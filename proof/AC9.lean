/-
  AC-9: arc consistency for constraints given as ranges ("runs").

  A machine-checked proof (Lean 4, core library only) that a model of the watch / event scheme
  of AC-9 computes the greatest arc-consistent subdomain, plus the arithmetic facts about aligned
  power-of-two blocks that the algorithm relies on.

  What is proved here
    * `ac9_correct`     every quiescent reachable state holds exactly the greatest
                        arc-consistent subdomain of the initial domains
    * `ac9_confluent`   so the result does not depend on the order of the steps
    * `Quiescent.step`  a quiescent state is final for the domains
    * `progress`        a state that is not quiescent can always take a step
    * `walk_exact`      the walk-up loop flags exactly the aligned blocks that died
    * `Greedy.count_le` a run of length `l < 2 ^ t` splits into at most `2 * t` blocks
    * `ac9_terminates`  there is no infinite execution; `steps_le` bounds its length
    * `code_steps_le`   under the implementation's policy (largest aligned block, and none on a
                        run that touches an end of the domain) an execution has at most
                        `2·e·d + Σ (2·B + 2)` steps, `B ≤ min(l, 2·⌊log₂ l⌋ + 2)` per run
    * `code_terminal`   and where that policy stops, the result is correct

  What is not proved here: the cost of a step in the implementation (its data structures), and
  the correspondence between this transition system and the Python or C++ code. For Python it is
  tested by `python/test_refinement.py`.
-/
set_option autoImplicit false

namespace AC9

/-! ## Networks and arc consistency -/

/-- A network over variables `V` and directed arcs `A`.

Variable `x` has positions `0 .. size x - 1` (its initial domain, sorted). On arc `a`, value `p`
of `src a` is supported by the positions of `dst a` inside its runs
`lo a p k .. hi a p k` for `k < len a p`. -/
structure Net (V A : Type) where
  size : V → Nat
  src : A → V
  dst : A → V
  len : A → Nat → Nat
  lo : A → Nat → Nat → Nat
  hi : A → Nat → Nat → Nat
  hi_lt : ∀ a p k, k < len a p → hi a p k < size (dst a)

section Definitions

variable {V A : Type} (N : Net V A) (Blk : Nat → Nat → Prop)

/-- Position `q` of `dst a` supports value `p` of `src a`. -/
def Supp (a : A) (p q : Nat) : Prop :=
  ∃ k, k < N.len a p ∧ N.lo a p k ≤ q ∧ q ≤ N.hi a p k

/-- `D` is a subdomain of the initial domains. -/
def Within (D : V → Nat → Prop) : Prop :=
  ∀ x q, D x q → q < N.size x

/-- Every value of `D` has a support in `D` on every arc. -/
def ArcConsistent (D : V → Nat → Prop) : Prop :=
  ∀ a p, D (N.src a) p → ∃ q, D (N.dst a) q ∧ Supp N a p q

/-! ## The state of the algorithm -/

/-- The single watch of a value on an arc.

* `idle r c`   between watches: the search stands at run `r`, position `c`
* `pre r h`    on run `r`, which reaches the low end of the domain; fires once `h` is swept
* `suf r l`    on run `r`, which reaches the high end of the domain; fires once `l` is swept
* `blk r b e`  on the block `b .. e` inside run `r`; fires once the block is flagged dead -/
inductive Watch where
  | idle (r c : Nat)
  | pre (r h : Nat)
  | suf (r l : Nat)
  | blk (r b e : Nat)

/-- Everything except the watches. `sweptHi x` is one more than the Python `swept_hi`, so that it
stays a natural number: positions `≥ sweptHi x` have been swept. `ev x p L R` is a queued
removal of `p` from `x` whose dead interval was `L .. R`. -/
structure Core (V : Type) where
  live : V → Nat → Prop
  flag : V → Nat → Nat → Prop
  sweptLo : V → Nat
  sweptHi : V → Nat
  ev : V → Nat → Nat → Nat → Prop

structure State (V A : Type) where
  core : Core V
  watch : A → Nat → Watch

/-- Runs `0 .. r - 1` of value `p` on arc `a` hold no live position. -/
def DeadRuns (live : V → Nat → Prop) (a : A) (p r : Nat) : Prop :=
  ∀ k, k < r → ∀ q, N.lo a p k ≤ q → q ≤ N.hi a p k → ¬ live (N.dst a) q

/-- Run `r` of value `p` on arc `a` holds no live position below `c`. -/
def DeadBelow (live : V → Nat → Prop) (a : A) (p r c : Nat) : Prop :=
  ∀ q, N.lo a p r ≤ q → q ≤ N.hi a p r → q < c → ¬ live (N.dst a) q

/-- What a watch promises about the runs it has already passed. -/
def WatchOK (live : V → Nat → Prop) (a : A) (p : Nat) : Watch → Prop
  | .idle r c => DeadRuns N live a p r ∧ DeadBelow N live a p r c
  | .pre r h => r < N.len a p ∧ h = N.hi a p r ∧
      (∀ q, q < N.lo a p r → ¬ live (N.dst a) q) ∧ DeadRuns N live a p r
  | .suf r l => r < N.len a p ∧ l = N.lo a p r ∧
      (∀ q, N.hi a p r < q → ¬ live (N.dst a) q) ∧ DeadRuns N live a p r
  | .blk r b e => r < N.len a p ∧ N.lo a p r ≤ b ∧ b ≤ e ∧ e ≤ N.hi a p r ∧ Blk b e ∧
      DeadRuns N live a p r ∧ DeadBelow N live a p r b

/-! ## Steps -/

/-- One move of the watch of value `p` on arc `a`: the body of `seek`, and the firing of a
watch whose bucket was swept or whose block was flagged. -/
inductive Move (c : Core V) (a : A) (p : Nat) : Watch → Watch → Prop
  /-- Run `r` reaches the low end of the domain: watch its high end. -/
  | regPre (r c0 : Nat) (hr : r < N.len a p)
      (hd : ∀ q, q < N.lo a p r → ¬ c.live (N.dst a) q) :
      Move c a p (.idle r c0) (.pre r (N.hi a p r))
  /-- Run `r` reaches the high end of the domain: watch its low end. -/
  | regSuf (r c0 : Nat) (hr : r < N.len a p)
      (hd : ∀ q, N.hi a p r < q → ¬ c.live (N.dst a) q) :
      Move c a p (.idle r c0) (.suf r (N.lo a p r))
  /-- Watch a block that starts at the cursor and stays inside run `r`. -/
  | regBlk (r c0 e : Nat) (hr : r < N.len a p) (hbe : max c0 (N.lo a p r) ≤ e)
      (he : e ≤ N.hi a p r) (hB : Blk (max c0 (N.lo a p r)) e) :
      Move c a p (.idle r c0) (.blk r (max c0 (N.lo a p r)) e)
  /-- Nothing live is left in run `r` from the cursor on: go to the next run. -/
  | skip (r c0 : Nat) (hr : r < N.len a p)
      (hd : ∀ q, N.lo a p r ≤ q → q ≤ N.hi a p r → c0 ≤ q → ¬ c.live (N.dst a) q) :
      Move c a p (.idle r c0) (.idle (r + 1) 0)
  /-- The low sweep has passed `h`. -/
  | firePre (r h : Nat) (hs : h < c.sweptLo (N.dst a)) :
      Move c a p (.pre r h) (.idle (r + 1) 0)
  /-- The high sweep has passed `l`. -/
  | fireSuf (r l : Nat) (hs : c.sweptHi (N.dst a) ≤ l) :
      Move c a p (.suf r l) (.idle (r + 1) 0)
  /-- The watched block has been flagged dead. -/
  | fireBlk (r b e : Nat) (hf : c.flag (N.dst a) b e) :
      Move c a p (.blk r b e) (.idle r (e + 1))

/-- A step that only moves the watch of `(a, p)`. -/
structure MoveStep (s s' : State V A) (a : A) (p : Nat) : Prop where
  core : s'.core = s.core
  move : Move N Blk s.core a p (s.watch a p) (s'.watch a p)
  frame : ∀ b q, ¬ (b = a ∧ q = p) → s'.watch b q = s.watch b q

/-- `drop`: value `p` of `src a` ran out of runs on arc `a`. It is removed, and the removal is
queued together with `L .. R`, the maximal dead interval around `p` (what `unlink` returns). -/
structure DropStep (s s' : State V A) (a : A) (p L R : Nat) : Prop where
  idle : ∃ r c0, s.watch a p = Watch.idle r c0 ∧ N.len a p ≤ r
  alive : s.core.live (N.src a) p
  live : ∀ y q, s'.core.live y q ↔ (s.core.live y q ∧ ¬ (y = N.src a ∧ q = p))
  lp : L ≤ p
  pr : p ≤ R
  rm : R < N.size (N.src a)
  dead : ∀ q, L ≤ q → q ≤ R → ¬ s'.core.live (N.src a) q
  left : L = 0 ∨ s'.core.live (N.src a) (L - 1)
  right : R + 1 = N.size (N.src a) ∨ s'.core.live (N.src a) (R + 1)
  ev : ∀ y q l r, s'.core.ev y q l r ↔
      (s.core.ev y q l r ∨ (y = N.src a ∧ q = p ∧ l = L ∧ r = R))
  flag : s'.core.flag = s.core.flag
  sweptLo : s'.core.sweptLo = s.core.sweptLo
  sweptHi : s'.core.sweptHi = s.core.sweptHi
  watch : s'.watch = s.watch

/-- Taking the removal `(x, p, L, R)` off the queue: advance the sweeps if the dead interval
touches an end of the domain, and flag every block around `p` that lies inside `L .. R`. -/
structure EventStep (s s' : State V A) (x : V) (p L R : Nat) : Prop where
  pending : s.core.ev x p L R
  live : s'.core.live = s.core.live
  ev : ∀ y q l r, s'.core.ev y q l r ↔
      (s.core.ev y q l r ∧ ¬ (y = x ∧ q = p ∧ l = L ∧ r = R))
  flag : ∀ y b e, s'.core.flag y b e ↔
      (s.core.flag y b e ∨ (y = x ∧ Blk b e ∧ b ≤ p ∧ p ≤ e ∧ L ≤ b ∧ e ≤ R))
  loFrame : ∀ y, y ≠ x → s'.core.sweptLo y = s.core.sweptLo y
  loHit : L = 0 → s'.core.sweptLo x = max (s.core.sweptLo x) (R + 1)
  loMiss : L ≠ 0 → s'.core.sweptLo x = s.core.sweptLo x
  hiFrame : ∀ y, y ≠ x → s'.core.sweptHi y = s.core.sweptHi y
  hiHit : R + 1 = N.size x → s'.core.sweptHi x = min (s.core.sweptHi x) L
  hiMiss : R + 1 ≠ N.size x → s'.core.sweptHi x = s.core.sweptHi x
  watch : s'.watch = s.watch

inductive Step : State V A → State V A → Prop
  | move {s s' : State V A} (a : A) (p : Nat) : MoveStep N Blk s s' a p → Step s s'
  | drop {s s' : State V A} (a : A) (p L R : Nat) : DropStep N s s' a p L R → Step s s'
  | event {s s' : State V A} (x : V) (p L R : Nat) : EventStep N Blk s s' x p L R → Step s s'

/-- Full domains, nothing flagged, swept or queued, every search at its start. -/
structure Init (s : State V A) : Prop where
  live : ∀ x q, s.core.live x q ↔ q < N.size x
  flag : ∀ x b e, ¬ s.core.flag x b e
  sweptLo : ∀ x, s.core.sweptLo x = 0
  sweptHi : ∀ x, s.core.sweptHi x = N.size x
  ev : ∀ x p L R, ¬ s.core.ev x p L R
  watch : ∀ a p, s.watch a p = Watch.idle 0 0

inductive Reach : State V A → Prop
  | init {s : State V A} : Init N s → Reach s
  | step {s s' : State V A} : Reach s → Step N Blk s s' → Reach s'

/-- A watch that is registered and has not been made stale. -/
def Settled (c : Core V) (a : A) : Watch → Prop
  | .idle _ _ => False
  | .pre _ h => c.sweptLo (N.dst a) ≤ h
  | .suf _ l => l < c.sweptHi (N.dst a)
  | .blk _ b e => ¬ c.flag (N.dst a) b e

/-- The queue is empty and every live value holds a settled watch on every arc. -/
structure Quiescent (s : State V A) : Prop where
  noEvents : ∀ x p L R, ¬ s.core.ev x p L R
  settled : ∀ a p, s.core.live (N.src a) p → Settled N s.core a (s.watch a p)

/-! ## Invariants -/

structure CoreInv (c : Core V) : Prop where
  within : ∀ x q, c.live x q → q < N.size x
  /-- A queued removal remembers an interval that is dead. -/
  evOK : ∀ x p L R, c.ev x p L R →
      L ≤ p ∧ p ≤ R ∧ R < N.size x ∧ ∀ q, L ≤ q → q ≤ R → ¬ c.live x q
  flagDead : ∀ x b e, c.flag x b e → ∀ q, b ≤ q → q ≤ e → ¬ c.live x q
  sweptLoDead : ∀ x q, q < c.sweptLo x → ¬ c.live x q
  sweptHiDead : ∀ x q, c.sweptHi x ≤ q → ¬ c.live x q
  /-- A dead block that is not flagged yet is covered by a queued removal. -/
  pendBlk : ∀ x b e, Blk b e → b ≤ e → e < N.size x →
      (∀ q, b ≤ q → q ≤ e → ¬ c.live x q) → ¬ c.flag x b e →
      ∃ p L R, c.ev x p L R ∧ b ≤ p ∧ p ≤ e ∧ L ≤ b ∧ e ≤ R
  /-- A dead prefix that is not swept yet is covered by a queued removal. -/
  pendLo : ∀ x h, h < N.size x → (∀ q, q ≤ h → ¬ c.live x q) → c.sweptLo x ≤ h →
      ∃ p R, c.ev x p 0 R ∧ h ≤ R
  /-- A dead suffix that is not swept yet is covered by a queued removal. -/
  pendHi : ∀ x l, (∀ q, l ≤ q → ¬ c.live x q) → l < c.sweptHi x →
      ∃ p L R, c.ev x p L R ∧ R + 1 = N.size x ∧ L ≤ l

structure Inv (s : State V A) : Prop where
  core : CoreInv N Blk s.core
  watch : ∀ a p, WatchOK N Blk s.core.live a p (s.watch a p)
  /-- Nothing that belongs to an arc-consistent subdomain has been removed. -/
  sound : ∀ E, Within N E → ArcConsistent N E → ∀ x q, E x q → s.core.live x q

end Definitions

section Proofs

variable {V A : Type} {N : Net V A} {Blk : Nat → Nat → Prop}

theorem DeadRuns.mono {live live' : V → Nat → Prop} (h : ∀ y q, live' y q → live y q)
    {a : A} {p r : Nat} (d : DeadRuns N live a p r) : DeadRuns N live' a p r :=
  fun k hk q h1 h2 hl => d k hk q h1 h2 (h _ _ hl)

theorem DeadBelow.mono {live live' : V → Nat → Prop} (h : ∀ y q, live' y q → live y q)
    {a : A} {p r c : Nat} (d : DeadBelow N live a p r c) : DeadBelow N live' a p r c :=
  fun q h1 h2 h3 hl => d q h1 h2 h3 (h _ _ hl)

/-- Removing values never breaks a watch's promise. -/
theorem WatchOK.mono {live live' : V → Nat → Prop} (h : ∀ y q, live' y q → live y q)
    {a : A} {p : Nat} {w : Watch} (ok : WatchOK N Blk live a p w) :
    WatchOK N Blk live' a p w := by
  cases w with
  | idle r c =>
    obtain ⟨h1, h2⟩ := ok
    exact ⟨h1.mono h, h2.mono h⟩
  | pre r t =>
    obtain ⟨h1, h2, h3, h4⟩ := ok
    exact ⟨h1, h2, fun q hq hl => h3 q hq (h _ _ hl), h4.mono h⟩
  | suf r l =>
    obtain ⟨h1, h2, h3, h4⟩ := ok
    exact ⟨h1, h2, fun q hq hl => h3 q hq (h _ _ hl), h4.mono h⟩
  | blk r b e =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ok
    exact ⟨h1, h2, h3, h4, h5, h6.mono h, h7.mono h⟩

/-- A move leaves the watch with a promise that holds. -/
theorem Move.ok {c : Core V} (inv : CoreInv N Blk c) {a : A} {p : Nat} {w w' : Watch}
    (ok : WatchOK N Blk c.live a p w) (m : Move N Blk c a p w w') :
    WatchOK N Blk c.live a p w' := by
  cases m with
  | regPre r c0 hr hd =>
    obtain ⟨h1, _⟩ := ok
    exact ⟨hr, rfl, hd, h1⟩
  | regSuf r c0 hr hd =>
    obtain ⟨h1, _⟩ := ok
    exact ⟨hr, rfl, hd, h1⟩
  | regBlk r c0 e hr hbe he hB =>
    obtain ⟨h1, h2⟩ := ok
    refine ⟨hr, Nat.le_max_right _ _, hbe, he, hB, h1, ?_⟩
    intro q hq1 hq2 hq3
    exact h2 q hq1 hq2 (by omega)
  | skip r c0 hr hd =>
    obtain ⟨h1, h2⟩ := ok
    refine ⟨?_, ?_⟩
    · intro k hk q hq1 hq2
      by_cases hkr : k < r
      · exact h1 k hkr q hq1 hq2
      · have hkeq : k = r := by omega
        subst hkeq
        by_cases hq : q < c0
        · exact h2 q hq1 hq2 hq
        · exact hd q hq1 hq2 (by omega)
    · intro q _ _ hq3
      exact absurd hq3 (Nat.not_lt_zero q)
  | firePre r h hs =>
    obtain ⟨_, h2, _, h4⟩ := ok
    refine ⟨?_, ?_⟩
    · intro k hk q hq1 hq2
      by_cases hkr : k < r
      · exact h4 k hkr q hq1 hq2
      · have hkeq : k = r := by omega
        subst hkeq
        exact inv.sweptLoDead _ q (by omega)
    · intro q _ _ hq3
      exact absurd hq3 (Nat.not_lt_zero q)
  | fireSuf r l hs =>
    obtain ⟨_, h2, _, h4⟩ := ok
    refine ⟨?_, ?_⟩
    · intro k hk q hq1 hq2
      by_cases hkr : k < r
      · exact h4 k hkr q hq1 hq2
      · have hkeq : k = r := by omega
        subst hkeq
        exact inv.sweptHiDead _ q (by omega)
    · intro q _ _ hq3
      exact absurd hq3 (Nat.not_lt_zero q)
  | fireBlk r b e hf =>
    obtain ⟨_, _, _, _, _, h6, h7⟩ := ok
    refine ⟨h6, ?_⟩
    intro q hq1 hq2 hq3
    by_cases hq : q < b
    · exact h7 q hq1 hq2 hq
    · exact inv.flagDead _ b e hf q (by omega) (by omega)

/-! ### The invariants hold initially -/

theorem Init.inv {s : State V A} (i : Init N s) : Inv N Blk s := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun x q h => (i.live x q).mp h
  · exact fun x p L R h => absurd h (i.ev x p L R)
  · exact fun x b e h => absurd h (i.flag x b e)
  · intro x q h
    rw [i.sweptLo] at h
    exact absurd h (Nat.not_lt_zero q)
  · intro x q h hl
    rw [i.sweptHi] at h
    have := (i.live x q).mp hl
    omega
  · intro x b e _ hbe he hdead _
    exact absurd ((i.live x e).mpr he) (hdead e hbe (Nat.le_refl e))
  · intro x h hh hdead _
    exact absurd ((i.live x h).mpr hh) (hdead h (Nat.le_refl h))
  · intro x l hdead hs
    rw [i.sweptHi] at hs
    exact absurd ((i.live x l).mpr hs) (hdead l (Nat.le_refl l))
  · intro a p
    rw [i.watch]
    exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun q _ _ h => absurd h (Nat.not_lt_zero q)⟩
  · exact fun E hE _ x q h => (i.live x q).mpr (hE x q h)

/-! ### `drop` preserves the invariants -/

theorem DropStep.coreInv {s s' : State V A} {a : A} {p L R : Nat}
    (d : DropStep N s s' a p L R) (inv : CoreInv N Blk s.core) : CoreInv N Blk s'.core := by
  have sub : ∀ y q, s'.core.live y q → s.core.live y q := fun y q h => ((d.live y q).mp h).1
  have keep : ∀ y q, s.core.live y q → ¬ (y = N.src a ∧ q = p) → s'.core.live y q :=
    fun y q h hne => (d.live y q).mpr ⟨h, hne⟩
  have old : ∀ y q l r, s.core.ev y q l r → s'.core.ev y q l r :=
    fun y q l r h => (d.ev y q l r).mpr (Or.inl h)
  have new : s'.core.ev (N.src a) p L R := (d.ev _ _ _ _).mpr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  have hlp := d.lp
  have hpr := d.pr
  have hrm := d.rm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x q h => inv.within x q (sub x q h)
  · intro x q l r h
    rcases (d.ev x q l r).mp h with h | ⟨hx, hq, hl, hr⟩
    · obtain ⟨h1, h2, h3, h4⟩ := inv.evOK x q l r h
      exact ⟨h1, h2, h3, fun t ht1 ht2 hlive => h4 t ht1 ht2 (sub _ _ hlive)⟩
    · rw [hx, hq, hl, hr]
      exact ⟨d.lp, d.pr, d.rm, d.dead⟩
  · intro x b e h q h1 h2 hlive
    rw [d.flag] at h
    exact inv.flagDead x b e h q h1 h2 (sub _ _ hlive)
  · intro x q h hlive
    rw [d.sweptLo] at h
    exact inv.sweptLoDead x q h (sub _ _ hlive)
  · intro x q h hlive
    rw [d.sweptHi] at h
    exact inv.sweptHiDead x q h (sub _ _ hlive)
  · -- a block that just became dead contains `p`, hence lies inside the maximal interval
    intro x b e hB hbe he hdead hnf
    rw [d.flag] at hnf
    by_cases hin : x = N.src a ∧ b ≤ p ∧ p ≤ e
    · obtain ⟨hx, hbp, hpe⟩ := hin
      rw [hx] at hdead he ⊢
      refine ⟨p, L, R, new, hbp, hpe, ?_, ?_⟩
      · rcases d.left with h0 | hlive
        · omega
        · by_cases hLb : L ≤ b
          · exact hLb
          · exact absurd hlive (hdead (L - 1) (by omega) (by omega))
      · rcases d.right with hm | hlive
        · omega
        · by_cases hRe : e ≤ R
          · exact hRe
          · exact absurd hlive (hdead (R + 1) (by omega) (by omega))
    · have hdead' : ∀ q, b ≤ q → q ≤ e → ¬ s.core.live x q := by
        intro q h1 h2 hlive
        refine hdead q h1 h2 (keep x q hlive ?_)
        intro hxq
        exact hin ⟨hxq.1, by have := hxq.2; omega, by have := hxq.2; omega⟩
      obtain ⟨p', L', R', hev, h1, h2, h3, h4⟩ := inv.pendBlk x b e hB hbe he hdead' hnf
      exact ⟨p', L', R', old _ _ _ _ hev, h1, h2, h3, h4⟩
  · intro x h hh hdead hs
    rw [d.sweptLo] at hs
    by_cases hin : x = N.src a ∧ p ≤ h
    · obtain ⟨hx, hph⟩ := hin
      rw [hx] at hdead hh ⊢
      have hL : L = 0 := by
        rcases d.left with h0 | hlive
        · exact h0
        · exact absurd hlive (hdead (L - 1) (by omega))
      have hR : h ≤ R := by
        rcases d.right with hm | hlive
        · omega
        · by_cases hRh : h ≤ R
          · exact hRh
          · exact absurd hlive (hdead (R + 1) (by omega))
      rw [hL] at new
      exact ⟨p, R, new, hR⟩
    · have hdead' : ∀ q, q ≤ h → ¬ s.core.live x q := by
        intro q h1 hlive
        refine hdead q h1 (keep x q hlive ?_)
        intro hxq
        exact hin ⟨hxq.1, by have := hxq.2; omega⟩
      obtain ⟨p', R', hev, h1⟩ := inv.pendLo x h hh hdead' hs
      exact ⟨p', R', old _ _ _ _ hev, h1⟩
  · intro x l hdead hs
    rw [d.sweptHi] at hs
    by_cases hin : x = N.src a ∧ l ≤ p
    · obtain ⟨hx, hlp'⟩ := hin
      rw [hx] at hdead ⊢
      refine ⟨p, L, R, new, ?_, ?_⟩
      · rcases d.right with hm | hlive
        · exact hm
        · exact absurd hlive (hdead (R + 1) (by omega))
      · rcases d.left with h0 | hlive
        · omega
        · by_cases hLl : L ≤ l
          · exact hLl
          · exact absurd hlive (hdead (L - 1) (by omega))
    · have hdead' : ∀ q, l ≤ q → ¬ s.core.live x q := by
        intro q h1 hlive
        refine hdead q h1 (keep x q hlive ?_)
        intro hxq
        exact hin ⟨hxq.1, by have := hxq.2; omega⟩
      obtain ⟨p', L', R', hev, h1, h2⟩ := inv.pendHi x l hdead' hs
      exact ⟨p', L', R', old _ _ _ _ hev, h1, h2⟩

theorem DropStep.inv {s s' : State V A} {a : A} {p L R : Nat}
    (d : DropStep N s s' a p L R) (inv : Inv N Blk s) : Inv N Blk s' := by
  have sub : ∀ y q, s'.core.live y q → s.core.live y q := fun y q h => ((d.live y q).mp h).1
  refine ⟨d.coreInv inv.core, ?_, ?_⟩
  · intro b q
    rw [d.watch]
    exact (inv.watch b q).mono sub
  · -- the dropped value has no support left, so no arc-consistent subdomain contains it
    intro E hE hAC x q h
    refine (d.live x q).mpr ⟨inv.sound E hE hAC x q h, ?_⟩
    intro hxq
    rw [hxq.1, hxq.2] at h
    obtain ⟨t, hEt, k, hk, h1, h2⟩ := hAC a p h
    obtain ⟨r, c0, hw, hlen⟩ := d.idle
    have ok := inv.watch a p
    rw [hw] at ok
    obtain ⟨hruns, _⟩ := ok
    exact hruns k (by omega) t h1 h2 (inv.sound E hE hAC _ t hEt)

/-! ### Taking a removal off the queue preserves the invariants -/

theorem EventStep.coreInv {s s' : State V A} {x : V} {p L R : Nat}
    (st : EventStep N Blk s s' x p L R) (inv : CoreInv N Blk s.core) :
    CoreInv N Blk s'.core := by
  obtain ⟨hLp, hpR, hRm, hdeadLR⟩ := inv.evOK x p L R st.pending
  have lo_le : ∀ y, s.core.sweptLo y ≤ s'.core.sweptLo y := by
    intro y
    by_cases hy : y = x
    · rw [hy]
      by_cases hL : L = 0
      · rw [st.loHit hL]; exact Nat.le_max_left _ _
      · rw [st.loMiss hL]; exact Nat.le_refl _
    · rw [st.loFrame y hy]; exact Nat.le_refl _
  have hi_le : ∀ y, s'.core.sweptHi y ≤ s.core.sweptHi y := by
    intro y
    by_cases hy : y = x
    · rw [hy]
      by_cases hR : R + 1 = N.size x
      · rw [st.hiHit hR]; exact Nat.min_le_left _ _
      · rw [st.hiMiss hR]; exact Nat.le_refl _
    · rw [st.hiFrame y hy]; exact Nat.le_refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y q h
    rw [st.live] at h
    exact inv.within y q h
  · intro y q l r h
    rw [st.live]
    exact inv.evOK y q l r ((st.ev y q l r).mp h).1
  · -- new flags lie inside the dead interval of the removal
    intro y b e h q h1 h2
    rw [st.live]
    rcases (st.flag y b e).mp h with h | ⟨hy, _, hbp, hpe, hLb, heR⟩
    · exact inv.flagDead y b e h q h1 h2
    · rw [hy]
      exact hdeadLR q (by omega) (by omega)
  · intro y q h
    rw [st.live]
    by_cases hy : y = x
    · rw [hy] at h ⊢
      by_cases hL : L = 0
      · rw [st.loHit hL] at h
        by_cases hq : q < s.core.sweptLo x
        · exact inv.sweptLoDead x q hq
        · exact hdeadLR q (by omega) (by omega)
      · rw [st.loMiss hL] at h
        exact inv.sweptLoDead x q h
    · rw [st.loFrame y hy] at h
      exact inv.sweptLoDead y q h
  · intro y q h
    rw [st.live]
    by_cases hy : y = x
    · rw [hy] at h ⊢
      by_cases hR : R + 1 = N.size x
      · rw [st.hiHit hR] at h
        by_cases hq : s.core.sweptHi x ≤ q
        · exact inv.sweptHiDead x q hq
        · by_cases hqR : q ≤ R
          · exact hdeadLR q (by omega) hqR
          · intro hlive
            have := inv.within x q hlive
            omega
      · rw [st.hiMiss hR] at h
        exact inv.sweptHiDead x q h
    · rw [st.hiFrame y hy] at h
      exact inv.sweptHiDead y q h
  · -- the removal that covered a dead block is the one that flags it
    intro y b e hB hbe he hdead hnf
    rw [st.live] at hdead
    have hnf' : ¬ s.core.flag y b e := fun hf => hnf ((st.flag y b e).mpr (Or.inl hf))
    obtain ⟨p', L', R', hev, h1, h2, h3, h4⟩ := inv.pendBlk y b e hB hbe he hdead hnf'
    by_cases hsame : y = x ∧ p' = p ∧ L' = L ∧ R' = R
    · obtain ⟨hy, hp', hL', hR'⟩ := hsame
      rw [hp'] at h1 h2
      rw [hL'] at h3
      rw [hR'] at h4
      exact absurd ((st.flag y b e).mpr (Or.inr ⟨hy, hB, h1, h2, h3, h4⟩)) hnf
    · exact ⟨p', L', R', (st.ev y p' L' R').mpr ⟨hev, hsame⟩, h1, h2, h3, h4⟩
  · intro y h hh hdead hs
    rw [st.live] at hdead
    obtain ⟨p', R', hev, h1⟩ := inv.pendLo y h hh hdead (Nat.le_trans (lo_le y) hs)
    by_cases hsame : y = x ∧ p' = p ∧ 0 = L ∧ R' = R
    · obtain ⟨hy, _, hL', hR'⟩ := hsame
      rw [hy] at hs
      have := st.loHit hL'.symm
      exfalso
      omega
    · exact ⟨p', R', (st.ev y p' 0 R').mpr ⟨hev, hsame⟩, h1⟩
  · intro y l hdead hs
    rw [st.live] at hdead
    obtain ⟨p', L', R', hev, h1, h2⟩ :=
      inv.pendHi y l hdead (Nat.lt_of_lt_of_le hs (hi_le y))
    by_cases hsame : y = x ∧ p' = p ∧ L' = L ∧ R' = R
    · obtain ⟨hy, _, hL', hR'⟩ := hsame
      rw [hy] at hs h1
      rw [hR'] at h1
      have := st.hiHit h1
      exfalso
      omega
    · exact ⟨p', L', R', (st.ev y p' L' R').mpr ⟨hev, hsame⟩, h1, h2⟩

theorem EventStep.inv {s s' : State V A} {x : V} {p L R : Nat}
    (st : EventStep N Blk s s' x p L R) (inv : Inv N Blk s) : Inv N Blk s' := by
  refine ⟨st.coreInv inv.core, ?_, ?_⟩
  · intro b q
    rw [st.watch, st.live]
    exact inv.watch b q
  · intro E hE hAC y q h
    rw [st.live]
    exact inv.sound E hE hAC y q h

theorem MoveStep.inv {s s' : State V A} {a : A} {p : Nat}
    (m : MoveStep N Blk s s' a p) (inv : Inv N Blk s) : Inv N Blk s' := by
  refine ⟨?_, ?_, ?_⟩
  · rw [m.core]
    exact inv.core
  · intro b q
    rw [m.core]
    by_cases h : b = a ∧ q = p
    · rw [h.1, h.2]
      exact Move.ok inv.core (inv.watch a p) m.move
    · rw [m.frame b q h]
      exact inv.watch b q
  · intro E hE hAC x q h
    rw [m.core]
    exact inv.sound E hE hAC x q h

theorem Reach.inv {s : State V A} (h : Reach N Blk s) : Inv N Blk s := by
  induction h with
  | init i => exact i.inv
  | step _ st ih =>
    cases st with
    | move a p m => exact m.inv ih
    | drop a p L R d => exact d.inv ih
    | event x p L R e => exact e.inv ih

/-! ## Correctness -/

/-- Soundness: no value of an arc-consistent subdomain is ever removed. -/
theorem sound {s : State V A} (hr : Reach N Blk s) {E : V → Nat → Prop}
    (hE : Within N E) (hAC : ArcConsistent N E) : ∀ x q, E x q → s.core.live x q :=
  hr.inv.sound E hE hAC

/-- Completeness: once the queue is empty and the watches are settled, what is left is
arc consistent. -/
theorem complete {s : State V A} (hr : Reach N Blk s) (hq : Quiescent N s) :
    ArcConsistent N s.core.live := by
  have inv := hr.inv
  intro a p hp
  have hs := hq.settled a p hp
  have ok := inv.watch a p
  cases hw : s.watch a p with
  | idle r c =>
    rw [hw] at hs
    exact False.elim hs
  | pre r h =>
    rw [hw] at hs ok
    obtain ⟨hr', hh, hlo, _⟩ := ok
    have hs' : s.core.sweptLo (N.dst a) ≤ h := hs
    by_cases hex : ∃ q, s.core.live (N.dst a) q ∧ N.lo a p r ≤ q ∧ q ≤ N.hi a p r
    · obtain ⟨q, hl, h1, h2⟩ := hex
      exact ⟨q, hl, r, hr', h1, h2⟩
    · exfalso
      have hdead : ∀ q, q ≤ h → ¬ s.core.live (N.dst a) q := by
        intro q hq hl
        by_cases h1 : q < N.lo a p r
        · exact hlo q h1 hl
        · exact hex ⟨q, hl, by omega, by omega⟩
      have hsize : h < N.size (N.dst a) := by
        rw [hh]
        exact N.hi_lt a p r hr'
      obtain ⟨p', R', hev, _⟩ := inv.core.pendLo (N.dst a) h hsize hdead hs'
      exact hq.noEvents _ _ _ _ hev
  | suf r l =>
    rw [hw] at hs ok
    obtain ⟨hr', hl', hhi, _⟩ := ok
    have hs' : l < s.core.sweptHi (N.dst a) := hs
    by_cases hex : ∃ q, s.core.live (N.dst a) q ∧ N.lo a p r ≤ q ∧ q ≤ N.hi a p r
    · obtain ⟨q, hl, h1, h2⟩ := hex
      exact ⟨q, hl, r, hr', h1, h2⟩
    · exfalso
      have hdead : ∀ q, l ≤ q → ¬ s.core.live (N.dst a) q := by
        intro q hq hl
        by_cases h1 : N.hi a p r < q
        · exact hhi q h1 hl
        · exact hex ⟨q, hl, by omega, by omega⟩
      obtain ⟨p', L', R', hev, _⟩ := inv.core.pendHi (N.dst a) l hdead hs'
      exact hq.noEvents _ _ _ _ hev
  | blk r b e =>
    rw [hw] at hs ok
    obtain ⟨hr', hlb, hbe, heh, hB, _, _⟩ := ok
    have hs' : ¬ s.core.flag (N.dst a) b e := hs
    by_cases hex : ∃ q, s.core.live (N.dst a) q ∧ b ≤ q ∧ q ≤ e
    · obtain ⟨q, hl, h1, h2⟩ := hex
      exact ⟨q, hl, r, hr', by omega, by omega⟩
    · exfalso
      have hdead : ∀ q, b ≤ q → q ≤ e → ¬ s.core.live (N.dst a) q :=
        fun q h1 h2 hl => hex ⟨q, hl, h1, h2⟩
      have hsize : e < N.size (N.dst a) := Nat.lt_of_le_of_lt heh (N.hi_lt a p r hr')
      obtain ⟨p', L', R', hev, _⟩ := inv.core.pendBlk (N.dst a) b e hB hbe hsize hdead hs'
      exact hq.noEvents _ _ _ _ hev

/-- **Main theorem.** In every quiescent reachable state the live values are the greatest
arc-consistent subdomain of the initial domains. It holds for every block family `Blk`. -/
theorem ac9_correct {s : State V A} (hr : Reach N Blk s) (hq : Quiescent N s) :
    Within N s.core.live ∧ ArcConsistent N s.core.live ∧
      ∀ E, Within N E → ArcConsistent N E → ∀ x q, E x q → s.core.live x q :=
  ⟨hr.inv.core.within, complete hr hq, hr.inv.sound⟩

/-- The result does not depend on the order in which the steps were taken. -/
theorem ac9_confluent {s₁ s₂ : State V A} (h₁ : Reach N Blk s₁) (q₁ : Quiescent N s₁)
    (h₂ : Reach N Blk s₂) (q₂ : Quiescent N s₂) :
    ∀ x q, s₁.core.live x q ↔ s₂.core.live x q := by
  obtain ⟨w₁, c₁, g₁⟩ := ac9_correct h₁ q₁
  obtain ⟨w₂, c₂, g₂⟩ := ac9_correct h₂ q₂
  exact fun x q => ⟨g₂ _ w₁ c₁ x q, g₁ _ w₂ c₂ x q⟩

/-! ## Quiescent states are final, and only they are -/

theorem Move.not_settled {c : Core V} {a : A} {p : Nat} {w w' : Watch}
    (m : Move N Blk c a p w w') (hs : Settled N c a w) : False := by
  cases m with
  | regPre r c0 hr hd => exact hs
  | regSuf r c0 hr hd => exact hs
  | regBlk r c0 e hr hbe he hB => exact hs
  | skip r c0 hr hd => exact hs
  | firePre r h hlt =>
    have hs' : c.sweptLo (N.dst a) ≤ h := hs
    omega
  | fireSuf r l hle =>
    have hs' : l < c.sweptHi (N.dst a) := hs
    omega
  | fireBlk r b e hf => exact hs hf

/-- From a quiescent state no step changes the domains, and the state stays quiescent. -/
theorem Quiescent.step {s s' : State V A} (hq : Quiescent N s) (st : Step N Blk s s') :
    s'.core = s.core ∧ Quiescent N s' := by
  cases st with
  | move a p m =>
    refine ⟨m.core, ?_, ?_⟩
    · intro x q L R
      rw [m.core]
      exact hq.noEvents x q L R
    · intro b q hl
      rw [m.core] at hl ⊢
      by_cases h : b = a ∧ q = p
      · rw [h.1, h.2] at hl
        exact False.elim (m.move.not_settled (hq.settled a p hl))
      · rw [m.frame b q h]
        exact hq.settled b q hl
  | drop a p L R d =>
    obtain ⟨r, c0, hw, _⟩ := d.idle
    have hs := hq.settled a p d.alive
    rw [hw] at hs
    exact False.elim hs
  | event x p L R e => exact absurd e.pending (hq.noEvents x p L R)

/-- The maximal dead interval to the left of a dead position. -/
theorem exists_left (D : Nat → Prop) (p : Nat) :
    ∀ l, l ≤ p → (∀ q, l ≤ q → q ≤ p → ¬ D q) →
      ∃ L, L ≤ l ∧ (∀ q, L ≤ q → q ≤ p → ¬ D q) ∧ (L = 0 ∨ D (L - 1)) := by
  intro l
  induction l with
  | zero =>
    intro _ h
    exact ⟨0, Nat.le_refl 0, h, Or.inl rfl⟩
  | succ l ih =>
    intro hl h
    by_cases hD : D l
    · exact ⟨l + 1, Nat.le_refl _, h, Or.inr (by rw [Nat.add_sub_cancel]; exact hD)⟩
    · have h' : ∀ q, l ≤ q → q ≤ p → ¬ D q := by
        intro q h1 h2
        by_cases hq : q = l
        · rw [hq]; exact hD
        · exact h q (by omega) h2
      obtain ⟨L, hL, hdead, hmax⟩ := ih (by omega) h'
      exact ⟨L, by omega, hdead, hmax⟩

/-- The maximal dead interval to the right of a dead position. -/
theorem exists_right (D : Nat → Prop) (p m : Nat) :
    ∀ n R, R + n + 1 = m → p ≤ R → (∀ q, p ≤ q → q ≤ R → ¬ D q) →
      ∃ R', R ≤ R' ∧ R' < m ∧ (∀ q, p ≤ q → q ≤ R' → ¬ D q) ∧ (R' + 1 = m ∨ D (R' + 1)) := by
  intro n
  induction n with
  | zero =>
    intro R hR _ h
    exact ⟨R, Nat.le_refl R, by omega, h, Or.inl (by omega)⟩
  | succ n ih =>
    intro R hR hpR h
    by_cases hD : D (R + 1)
    · exact ⟨R, Nat.le_refl R, by omega, h, Or.inr hD⟩
    · have h' : ∀ q, p ≤ q → q ≤ R + 1 → ¬ D q := by
        intro q h1 h2
        by_cases hq : q = R + 1
        · rw [hq]; exact hD
        · exact h q h1 (by omega)
      obtain ⟨R', hR', hlt, hdead, hmax⟩ := ih (R + 1) (by omega) (by omega) h'
      exact ⟨R', by omega, hlt, hdead, hmax⟩

open Classical in
/-- A move that is enabled can be taken; it changes the watch of `(a, p)` and no other. -/
theorem exists_move' (s : State V A) (a : A) (p : Nat) {w w' : Watch} (hw : s.watch a p = w)
    (m : Move N Blk s.core a p w w') :
    ∃ s', Step N Blk s s' ∧ s'.watch a p = w' ∧
      ∀ b q, ¬ (b = a ∧ q = p) → s'.watch b q = s.watch b q := by
  refine ⟨⟨s.core, fun b q => if b = a ∧ q = p then w' else s.watch b q⟩,
    Step.move a p ⟨rfl, ?_, ?_⟩, ite_eq_left ⟨rfl, rfl⟩, fun b q h => ite_eq_right h⟩
  · have h : (if a = a ∧ p = p then w' else s.watch a p) = w' := ite_eq_left ⟨rfl, rfl⟩
    rw [hw]
    show Move N Blk s.core a p w (if a = a ∧ p = p then w' else s.watch a p)
    rw [h]
    exact m
  · intro b q h
    exact ite_eq_right h

theorem exists_move (s : State V A) (a : A) (p : Nat) {w w' : Watch} (hw : s.watch a p = w)
    (m : Move N Blk s.core a p w w') : ∃ s', Step N Blk s s' :=
  let ⟨s', h, _⟩ := exists_move' s a p hw m
  ⟨s', h⟩

open Classical in
/-- A queued removal can be taken off the queue; no watch changes. -/
theorem exists_event' (s : State V A) (x : V) (p L R : Nat) (hev : s.core.ev x p L R) :
    ∃ s', Step N Blk s s' ∧ s'.watch = s.watch := by
  refine ⟨⟨⟨s.core.live,
      fun y b e => s.core.flag y b e ∨ (y = x ∧ Blk b e ∧ b ≤ p ∧ p ≤ e ∧ L ≤ b ∧ e ≤ R),
      fun y => if y = x ∧ L = 0 then max (s.core.sweptLo y) (R + 1) else s.core.sweptLo y,
      fun y => if y = x ∧ R + 1 = N.size x then min (s.core.sweptHi y) L else s.core.sweptHi y,
      fun y q l r => s.core.ev y q l r ∧ ¬ (y = x ∧ q = p ∧ l = L ∧ r = R)⟩, s.watch⟩,
    Step.event x p L R
      ⟨hev, rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, rfl⟩
  · intro y hy
    exact ite_eq_right (fun h => hy h.1)
  · intro hL
    exact ite_eq_left ⟨rfl, hL⟩
  · intro hL
    exact ite_eq_right (fun h => hL h.2)
  · intro y hy
    exact ite_eq_right (fun h => hy h.1)
  · intro hR
    exact ite_eq_left ⟨rfl, hR⟩
  · intro hR
    exact ite_eq_right (fun h => hR h.2)

theorem exists_event (s : State V A) (x : V) (p L R : Nat) (hev : s.core.ev x p L R) :
    ∃ s', Step N Blk s s' :=
  let ⟨s', h, _⟩ := exists_event' (Blk := Blk) s x p L R hev
  ⟨s', h⟩

/-- A live value whose search ran out of runs can be removed; no watch changes. -/
theorem exists_drop' {s : State V A} (inv : CoreInv N Blk s.core) (a : A) (p r c0 : Nat)
    (hw : s.watch a p = Watch.idle r c0) (hlen : N.len a p ≤ r)
    (hp : s.core.live (N.src a) p) : ∃ s', Step N Blk s s' ∧ s'.watch = s.watch := by
  have hpm : p < N.size (N.src a) := inv.within _ _ hp
  have hDp : ∀ q, p ≤ q → q ≤ p →
      ¬ (s.core.live (N.src a) q ∧ ¬ (N.src a = N.src a ∧ q = p)) :=
    fun q h1 h2 h => h.2 ⟨rfl, by omega⟩
  obtain ⟨L, hLp, hdeadL, hmaxL⟩ :=
    exists_left (fun q => s.core.live (N.src a) q ∧ ¬ (N.src a = N.src a ∧ q = p)) p p
      (Nat.le_refl p) hDp
  obtain ⟨R, hpR, hRm, hdeadR, hmaxR⟩ :=
    exists_right (fun q => s.core.live (N.src a) q ∧ ¬ (N.src a = N.src a ∧ q = p)) p
      (N.size (N.src a)) (N.size (N.src a) - 1 - p) p (by omega) (Nat.le_refl p) hDp
  refine ⟨⟨⟨fun y q => s.core.live y q ∧ ¬ (y = N.src a ∧ q = p), s.core.flag,
      s.core.sweptLo, s.core.sweptHi,
      fun y q l r => s.core.ev y q l r ∨ (y = N.src a ∧ q = p ∧ l = L ∧ r = R)⟩, s.watch⟩,
    Step.drop a p L R
      ⟨⟨r, c0, hw, hlen⟩, hp, fun _ _ => Iff.rfl, hLp, hpR, hRm, ?_, hmaxL, hmaxR,
        fun _ _ _ _ => Iff.rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  intro q h1 h2
  by_cases hq : q ≤ p
  · exact hdeadL q h1 hq
  · exact hdeadR q (by omega) h2

theorem exists_drop {s : State V A} (inv : CoreInv N Blk s.core) (a : A) (p r c0 : Nat)
    (hw : s.watch a p = Watch.idle r c0) (hlen : N.len a p ≤ r)
    (hp : s.core.live (N.src a) p) : ∃ s', Step N Blk s s' :=
  let ⟨s', h, _⟩ := exists_drop' inv a p r c0 hw hlen hp
  ⟨s', h⟩

/-- Deadlock freedom: a reachable state in which no step is possible is quiescent. It needs
only that every single position is a block. -/
theorem stuck_quiescent (hB : ∀ b, Blk b b) {s : State V A} (hr : Reach N Blk s)
    (hstuck : ¬ ∃ s', Step N Blk s s') : Quiescent N s := by
  have inv := hr.inv
  refine ⟨?_, ?_⟩
  · intro x p L R hev
    exact hstuck (exists_event s x p L R hev)
  · intro a p hp
    cases hw : s.watch a p with
    | idle r c0 =>
      exfalso
      apply hstuck
      by_cases hlen : N.len a p ≤ r
      · exact exists_drop inv.core a p r c0 hw hlen hp
      · by_cases hb : max c0 (N.lo a p r) ≤ N.hi a p r
        · exact exists_move s a p hw
            (Move.regBlk r c0 (max c0 (N.lo a p r)) (by omega) (Nat.le_refl _) hb (hB _))
        · exact exists_move s a p hw
            (Move.skip r c0 (by omega) (fun q h1 h2 h3 _ => by omega))
    | pre r h =>
      by_cases hs : s.core.sweptLo (N.dst a) ≤ h
      · exact hs
      · exact False.elim (hstuck (exists_move s a p hw (Move.firePre r h (by omega))))
    | suf r l =>
      by_cases hs : l < s.core.sweptHi (N.dst a)
      · exact hs
      · exact False.elim (hstuck (exists_move s a p hw (Move.fireSuf r l (by omega))))
    | blk r b e =>
      by_cases hf : s.core.flag (N.dst a) b e
      · exact False.elim (hstuck (exists_move s a p hw (Move.fireBlk r b e hf)))
      · exact hf

/-- Progress: a reachable state that is not quiescent can take a step. -/
theorem progress (hB : ∀ b, Blk b b) {s : State V A} (hr : Reach N Blk s)
    (hnq : ¬ Quiescent N s) : ∃ s', Step N Blk s s' :=
  Classical.byContradiction fun h => hnq (stuck_quiescent hB hr h)

/-- Partial correctness in one statement: when no step is left, the live values are the
greatest arc-consistent subdomain of the initial domains. -/
theorem ac9_terminal (hB : ∀ b, Blk b b) {s : State V A} (hr : Reach N Blk s)
    (hstuck : ¬ ∃ s', Step N Blk s s') :
    Within N s.core.live ∧ ArcConsistent N s.core.live ∧
      ∀ E, Within N E → ArcConsistent N E → ∀ x q, E x q → s.core.live x q :=
  ac9_correct hr (stuck_quiescent hB hr hstuck)

end Proofs

/-! ## Aligned power-of-two blocks -/

/-- `b .. e` is an aligned block: positions `i * 2^k .. (i + 1) * 2^k - 1` for some level `k`. -/
def Aligned (b e : Nat) : Prop := ∃ k i, b = i * 2 ^ k ∧ e + 1 = (i + 1) * 2 ^ k

theorem aligned_single (b : Nat) : Aligned b b := ⟨0, b, by simp, by simp⟩

/-- At each level exactly one aligned block contains `p`: the one with index `p / 2^k`. -/
theorem aligned_index {k i b e p : Nat} (hb : b = i * 2 ^ k) (he : e + 1 = (i + 1) * 2 ^ k)
    (hbp : b ≤ p) (hpe : p ≤ e) : i = p / 2 ^ k := by
  symm
  apply Nat.div_eq_of_lt_le
  · omega
  · omega

/-- The level-`k` block around `p`, that is `p / 2^k * 2^k .. p / 2^k * 2^k + 2^k - 1`,
lies inside `L .. R`. This is the loop condition of the walk-up in the event handler. -/
def InBlock (p k L R : Nat) : Prop :=
  L ≤ p / 2 ^ k * 2 ^ k ∧ p / 2 ^ k * 2 ^ k + 2 ^ k ≤ R + 1

theorem half_step (a X : Nat) :
    a / 2 * (X * 2) ≤ a * X ∧ a * X + X ≤ a / 2 * (X * 2) + X * 2 := by
  have h1 : a / 2 * 2 ≤ a := Nat.div_mul_le_self a 2
  have h2 : a < a / 2 * 2 + 2 := Nat.lt_div_mul_add (by decide)
  have e1 : a / 2 * (X * 2) = a / 2 * 2 * X := by
    rw [Nat.mul_comm X 2, ← Nat.mul_assoc]
  have h3 : a / 2 * 2 * X ≤ a * X := Nat.mul_le_mul_right X h1
  have h4 : (a + 1) * X ≤ (a / 2 * 2 + 2) * X := Nat.mul_le_mul_right X (by omega)
  rw [Nat.add_mul, Nat.add_mul] at h4
  rw [e1]
  constructor
  · exact h3
  · omega

/-- The blocks around `p` are nested: each level lies inside the next. -/
theorem block_nested (p k : Nat) :
    p / 2 ^ (k + 1) * 2 ^ (k + 1) ≤ p / 2 ^ k * 2 ^ k ∧
      p / 2 ^ k * 2 ^ k + 2 ^ k ≤ p / 2 ^ (k + 1) * 2 ^ (k + 1) + 2 ^ (k + 1) := by
  have h := half_step (p / 2 ^ k) (2 ^ k)
  rw [Nat.div_div_eq_div_mul] at h
  rw [Nat.pow_succ]
  exact h

theorem InBlock.down {p k L R : Nat} (h : InBlock p (k + 1) L R) : InBlock p k L R := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨n1, n2⟩ := block_nested p k
  exact ⟨Nat.le_trans h1 n1, Nat.le_trans n2 h2⟩

theorem InBlock.mono {p L R j k : Nat} (hjk : j ≤ k) (h : InBlock p k L R) :
    InBlock p j L R := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    rw [hj]
    exact h
  | succ k ih =>
    by_cases hj : j = k + 1
    · rw [hj]
      exact h
    · exact ih (by omega) h.down

/-- The walk-up loop is exact. If levels `0 .. K - 1` around `p` lie inside `L .. R` and level
`K` does not, then the blocks it flags are precisely the aligned blocks that contain `p` and
lie inside `L .. R`: stopping at the first level that sticks out loses nothing. -/
theorem walk_exact {p L R K : Nat} (hin : ∀ k, k < K → InBlock p k L R)
    (hout : ¬ InBlock p K L R) (b e : Nat) :
    (Aligned b e ∧ b ≤ p ∧ p ≤ e ∧ L ≤ b ∧ e ≤ R) ↔
      ∃ k, k < K ∧ b = p / 2 ^ k * 2 ^ k ∧ e + 1 = p / 2 ^ k * 2 ^ k + 2 ^ k := by
  constructor
  · rintro ⟨⟨k, i, hb, he⟩, hbp, hpe, hLb, heR⟩
    have hi : i = p / 2 ^ k := aligned_index hb he hbp hpe
    rw [hi] at hb he
    rw [Nat.add_mul, Nat.one_mul] at he
    refine ⟨k, ?_, hb, he⟩
    by_cases hk : k < K
    · exact hk
    · have hk' : K ≤ k := by omega
      have hblk : InBlock p k L R := ⟨by omega, by omega⟩
      exact absurd (hblk.mono hk') hout
  · rintro ⟨k, hk, hb, he⟩
    obtain ⟨h1, h2⟩ := hin k hk
    have h3 := Nat.div_mul_le_self p (2 ^ k)
    have h4 : p < p / 2 ^ k * 2 ^ k + 2 ^ k := Nat.lt_div_mul_add (Nat.two_pow_pos k)
    refine ⟨⟨k, p / 2 ^ k, hb, ?_⟩, by omega, by omega, by omega, by omega⟩
    rw [Nat.add_mul, Nat.one_mul]
    exact he

/-! ## The greedy decomposition of a run -/

/-- `Greedy c hi n`: cutting the positions `c .. hi` into aligned blocks, always taking the
largest block that starts at the cursor and fits (level `k` with `2^k ∣ c` and `c + 2^k ≤ hi + 1`,
but not level `k + 1`), yields `n` blocks. This is the inner loop of `seek`. -/
inductive Greedy : Nat → Nat → Nat → Prop
  | done {c hi : Nat} : hi < c → Greedy c hi 0
  | step {c hi n : Nat} (k : Nat) : 2 ^ k ∣ c → c + 2 ^ k ≤ hi + 1 →
      ¬ (2 ^ (k + 1) ∣ c ∧ c + 2 ^ (k + 1) ≤ hi + 1) →
      Greedy (c + 2 ^ k) hi n → Greedy c hi (n + 1)

/-- Every block is aligned, so the model's block family covers what `seek` watches. -/
theorem aligned_of_dvd {k c : Nat} (h : 2 ^ k ∣ c) : Aligned c (c + 2 ^ k - 1) := by
  obtain ⟨i, hi⟩ := h
  have hpos := Nat.two_pow_pos k
  refine ⟨k, i, by rw [hi, Nat.mul_comm], ?_⟩
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm i, ← hi]
  omega

theorem Greedy.le_length {c hi n : Nat} (g : Greedy c hi n) : n ≤ hi + 1 - c := by
  induction g with
  | done h => omega
  | step k hd hle hmax g ih =>
    have := Nat.two_pow_pos k
    omega

theorem dvd_add_pow {k c : Nat} (h : 2 ^ k ∣ c) (hn : ¬ 2 ^ (k + 1) ∣ c) :
    2 ^ (k + 1) ∣ c + 2 ^ k := by
  obtain ⟨i, hi⟩ := h
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · exfalso
    apply hn
    refine ⟨i / 2, ?_⟩
    have hi2 : i = 2 * (i / 2) := by omega
    rw [hi, Nat.pow_succ, Nat.mul_assoc, ← hi2]
  · refine ⟨i / 2 + 1, ?_⟩
    have hi2 : i + 1 = 2 * (i / 2 + 1) := by omega
    rw [hi, Nat.pow_succ, Nat.mul_assoc, ← hi2, Nat.mul_add, Nat.mul_one]

theorem pow_lt_of_le_lt {k t m : Nat} (h1 : 2 ^ k ≤ m) (h2 : m < 2 ^ t) : k < t := by
  by_cases h : k < t
  · exact h
  · have := Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : t ≤ k)
    omega

/-- Once the cursor is aligned beyond the remaining length, block levels strictly fall. -/
theorem Greedy.descending (t : Nat) : ∀ {c hi n : Nat}, Greedy c hi n →
    hi + 1 - c < 2 ^ t → 2 ^ t ∣ c → n ≤ t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro c hi n g hm hd
    cases g with
    | done h => omega
    | step k hk hle hmax g' =>
      have hkt : k < t := pow_lt_of_le_lt (m := hi + 1 - c) (by omega) hm
      have hsmall : hi + 1 < c + 2 ^ (k + 1) := by
        by_cases h : c + 2 ^ (k + 1) ≤ hi + 1
        · exact absurd ⟨Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd, h⟩ hmax
        · omega
      have := ih k hkt g' (by omega) (Nat.dvd_add hk (Nat.dvd_refl _))
      omega

/-- Before that, block levels strictly rise. -/
theorem Greedy.ascending (d : Nat) : ∀ (t j : Nat) {c hi n : Nat}, Greedy c hi n →
    hi + 1 - c < 2 ^ t → 2 ^ j ∣ c → t ≤ j + d → n ≤ d + t := by
  induction d with
  | zero =>
    intro t j c hi n g hm hd hjd
    have := Greedy.descending t g hm (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd)
    omega
  | succ d ih =>
    intro t j c hi n g hm hd hjd
    cases g with
    | done h => omega
    | step k hk hle hmax g' =>
      have hkt : k < t := pow_lt_of_le_lt (m := hi + 1 - c) (by omega) hm
      by_cases hdiv : 2 ^ (k + 1) ∣ c
      · have hsmall : hi + 1 < c + 2 ^ (k + 1) := by
          by_cases h : c + 2 ^ (k + 1) ≤ hi + 1
          · exact absurd ⟨hdiv, h⟩ hmax
          · omega
        have := Greedy.descending k g' (by omega) (Nat.dvd_add hk (Nat.dvd_refl _))
        omega
      · have hjk : j ≤ k := by
          by_cases h : j ≤ k
          · exact h
          · exact absurd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hd) hdiv
        have := ih t (k + 1) g' (by omega) (dvd_add_pow hk hdiv) (by omega)
        omega

/-- A run of length `l < 2^t` is cut into at most `2 * t` blocks. -/
theorem Greedy.count_le {c hi n t : Nat} (g : Greedy c hi n) (h : hi + 1 - c < 2 ^ t) :
    n ≤ 2 * t := by
  have := Greedy.ascending t t 0 g h (by simp) (by omega)
  omega

/-- A run of length `l` is cut into at most `2 * ⌊log₂ l⌋ + 2` blocks. -/
theorem Greedy.count_le_log {c hi n : Nat} (g : Greedy c hi n) :
    n ≤ 2 * ((hi + 1 - c).log2 + 1) :=
  g.count_le Nat.lt_log2_self

/-! ## Termination and the number of steps

A potential that every step lowers. It is the sum, over arcs `a` and values `p` of `src a`, of

* what the search of `p` on `a` may still spend: two moves for every block it may still watch
  (watch it, be woken) and two more to leave each run it has not left yet,
* two if `p` is live (its removal, and the removal's turn in the queue),
* one if a removal of `p` is queued.

How many blocks a run may cost is a parameter `B`, the budget. Two budgets are used: one position
per block, which every execution respects, and the greedy cut, which the implementation respects. -/

/-- `sumTo f n = f 0 + … + f (n - 1)`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_le {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumTo f n ≤ sumTo g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    show sumTo f n + f n ≤ sumTo g n + g n
    omega

theorem sumTo_lt {f g : Nat → Nat} {n j : Nat} (h : ∀ i, i < n → f i ≤ g i) (hj : j < n)
    (hlt : f j < g j) : sumTo f n < sumTo g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    show sumTo f n + f n < sumTo g n + g n
    have h2 := h n (by omega)
    by_cases hjn : j = n
    · have h1 : sumTo f n ≤ sumTo g n := sumTo_le (fun i hi => h i (by omega))
      rw [hjn] at hlt
      omega
    · have h1 := ih (fun i hi => h i (by omega)) (by omega)
      omega

theorem sumTo_mono (f : Nat → Nat) {m n : Nat} (h : m ≤ n) : sumTo f m ≤ sumTo f n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    rw [hm]
    exact Nat.le_refl _
  | succ n ih =>
    by_cases hm : m = n + 1
    · rw [hm]
      exact Nat.le_refl _
    · have := ih (by omega)
      show sumTo f m ≤ sumTo f n + f n
      omega

/-- The sum of `f` over a list. -/
def sumL {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => f a + sumL f l

theorem sumL_le {α : Type} {f g : α → Nat} {l : List α} (h : ∀ a, a ∈ l → f a ≤ g a) :
    sumL f l ≤ sumL g l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    have h1 := h a (List.mem_cons.mpr (Or.inl rfl))
    have h2 := ih (fun b hb => h b (List.mem_cons.mpr (Or.inr hb)))
    show f a + sumL f l ≤ g a + sumL g l
    omega

theorem sumL_lt {α : Type} {f g : α → Nat} {l : List α} {a : α} (h : ∀ b, b ∈ l → f b ≤ g b)
    (ha : a ∈ l) (hlt : f a < g a) : sumL f l < sumL g l := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    show f b + sumL f l < g b + sumL g l
    have hb := h b (List.mem_cons.mpr (Or.inl rfl))
    have hl : ∀ c, c ∈ l → f c ≤ g c := fun c hc => h c (List.mem_cons.mpr (Or.inr hc))
    rcases List.mem_cons.mp ha with heq | hmem
    · have := sumL_le hl
      rw [heq] at hlt
      omega
    · have := ih hl hmem
      omega

open Classical in
/-- `1` if `P` holds, `0` if not. -/
noncomputable def ind (P : Prop) : Nat := if P then 1 else 0

open Classical in
theorem ind_pos {P : Prop} (h : P) : ind P = 1 := ite_eq_left h

open Classical in
theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := ite_eq_right h

theorem ind_le_one (P : Prop) : ind P ≤ 1 := by
  by_cases h : P
  · rw [ind_pos h]
    exact Nat.le_refl _
  · rw [ind_neg h]
    omega

theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by
  rw [propext h]

section Cost

variable {V A : Type} {N : Net V A} {Blk : Nat → Nat → Prop}

/-- The queue holds at most one removal of a value, and only of values of a variable that
some arc leaves. -/
structure EvInv (N : Net V A) (c : Core V) : Prop where
  uniq : ∀ x p L R L' R', c.ev x p L R → c.ev x p L' R' → L = L' ∧ R = R'
  src : ∀ x p L R, c.ev x p L R → ∃ a, N.src a = x

theorem Reach.evInv {s : State V A} (h : Reach N Blk s) : EvInv N s.core := by
  induction h with
  | init i =>
    exact ⟨fun x p L R _ _ h _ => absurd h (i.ev x p L R), fun x p L R h => absurd h (i.ev x p L R)⟩
  | @step s s' hr st ih =>
    cases st with
    | move a p m =>
      rw [m.core]
      exact ih
    | drop a p L R d =>
      have nodup : ∀ l r, ¬ s.core.ev (N.src a) p l r := by
        intro l r hev
        obtain ⟨h1, h2, _, hdead⟩ := hr.inv.core.evOK _ _ _ _ hev
        exact hdead p h1 h2 d.alive
      refine ⟨?_, ?_⟩
      · intro x q l r l' r' h1 h2
        rcases (d.ev x q l r).mp h1 with h1 | ⟨hx, hq, hl, hr1⟩
        · rcases (d.ev x q l' r').mp h2 with h2 | ⟨hx2, hq2, _, _⟩
          · exact ih.uniq x q l r l' r' h1 h2
          · rw [hx2, hq2] at h1
            exact absurd h1 (nodup l r)
        · rcases (d.ev x q l' r').mp h2 with h2 | ⟨_, _, hl2, hr2⟩
          · rw [hx, hq] at h2
            exact absurd h2 (nodup l' r')
          · exact ⟨by rw [hl, hl2], by rw [hr1, hr2]⟩
      · intro x q l r h
        rcases (d.ev x q l r).mp h with h | ⟨hx, _⟩
        · exact ih.src x q l r h
        · exact ⟨a, hx.symm⟩
    | event x p L R e =>
      refine ⟨?_, ?_⟩
      · intro y q l r l' r' h1 h2
        exact ih.uniq y q l r l' r' ((e.ev y q l r).mp h1).1 ((e.ev y q l' r').mp h2).1
      · intro y q l r h
        exact ih.src y q l r ((e.ev y q l r).mp h).1

/-- What run `k` may cost: two moves for each block of its budget, and two to leave it. -/
def runCost (B : A → Nat → Nat → Nat → Nat) (a : A) (p k : Nat) : Nat := 2 * B a p k 0 + 2

/-- What the runs from `r` on may cost. -/
def rest (N : Net V A) (B : A → Nat → Nat → Nat → Nat) (a : A) (p r : Nat) : Nat :=
  sumTo (runCost B a p) (N.len a p) - sumTo (runCost B a p) r

theorem rest_step {B : A → Nat → Nat → Nat → Nat} {a : A} {p r : Nat} (h : r < N.len a p) :
    rest N B a p r = runCost B a p r + rest N B a p (r + 1) := by
  unfold rest
  have h1 : sumTo (runCost B a p) (r + 1) ≤ sumTo (runCost B a p) (N.len a p) :=
    sumTo_mono _ (by omega)
  have h2 : sumTo (runCost B a p) (r + 1) = sumTo (runCost B a p) r + runCost B a p r := rfl
  omega

theorem rest_of_le {B : A → Nat → Nat → Nat → Nat} {a : A} {p r : Nat} (h : N.len a p ≤ r) :
    rest N B a p r = 0 := by
  unfold rest
  have := sumTo_mono (runCost B a p) h
  omega

theorem rest_zero (B : A → Nat → Nat → Nat → Nat) (a : A) (p : Nat) :
    rest N B a p 0 = sumTo (runCost B a p) (N.len a p) := by
  unfold rest
  have : sumTo (runCost B a p) 0 = 0 := rfl
  omega

/-- What the search behind a watch may still spend. `B a p r c` bounds the number of blocks
that may still be watched in run `r` once the cursor stands at `c`. -/
def wpot (N : Net V A) (B : A → Nat → Nat → Nat → Nat) (a : A) (p : Nat) : Watch → Nat
  | .idle r c => if r < N.len a p then 2 * B a p r c + 2 + rest N B a p (r + 1) else 0
  | .pre r _ => 1 + rest N B a p (r + 1)
  | .suf r _ => 1 + rest N B a p (r + 1)
  | .blk r _ e => 2 * B a p r (e + 1) + 3 + rest N B a p (r + 1)

theorem wpot_idle_zero (B : A → Nat → Nat → Nat → Nat) (a : A) (p r : Nat) :
    wpot N B a p (.idle r 0) = rest N B a p r := by
  show (if r < N.len a p then 2 * B a p r 0 + 2 + rest N B a p (r + 1) else 0) = rest N B a p r
  by_cases h : r < N.len a p
  · rw [ite_eq_left h, rest_step h]
    rfl
  · rw [ite_eq_right h, rest_of_le (by omega)]

/-- Every move lowers the potential of its watch, provided a block watch stays within budget. -/
theorem Move.wpot_lt {B : A → Nat → Nat → Nat → Nat} {c : Core V} {a : A} {p : Nat}
    {w w' : Watch} (m : Move N Blk c a p w w')
    (hB : ∀ r c0 b e, w = .idle r c0 → w' = .blk r b e → B a p r (e + 1) + 1 ≤ B a p r c0) :
    wpot N B a p w' < wpot N B a p w := by
  cases m with
  | regPre r c0 hr hd =>
    show 1 + rest N B a p (r + 1) <
      (if r < N.len a p then 2 * B a p r c0 + 2 + rest N B a p (r + 1) else 0)
    rw [ite_eq_left hr]
    omega
  | regSuf r c0 hr hd =>
    show 1 + rest N B a p (r + 1) <
      (if r < N.len a p then 2 * B a p r c0 + 2 + rest N B a p (r + 1) else 0)
    rw [ite_eq_left hr]
    omega
  | regBlk r c0 e hr hbe he hBlk =>
    show 2 * B a p r (e + 1) + 3 + rest N B a p (r + 1) <
      (if r < N.len a p then 2 * B a p r c0 + 2 + rest N B a p (r + 1) else 0)
    rw [ite_eq_left hr]
    have := hB r c0 _ e rfl rfl
    omega
  | skip r c0 hr hd =>
    show wpot N B a p (.idle (r + 1) 0) <
      (if r < N.len a p then 2 * B a p r c0 + 2 + rest N B a p (r + 1) else 0)
    rw [wpot_idle_zero, ite_eq_left hr]
    omega
  | firePre r h hs =>
    show wpot N B a p (.idle (r + 1) 0) < 1 + rest N B a p (r + 1)
    rw [wpot_idle_zero]
    omega
  | fireSuf r l hs =>
    show wpot N B a p (.idle (r + 1) 0) < 1 + rest N B a p (r + 1)
    rw [wpot_idle_zero]
    omega
  | fireBlk r b e hf =>
    show (if r < N.len a p then 2 * B a p r (e + 1) + 2 + rest N B a p (r + 1) else 0) <
      2 * B a p r (e + 1) + 3 + rest N B a p (r + 1)
    by_cases hr : r < N.len a p
    · rw [ite_eq_left hr]
      omega
    · rw [ite_eq_right hr]
      omega

/-- A watch can only move on a value that has runs. -/
theorem Move.len_pos {c : Core V} {a : A} {p : Nat} {w w' : Watch} (m : Move N Blk c a p w w')
    (ok : WatchOK N Blk c.live a p w) : 0 < N.len a p := by
  cases m with
  | regPre r c0 hr hd => omega
  | regSuf r c0 hr hd => omega
  | regBlk r c0 e hr hbe he hBlk => omega
  | skip r c0 hr hd => omega
  | firePre r h hs =>
    obtain ⟨h1, _⟩ := ok
    omega
  | fireSuf r l hs =>
    obtain ⟨h1, _⟩ := ok
    omega
  | fireBlk r b e hf =>
    obtain ⟨h1, _⟩ := ok
    omega

/-- The share of value `p` on arc `a` in the potential. -/
noncomputable def cell (N : Net V A) (B : A → Nat → Nat → Nat → Nat) (s : State V A) (a : A)
    (p : Nat) : Nat :=
  wpot N B a p (s.watch a p) + 2 * ind (s.core.live (N.src a) p) +
    ind (∃ L R, s.core.ev (N.src a) p L R)

/-- The potential of a state. -/
noncomputable def potential (N : Net V A) (B : A → Nat → Nat → Nat → Nat) (arcs : List A)
    (s : State V A) : Nat :=
  sumL (fun a => sumTo (cell N B s a) (N.size (N.src a))) arcs

/-- The potential of the initial state. -/
def budget (N : Net V A) (B : A → Nat → Nat → Nat → Nat) (arcs : List A) : Nat :=
  sumL (fun a => sumTo (fun p => sumTo (runCost B a p) (N.len a p) + 2) (N.size (N.src a))) arcs

/-- A step respects the budget `B` if the block it puts a watch on leaves a budget that is
smaller by at least one. -/
def Respects (B : A → Nat → Nat → Nat → Nat) (s s' : State V A) : Prop :=
  ∀ a p r c b e, s.watch a p = .idle r c → s'.watch a p = .blk r b e →
    B a p r (e + 1) + 1 ≤ B a p r c

/-- **Every step lowers the potential.** `arcs` lists all arcs, and values outside the domain
have no runs. -/
theorem Step.potential_lt {B : A → Nat → Nat → Nat → Nat} {arcs : List A}
    (harcs : ∀ a, a ∈ arcs) (hrows : ∀ a p, N.size (N.src a) ≤ p → N.len a p = 0)
    {s s' : State V A} (hr : Reach N Blk s) (st : Step N Blk s s') (hB : Respects B s s') :
    potential N B arcs s' < potential N B arcs s := by
  have inv := hr.inv
  have einv := hr.evInv
  have key : ∀ a p, p < N.size (N.src a) →
      (∀ a' p', cell N B s' a' p' ≤ cell N B s a' p') →
      cell N B s' a p < cell N B s a p → potential N B arcs s' < potential N B arcs s := by
    intro a p hp hle hlt
    unfold potential
    exact sumL_lt (fun b _ => sumTo_le (fun i _ => hle b i)) (harcs a)
      (sumTo_lt (fun i _ => hle a i) hp hlt)
  cases st with
  | move a p m =>
    have hp : p < N.size (N.src a) := by
      have hpos := m.move.len_pos (inv.watch a p)
      by_cases hp : p < N.size (N.src a)
      · exact hp
      · have := hrows a p (by omega)
        omega
    have hw : wpot N B a p (s'.watch a p) < wpot N B a p (s.watch a p) :=
      m.move.wpot_lt (hB a p)
    have hcore := m.core
    refine key a p hp ?_ ?_
    · intro a' p'
      unfold cell
      rw [hcore]
      by_cases h : a' = a ∧ p' = p
      · rw [h.1, h.2]
        omega
      · rw [m.frame a' p' h]
        exact Nat.le_refl _
    · unfold cell
      rw [hcore]
      omega
  | drop a p L R d =>
    have hp : p < N.size (N.src a) := inv.core.within _ _ d.alive
    have noev : ∀ l r, ¬ s.core.ev (N.src a) p l r := by
      intro l r hev
      obtain ⟨h1, h2, _, hdead⟩ := inv.core.evOK _ _ _ _ hev
      exact hdead p h1 h2 d.alive
    have hcell : ∀ a' p',
        (N.src a' = N.src a ∧ p' = p → cell N B s' a' p' < cell N B s a' p') ∧
        (¬ (N.src a' = N.src a ∧ p' = p) → cell N B s' a' p' = cell N B s a' p') := by
      intro a' p'
      unfold cell
      rw [d.watch]
      constructor
      · rintro ⟨hx, hq⟩
        have h1 : ind (s'.core.live (N.src a') p') = 0 :=
          ind_neg (fun h => ((d.live _ _).mp h).2 ⟨hx, hq⟩)
        have h2 : ind (s.core.live (N.src a') p') = 1 :=
          ind_pos (by rw [hx, hq]; exact d.alive)
        have h3 : ind (∃ L R, s.core.ev (N.src a') p' L R) = 0 :=
          ind_neg (by rw [hx, hq]; exact fun ⟨l, r, h⟩ => noev l r h)
        have h4 := ind_le_one (∃ L R, s'.core.ev (N.src a') p' L R)
        omega
      · intro hne
        have h1 : ind (s'.core.live (N.src a') p') = ind (s.core.live (N.src a') p') :=
          ind_congr ⟨fun h => ((d.live _ _).mp h).1, fun h => (d.live _ _).mpr ⟨h, hne⟩⟩
        have h2 : ind (∃ L R, s'.core.ev (N.src a') p' L R) =
            ind (∃ L R, s.core.ev (N.src a') p' L R) :=
          ind_congr
            ⟨fun ⟨l, r, h⟩ => ((d.ev _ _ _ _).mp h).elim (fun h => ⟨l, r, h⟩)
                (fun h => absurd ⟨h.1, h.2.1⟩ hne),
              fun ⟨l, r, h⟩ => ⟨l, r, (d.ev _ _ _ _).mpr (Or.inl h)⟩⟩
        omega
    refine key a p hp ?_ ((hcell a p).1 ⟨rfl, rfl⟩)
    intro a' p'
    by_cases h : N.src a' = N.src a ∧ p' = p
    · exact Nat.le_of_lt ((hcell a' p').1 h)
    · exact Nat.le_of_eq ((hcell a' p').2 h)
  | event x p L R e =>
    obtain ⟨_, hpR, hRm, _⟩ := inv.core.evOK _ _ _ _ e.pending
    obtain ⟨a, ha⟩ := einv.src _ _ _ _ e.pending
    have hp : p < N.size (N.src a) := by
      rw [ha]
      omega
    have hcell : ∀ a' p',
        (N.src a' = x ∧ p' = p → cell N B s' a' p' < cell N B s a' p') ∧
        (¬ (N.src a' = x ∧ p' = p) → cell N B s' a' p' = cell N B s a' p') := by
      intro a' p'
      unfold cell
      rw [e.watch, e.live]
      constructor
      · rintro ⟨hx, hq⟩
        have h1 : ind (∃ L R, s'.core.ev (N.src a') p' L R) = 0 := by
          apply ind_neg
          rintro ⟨l, r, h⟩
          obtain ⟨h1, h2⟩ := (e.ev _ _ _ _).mp h
          rw [hx, hq] at h1
          obtain ⟨hl, hr1⟩ := einv.uniq _ _ _ _ _ _ h1 e.pending
          exact h2 ⟨hx, hq, hl, hr1⟩
        have h2 : ind (∃ L R, s.core.ev (N.src a') p' L R) = 1 :=
          ind_pos ⟨L, R, by rw [hx, hq]; exact e.pending⟩
        omega
      · intro hne
        have h1 : ind (∃ L R, s'.core.ev (N.src a') p' L R) =
            ind (∃ L R, s.core.ev (N.src a') p' L R) :=
          ind_congr
            ⟨fun ⟨l, r, h⟩ => ⟨l, r, ((e.ev _ _ _ _).mp h).1⟩,
              fun ⟨l, r, h⟩ => ⟨l, r, (e.ev _ _ _ _).mpr ⟨h, fun h' => hne ⟨h'.1, h'.2.1⟩⟩⟩⟩
        omega
    refine key a p hp ?_ ((hcell a p).1 ⟨ha, rfl⟩)
    intro a' p'
    by_cases h : N.src a' = x ∧ p' = p
    · exact Nat.le_of_lt ((hcell a' p').1 h)
    · exact Nat.le_of_eq ((hcell a' p').2 h)

theorem Init.potential_le {s : State V A} (i : Init N s) (B : A → Nat → Nat → Nat → Nat)
    (arcs : List A) : potential N B arcs s ≤ budget N B arcs := by
  unfold potential budget
  apply sumL_le
  intro a _
  apply sumTo_le
  intro p _
  show cell N B s a p ≤ sumTo (runCost B a p) (N.len a p) + 2
  unfold cell
  rw [i.watch, wpot_idle_zero, rest_zero]
  have h1 := ind_le_one (s.core.live (N.src a) p)
  have h2 : ind (∃ L R, s.core.ev (N.src a) p L R) = 0 :=
    ind_neg (fun ⟨l, r, h⟩ => i.ev _ _ _ _ h)
  omega

/-- `Run B n s`: `s` is reached from an initial state in `n` steps that respect the budget `B`. -/
inductive Run (N : Net V A) (Blk : Nat → Nat → Prop) (B : A → Nat → Nat → Nat → Nat) :
    Nat → State V A → Prop
  | init {s : State V A} : Init N s → Run N Blk B 0 s
  | step {n : Nat} {s s' : State V A} : Run N Blk B n s → Step N Blk s s' → Respects B s s' →
      Run N Blk B (n + 1) s'

theorem Run.reach {B : A → Nat → Nat → Nat → Nat} {n : Nat} {s : State V A}
    (h : Run N Blk B n s) : Reach N Blk s := by
  induction h with
  | init i => exact .init i
  | step _ st _ ih => exact .step ih st

/-- The steps taken and the potential left never exceed the budget. -/
theorem Run.steps_le {B : A → Nat → Nat → Nat → Nat} {arcs : List A}
    (harcs : ∀ a, a ∈ arcs) (hrows : ∀ a p, N.size (N.src a) ≤ p → N.len a p = 0)
    {n : Nat} {s : State V A} (h : Run N Blk B n s) :
    n + potential N B arcs s ≤ budget N B arcs := by
  induction h with
  | init i =>
    have := i.potential_le B arcs
    omega
  | step hrun st hB ih =>
    have := st.potential_lt harcs hrows hrun.reach hB
    omega

/-! ### Every execution terminates -/

/-- The positions of run `r` from the cursor `c` on: a budget that every step respects,
because a block holds at least one position. -/
def span (N : Net V A) (a : A) (p r c : Nat) : Nat := N.hi a p r + 1 - max c (N.lo a p r)

/-- If a step turns an idle watch into a block watch, it was the rule `regBlk`. -/
theorem Step.blk_shape {s s' : State V A} (st : Step N Blk s s') {a : A} {p r c b e : Nat}
    (h1 : s.watch a p = .idle r c) (h2 : s'.watch a p = .blk r b e) :
    b = max c (N.lo a p r) ∧ b ≤ e ∧ e ≤ N.hi a p r := by
  cases st with
  | move a' p' m =>
    by_cases h : a = a' ∧ p = p'
    · obtain ⟨rfl, rfl⟩ := h
      have mv := m.move
      rw [h1, h2] at mv
      cases mv with
      | regBlk _ _ _ hr hbe he hBlk => exact ⟨rfl, hbe, he⟩
    · rw [m.frame a p h, h1] at h2
      cases h2
  | drop a' p' L R d =>
    rw [d.watch, h1] at h2
    cases h2
  | event x p' L R ev =>
    rw [ev.watch, h1] at h2
    cases h2

theorem Step.respects_span {s s' : State V A} (st : Step N Blk s s') :
    Respects (span N) s s' := by
  intro a p r c b e h1 h2
  obtain ⟨hb, hbe, he⟩ := st.blk_shape h1 h2
  unfold span
  omega

/-- `ReachIn n s`: `s` is reached from an initial state in `n` steps. -/
inductive ReachIn (N : Net V A) (Blk : Nat → Nat → Prop) : Nat → State V A → Prop
  | init {s : State V A} : Init N s → ReachIn N Blk 0 s
  | step {n : Nat} {s s' : State V A} : ReachIn N Blk n s → Step N Blk s s' →
      ReachIn N Blk (n + 1) s'

theorem ReachIn.reach {n : Nat} {s : State V A} (h : ReachIn N Blk n s) : Reach N Blk s := by
  induction h with
  | init i => exact .init i
  | step _ st ih => exact .step ih st

theorem ReachIn.run {n : Nat} {s : State V A} (h : ReachIn N Blk n s) :
    Run N Blk (span N) n s := by
  induction h with
  | init i => exact .init i
  | step _ st ih => exact .step ih st st.respects_span

/-- The bound on the length of any execution: for every arc and value, two steps for each
position of each run, two for each run, and two for the removal of the value. -/
def lengthBound (N : Net V A) (arcs : List A) : Nat :=
  sumL (fun a => sumTo (fun p =>
    sumTo (fun r => 2 * (N.hi a p r + 1 - N.lo a p r) + 2) (N.len a p) + 2)
    (N.size (N.src a))) arcs

/-- **No execution is longer than `lengthBound`**, whatever the block family and whatever the
order of the steps. `arcs` lists all arcs, and values outside the domain have no runs. -/
theorem steps_le {arcs : List A} (harcs : ∀ a, a ∈ arcs)
    (hrows : ∀ a p, N.size (N.src a) ≤ p → N.len a p = 0) {n : Nat} {s : State V A}
    (h : ReachIn N Blk n s) : n ≤ lengthBound N arcs := by
  have h1 := h.run.steps_le harcs hrows
  have h2 : budget N (span N) arcs ≤ lengthBound N arcs := by
    unfold budget lengthBound
    apply sumL_le
    intro a _
    apply sumTo_le
    intro p _
    apply Nat.add_le_add_right
    apply sumTo_le
    intro r _
    show 2 * (N.hi a p r + 1 - max 0 (N.lo a p r)) + 2 ≤ 2 * (N.hi a p r + 1 - N.lo a p r) + 2
    omega
  omega

/-- **Termination.** There is no infinite execution. -/
theorem ac9_terminates {arcs : List A} (harcs : ∀ a, a ∈ arcs)
    (hrows : ∀ a p, N.size (N.src a) ≤ p → N.len a p = 0) :
    ¬ ∃ f : Nat → State V A, Init N (f 0) ∧ ∀ i, Step N Blk (f i) (f (i + 1)) := by
  rintro ⟨f, h0, hstep⟩
  have hreach : ∀ i, ReachIn N Blk i (f i) := by
    intro i
    induction i with
    | zero => exact .init h0
    | succ i ih => exact .step ih (hstep i)
  have := steps_le harcs hrows (hreach (lengthBound N arcs + 1))
  omega

/-! ### The implementation's policy: the logarithmic bound

The implementation is more frugal than the rules demand. It puts a block watch only on a run
that touches neither end of the domain, and always on the largest aligned block that fits. -/

theorem exists_boundary (P : Nat → Prop) (h0 : P 0) {m : Nat} (hm : ¬ P m) :
    ∃ k, P k ∧ ¬ P (k + 1) := by
  induction m with
  | zero => exact absurd h0 hm
  | succ m ih =>
    by_cases h : P m
    · exact ⟨m, h, hm⟩
    · exact ih h

/-- At a cursor inside a run there is a largest level that fits. -/
theorem exists_level {c hi : Nat} (h : c ≤ hi) :
    ∃ k, (2 ^ k ∣ c ∧ c + 2 ^ k ≤ hi + 1) ∧ ¬ (2 ^ (k + 1) ∣ c ∧ c + 2 ^ (k + 1) ≤ hi + 1) := by
  refine exists_boundary (fun k => 2 ^ k ∣ c ∧ c + 2 ^ k ≤ hi + 1) (m := hi + 1) ?_ ?_
  · show 2 ^ 0 ∣ c ∧ c + 2 ^ 0 ≤ hi + 1
    rw [Nat.pow_zero]
    exact ⟨Nat.one_dvd c, by omega⟩
  · intro ⟨_, h2⟩
    have h3 : hi + 1 < 2 ^ (hi + 1) := Nat.lt_two_pow_self
    omega

/-- That level is unique, because the levels that fit are downward closed. -/
theorem level_unique {c hi k k' : Nat} (h : 2 ^ k ∣ c ∧ c + 2 ^ k ≤ hi + 1)
    (hmax : ¬ (2 ^ (k + 1) ∣ c ∧ c + 2 ^ (k + 1) ≤ hi + 1))
    (h' : 2 ^ k' ∣ c ∧ c + 2 ^ k' ≤ hi + 1)
    (hmax' : ¬ (2 ^ (k' + 1) ∣ c ∧ c + 2 ^ (k' + 1) ≤ hi + 1)) : k = k' := by
  have down : ∀ i j : Nat, i ≤ j → (2 ^ j ∣ c ∧ c + 2 ^ j ≤ hi + 1) →
      (2 ^ i ∣ c ∧ c + 2 ^ i ≤ hi + 1) := by
    intro i j hij ⟨h1, h2⟩
    have := Nat.pow_le_pow_right (by decide : 2 > 0) hij
    exact ⟨Nat.dvd_trans (Nat.pow_dvd_pow 2 hij) h1, by omega⟩
  by_cases h1 : k < k'
  · exact absurd (down (k + 1) k' (by omega) h') hmax
  · by_cases h2 : k' < k
    · exact absurd (down (k' + 1) k (by omega) h) hmax'
    · omega

/-- The greedy cut exists … -/
theorem Greedy.total (m : Nat) : ∀ c hi : Nat, hi + 1 - c ≤ m → ∃ n, Greedy c hi n := by
  induction m with
  | zero =>
    intro c hi h
    exact ⟨0, .done (by omega)⟩
  | succ m ih =>
    intro c hi h
    by_cases hc : hi < c
    · exact ⟨0, .done hc⟩
    · obtain ⟨k, ⟨hk, hle⟩, hmax⟩ := exists_level (c := c) (hi := hi) (by omega)
      have hpos := Nat.two_pow_pos k
      obtain ⟨n, g⟩ := ih (c + 2 ^ k) hi (by omega)
      exact ⟨n + 1, .step k hk hle hmax g⟩

/-- … and is unique, so the number of its blocks is a function of the run. -/
theorem Greedy.unique {c hi n n' : Nat} (g : Greedy c hi n) (g' : Greedy c hi n') : n = n' := by
  induction g generalizing n' with
  | done h =>
    cases g' with
    | done _ => rfl
    | step k _ hle _ _ =>
      have := Nat.two_pow_pos k
      omega
  | step k hk hle hmax g ih =>
    cases g' with
    | done h =>
      have := Nat.two_pow_pos k
      omega
    | step k' hk' hle' hmax' g2 =>
      have hkk : k = k' := level_unique ⟨hk, hle⟩ hmax ⟨hk', hle'⟩ hmax'
      subst hkk
      rw [ih g2]

/-- The number of blocks in the greedy cut of the positions `c .. hi`. -/
noncomputable def gcount (c hi : Nat) : Nat :=
  Classical.choose (Greedy.total (hi + 1 - c) c hi (Nat.le_refl _))

theorem gcount_spec (c hi : Nat) : Greedy c hi (gcount c hi) :=
  Classical.choose_spec (Greedy.total (hi + 1 - c) c hi (Nat.le_refl _))

theorem gcount_step {c hi k : Nat} (hk : 2 ^ k ∣ c) (hle : c + 2 ^ k ≤ hi + 1)
    (hmax : ¬ (2 ^ (k + 1) ∣ c ∧ c + 2 ^ (k + 1) ≤ hi + 1)) :
    gcount c hi = gcount (c + 2 ^ k) hi + 1 :=
  (gcount_spec c hi).unique (.step k hk hle hmax (gcount_spec _ hi))

/-- Run `r` touches an end of the domain. -/
def Boundary (N : Net V A) (a : A) (p r : Nat) : Prop :=
  N.lo a p r = 0 ∨ N.hi a p r + 1 = N.size (N.dst a)

instance (N : Net V A) (a : A) (p r : Nat) : Decidable (Boundary N a p r) := by
  unfold Boundary
  exact inferInstance

/-- The implementation's policy. If a step puts a block watch on run `r`, then the run touches
neither end of the domain, and the block is the largest aligned block that starts at the cursor
and fits into the run. -/
def Frugal (N : Net V A) (s s' : State V A) : Prop :=
  ∀ a p r c b e, s.watch a p = .idle r c → s'.watch a p = .blk r b e →
    ¬ Boundary N a p r ∧
      ∃ k, e + 1 = b + 2 ^ k ∧ 2 ^ k ∣ b ∧
        ¬ (2 ^ (k + 1) ∣ b ∧ b + 2 ^ (k + 1) ≤ N.hi a p r + 1)

/-- The budget of the policy: the blocks of the greedy cut from the cursor on, and none for a
run that touches an end of the domain. -/
noncomputable def cut (N : Net V A) (a : A) (p r c : Nat) : Nat :=
  if Boundary N a p r then 0 else gcount (max c (N.lo a p r)) (N.hi a p r)

theorem Step.respects_cut {s s' : State V A} (st : Step N Blk s s') (hf : Frugal N s s') :
    Respects (cut N) s s' := by
  intro a p r c b e h1 h2
  obtain ⟨hnb, k, hek, hdvd, hmax⟩ := hf a p r c b e h1 h2
  obtain ⟨hb, hbe, he⟩ := st.blk_shape h1 h2
  have hpos := Nat.two_pow_pos k
  have e1 : max (e + 1) (N.lo a p r) = e + 1 := by omega
  have hstep := gcount_step (hi := N.hi a p r) hdvd (by omega) hmax
  unfold cut
  rw [ite_eq_right hnb, ite_eq_right hnb, e1, ← hb, hek]
  omega

/-- `CodeRun n s`: `s` is reached from an initial state in `n` steps that follow the policy. -/
inductive CodeRun (N : Net V A) : Nat → State V A → Prop
  | init {s : State V A} : Init N s → CodeRun N 0 s
  | step {n : Nat} {s s' : State V A} : CodeRun N n s → Step N Aligned s s' → Frugal N s s' →
      CodeRun N (n + 1) s'

theorem CodeRun.run {n : Nat} {s : State V A} (h : CodeRun N n s) :
    Run N Aligned (cut N) n s := by
  induction h with
  | init i => exact .init i
  | step _ st hf ih => exact .step ih st (st.respects_cut hf)

theorem CodeRun.reach {n : Nat} {s : State V A} (h : CodeRun N n s) : Reach N Aligned s :=
  h.run.reach

/-- How many blocks a run of length `l` may cost under the policy: none if it touches an end of
the domain, and otherwise at most `l` and at most `2 * ⌊log₂ l⌋ + 2`. -/
def allowance (N : Net V A) (a : A) (p r : Nat) : Nat :=
  if Boundary N a p r then 0
  else min (N.hi a p r + 1 - N.lo a p r) (2 * ((N.hi a p r + 1 - N.lo a p r).log2 + 1))

theorem cut_le (a : A) (p r : Nat) : cut N a p r 0 ≤ allowance N a p r := by
  unfold cut allowance
  by_cases h : Boundary N a p r
  · rw [ite_eq_left h, ite_eq_left h]
    exact Nat.le_refl _
  · rw [ite_eq_right h, ite_eq_right h, Nat.max_eq_right (Nat.zero_le _)]
    exact Nat.le_min.mpr ⟨(gcount_spec _ _).le_length, (gcount_spec _ _).count_le_log⟩

/-- The bound on the length of an execution that follows the policy: for every arc and value,
two steps for each block a run is allowed, two for each run, and two for the removal. -/
def codeBound (N : Net V A) (arcs : List A) : Nat :=
  sumL (fun a => sumTo (fun p =>
    sumTo (fun r => 2 * allowance N a p r + 2) (N.len a p) + 2)
    (N.size (N.src a))) arcs

/-- **The step bound of the implementation's policy.** With `e` arcs, domains of size `d` and
runs of lengths `l`, `codeBound` is `2·e·d + Σ (2·B + 2)` over all runs, where `B = 0` for a
run that touches an end of the domain and `B ≤ min(l, 2·⌊log₂ l⌋ + 2)` otherwise. -/
theorem code_steps_le {arcs : List A} (harcs : ∀ a, a ∈ arcs)
    (hrows : ∀ a p, N.size (N.src a) ≤ p → N.len a p = 0) {n : Nat} {s : State V A}
    (h : CodeRun N n s) : n ≤ codeBound N arcs := by
  have h1 := h.run.steps_le harcs hrows
  have h2 : budget N (cut N) arcs ≤ codeBound N arcs := by
    unfold budget codeBound
    apply sumL_le
    intro a _
    apply sumTo_le
    intro p _
    apply Nat.add_le_add_right
    apply sumTo_le
    intro r _
    show 2 * cut N a p r 0 + 2 ≤ 2 * allowance N a p r + 2
    have := cut_le (N := N) a p r
    omega
  omega

theorem frugal_of_watch_eq {s s' : State V A} (h : s'.watch = s.watch) : Frugal N s s' := by
  intro a p r c b e h1 h2
  rw [h, h1] at h2
  cases h2

theorem frugal_of_frame {s s' : State V A} {a : A} {p : Nat} {w' : Watch}
    (hnew : s'.watch a p = w')
    (hframe : ∀ b q, ¬ (b = a ∧ q = p) → s'.watch b q = s.watch b q)
    (hcond : ∀ r c b e, s.watch a p = .idle r c → w' = .blk r b e →
      ¬ Boundary N a p r ∧
        ∃ k, e + 1 = b + 2 ^ k ∧ 2 ^ k ∣ b ∧
          ¬ (2 ^ (k + 1) ∣ b ∧ b + 2 ^ (k + 1) ≤ N.hi a p r + 1)) : Frugal N s s' := by
  intro a' p' r c b e h1 h2
  by_cases h : a' = a ∧ p' = p
  · obtain ⟨rfl, rfl⟩ := h
    rw [hnew] at h2
    exact hcond r c b e h1 h2
  · rw [hframe a' p' h, h1] at h2
    cases h2

/-- The policy cannot get stuck early: a reachable state in which no step that follows the
policy is possible is quiescent. -/
theorem frugal_stuck_quiescent {s : State V A} (hr : Reach N Aligned s)
    (hstuck : ¬ ∃ s', Step N Aligned s s' ∧ Frugal N s s') : Quiescent N s := by
  have inv := hr.inv
  have fire : ∀ (a : A) (p : Nat) (w w' : Watch), s.watch a p = w →
      Move N Aligned s.core a p w w' → (∀ r b e, w' ≠ .blk r b e) → False := by
    intro a p w w' hw m hne
    obtain ⟨s', st, hnew, hframe⟩ := exists_move' s a p hw m
    exact hstuck ⟨s', st, frugal_of_frame hnew hframe (fun r c b e _ h => absurd h (hne r b e))⟩
  refine ⟨?_, ?_⟩
  · intro x p L R hev
    obtain ⟨s', st, hwatch⟩ := exists_event' (N := N) (Blk := Aligned) s x p L R hev
    exact hstuck ⟨s', st, frugal_of_watch_eq hwatch⟩
  · intro a p hp
    cases hw : s.watch a p with
    | idle r c0 =>
      exfalso
      by_cases hlen : N.len a p ≤ r
      · obtain ⟨s', st, hwatch⟩ := exists_drop' inv.core a p r c0 hw hlen hp
        exact hstuck ⟨s', st, frugal_of_watch_eq hwatch⟩
      · by_cases hbd : Boundary N a p r
        · rcases hbd with hlo | hhi
          · exact fire a p _ _ hw (Move.regPre r c0 (by omega) (fun q hq _ => by omega))
              (fun _ _ _ h => by cases h)
          · exact fire a p _ _ hw
              (Move.regSuf r c0 (by omega) (fun q hq hl => by
                have := inv.core.within _ _ hl
                omega))
              (fun _ _ _ h => by cases h)
        · by_cases hb : max c0 (N.lo a p r) ≤ N.hi a p r
          · obtain ⟨k, ⟨hk, hle⟩, hmax⟩ := exists_level hb
            have hpos := Nat.two_pow_pos k
            obtain ⟨s', st, hnew, hframe⟩ := exists_move' s a p hw
              (Move.regBlk r c0 (max c0 (N.lo a p r) + 2 ^ k - 1) (by omega) (by omega)
                (by omega) (aligned_of_dvd hk))
            refine hstuck ⟨s', st, frugal_of_frame hnew hframe ?_⟩
            intro r' c' b e h1 h2
            rw [hw] at h1
            cases h1
            cases h2
            exact ⟨hbd, k, by omega, hk, hmax⟩
          · exact fire a p _ _ hw
              (Move.skip r c0 (by omega) (fun q h1 h2 h3 _ => by omega))
              (fun _ _ _ h => by cases h)
    | pre r h =>
      by_cases hs : s.core.sweptLo (N.dst a) ≤ h
      · exact hs
      · exact (fire a p _ _ hw (Move.firePre r h (by omega)) (fun _ _ _ h => by cases h)).elim
    | suf r l =>
      by_cases hs : l < s.core.sweptHi (N.dst a)
      · exact hs
      · exact (fire a p _ _ hw (Move.fireSuf r l (by omega)) (fun _ _ _ h => by cases h)).elim
    | blk r b e =>
      by_cases hf : s.core.flag (N.dst a) b e
      · exact (fire a p _ _ hw (Move.fireBlk r b e hf) (fun _ _ _ h => by cases h)).elim
      · exact hf

/-- **The policy is correct where it stops.** When no step that follows the policy is left,
the live values are the greatest arc-consistent subdomain of the initial domains. -/
theorem code_terminal {n : Nat} {s : State V A} (h : CodeRun N n s)
    (hstuck : ¬ ∃ s', Step N Aligned s s' ∧ Frugal N s s') :
    Within N s.core.live ∧ ArcConsistent N s.core.live ∧
      ∀ E, Within N E → ArcConsistent N E → ∀ x q, E x q → s.core.live x q :=
  ac9_correct h.reach (frugal_stuck_quiescent h.reach hstuck)

end Cost

end AC9
