# Related work

These are the closest papers from a search in December 2026, which Claude did through web search and open PDFs. It is not a systematic review. The section at the end lists what the search missed.

## Closest

**AC-5.** P. Van Hentenryck, Y. Deville, C.-M. Teng. [A generic arc-consistency algorithm and its specializations](https://www.dcs.gla.ac.uk/~pat/cpM/papers/aij57.pdf). Artificial Intelligence 57, 1992.
AC-5 already uses the structure of a constraint and reaches O(ed) for functional, anti-functional and monotonic constraints and their piecewise versions. AC-9 handles a range that touches an end of the domain in the same way AC-5 handles monotonic constraints. AC-5 has no class for arbitrary ranges per value and doesn't use blocks.

**Arc consistency as SAT.** S. Kasif. On the parallel complexity of discrete relaxation. Artificial Intelligence 45, 1990. I. P. Gent. [Arc consistency in SAT](https://sites.cs.st-andrews.ac.uk/people/ipg1/papers/ipgECAI.pdf). ECAI 2002.
Unit propagation on a suitable encoding enforces arc consistency. If you add one literal per power-of-two block ("this block still has a live value") and write every row as a clause over its blocks, a solver with watched literals does nearly the same work as AC-9. I found no paper that does this, but anyone who knows both parts could write it down.

**Watched literals in constraint solvers.** I. P. Gent, C. Jefferson, I. Miguel. [Watched literals for constraint propagation in Minion](https://sites.cs.st-andrews.ac.uk/people/ipg1/papers/GentJeffersonMiguelCP06.pdf). CP 2006.
A propagator only wakes up when a watched value disappears. AC-9 does this with blocks of values.

**AC-6.** C. Bessière. [Arc-consistency and arc-consistency again](https://hal-lirmm.ccsd.cnrs.fr/lirmm-02310614/document). Artificial Intelligence 65, 1994.
One remembered support per value and constraint, and a search that only moves forward. AC-9 has the same structure and remembers a block where AC-6 remembers a value.

## Constraints stored as ranges

- S. Mitra, P. Dutta, A. Bhattacharya. [Constraint satisfaction over generalized staircase constraints](https://arxiv.org/abs/1304.5051). arXiv, 2013. One range per value, with ends that only move in one direction from value to value. For this narrower class they get O(cd) for c constraints.
- Y. Zhang. [Fast algorithm for connected row convex constraints](https://www.ijcai.org/Proceedings/07/Papers/029.pdf). IJCAI 2007. One range per value, updated by scanning the rows after each deletion.
- R. Barták, R. Mecl. [Implementing propagators for tabular constraints](https://ktiml.mff.cuni.cz/~bartak/downloads/ERCIM2004procTab.pdf). About 2004. Several ranges per value, checked again on every call.
- P. Nightingale, I. P. Gent, C. Jefferson, I. Miguel. [Short and long supports for constraint propagation](https://arxiv.org/abs/1402.0559). JAIR, 2013. One support can stand for many values.

## Scheduling

Rules like "15 minutes to 3 hours before, or about the same time the day before" are temporal constraint satisfaction problems. The standard reference is R. Dechter, I. Meiri, J. Pearl, Temporal constraint networks, Artificial Intelligence 49, 1991. A. Isli gives an arc consistency algorithm for them that works on whole domains: [A binarized-domains arc-consistency algorithm for TCSPs](https://arxiv.org/abs/2002.11508), arXiv.

## What the search missed

- Y. Zhang and S. Marisetti's 2009 journal paper on connected row convex constraints (Artificial Intelligence 173) was not available to read.
- The source code of solvers such as Gecode, Choco and OR-Tools was not searched. Some propagator there may already work like this.
- SAT encodings of ranges were only covered briefly.

The name AC-9 seemed to be free. AC-8 exists (A. Chmeiss, P. Jégou, 1998).
