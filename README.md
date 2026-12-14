# Plücker sections of Dynkin quiver Grassmannians

[Research manuscript](Quiver.pdf) · [LaTeX](Quiver.tex) · [Fedotov and Feigin, Conjecture 7.3](https://arxiv.org/pdf/2512.09731#page=17)

**Status.** This repository contains a proposed mathematical proof and a **partial** Lean 4 formalization. The Lean theorem `Plucker.sections` is a conditional theorem about numerical spectral-sequence data. It does not assert Conjecture 7.3 directly about schemes.

## Reproduce

With Lean 4.24.0 on the path, run

```sh
lake build
lake env lean Sections.lean
python3 check_quiver.py
```

The Python check is separate. The Lean code imports only Lean's core library and local modules. The last lines of `Sections.lean` print the axioms of the main results.

## Proof map

* [Frames.lean](Frames.lean) treats a quiver extension in coordinates over a commutative ring. Rigidity is the explicit surjectivity of the self-extension coboundary. For any morphism to the quotient, `liftFrame` constructs a compatible moving frame. `arc` proves the invariant graph equations at **every formal order**, using a coefficientwise inverse in `retraction`. `derivative` identifies the first coefficient.
* [Tangent.lean](Tangent.lean) passes from one rigid summand to the whole representation. Given an identity decomposition into morphisms through rigid representations, `tangent` proves that the additive span of the velocities of the constructed invariant formal graphs in the full chart is exactly the space of quiver morphisms to the quotient.
* [Bott.lean](Bott.lean) proves the slot-count bounds on the inversion number for two regular decreasing blocks, then a strict global inequality by a cut argument. `cutBound` handles the unit deficit that occurs in Appendix A.
* [Weights.lean](Weights.lean) builds the two blocks from padded partitions and a nonnegative twist. It stores the lists $A_r$ and $-B_c$ in decreasing order. An inversion occurs if their sum is positive. In a topological ordering, each arrow is repeated according to its exterior degree. `sweep` and `bottVanishing` prove $q<p$ for nonempty edge lists with matching partition sizes.
* [Sections.lean](Sections.lean) makes the remaining inputs visible in `Pages` and `Weights`. The first records finite convergence, page dimension monotonicity and the edge rank. The second records ambient vanishing and the existence of contributing weights for a nonzero first-page term. Lean deduces concentration, vanishing in positive degrees and equality of the restriction rank with the target dimension.

## Boundary of the verification

The identification of formal arcs with tangent vectors on the reduction, the Dynkin rigidity theorem, the scheme-theoretic complete intersection and reducedness arguments, and the construction of the spectral sequence from sheaf cohomology are in the manuscript. Cauchy decomposition, Littlewood–Richardson, Borel–Weil–Bott, Künneth and Plücker generation have not been implemented as Lean theorems here. The appendices and the Hilbert function corollary are not fully formalized either.

The draft discusses an apparent tension with Remark 7.2 concerning repeated summands. The independent [rank computation](check_quiver.py) checks two multidegrees on three fibers and cannot settle that discrepancy. The conjecture's original multiplicity-one case is distinct from this extension.

The manuscript and formalization were developed with AI assistance. They have not undergone independent peer review.
