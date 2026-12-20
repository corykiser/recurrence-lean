# First negative terms of rational linear recurrences

How many bits does it take to write the index of the first negative term?

> **AI assistance.** AI contributed to the mathematical arguments, Lean proofs, and writing. This work has not been peer reviewed. No claim of novelty or priority is made.

## Results

Let $L$ be the [binary encoding length](Recurrence/Input.lean) of the order, rational recurrence coefficients, and initial values. Indices start at zero. Constants below are independent of the input.

- **Order at most four.** If any term is negative, the [first negative index](Recurrence/ConcreteBounds.lean) is below $2^{C(L+1)^2}$.
- **Eventually nonnegative sequences of order at most four.** [Every negative index](Recurrence/LinearWindow.lean) is below $2^{C(L+1)}$. This linear bit bound is sharp up to constants. For $b\ge 3$, the [order-three sequence](Recurrence/LinearWindowExample.lean) $u_n=(n-2^b)^2-1$ uses $12b+45$ input bits and is negative only at $n=2^b$.

## The open linear bound

Write $W_d$ for the assertion that $2^{C(L+1)}$ suffices to bound the first negative index whenever one exists, for every recurrence of order at most $d$. Lean proves the [equivalence](Recurrence/LinearEquivalence.lean)

$$
W_4 \iff W_3 \iff G.
$$

Here $G$ asserts that a single constant $K$ satisfies

$$
(2Dq)^K\,|z^q-1| \ge 1
$$

for every positive integer $q$ and every complex unit $z$ of infinite multiplicative order with $\operatorname{Re}(z)=A/D$ in lowest terms, $D>0$.

The [order-three construction](Recurrence/CosineInput.lean) turns a close return of $z^q$ to 1 into a long nonnegative prefix. In the reverse direction, [matching a real root](Recurrence/MatchedModels.lean) forces the relevant rotation to have rational real part.

The same question is [equivalent for four-state Markov chains](Recurrence/MarkovEquivalence.lean). Start in state zero and ask when the expected instantaneous reward first becomes negative. The equivalence holds even for doubly stochastic transitions in $[1/8,3/8]$ and rewards summing to zero.

**The truth of $G$ remains open here.** These index bounds do not establish a polynomial-time decision algorithm.

## Build

With [elan](https://github.com/leanprover/elan) installed, run from the repository root

```sh
lake exe cache get
lake build
```

[Recurrence.lean](Recurrence.lean) imports all proofs. Lean, Mathlib, and the [Matveev formalization](https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550) are pinned.

## Related work

- Ouaknine and Worrell, [Positivity Problems for Low-Order Linear Recurrence Sequences](https://arxiv.org/abs/1307.2779)
- Waldschmidt, [Open Diophantine Problems](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/ODP-MoscowMathJ.pdf#page=44), Conjecture 4.14(1)
- Vahanwala, [Skolem and Positivity Completeness of Ergodic Markov Chains](https://arxiv.org/abs/2305.04881)

## License and citation

The original Lean proofs and documentation are available under [BSD with Attribution](LICENSE). You may use and modify them for any purpose, including commercial use. If you redistribute them, with or without changes, you must retain the acknowledgment in clause 4 and follow the other license terms. Dependencies keep their own licenses.

If you use these results in a paper, please [cite this work](CITATION.cff).

> Cory Kiser (2026). *First negative terms of rational linear recurrences* (version 0.6.0). [GitHub](https://github.com/corykiser/recurrence-lean).
