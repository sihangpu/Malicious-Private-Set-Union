# Verifying Appendix D with Lean 4

This project formalizes the revised proof of Theorem D.1 in [Malicious Private Set Union with Two-Sided Output](https://opencryptology.org/2026/204). It covers the **one-sided** reduction in which a protocol uses standard PSU to realize enhanced PSU. The two main theorems are [`PSU.Joint.appendixD` and `PSU.Joint.one_session`](AppendixD.lean).

Lean checks the simulation and statistical bounds in a finite activation model. The [model assumptions](#model-assumptions) matter when comparing the result to Figures 2 and 3 of the paper. This project is independent of the Rust implementation.

## Run the verification

Install [Lean and Lake](https://lean-lang.org/install/). The [toolchain file](lean-toolchain) pins Lean **4.19.0**. If you use [Elan](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Managing-Toolchains-with-Elan/), run the commands inside `lean/` so it selects the pinned version. The first run may download the toolchain. The proofs use only the Lean standard library and local modules.

From a fresh checkout, start at the repository root and run these commands in a shell or PowerShell.

```sh
cd lean
lean --version
lake build
lake env lean -DwarningAsError=true Audit.lean
```

1. Check that the version is `4.19.0`.
2. The build should end with `Build completed successfully.` Lake treats warnings as errors and checks the proofs and [13 examples](Sanity.lean).
3. [Audit.lean](Audit.lean) prints the two main theorems and the axiom dependencies of 24 declarations. Look for these lines in the output.

```text
'PSU.Joint.appendixD' depends on axioms: [propext, Classical.choice, Quot.sound]
'PSU.Joint.one_session' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The audit reports dependencies for manual inspection. Each declaration should use only the listed standard Lean axioms or a subset of them. A dependency on `sorryAx` would indicate an unfinished proof. To repeat the check from scratch, run `lake clean` inside this directory, then repeat the build and audit commands.

## What Lean proves

Let $n$ and $N$ be the receiver and sender set sizes, $\ell$ the word length in bits, and $m$ the number of sessions. Honest inputs are duplicate-free lists of the specified sizes. The model compares union outputs by membership, so list order is unobservable.

- **Prescribed behavior and malicious senders.** The hybrid and ideal observations agree exactly for every finite schedule. With a semi-honest corruption, these observations include the corrupted party's prescribed local state.
- **Malicious receiver.** The statistical distance is at most $nN/2^\ell$ for one session, even if the receiver chooses its input after observing `Finished`. The bound is at most $2^{-\lambda}$ whenever $nN\,2^\lambda \le 2^\ell$.
- **Interleaved sessions.** For any fixed assignment of corruption roles to sessions, the joint distance is at most $mnN/2^\ell$. The controller can choose the next session, action, and input using all earlier observations.

The distance predicate [`PSU.Within`](Bound.lean) bounds the difference in acceptance probabilities for every Boolean test of the transcript. It uses both directions of the inequality and clears the positive denominators, so the proof uses exact integer arithmetic.

## Where to look in the source

| Question | Lean declarations in the `PSU` namespace |
| --- | --- |
| Can the sender finish before the receiver submits its input? | [`Honest.delayed_receiver`, `Honest.reply_requires_input`](Honest.lean) |
| Can a delayed reply leave only the sender finished when both parties follow the protocol? | [`Honest.delayed_reply`, `Honest.completion_iff_union`](Honest.lean) |
| Which observations does the simulator reproduce? | [`Honest.trace_eq`](Honest.lean), [`Sender.adaptive_eq`, `Sender.simulator_independent`](Sender.lean) |
| How does the simulator answer a late receiver input? | [`Receiver.recovery`, `Receiver.trace_eq`](Receiver.lean) |
| Why does a uniform XOR mask collide with the sender's set with probability at most $nN/2^\ell$? | [`nodup_dummy`, `word_count`, `bad_bound`](Mask.lean), [`Receiver.statistical`](Bound.lean) |
| How does the argument extend to adaptive schedules and independent masks? | [`many_bad`](Many.lean), [`Joint.run_eq`](Joint.lean), [`Joint.appendixD`](AppendixD.lean) |

## Model assumptions

- **Signals and delivery.** The model assumes authenticated signals bound to a session and direction. If the start signal arrives first, the receiver needs a separate `Continue` after submitting its input. Delivery can be delayed indefinitely.
- **Activation boundaries.** Standard PSU processes the second valid input immediately. No outside observer can read the sender's flag between setting it and processing that input. Enhanced PSU sends valid-input notices to the simulator and makes both outputs available together on its response. These conventions come from the revised Appendix D.1 and are essential to the proof.
- **Corruption.** Each session has a static role assignment. A malicious sender controls what it reports to the environment. Its ideal flag stays private to the simulator. The simulator also keeps a malicious receiver's ideal union private until the simulated receiver is due an answer. With both parties malicious, both executions use the same local computation.
- **Randomness.** The controller draws uniformly from any nonempty finite list of private tapes, with repetitions allowed. Each tape selects a finite list of adaptive rules. There is no fixed bound on the number of rules. The simulator's uniform masks are independent of these tapes and of one another.

The formalization leaves open the correspondence between this model and a full UC interactive Turing machine execution, the polynomial running time of the simulator, and the application of the UC composition theorem. It does not cover the converse reduction in Theorem 1, the two-sided construction, or the correctness of the Rust code.
