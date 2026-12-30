# Jacobs Geometry: Evidence and Proof Guide

Tim Jacobs | KTS Global | Companion to Foundations of Jacobs Geometry | Version 1.0.0 | Paper DOI 10.5281/zenodo.25760643 | Library DOI 10.5281/zenodo.25760658

The central question is whether two opposed extensions can have a fixed midpoint and zero combined displacement while generating unlimited movement. The answer is yes. The available rays are unbounded by geometry, but the distances actually reached depend on the speed integrals. This guide connects each part of that answer to its exact mathematical evidence.

## The shortest way to check the main result

1. **Start with the geometry.** In `Rays`, lines 14–47, fix any unit direction. The metric on the signed line is the usual absolute difference. Both orientations exceed any prescribed finite bound at the same radius.
2. **Insert the clock.** In `Extension`, line 7, the radius is the actual interval integral of the common speed. Lean checks both individual radii, cancellation of displacements, the fixed midpoint, endpoint separation, the sum of the radii and continuity on the interval.
3. **Check the meaning of length.** In `Clocks`, line 15, the clock is monotone. In `Extension`, line 55, every finite monotone subdivision gives the same sum. Taking the supremum is the paper's hand argument. This is the step that identifies the sum of the radii with accumulated path length for outward travel.
4. **Check the converse.** In `Extension`, line 29, every real signed coordinate is reached if and only if the cumulative integral tends to positive infinity. No positivity of a limiting speed is assumed.
5. **Test the boundary.** In `Clocks`, lines 75–107, a strictly positive speed produces a finite unattained limit. At line 108 onwards, a different speed reaches each finite target on a half-open time interval. The latter quantifiers allow the arrival time to depend on the target.

For the constant-speed case substitute $`L(t)=vt`$. Each length is $`vt`$; separation and total movement are $`2vt`$. Both the sum of signed displacements and the displacement of the midpoint are zero. With $`v,t>0`$, the first two quantities are strictly positive. If either is zero there is no travel.

## Concordance of formal results

Every name below belongs to the namespace `JacobsGeometry`. File names refer to the `JacobsGeometry/` directory, and line numbers are the start of each theorem in this edition. The letters A to L refer to the paper. The archive's `Verification.log` includes the statements printed by Lean, not just editorial descriptions.

### [Rays.lean](../JacobsGeometry/Rays.lean) · 10 declarations

| Line | Declaration | Paper | Precisely what is checked |
|---:|---|---|---|
| 14 | `line_metric` | A | For a unit direction, the distance between parameters $`s,t`$ is their absolute difference. |
| 19 | `opposite_radii` | A | Both signs of the same nonnegative parameter have that radius. |
| 23 | `both_beyond` | A | One common radius puts both ends beyond any real bound. |
| 29 | `joint_motion` | B | For nonnegative $`a,b`$, gives separation, displacement sum and midpoint simultaneously. |
| 38 | `equal_motion` | B | For equal radii, gives cancellation and a fixed midpoint. Separation and the sum of the two radii each equal twice one radius. |
| 48 | `rebase` | G | Changing base by $`a`$ and coordinate by $`-a`$ preserves the point. |
| 53 | `change_of_radius` | F | Absolute change in distance to the reference point cannot exceed endpoint distance. |
| 56 | `overlap` | I | Two closed intervals with ordered centres and nonnegative radii intersect exactly when their radii sum to at least the centre gap. |
| 64 | `facing_meet` | I | For positive combined speed, equality of facing coordinates is equivalent to the stated quotient for time. Ordered starts give nonnegative time. |
| 68 | `two_centres` | H | For a real-valued function on the line, two reflection invariances imply invariance under translation by twice their signed gap. |

### [Clocks.lean](../JacobsGeometry/Clocks.lean) · 12 declarations

| Line | Declaration | Paper | Precisely what is checked |
|---:|---|---|---|
| 15 | `clock_mono` | C | Pointwise nonnegative speed, integrable on each finite initial interval, gives a nondecreasing clock. |
| 24 | `coverage` | D | A continuous monotone clock starting at zero reaches a signed target on one side by $`T`$ exactly when its magnitude is at most $`H(T)`$. |
| 41 | `unlimited_iff` | D | For such a clock, all signed targets are reached exactly when the clock tends to positive infinity. |
| 56 | `constant_travel` | B, C | The integral of a constant from zero to $`t`$ is $`vt`$. |
| 59 | `speed_cap` | E | An integrable speed bounded above by $`M`$ on the interval gives $`L(t)\le Mt`$ for $`t\ge0`$. |
| 65 | `harmonic_travel` | D | For $`t\ge0`$, the reciprocal speed integrates to $`\log(1+t)`$. |
| 75 | `squared_travel` | D | The squared-reciprocal speed integrates to $`t/(1+t)`$. |
| 88 | `squared_misses` | D | The squared-reciprocal clock is strictly below one at every nonnegative time. |
| 92 | `harmonic_limit` | D | The reciprocal clock diverges to positive infinity. |
| 98 | `squared_limit` | D | The squared-reciprocal clock tends to one. |
| 108 | `finite_horizon` | E | On $`0\le t<T`$, the deadline integral equals $`\log T-\log(T-t)`$. |
| 121 | `every_distance_before` | E | Given $`T>0`$ and $`r\ge0`$, a time in $`[0,T)`$ realises $`r`$; the proof supplies $`T-Te^{-r}`$. |

### [Extension.lean](../JacobsGeometry/Extension.lean) · 3 declarations

| Line | Declaration | Paper | Precisely what is checked |
|---:|---|---|---|
| 7 | `integrated_pair` | B, C | The common speed integral gives the seven simultaneous facts in step 2, including continuity on the finite interval. |
| 29 | `integral_reach` | D | The two-sided reach equivalence is proved directly for a nonnegative locally integrable speed, not by assuming coverage. |
| 55 | `polygon_length` | C | For any monotone real sequence and any finite number of steps along a unit line, the sum of successive distances telescopes. |

### [Direction.lean](../JacobsGeometry/Direction.lean) · 5 declarations

| Line | Declaration | Paper | Precisely what is checked |
|---:|---|---|---|
| 12 | `radial_derivative` | F | In a real inner-product space, at a differentiability point off the centre, the radius derivative is the radial inner product divided by radius. |
| 21 | `turn_bound` | F | In a complete real normed space, an interval-integrable derivative on an ordered interval bounds the absolute radial change by the integral of its norm. |
| 30 | `log_rate` | L | The derivative of the logarithm of a positive observable relative to a fixed positive baseline is its relative derivative. |
| 37 | `log_scaling` | L | Multiplication and division by $`2^n`$ give opposite shifts for every natural $`n`$. |
| 46 | `log_expenditure` | L | Assuming positivity, differentiability and an integrable relative derivative, the absolute log change is bounded by integrated absolute relative rate. A fixed reference cancels from the difference. |

### [Mirror.lean](../JacobsGeometry/Mirror.lean) · 7 declarations

| Line | Declaration | Paper | Precisely what is checked |
|---:|---|---|---|
| 11 | `scan_reflection` | J | Both reflection $`1-z`$ and conjugation reverse height on the critical line. |
| 16 | `transverse_distance` | K | Squared distance splits into the squared horizontal offset and squared height error. |
| 21 | `distance_minimum` | K | The squared horizontal offset is a lower bound, attained if and only if heights match. |
| 28 | `positive_half_zero` | J | In Mathlib's definitions, at positive real part, zeta vanishes exactly when completed zeta does. The paper uses this only in the open strip, away from the pole. |
| 34 | `strip_pair` | J | For $`0<\Re z<1`$, zeta vanishes at $`z`$ exactly when it vanishes at $`1-z`$. |
| 39 | `paired_zeros` | J | Actual Riemann zeta zero equivalence at opposite critical-line heights, for every real height. |
| 44 | `symmetric_off_line` | K | A concrete function has both stated symmetries, an off-line open-strip zero and no critical-line zeros. The witness is the quadratic in the paper. |

## What the evidence does and does not cover

| Evidence class | Included | Limit |
|---|---|---|
| Formal proof | The 37 statements listed here, including ordinary supporting lemmas. | Not 37 independent discoveries. The printed hypotheses and conclusions govern. |
| Hand derivation | Partition supremum, inverse reconstruction, different clocks, reversal, power threshold, spiral calculations, angular deficit and inverse estimate, overlapping histories, varying metric and scalar budget examples. | Not separately certified by the Lean run. |
| Published background | [NIST reflection formulas](https://dlmf.nist.gov/25.4), [NIST zeta zeros](https://dlmf.nist.gov/25.10), [Platt and Trudgian](https://arxiv.org/html/2004.09765), [Fefferman's problem statement](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf). | The finite zeta calculation was not rerun. None of these references verifies the research programme as a whole. |

A zero signed sum loses intensity of movement. A radius loses direction. A visited set loses the time of each visit. A scan on the line loses transverse information. The counterexamples in the paper exhibit these losses; no inference about an unobserved physical field follows merely from a missing coordinate.

## Reproduction and trust

**Recorded result: PASS.** Lean printed 37 named theorem types and 37 matching dependency reports. Every report listed exactly `propext`, `Classical.choice` and `Quot.sound`. A second build on 29 December 2026, from a fresh dependency checkout on a separate Linux machine, gave the same result (`verification/Replay-2026-12-29.log`). It used the same Lean version and Mathlib's precompiled cache.

The recorded local run used Lean 4.34.1 on Linux with warnings treated as errors. The project pins [Mathlib v4.34.1](https://github.com/leanprover-community/mathlib4/tree/v4.34.1). The dependency configuration associated with the precompiled library matched the public tag's revision. The cached dependency binaries were not independently rebuilt or authenticated from source. The five project modules and their umbrella import were rebuilt in a temporary output directory.

The audit uses `#check` and `#print axioms` on every named theorem. The permitted set is `propext`, `Classical.choice` and `Quot.sound`. These are not axiom-free proofs. The result does not certify editorial prose, novelty, independent peer review or an independent kernel implementation. See the [Lean manual on validating proofs](https://lean-lang.org/doc/reference/4.30.0/ValidatingProofs/) for the distinction. The manual link is background, not the version record for this run.

For an independent replay, follow the archive's `README.md`. The proof sources and the types in `Verification.log` are the primary evidence. Only standard mathematical modules and project-local imports are needed. No proprietary proof dependencies are required.
