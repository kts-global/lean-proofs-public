# Foundations of Jacobs Geometry

## Moving Infinity in Both Directions: Distance, Direction and Time

**Every Point an Origin**  
Tim Jacobs | KTS Global | Geometry Intelligence Research Programme  
Dubai, United Arab Emirates | JG-001 to JG-004 | Consolidated paper | Version 1.0.0 (2026) | DOI [10.5281/zenodo.25760643](https://doi.org/10.5281/zenodo.25760643)

> **Tim Jacobs · Principle of Infinite Outward Extension (proposed formulation)**
>
> From any point in an unbounded Euclidean geometry, an outward straight-line extension possesses the same unlimited intrinsic length in every direction and every spatial dimension. Direction determines orientation; dimension determines the available directions; speed determines the realised extension through time. Opposing extensions can possess identical lengths whilst retaining opposite orientations, zero resultant displacement and nonzero accumulated movement.

**Precise scope.** Take any point of a full Euclidean space of positive dimension and choose a unit direction and its opposite. Both rays must be available without restriction. Equal opposing advances cancel in signed displacement at every finite instant, while their lengths and their separation add. The combined movement is positive as soon as the common advance is positive.

## Abstract

Two observers leave a point in opposite directions at one unit of speed. An hour later their displacements sum to zero, yet their separation and the total distance travelled are both two units. A record that stores only the resultant cannot distinguish this event from two observers who never moved. This is the starting problem of Jacobs Geometry: **what information about a movement survives the way we measure it?**

We establish a dimension-independent distance law for both orientations, derive its exact time-dependent form, and prove a converse: the two moving endpoints together visit every signed coordinate precisely when the cumulative outward speed integral diverges. We distinguish visiting every finite position from arriving at infinity. Three positive speed laws show that the same unbounded geometry supports linear travel, logarithmic travel and travel bounded by one. A fourth law realises every finite distance before a finite deadline.

For paths that turn, speed still measures length but radial progress depends on direction. For different origins, overlapping histories and simultaneous encounters answer different questions. Applied to the Riemann critical line, bidirectional observation pairs actual zeta zeros but cannot detect an off-line point. Applied to a positive growth observable, the same distinction separates logarithmic displacement from cumulative variation and from the dynamics of the underlying field.

The propositions below use conventional mathematics. This edition supplies new Lean 4 proofs of specified results, not an original historical proof archive. The research programme, its interpretations and its open questions are distinguished from the mathematical claims. No priority, universal physical law or solution of a Millennium problem is claimed.

**Keywords:** line isometry; bidirectional extension; integral divergence; finite-time reach; radial projection; change of origin; reflection symmetry; Riemann zeta function; logarithmic variation; Lean 4; Mathlib.

## How to read the argument

| Study | Question | Decisive comparison |
|---|---|---|
| JG-001 · Foundations of Jacobs Geometry | What does the geometry make possible? | Both oriented rays preserve distance exactly. |
| JG-002 · Moving Infinity | What does the clock actually reach? | A supremum need not be visited. The critical line is not the strip. |
| JG-003 · Distance, direction and time | How much movement becomes progress? | Equal travel budgets can give different final radii. |
| JG-004 · Every point an origin | What changes when zero moves? | Coordinates change; incidence and distance do not. Symmetry needs its own proof. |

The four studies share a single argument here. Results marked **Lean** have named declarations in the companion; **derivation** denotes mathematical reasoning printed here but not fully formalised there.

## The object that moves

Think first of an advancing pair of ends, not of a remote point called infinity. Fix the origin $`P`$ and a unit direction $`u`$. At time $`t`$, the positive end is $`P+L(t)u`$ and the negative end is $`P-L(t)u`$. The past positions, the current endpoints and the available line are three different geometric objects.

~~~
Available line      ←──────────────────── P ────────────────────→
At time t                    X₋(t) ├───────┼───────┤ X₊(t)
Signed coordinate                 −L(t)   0      +L(t)
At a later time        X₋(s) ├─────────────┼─────────────┤ X₊(s)
~~~

Figure 1. Both ends move outwards as the same nonnegative clock advances. The diagram assumes $`L(s)>L(t)`$; the full line was available at both times. The arrows denote continuing extension, not extra real points.

This interpretation of Moving Infinity has an exact quantifier. For each finite target there is a time when it is reached. There is no assertion that one finite time reaches every target. In symbols, $`\forall R\ \exists t_R`$ does not mean $`\exists t\ \forall R`$. Even for a finite deadline, times may approach that deadline without there being a last position.

## Infinite outward extension

### The intrinsic line does not grow with its ambient dimension

Let $`E`$ be a real normed space with a unit element $`u`$, meaning $`\|u\|=1`$. Euclidean space $`\mathbb R^n`$, $`n\ge1`$, is the intended example. Define a signed parametrisation $`F_{P,u}:\mathbb R\to E`$ by $`F_{P,u}(s)=P+su`$.

**Theorem A · Line isometry (Lean: line_metric, opposite_radii, both_beyond).** For any real $`s,t`$,

```math
d(F_{P,u}(s),F_{P,u}(t))=\|(s-t)u\|=|s-t|.
```

Proof. The base point cancels in the difference. Absolute homogeneity of the norm then gives $`|s-t|\|u\|`$, which is $`|s-t|`$. Restriction to nonnegative inputs gives an isometric copy of $`[0,\infty)`$; replacing $`s`$ by $`-s`$ gives another one. For any proposed real bound $`B`$, both points with signed coordinates $`\pm(|B|+1)`$ lie farther than $`B`$ from $`P`$. The same finite witness works on both sides.

This proof needs neither a special dimension nor completeness of the ambient normed space. Its ingredients are the norm laws described in [Norms and Inner Products](https://e.math.cornell.edu/people/belk/measuretheory/NormInnerProduct.pdf). The unrestricted line is essential: a half-space is unbounded but can block a ray pointing out through its boundary. An unbounded subset of Euclidean space is not the same thing as the full space.

| Ambient Euclidean dimension | Unit direction choices | Intrinsic geometry of each selected ray | Length realised at common clock value $`r`$ |
|---|---|---|---:|
| 1 | Two orientations | $`[0,\infty)`$ | $`r`$ |
| 2 | Unit circle | $`[0,\infty)`$ | $`r`$ |
| 3 | Unit sphere | $`[0,\infty)`$ | $`r`$ |
| Any integer $`n\ge1`$ | $`S^{n-1}`$ | $`[0,\infty)`$ | $`r`$ |

There is no dimensional multiplier. To see why normalisation matters, compare the diagonal direction $`(1,\ldots,1)`$ with the unit diagonal $`(1,\ldots,1)/\sqrt n`$. The former travels $`\sqrt n`$ units per unit parameter because its speed is larger. The latter travels one. Holding each component fixed is not holding total speed fixed.

A single ray is one-dimensional. Its family of possible orientations and the region swept by many rays may have other dimensions. Adding directions changes that family without lengthening the selected ray.

### Two signs, three measurements

Let $`a,b\ge0`$ be the respective outward distances. Write $`X_+=P+au`$, $`X_-=P-bu`$, and take all displacements relative to $`P`$.

**Theorem B · Bidirectional identities (Lean: joint_motion, equal_motion).** Simultaneously,

```math
\begin{aligned}
(X_+-P)+(X_--P)&=(a-b)u,\\
d(X_+,X_-)&=a+b,\\
M=\tfrac12(X_++X_-)&=P+\tfrac{a-b}{2}u.
\end{aligned}
```

Proof. Addition of displacements subtracts the two scalar magnitudes. Subtraction of positions adds them. Apply Theorem A to the latter and divide the sum of the positions by two for the midpoint. No limiting operation is involved.

With equal constant outward speed $`v\ge0`$ and elapsed time $`t\ge0`$, set $`r=vt`$. With equal variable outward speeds, set $`r=\int_0^t v(q)\,dq`$. The following statements hold at every such time.

| Observation | Exact value | What is preserved |
|---|---:|---|
| Signed coordinates | $`+r,-r`$ | Opposite orientations |
| Individual lengths | $`r,r`$ | Equality, including at launch |
| Difference of lengths | $`0`$ | Balance |
| Sum of displacements from $`P`$ | $`0`$ | Cancellation |
| Endpoint separation | $`2r`$ | Spatial spread |
| Combined accumulated travel | $`2r`$ | Motion on both rays |
| Midpoint displacement | $`0`$ | Stationary centre |

At $`v=3`$ and $`t=4`$, each endpoint has travelled 12 units, the separation is 24 and the displacement sum is zero. At rest the sum is also zero, but the separation is zero. The first measurement cannot decide between those histories. No expression of the form $`\infty-\infty`$ is needed or defined.

**Inverse reading (derivation).** Given the separation $`D`$ and signed midpoint offset $`m`$ along the oriented line, recover

```math
a=D/2+m,\qquad b=D/2-m.
```

Such a pair is possible precisely when $`D\ge0`$ and $`2|m|\le D`$. The solution is unique for labelled sides. With separation alone, $`D=10`$ admits $`(5,5)`$ and $`(8,2)`$; the respective midpoint offsets are 0 and 3. With the resultant alone one loses all equal outward movement. Taking the two measurements together removes this ambiguity, but does not reconstruct how speeds varied before that instant.

Here positive and negative designate orientations. Both lengths are nonnegative, and both motions can be outward on the same forward clock. Reversing the choice of $`u`$ exchanges the labels and changes the sign of the midpoint coordinate, not the underlying positions. Neither negative length nor negative elapsed time is required.

## Moving Infinity as a reach theorem

### Why a speed integral is sufficient on a ray

Suppose $`v\ge0`$ is integrable on every compact time interval under discussion. Define the outward clock and its two endpoints by

```math
L(t)=\int_0^t v(q)\,dq,\qquad X_\pm(t)=P\pm L(t)u.
```

**Theorem C · Realised length (Lean: clock_mono, polygon_length, integrated_pair).** Each endpoint has travelled exactly $`L(t)`$ from launch, and the separation is $`2L(t)`$. To prove the length claim directly, take any finite partition $`0=t_0<\cdots<t_k=t`$. Nonnegativity makes the clock nondecreasing. In either orientation the polygonal length is

```math
\sum_{j=1}^k d(X_\pm(t_j),X_\pm(t_{j-1}))
=\sum_{j=1}^k [L(t_j)-L(t_{j-1})]=L(t).
```

Every partition gives the same value, hence so does the supremum defining path length. The Lean proof checks the finite telescoping sum for every monotone sequence of parameters; the passage to its supremum is the preceding hand argument. The negative orientation uses the unit direction $`-u`$. The interval integral also gives continuity, so no intermediate point is skipped.

The direction is fixed in this theorem. If a traveller can turn back, the signed integral of velocity gives displacement, whereas the integral of speed gives accumulated length. On the line a journey from 0 to 5 and back to 2 has length 8, final signed coordinate 2 and furthest excursion 5. Substituting any of the three for another would change the answer.

### Exactly which positions have been visited?

**Theorem D · Two-sided coverage (Lean: coverage, unlimited_iff, integral_reach).** Let $`H(0)=0`$ and let $`H`$ be continuous and nondecreasing for $`t\ge0`$. By time $`T`$, the signed coordinates visited by the pair are exactly $`[-H(T),H(T)]`$. In particular,

```math
\left(\forall y\in\mathbb R\ \exists t\ge0:\ H(t)=y\ \text{or}\ -H(t)=y\right)
\quad\Longleftrightarrow\quad
\lim_{t\to\infty}H(t)=+\infty .
```

Proof. A visited coordinate has magnitude at most $`H(T)`$ by monotonicity. Conversely the intermediate value theorem gives a time with $`H(t)=|y|`$ whenever $`|y|\le H(T)`$. Choose the sign of $`y`$. If every magnitude is reached, monotonicity keeps the clock above each bound thereafter. Conversely divergence supplies a sufficiently late $`T`$ for each chosen magnitude.

For $`H=L`$, the right side is exactly the improper-integral statement

```math
\boxed{\int_0^\infty v(q)\,dq=+\infty.}
```

The Lean statement uses divergence of the finite integrals to positive infinity. It does not write an infinite value as an ordinary real integral. For a finite supremum $`S`$, every $`|y|<S`$ is reached and no $`|y|>S`$ is reached. Both boundary positions are reached if and only if $`H`$ attains $`S`$. At $`S=0`$ these positions coincide.

| Clock | Supremum | Visited signed coordinates | Reason |
|---|---:|---|---|
| $`t`$ | Unbounded | $`\mathbb R`$ | Choose $`t=\lvert y\rvert`$. |
| $`t/(1+t)`$ | 1 | $`(-1,1)`$ | For $`r<1`$, choose $`t=r/(1-r)`$. |
| $`\min(t,1)`$ | 1 | $`[-1,1]`$ | The boundary is reached at time 1. |
| $`\lfloor t\rfloor`$ | Unbounded | $`\mathbb Z`$ | The clock jumps. Continuity is missing. |

The last row is a counterexample to replacing coverage by an unbounded sequence of observations. A continuous scan and a sampled record of that scan do not have identical coverage.

### Three positive speeds, one geometry

The following examples use dimensionless time and distance units. At any indicated radius the negative observer is at its negative and the positive observer at its positive. The same $`P,u`$ are used throughout.

| Outward speed | Each length $`L(t)`$ | At $`t=3`$ | Limiting reach | Time to magnitude $`r\ge0`$ |
|---|---|---:|---|---|
| $`1`$ | $`t`$ | 3 | Unlimited | $`r`$ |
| $`1/(1+t)`$ | $`\log(1+t)`$ | $`\log4`$ | Unlimited | $`e^r-1`$ |
| $`1/(1+t)^2`$ | $`t/(1+t)`$ | $`3/4`$ | 1, never attained | $`r/(1-r)`$ if $`r<1`$; otherwise never |

**Proof (Lean: constant_travel, harmonic_travel, harmonic_limit, squared_travel, squared_misses, squared_limit).** Each length vanishes at zero. Differentiation gives the displayed speed; the fundamental theorem of calculus gives the integral. The logarithm diverges, whereas $`t/(1+t)=1-1/(1+t)`$ stays strictly below one and tends to one. The inverse times follow by solving the three equations for $`t`$.

The second and third speeds both tend to zero. Their ratio is $`1+t`$, and their tails have different integrability. It is the accumulated speed history, not positivity at each instant, the final speed or the availability of space, that decides unlimited travel. With independent clocks on the two sides, a linear positive clock and a squared-reciprocal negative clock eventually cover $`(-1,\infty)`$. Their separation diverges even though one side remains within a unit of the origin.

### When the sides have different clocks

The following converse is a derivation for two continuous nondecreasing clocks $`a(t),b(t)`$ starting at zero. In signed coordinates the visited region by time $`t`$ is $`[-b(t),a(t)]`$. Consequently the pair covers the whole line over its lifetime if and only if **both** clocks are unbounded. It separates beyond every finite distance if and only if **at least one** clock is unbounded. The first assertion follows by testing each half-line separately. For the second, bounded clocks have a bounded sum and a single unbounded nonnegative summand forces an unbounded sum.

For outward speeds $`v_+,v_-`$ integrable on every compact interval, the midpoint offset is

```math
m(t)=\frac12\int_0^t (v_+(q)-v_-(q))\,dq.
```

Thus the midpoint remains fixed at the launch point at every time if and only if $`v_+=v_-`$ almost everywhere. In one direction equality of the integrals is immediate. In the other, the derivative of the identically zero absolutely continuous offset is zero almost everywhere, giving equality of speeds there. For continuous speeds the equality is pointwise. Equality at one observation time is weaker: over two hours let one speed be 2 then 1 and the other 1 then 2, switching at the hour. They finish balanced at distance 3 each but their midpoint was half a unit off centre at the switch.

If both travellers reverse together after reaching distance $`R>0`$ and retrace their paths, cancellation and a fixed midpoint persist. At distance $`r`$ on the way back, the separation is $`2r`$, but the travel already accumulated is $`2(2R-r)`$. At the reunion the separation is zero, total travel is $`4R`$, and the two labelled histories are still distinct. This is why outward-only motion matters when identifying separation with accumulated movement.

### Can every finite distance be crossed before a finite deadline?

**Theorem E · Finite horizon (Lean: speed_cap, finite_horizon, every_distance_before).** Let $`T>0`$ and $`0\le t<T`$. The mathematical speed $`v(t)=1/(T-t)`$ gives

```math
L(t)=\log\frac{T}{T-t},\qquad
t_r=T(1-e^{-r})<T,\qquad L(t_r)=r
```

for every finite $`r\ge0`$. Integrating the derivative of $`-\log(T-t)`$ proves the formula. Substitution gives the time, and positivity of $`e^{-r}`$ gives the strict deadline. The same time serves both $`+r`$ and $`-r`$.

At $`T=1`$, the endpoints reach coordinates $`\pm\log2,\ \pm2\log2,\ \pm3\log2`$ at times $`1/2,3/4,7/8`$. Successive equal steps take half as long. The pair remains balanced at every one of these times. Neither endpoint has a finite Euclidean position at $`T`$.

Unbounded speed is necessary here if motion would otherwise have a uniform finite speed cap $`M`$: such a cap forces $`L(t)\le Mt\le MT`$. It is not sufficient. The speed $`(T-t)^{-1/2}`$ is unbounded and its integral is $`2(\sqrt T-\sqrt{T-t})`$, bounded by $`2\sqrt T`$. More generally, direct integration of $`(T-t)^{-p}`$ gives $`[T^{1-p}-(T-t)^{1-p}]/(1-p)`$ for $`p\ne1`$. The threshold for divergence is $`p\ge1`$. The general power classification is a hand derivation, not an assertion about physically attainable speeds.

## Distance, direction and time

### What survives a turn

Let $`X`$ be a continuously differentiable path in Euclidean space, $`P`$ a fixed reference point, and $`V=X'`$. Denote the speed by $`s=\|V\|`$, the radius by $`r=\|X-P\|`$ and the path length on $`[a,b]`$ by $`\ell_{ab}=\int_a^b s(t)\,dt`$. The launch point $`X(a)`$ need not equal $`P`$. For the more general distinction between variation and metric speed, see [Boldt, Stollmann and Wirth, The speed measure and absolute continuity for curves in metric spaces](https://arxiv.org/html/2507.23584).

**Theorem F · Radial projection and its global bound (Lean: radial_derivative, change_of_radius, turn_bound).** At any time with $`X(t)\ne P`$,

```math
r'(t)=\frac{\langle X(t)-P,V(t)\rangle}{\|X(t)-P\|}.
```

When $`s(t)>0`$, this is $`s(t)\cos\theta(t)`$, where $`\theta`$ is the angle between the outward radius and the velocity. Differentiate $`r^2=\langle X-P,X-P\rangle`$ and divide by $`2r`$. The inner-product formula, rather than a separately defined angle, is the formal result. At zero velocity away from $`P`$, it gives zero without assigning an angle. At $`P`$ a two-sided derivative of radius can fail: $`X(t)=t`$ gives $`|t|`$.

For every $`a\le b`$, including passages through $`P`$,

```math
|r(b)-r(a)|\le\|X(b)-X(a)\|
=\left\|\int_a^b V(t)\,dt\right\|\le\ell_{ab}.
```

The first inequality is the reverse triangle inequality. The second bounds the norm of an integral by the integral of the norm. The signed radial change can be negative while accumulated length never decreases. If the path is piecewise smooth, apply the bound on each piece and add.

**Two-way time bound (derivation).** A speed cap $`M>0`$ implies that changing radius by $`d`$ in either direction needs at least $`|d|/M`$ units of time. Conversely a fixed radial direction at speed $`M`$ attains the bound for a feasible target radius. A lower bound on speed alone gives no arrival guarantee. A lower bound $`r'\ge c>0`$ throughout the relevant outward interval does: a target $`d`$ units further out is reached within $`d/c`$, provided the motion exists that long.

### Three travellers, one clock

Start at $`(1,0)`$ with reference centre $`(0,0)`$. In polar coordinates put $`X(t)=(r(t)\cos\phi(t),r(t)\sin\phi(t))`$. Differentiation and cancellation of the mixed terms give $`s^2=(r')^2+(r\phi')^2`$.

| Journey | $`r(t)`$ | $`\phi(t)`$ | Speed | Length by time 4 | Radius at 4 | First time at radius 3 |
|---|---|---|---:|---:|---:|---|
| Straight out | $`1+t`$ | $`0`$ | 1 | 4 | 5 | 2 |
| Circle | $`1`$ | $`t`$ | 1 | 4 | 1 | Never |
| Expanding spiral | $`1+t/2`$ | $`\sqrt3\log(1+t/2)`$ | 1 | 4 | 3 | 4 |

For the spiral, $`r'=1/2`$ and $`r\phi'=\sqrt3/2`$, so $`s^2=1/4+3/4=1`$. The circle's radius is constant even though it travels indefinitely. Its distance from its launch point is instead $`2|\sin(t/2)|`$. The three final radii are distances from the reference centre, not all distances from launch.

There is an even stricter counterexample. Set $`r(t)=1+t/(1+t)`$ and $`\phi(t)=\int_0^t \sqrt{1-r'(q)^2}/r(q)\,dq`$. Then $`0<r'(t)\le1`$ and $`s=1`$. The traveller moves forever, always gains radius, and never reaches radius 2. This is not a consequence of slowing down. It is a consequence of how the speed is divided between radial and tangential motion.

### An exact account of what direction costs

On an interval away from $`P`$, let $`e(t)=(X(t)-P)/r(t)`$, and where the speed is positive let $`w(t)=V(t)/s(t)`$. The following identity is a hand derivation that combines Theorem F with the unit-vector norm law:

```math
\boxed{\ell_{ab}-[r(b)-r(a)]
=\int_a^b s(t)(1-\cos\theta(t))\,dt
=\tfrac12\int_a^b s(t)\|w(t)-e(t)\|^2\,dt.}
```

At rest take the weighted integrands to be zero. Expand the square and use $`\|w\|=\|e\|=1`$. On integration the inner product term is precisely radial advancement. For the inward target, replace $`e`$ by $`-e`$ and subtract inward advancement $`r(a)-r(b)`$ instead. In either orientation the difference is nonnegative, and vanishes exactly when motion is aligned with the chosen radial direction almost everywhere that speed is positive.

For the three journeys the outward differences at time 4 are 0, 4 and 2. These quantities describe shortfall relative to an outward objective, not dissipation of energy. A perfect circle is entirely successful if the objective is to maintain radius. The measurement is meaningful only once the objective has been specified.

A useful inverse estimate follows. If $`\ell_{ab}-[r(b)-r(a)]\le\varepsilon`$, then the length spent at angles at least $`\alpha`$, with $`0<\alpha\le\pi`$, is at most $`\varepsilon/(1-\cos\alpha)`$. On that portion of the journey the integrand is at least $`s(1-\cos\alpha)`$. In particular, a path of length 100 gaining 99 units of radius can spend at most two length units at angles of 60 degrees or more. This does not tell us when the deviation happened.

## Every point an origin

### Coordinates, launch records and centres

Take $`Q=P+au`$ on the line. For $`X=P+xu`$, Theorem G gives

```math
X=Q+(x-a)u,\qquad |(x-a)-(y-a)|=|x-y|.
```

**Theorem G · Change of origin (Lean: rebase, line_metric).** Substitute $`Q=P+au`$ and collect coefficients. Translation changes the numerical coordinate but not the point or its distance to any other fixed point. Theorem A applies again at $`Q`$ on both sides. The finite journey from $`P`$ to $`Q`$ used no part of a finite stock of available line.

A coordinate origin is a convention. A launch point belongs to a history. A symmetry centre is a property of a specified object. As a simple example, $`f(x)=x^2`$ can be described using zero at 3; it becomes $`f(3+y)=(3+y)^2`$, unequal at $`y=1`$ and $`y=-1`$. Changing the coordinates did not create symmetry about 3.

**Theorem H · Two centres force a period (Lean: two_centres).** Put $`R_a(x)=2a-x`$. If $`f(R_a x)=f(x)`$ and $`f(R_b x)=f(x)`$ for all $`x`$, then

```math
R_b(R_a(x))=x+2(b-a),\qquad f(x+2(b-a))=f(x).
```

Composition proves the result. Distinct centres yield a nonzero period. If every point were a symmetry centre, every real translation would be a period and the function would be constant. This separates the freedom to start anywhere from a substantially stronger invariance claim.

### Two origins, four ends and the first meeting

Let the origins have signed coordinates $`A\le B`$, with $`d=B-A`$. Let continuous nondecreasing bidirectional clocks $`a,b`$ start at zero. By time $`t`$ the visited sets are the closed intervals $`I_A=[A-a,A+a]`$ and $`I_B=[B-b,B+b]`$, with clocks evaluated at $`t`$.

**Theorem I · Overlap and encounter (Lean: overlap, facing_meet).** The visited intervals intersect exactly when $`a+b\ge d`$. Indeed, their facing ends satisfy $`A+a\ge B-b`$, and the other endpoint inequality follows from $`A\le B`$ and nonnegative radii. Equality means the facing travellers meet now; strict inequality means they have passed one another, assuming they continued on their respective rays.

For constant nonnegative speeds $`v,w`$ with $`v+w>0`$, the first meeting time is $`d/(v+w)`$. The facing separation is $`|d-(v+w)t|`$; the separation of the two outer ends is $`d+(v+w)t`$. Both statements follow by subtracting the appropriate coordinates. If both speeds vanish, distinct origins never meet and coincident origins already agree.

For $`A=0,B=10,v=2,w=3`$, the facing ends meet at time 2 at coordinate 4. By time 3 the visited intervals overlap on $`[1,6]`$, while the facing ends are at 6 and 1. The point 3 was reached from $`A`$ at $`3/2`$ and from $`B`$ at $`7/3`$. Position alone does not encode either arrival time or which traveller arrived.

A minimal mathematical record is the labelled event $`(\text{origin},\text{orientation},\text{time},\text{position})`$. Projecting such events to position is generally many-to-one. This is the precise sense in which coincidence need not erase identity. There is no need for different universes, and there is no deduction here about the physical identity of particles.

## Mirror Riemann: what a two-sided observation can establish

### Fixed zeros and a moving observation

Identify the complex plane with the Euclidean plane and put $`C(h)=1/2+ih`$. The pair $`C(H(t)),C(-H(t))`$ starts at $`1/2`$ when $`H(0)=0`$. For a common clock its midpoint is fixed and its separation is $`2H(t)`$. With separate clocks $`a,b`$, the separation is $`a+b`$ and the midpoint height is $`(a-b)/2`$. A zero is a fixed point of the zero set. What moves here is the observation, not the zero.

**Theorem J · Pairing on the critical line (Lean: scan_reflection, positive_half_zero, strip_pair, paired_zeros).** For every real $`h`$,

```math
1-C(h)=\overline{C(h)}=C(-h),\qquad
\zeta(C(h))=0\ \Longleftrightarrow\ \zeta(C(-h))=0 .
```

This is not just a formal consequence of two drawn rays. In the open strip $`0<\Re s<1`$, the gamma factors at $`s`$ and $`1-s`$ are nonzero. The completed zeta function satisfies the reflection equation, so the vanishing statements for $`\zeta(s)`$ and $`\zeta(1-s)`$ are equivalent. On the critical line the reflected point is exactly the conjugate point. The formal proof uses Mathlib's actual Riemann zeta and completed zeta, not an assumed zero-set predicate. See [NIST DLMF §25.4](https://dlmf.nist.gov/25.4) for reflection formulas and [§25.10](https://dlmf.nist.gov/25.10) for the geometry of the zeros.

With a continuous unbounded outward clock, Theorem D visits every finite critical-line height. Thus every zero already on the line is encountered in this idealised sense. Coverage by a continuous mathematical path is not an algorithm that evaluates the function at uncountably many points, nor a certification that a numerical sampler isolated all zeros between samples.

### The missing transverse coordinate

For $`z=\sigma+i\gamma`$ the distance identity is

```math
\|z-C(h)\|^2=(\sigma-1/2)^2+(\gamma-h)^2.
```

**Theorem K · Exact blind distance (Lean: transverse_distance, distance_minimum).** Its minimum over $`h`$ is $`(\sigma-1/2)^2`$, attained only at $`h=\gamma`$. The point is on the scan if and only if the transverse term vanishes. Increasing the height range cannot shrink a nonzero transverse distance to zero.

~~~
                         imaginary height
                                ↑
        σ + iγ     ●────────────┼────────────●    1−σ + iγ
                                │
             0 ─────────────────½───────────────── 1  → real part
                                │
        σ − iγ     ●────────────┼────────────●    1−σ − iγ
                                ↓
~~~

Figure 2. The dots are a hypothetical symmetry orbit with $`\sigma\ne1/2`$ and $`\gamma>0`$, not reported zeta zeros. The scanning pair travels along the centre line. The horizontal segments show the independent coordinate that vertical motion cannot test.

**Symmetry counterexample (Lean: symmetric_off_line).** The polynomial $`F(z)=(z-1/4)(z-3/4)`$ obeys $`F(1-z)=F(z)`$ and $`F(\bar z)=\overline{F(z)}`$. It vanishes inside the strip at $`1/4,3/4`$, yet never on the critical line because $`F(C(h))=-1/16-h^2`$. If nonreal examples are desired, take the product of $`(z-1/4)^2+1`$ and $`(z-3/4)^2+1`$; the four roots are the corresponding real parts with heights $`\pm1`$. The second example is by hand. Neither polynomial is a counterexample to RH. They disprove an inference from these symmetries alone.

An exact reformulation of the outstanding assertion is that every nontrivial zeta zero has zero minimum distance to the line. Theorem K identifies that residual; it does not make it vanish. Platt and Trudgian report a rigorous finite verification for $`0<\gamma\le3\cdot10^{12}`$ in [The Riemann hypothesis is true up to three trillion](https://arxiv.org/html/2004.09765). This is independent, finite-height evidence about zeta, not a computation repeated here, not evidence of novelty and not a proof at unrestricted heights.

## Logarithmic movement and the field question

### Growth and decay in the same coordinate

Let $`G(t)>0`$ be a differentiable observable on the interval in question and let $`G_0>0`$ be a fixed reference in the same units. Introduce the dimensionless signed coordinate

```math
Y(t)=\log\frac{G(t)}{G_0},\qquad
Y'(t)=\frac{G'(t)}{G(t)}.
```

**Theorem L · Scaling and variation (Lean: log_rate, log_scaling, log_expenditure).** Multiplication by $`2^n`$ shifts $`Y`$ by $`n\log2`$; division by $`2^n`$ shifts it by $`-n\log2`$. For an integrable relative derivative under the conditions of the fundamental theorem of calculus,

```math
|Y(b)-Y(a)|\le \int_a^b \left|\frac{G'(t)}{G(t)}\right|\,dt.
```

The derivative is signed. Its absolute value is speed in the logarithmic coordinate. The chain rule gives the first identity, logarithm laws give the shifts, and the triangle inequality for the integral gives the bound. At $`G=0`$ this coordinate ceases to apply. A lower bound away from zero cannot simply be omitted when interpreting a trajectory through zero.

| History from $`G_0`$ | Final displacement in $`Y`$ | Total logarithmic movement on monotone legs |
|---|---:|---:|
| Hold $`G_0`$ | 0 | 0 |
| Double, then halve | 0 | $`2\log2`$ |
| Halve, then double | 0 | $`2\log2`$ |
| Double twice | $`2\log2`$ | $`2\log2`$ |

For two simultaneous reciprocal histories $`G_\pm=G_0e^{\pm L}`$, the log midpoint is zero and $`G_+G_-=G_0^2`$. The fixed centre in the original units is their geometric mean, not generally their arithmetic mean. This is an example of how the measurement convention affects the meaning of balance.

### Equal steps do not establish how much physical time is spent

Suppose one positive history reaches $`2^nG_0`$ at successive times $`t_n`$. Each passage costs at least $`\log2`$ in absolute logarithmic variation, even if the history turns between levels. Adding the inequalities over $`N`$ consecutive passages gives at least $`N\log2`$. If that variation is uniformly bounded by $`B`$, then at most $`\lfloor B/\log2\rfloor`$ such passages fit.

This is a statement about variation, not elapsed time. Consider the scalar history $`G(t)=G_0T/(T-t)`$ on $`[0,T)`$. It has $`t_n=T(1-2^{-n})`$, with step times $`T2^{-(n+1)}`$. Its total time is finite and its logarithmic variation is unbounded. By contrast $`G(t)=G_0e^{ct}`$, $`c>0`$, spends $`\log2/c`$ units of time on every doubling. The equal steps alone cannot distinguish the histories.

A different expenditure requires a different argument. If some nonnegative density $`q`$ has an available total budget $`B`$ and each disjoint doubling interval requires at least $`c_n`$ of that budget, then $`\sum_{n<N}c_n\le B`$. A divergent sum of required costs excludes infinitely many such intervals. Merely knowing $`c_n>0`$ does not: the sequence $`2^{-n}`$ is positive and summable. This conditional argument is a hand derivation; it does not supply the required estimates for a fluid.

### Why the underlying field matters

For incompressible flow the velocity and pressure must jointly satisfy the momentum equation and divergence constraint in the required domain with the stated data and forcing. The governing problem is defined in [Fefferman, Existence and Smoothness of the Navier–Stokes Equation](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf). A chosen scalar gradient observable must be derived from that same evolution. An arbitrary positive $`G`$ with a desired growth rate does not construct a solution.

There are two logically different directions. To exclude a proposed mechanism, derive a restriction from the equation that every admissible field obeys and show that the proposed history violates it. To establish realisability, exhibit an admissible field throughout the claimed interval with the asserted history. Satisfying selected necessary conditions is not sufficient for the second direction. For example, $`X_1(t)=(1,0)`$ and $`X_2(t)=(\cos t,\sin t)`$ have identical radii, but only the first satisfies $`X'=0`$. An observation can conceal exactly the derivative needed by the governing equation.

No ray theorem is transferred to a fluid here, and no regularity proof, singular solution or physical speed bound is supplied.

## Limits of the Euclidean argument

### Where the Euclidean result stops

For an arbitrary metric space the exact condition needed by the line argument is an isometric embedding $`F:\mathbb R\to X`$. Given that condition, the two rays, their distances and the clock coverage survive. The midpoint can be named $`F(0)`$ on this line, but vector addition and uniqueness of an ambient midpoint need separate structure.

Geodesic continuation alone is weaker. On a unit circle with intrinsic shortest-arc distance, a unit-speed traveller can continue forever, return after $`2\pi`$, and never be farther than $`\pi`$ from launch. Its travelled length is unbounded; its intrinsic distance from launch is bounded. Conversely, an open Euclidean ball allows straight motion locally but interrupts it at the boundary. These examples separate indefinite continuation, distance minimisation and available domain.

Nor does motion in a changing geometry automatically obey the fixed-metric derivative formula. For a time-dependent positive-definite matrix $`A(t)`$, write $`z=X-P`$ and $`r^2=z^\mathsf{T}A(t)z`$. For a symmetric differentiable $`A`$ and $`r>0`$, the product rule gives

```math
r'=\frac{z^\mathsf{T}A z'}{r}+\frac{z^\mathsf{T}A' z}{2r}.
```

With $`z`$ fixed and $`A(t)=e^{2t}I`$, radius grows like $`e^t`$ without coordinate motion. This hand example shows why a distance convention must be fixed before saying that speed alone determines travel. It is not a spacetime model. Physical spacetime or another proposed manifold requires its own definitions of admissible paths, clocks, distance and invariants.

## Evidence, challenges and conclusions

### What would falsify an overstatement?

| Proposed inference | Decisive test | Outcome |
|---|---|---|
| A larger ambient dimension makes the same unit ray longer. | Compare unit diagonals at the same clock value. | False. Normalised length stays $`r`$. |
| Zero resultant means nothing moved. | Compare the balanced pair with rest. | False. The separation distinguishes them. |
| Positive speed forever reaches every radius. | Use the squared-reciprocal speed. | False. Radius 1 is never reached. |
| Unlimited length implies unlimited outward radius. | Follow the circle or bounded increasing spiral. | False, even with strictly positive radial gain in the latter. |
| Every possible origin is a symmetry centre. | Reflect $`x^2`$ about 3. | False. Coordinate freedom is weaker. |
| Covering the critical line tests the entire strip. | Hold a nonzero transverse offset fixed at the correct height. | False. A positive minimum distance remains. |
| Equal doubling cost in log distance excludes a finite deadline. | Use the explicit geometric sequence of crossing times. | False. A physical-time or finite-budget estimate is still needed. |

Each counterexample changes one assumption or one measured quantity. None is experimental evidence for a physical mechanism. The evidence companion records the precise Lean declarations, remaining hand arguments and reproduction procedure.

### Conclusion

A point can be the origin of two indefinitely extensible rays without being a privileged centre of the surrounding world. Each ray has the same intrinsic geometry regardless of how many independent directions the surrounding space admits. At equal outward speeds the endpoints separate while the midpoint remains still. Their signed sum is zero at every finite instant, not after an operation on infinities.

The substantive distinction is between **what is available, what is traversed, what is reached and what an observation can recover**. The speed integral settles reach on a fixed ray. Direction settles how much travel becomes radial progress. A change of origin alters coordinates without rewriting a history. An observation confined to one line cannot certify the absence of objects off it. Those are the results supported here. The larger field and spacetime questions require additional mathematics of their own.

## Formal verification method

The accompanying library has five modules and 37 named theorems, built with Lean 4.34.1 and Mathlib v4.34.1 with warnings treated as errors. Every theorem's printed type and transitive axiom dependencies are recorded. Each report lists only `propext`, `Classical.choice` and `Quot.sound`. This is machine checking of the stated propositions. It is not peer review, a check by an independent kernel, or a claim of novelty. The theorem-to-declaration concordance is given in the Evidence and Proof Guide.

To reproduce: run `lake update`, `lake exe cache get`, then `lake env bash replay.sh`.

## Limitations

The results are elementary or classical and are presented as a formalisation and an organised account. Partition suprema, inverse reconstruction, separate clocks, reversal, the power threshold, the spiral calculations and the angular deficit identity are hand derivations. No result here establishes the Riemann hypothesis, regularity or breakdown for Navier-Stokes, or any physical law. A search for earlier published work and independent mathematical examination are still outstanding.

## Contributions and acknowledgements

Tim Jacobs set the research direction, stated the bidirectional principle and is responsible for the publication. Manuscript drafting and Lean 4 proof development were carried out with AI assistance under his direction. The proofs build on Lean and Mathlib, the work of their contributors.

## References

1. Norm axioms: D. Belk, [Norms and Inner Products](https://e.math.cornell.edu/people/belk/measuretheory/NormInnerProduct.pdf).
2. NIST Digital Library of Mathematical Functions, [§25.4](https://dlmf.nist.gov/25.4) and [§25.10](https://dlmf.nist.gov/25.10).
3. D. Platt and T. Trudgian, [The Riemann hypothesis is true up to 3·10^12](https://arxiv.org/html/2004.09765).
4. Boldt, Stollmann and Wirth, [The speed measure and absolute continuity for curves in metric spaces](https://arxiv.org/html/2507.23584).
5. C. L. Fefferman, [Existence and Smoothness of the Navier-Stokes Equation](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf).
6. The Mathlib Community, [Mathlib v4.34.1](https://github.com/leanprover-community/mathlib4/tree/v4.34.1).

## How to cite

Jacobs, Tim. Foundations of Jacobs Geometry: Moving Infinity in Both Directions: Distance, Direction and Time. KTS Global. Version 1.0.0, 2026. https://doi.org/10.5281/zenodo.25760643. Proof library: https://doi.org/10.5281/zenodo.25760658.

© 2026 Tim Jacobs / KTS Global. Licensed under [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/). Commercial use requires a separate written licence from KTS Global (https://ktsglobal.live/). The accompanying Lean code is licensed under PolyForm Noncommercial 1.0.0.
