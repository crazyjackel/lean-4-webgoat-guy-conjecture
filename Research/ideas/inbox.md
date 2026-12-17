# Ideas inbox

## radix-factorions

- [Concatenation theory](radix-factorions/concatenation-theory.md) — formalized — `Concatenation.Problem` defines the equation, and `factorialAddition_membership` identifies `S(factorial, +, 10)` with `A182478.seq`
- [General block weights for the radix correction argument](radix-factorions/general-block-weights.md) — formalized — Theorem 1 ingredients are recorded, and the factorial constructions realize the correction for signed integer radices
- [Signed-radix extended factorions](radix-factorions/signed-radix-extended-factorions.md) — formalized — `signed_residue_classes_infinite` proves residue-class infinitude for every integer radix with absolute value at least `2`
- [Residue-class infinitude of A182478](radix-factorions/residue-class-infinitude-a182478.md) — formalized — every residue class of `seq` is infinite, and every last-digit class of `seq` is infinite
- [Explicit threshold for signed integer radices](radix-factorions/explicit-threshold-signed-integer-radices.md) — formalized — Proposition 5 constants are recorded, and the constructions use explicit thresholds in `b` and `c`
- [Root transfer by zero insertion](radix-factorions/root-transfer-zero-insertion.md) — formalized — inserting zeros transports a radix evaluation to a root of that radix
- [Fixed-width radix coding, including `-1 + i`](radix-factorions/fixed-width-radix-coding.md) — formalized — fixed-width substitution preserves evaluation, and the binary codes of `-1 + i` are checked
- [Algebraic obstruction for non-integer radices](radix-factorions/algebraic-obstruction-noninteger-radices.md) — formalized — a polynomial vanishing at a transcendental radix is zero, and single-digit factorial solutions are `1` and `2`
- [Carlitz factorials over `F_q[T]`](radix-factorions/carlitz-factorials-fq.md) — formalized — the `F_2[T]` product `D_2` and the example partition are recorded
- [Subexponential enumeration of radix factorions](radix-factorions/subexponential-enumeration-radix-factorions.md) — formalized — multiplicity vectors are bounded by a binomial coefficient, and a bounded example does not prove an unbounded claim
- [Profinite and `p`-adic density from residue coverage](radix-factorions/profinite-padic-density.md) — formalized — residue coverage meets every residue fiber of `seq`, including moduli `p^k`
- [Superfactorial and factorial-power weights](radix-factorions/superfactorial-factorial-power-weights.md) — active — the paper applies the weight theorem to these weights; their constructions are not yet formalized

## constructions

- [Workspace layout for class facts](constructions/workspace-class-layout.md) — formalized — class facts live under `Project/Workspace`, grouped by the constructions they serve
- [Characterize block-factorion constructions](constructions/characterize-block-factorion-constructions.md) — active — the repository goal is a characterization of the constructions that generate block factorions
- [Bushuev construction](constructions/bushuev-construction.md) — formalized — `bushuevMembers_infinite` proves that the trailing construction near large factorials is infinite
- [Remaining constructions after Bushuev](constructions/remaining-constructions-after-bushuev.md) — active — after Bushuev members are excluded, the remaining candidates are leading-largest, trailing-largest, middle-pivot, palindromic, and centered-pivot members outside that family
- [Prove A182478 finite or infinite](constructions/prove-a182478-finite-or-infinite.md) — formalized — `infiniteSequence` proves `InfiniteSequence` from the trailing construction near large factorials
- [Bidirectional pivot construction](constructions/bidirectional-pivot-construction.md) — active — ranking is a block-cost analysis; leading intervals, trailing congruences, and the pivot equation constrain placement, and a general distribution rule remains open
- [Literature construction near factorials](constructions/literature-construction-near-factorials.md) — formalized — the trailing construction is proved for `IsMember`, and it supplies the infinitude witnesses

## leading-bounds

- [Leading-largest members are finite](leading-bounds/leading-largest-finite.md) — active — reduced to bounded leading block values; hierarchy constraints bound repetition and leftover sums, and the leading-value bound remains open
- [Leading value bounded](leading-bounds/leading-value-bounded.md) — active — assembled from `LeadingPartBounded` and `LargeRemainderMiddleBandTight`; digit cost and leftover sums constrain a fixed leading value and do not bound `M`
- [Palindrome links to the leading-value bound](leading-bounds/palindrome-leading-value-links.md) — active — the global bound splits into the palindromic and non-palindromic halves; the equal-tail palindromic small-remainder case has leading value at most `7`
- [Prefix window bound](leading-bounds/prefix-window-leading-value.md) — active — longer-than-block bound follows from `LeadingPartBounded` and `LargeRemainderMiddleBandTight`
- [Prefix-window large remainder bound](leading-bounds/prefix-window-large-remainder-bounded.md) — active — bound leading values when the longer witness has a remainder at least the place value
- [Leading part bounded](leading-bounds/leading-part-bounded.md) — active — remainder zero implies leading value at most `4`; the positive-remainder bound remains open; the palindromic equal-tail case is at most `7`
- [Large remainder impossible](leading-bounds/large-remainder-impossible.md) — active — reduced to `LargeRemainderMiddleBandTight`
- [Large remainder residual](leading-bounds/large-remainder-residual.md) — active — remaining large-remainder comparison for leading values at least `8`
- [Large remainder middle band](leading-bounds/large-remainder-middle-band.md) — active — remaining large-remainder comparison in the middle tail band
- [Large remainder middle-band tight](leading-bounds/large-remainder-middle-band-tight.md) — active — written exclusions cover leading values `8` through `12` and `14`; the claim remains open from leading value `15`, and the middle-band modules are left out of the project build
- [Middle-band build isolation](leading-bounds/middle-band-build-isolation.md) — active — elaborate the middle-band modules only after the recursion-heavy numeric proofs are rewritten, and only one small module at a time

## trailing-bounds

- [Trailing-largest members are finite](trailing-bounds/trailing-largest-finite.md) — rejected — `not_trailingLargestFinite` proves that the trailing-largest class is infinite
- [Trailing value bounded](trailing-bounds/trailing-value-bounded.md) — rejected — `not_trailingValueBounded` proves that trailing-largest witnesses have unbounded trailing values
- [Trailing modular bound](trailing-bounds/trailing-modular-bound.md) — active — modular constraints recover the trailing value; the below-modulus universality claim is false, and the bound remains open for `T ≥ 10`
- [Trailing surviving-sum cases](trailing-bounds/trailing-surviving-sum.md) — active — `145` shows the surviving sum can reach the modulus; the remaining gap is a bound for trailing values at least `10`

## membership-classes

- [Middle-pivot remainder](membership-classes/middle-pivot-remainder.md) — active — members outside the edge classes have a middle pivot
- [Remaining infinite class](membership-classes/remaining-infinite-class.md) — active — a leading-value bound makes the longer leading-largest class finite, leaving the trailing class and the middle-pivot remainder
- [Edge finiteness link](membership-classes/edge-finiteness-link.md) — active — reversal and shared residues link the two edge classes, and `EdgeFinitenessEquivalent` remains open
- [Palindromic block-factorion finiteness](membership-classes/palindromic-members-finite.md) — active — two-block palindromic members are empty, several three-block length classes have bounded leading value, and palindromic members are finite if the block count is bounded and each fixed block-count class is finite; under the unproved leading-zero-run hypothesis, polynomial palindromic factorial shifts are finite
- [Palindromic search from Bushuev ideas](membership-classes/palindromic-bushuev-search.md) — active — a palindromic Bushuev witness has parameter not ending in `0` and forces a leading zero run; under the unproved sublinear zero-run hypothesis those members are finite, and emptiness of the intersection remains open
- [Non-palindromic leading-largest finiteness](membership-classes/nonpalindromic-leading-largest-finite.md) — active — follows from `LeadingValueBounded`, and otherwise reduces to `NonPalindromicLeadingValueBounded`, the remaining non-palindromic half of the global bound
- [Non-palindromic trailing-largest finiteness](membership-classes/nonpalindromic-trailing-largest-finite.md) — active — reduced to `NonPalindromicTrailingValueBounded`; `145` shows the below-modulus claim is false, and the uniform trailing-value bound remains open

## hierarchy

- [Centered pivot construction](hierarchy/centered-pivot-construction.md) — active — `6402374184741226` is a centered pivot whose tree branches, and the value `4` occurs on both sides
- [Pivot tree of second pivots](hierarchy/pivot-tree.md) — active — middle-pivot witnesses have a tree step; ranking and the side split apply to the sides, and depth and branching bounds remain open
- [Zeros and nearby factorials](hierarchy/zero-counting-nearby-factorials.md) — inbox — a padding zero preserves the block value, and nearby values in one range of length `5` have factorials with the same trailing-zero count
- [Prime valuations of block factorials](hierarchy/prime-factorial-moduli.md) — active — the trailing residue is `0` when every block value reaches the survival threshold; this does not bound an arbitrary trailing value
- [Side-sum subtraction and factorial ranking](hierarchy/side-sum-subtraction.md) — formalized — matching side multisets differ in factorial sum by the unmatched factorials; ranking recovers dominated multiplicities, and the side split distributes those multiplicities
- [Factorial hierarchy positions](hierarchy/factorial-hierarchy-positions.md) — active — digit cost, padding, leftover sums, and side placement constrain recovered copies, including leading-largest witnesses; digit positions remain free, and the next check is the bidirectional placement constraints

## local-constraints

- [Last-digit control by values underneath 5!](local-constraints/last-digit-under-five-factorial.md) — active — values less than `5` control the last digit completely; the surviving-value counts occupy modular classes modulo `2`, `3`, `4`, `5`, `6`, `8`, `9`, and `10`
- [Last-digit classes and finite partitions](local-constraints/last-digit-finite-classes.md) — active — finiteness of every last-digit class implies finiteness of the category; other finite partitions help bounding when they constrain a value, a length, or a count
- [Small-value finite members](local-constraints/small-value-finite-members.md) — formalized — members with a witness whose block values are all at most `9` are finite; a member outside that class has a block of value at least `10` in every witnessing truncation
- [Leading-smallest members](local-constraints/leading-smallest-members.md) — active — a smallest leading block of value at least `2` forces every block value to be at least that value; finiteness of the class is not claimed
- [Trailing-smallest members](local-constraints/trailing-smallest-members.md) — active — a trailing-smallest witness has trailing value at most `4`; finiteness of the class is not claimed
- [Leading-largest trailing-smallest class](local-constraints/leading-largest-trailing-smallest.md) — active — mixed slices of fixed leading value are finite, the mixed trailing value is at most `4`, and mixed finiteness follows from a bound on the mixed leading value
- [Combination conjectures](local-constraints/combination-conjectures.md) — inbox — unverified conjectures that combine smallest edges, last digits, palindromes, small values, equal edges, pivot trees, padding zeros, and remainders
- [Trailing-smallest last-digit parity](local-constraints/trailing-smallest-last-digit-parity.md) — inbox — a smallest-edge witness with edge value at least `2` is conjectured to have even last digit
- [Palindromic leading-smallest value at most 4](local-constraints/palindromic-leading-smallest-value.md) — inbox — a palindromic leading-smallest witness is conjectured to have leading value at most `4`
- [Small-value reduction to values at least 10](local-constraints/small-value-reduction-from-ten.md) — inbox — mixed, trailing-largest, and middle-pivot members with maximal value at most `9` are conjectured to lie in `SmallValueMembers 9`
- [Equal largest-and-smallest edges](local-constraints/equal-largest-smallest-edges.md) — inbox — an edge that is both largest and smallest is conjectured to force equal block values
- [Leading-smallest trailing-largest class](local-constraints/leading-smallest-trailing-largest.md) — inbox — the opposite mixed class constrains block values between the two edge values
- [Odd members and blocks of value 0 or 1](local-constraints/odd-members-zero-one-blocks.md) — inbox — an odd member is conjectured to have an odd number of blocks of value `0` or `1`
