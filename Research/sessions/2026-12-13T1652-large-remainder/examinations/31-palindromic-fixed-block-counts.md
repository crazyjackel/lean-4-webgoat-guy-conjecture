# Examination 31: Fixed palindromic block-count classes

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization, mathlib
- Request: Prove the available fixed block-count finiteness results and name the per-count leading-value bound.

## Question

Which fixed block-count classes of palindromic members are already finite, and which remaining fixed-count classes reduce to a leading-value bound?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/30-palindromic-block-count-implication.md`: palindromic finiteness follows from a bounded block count and finite fixed-count classes.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/26-two-block-palindromic-empty.md`: palindromic two-block leading-largest members are empty.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/29-nblock-palindromic-induction.md`: `PalindromicShortLengthOfCount k` is finite.

## Evidence

- Sources inspected: `Project/A182478/Palindromic/BlockCount.lean`, `Project/A182478/EdgeLink.lean`, `Project/A182478/Palindromic/TwoBlock.lean`, `Project/A182478/Palindromic/NBlock.lean`
- Searches: local declarations for `singleBlock_eq_one_or_two`, `palindromicTwoBlockLeading_empty`, `palindromicShortLengthOfCount_finite`, and `palindromicLeading_finite_of_value_le`
- Commands: `just check-file Project/A182478/Palindromic/BlockCount.lean` succeeded; `just check` succeeded

## Findings

- Verified: `PalindromicMembersOfBlockCount 0` is empty, because a truncation is nonempty.
- Verified: a one-block palindromic member is a single-block member, and equals `1` or `2`. `PalindromicMembersOfBlockCount 1` is finite.
- Verified: a two-block palindromic leading-largest witness is impossible, using `palindromicTwoBlockLeading_empty`. This does not by itself empty `PalindromicMembersOfBlockCount 2`, because a two-block witness need not be leading-largest.
- Verified: for a fixed block count `k`, the members whose `k`-block witness is leading-largest and whose blocks are each at most as long as the leading block are finite. This is `PalindromicShortLengthOfCount k`.
- Verified: `PalindromicBlockCountLeadingValueBounded k` names the claim that the leading values of palindromic leading-largest witnesses of block count `k` are bounded.
- Verified: if `PalindromicBlockCountLeadingValueBounded k` holds, then `PalindromicLeadingOfBlockCount k` is finite.
- Verified: if `PalindromicBlockCountLeadingValueBounded k` holds for every `k`, then every fixed-count leading-largest palindromic class is finite. This still does not give `PalindromicBlockCountFinite`, because a palindromic member may have a witness that is not leading-largest.
- `PalindromicNBlockLeadingValueBounded` remains the uniform leading-value bound. A bound for each fixed block count is weaker, and it is the bound used by this route.
- `PalindromicBlockCountBounded`, `PalindromicBlockCountFinite`, `PalindromicBlockCountLeadingValueBounded`, and `PalindromicMembersFinite` remain unproved.
- These results do not prove finiteness of either full edge class.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`
- Edge finiteness link — `Research/ideas/membership-classes/edge-finiteness-link.md`
- Leading-largest members are finite — `Research/ideas/leading-bounds/leading-largest-finite.md`
- Trailing-largest members are finite — `Research/ideas/trailing-bounds/trailing-largest-finite.md`

## Open points

- Bound the leading value of each fixed-count leading-largest palindromic class.
- Decide finiteness of `PalindromicMembersOfBlockCount 2` and of the later fixed-count classes.
- Decide `PalindromicBlockCountBounded` and `PalindromicBlockCountFinite`.
