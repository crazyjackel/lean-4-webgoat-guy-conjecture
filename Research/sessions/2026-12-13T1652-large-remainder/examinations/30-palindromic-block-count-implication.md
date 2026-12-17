# Examination 30: Palindromic finiteness from finite block counts

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, number-theory, lean-formalization, mathlib
- Request: Develop the implication that palindromic members are finite if only finitely many block counts occur and each fixed block-count class is finite.

## Question

If only finitely many block counts occur among palindromic members, and each occurring fixed-count class is finite, are the palindromic members finite?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/29-nblock-palindromic-induction.md`: a finite bound for each fixed block count does not give finiteness of the union over all block counts.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/17-palindromic-finiteness-reduction.md`: `PalindromicMembersFinite` follows from `PalindromicDigitLengthBounded`.

## Evidence

- Sources inspected: `Project/A182478/Palindromic/BlockCount.lean`, `Project/A182478/Palindromic/NBlock.lean`, `Project/A182478/Palindromic/Suffix.lean`, `Project/A182478/LeadingLargest.lean`
- Searches: local declarations for `blocks_length_le_digits`, `PalindromicMembers`, `PalindromicDigitLengthBounded`, and finite unions
- Commands: `just check-file Project/A182478/Palindromic/BlockCount.lean` succeeded; `just check-file Project/A182478/Palindromic.lean` succeeded; `just check` succeeded

## Findings

- Each member has only finitely many blocks in a given witness, because every block is nonempty and the block count is at most the digit length. That finiteness is for one witness. It does not bound the block count across all palindromic members, and it does not by itself make the set of palindromic members finite.
- A bound on the digit length bounds the block count, since the block count is at most the digit length. A bound on the block count does not bound the digit length, because blocks may be long.
- Verified: `PalindromicMembersOfBlockCount k` is the set of palindromic members that have a witnessing truncation with exactly `k` blocks.
- Verified: `PalindromicBlockCountBounded` says that some `K` bounds the block count of a witnessing truncation of every palindromic member.
- Verified: `PalindromicBlockCountFinite` says that `PalindromicMembersOfBlockCount k` is finite for every `k`.
- Verified: if the block count is bounded by `K`, then every palindromic member belongs to one of the classes of block count at most `K`.
- Verified: if `PalindromicBlockCountBounded` and `PalindromicBlockCountFinite` both hold, then `PalindromicMembersFinite` holds. The finite union of the classes of block count at most `K` contains every palindromic member.
- Verified: the same conclusion follows if only finitely many block counts occur, together with finiteness of each occurring class.
- Verified: `PalindromicDigitLengthBounded` implies `PalindromicBlockCountBounded`.
- `PalindromicBlockCountBounded` and `PalindromicBlockCountFinite` remain named claims. `PalindromicMembersFinite` is not claimed.
- These results do not prove finiteness of either full edge class.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`

## Open points

- Decide `PalindromicBlockCountBounded`.
- Decide `PalindromicBlockCountFinite`.
- Decide `PalindromicMembersFinite`.
