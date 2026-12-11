-- trureturing-ref: e277c80d045570daf43bd03b4e313f7ce457b4e2
import Target
import D5.S3.Combinatorics.Graph.Domination.MertensGridGrowth

open D5.S3.Combinatorics.Graph.Domination.MertensGridGrowth
open D5.S3.Combinatorics.Graph.DominatingSetAverage

private theorem same_count (m n : ℕ) : wishpool_g m n = count (grid m n) := by
  classical
  change {S : Finset (Fin m × Fin n) | wishpool_dominates (grid m n) S}.ncard =
    (domSets (grid m n)).card
  rw [← Set.ncard_coe_finset]
  congr 1
  ext S
  change wishpool_dominates (grid m n) S ↔ S ∈ domSets (grid m n)
  rw [mem_domSets]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro a b M N _ _ _ _
  simpa only [same_count] using tiling_count a b M N
