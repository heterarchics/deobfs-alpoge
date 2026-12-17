module
public import Proofs.squarefree_value_density_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3

private lemma zeta_tail_bound {s : ℝ} (hs : 1 < s) {Y Z : ℕ} (hY : 1 ≤ Y) (map_eq_target : Y ≤ Z) :
    ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) ≤ (Y : ℝ) ^ (1 - s) / (s - 1) := by
  have log_height_nonneg_4 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc (Y : ℝ) Z) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le log_height_nonneg_4 hx.1) hxy (by linarith)
  have hsum := hanti.sum_le_integral_Ico map_eq_target
  have h_sum_reindex : ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) = ∑ i ∈ Finset.Ico Y Z, ((i + 1 : ℕ) : ℝ) ^ (-s) := by
    rw [Finset.sum_Ico_add' (fun d : ℕ => (d : ℝ) ^ (-s)), Finset.Ico_add_one_add_one_eq_Ioc]
  have hint : ∫ x in (Y : ℝ)..(Z : ℝ), x ^ (-s) = ((Z : ℝ) ^ (1 - s) - (Y : ℝ) ^ (1 - s)) / (1 - s) := by
    rw [integral_rpow]
    · ring_nf
    · right
      refine ⟨by linarith, fun h0 => ?_⟩
      rw [Set.uIcc_of_le (by exact_mod_cast map_eq_target)] at h0
      linarith [h0.1]
  rw [h_sum_reindex]
  refine hsum.trans (le_of_eq_of_le hint ?_)
  have morphism_evaluation_at_points : 0 ≤ (Z : ℝ) ^ (1 - s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h1 : ((Z : ℝ) ^ (1 - s) - (Y : ℝ) ^ (1 - s)) / (1 - s) =
      ((Y : ℝ) ^ (1 - s) - (Z : ℝ) ^ (1 - s)) / (s - 1) := by
    rw [← neg_sub, ← neg_sub s 1, neg_div_neg_eq]
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem main_result_tail_sum_bound : tail_sum_bound_squarefree_value_density_3 := by
  intro s hs
  refine ⟨1 / (s - 1), fun Y Z hY => ?_⟩
  rcases le_total Y Z with map_eq_target | morphism_eq_z
  · rw [one_div_mul_eq_div]
    exact zeta_tail_bound hs hY map_eq_target
  · rw [Finset.Ioc_eq_empty_of_le morphism_eq_z, Finset.sum_empty]
    have : 0 < s - 1 := by linarith
    positivity

end bounded_height_framework.squarefree_value_density_3
