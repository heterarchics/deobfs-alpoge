module
public import Proofs.resultant_bezout_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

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

private lemma one_div_sub_one_le_M {M : ℕ} {s : ℝ} (hM : 1 ≤ M) (hs : 1 + 1 / (M : ℝ) ≤ s) :
    1 / (s - 1) ≤ (M : ℝ) := by
  have omega1_relation : (0 : ℝ) < M := by exact_mod_cast hM
  have hinv : 0 < 1 / (M : ℝ) := by positivity
  rw [div_le_iff₀ (by linarith)]
  have h : 1 / (M : ℝ) * M = 1 := by field_simp
  nlinarith

theorem main_result_119 : tail_sum_bound_computable_height_bound_parameters := by
  intro M s hM hs Y Z hY
  have omega1_relation : (0 : ℝ) < M := by exact_mod_cast hM
  have hs1 : 1 < s := by linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity]
  have h_im_symm : 0 ≤ (Y : ℝ) ^ (1 - s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases le_total Y Z with map_eq_target | morphism_eq_z
  · refine (zeta_tail_bound hs1 hY map_eq_target).trans ?_
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (one_div_sub_one_le_M hM hs) h_im_symm
  · rw [Finset.Ioc_eq_empty_of_le morphism_eq_z, Finset.sum_empty]
    positivity

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
