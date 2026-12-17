import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.A.abc_counting_estimates

theorem log_ratio_bound_abc_counting_estimates (θ κ ρ η : ℝ) (hκ : 1 ≤ κ) (hθ : 0 < θ) (h_theta_le_bound : θ ≤ 1 / (16 * κ)) (hρ : 0 < ρ)
    (hη : 0 < η) (hX : 1 ≤ Real.log (1 / η)) :
    max (Real.log (θ * ρ / 2) - Real.log (η * ρ / (4 * κ))) 0 / Real.log 2 ≤
      2 * Real.log (1 / η) := by
  have h_nonneg_expression : 0 < κ := by linarith
  have h_log_two_gt_2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have e : Real.log (η * ρ / (4 * κ)) = Real.log (ρ / (4 * κ)) - Real.log (1 / η) := by
    rw [show η * ρ / (4 * κ) = (ρ / (4 * κ)) / (1 / η) by field_simp,
      Real.log_div (by positivity) (by positivity)]
  have h1 : Real.log (θ * ρ / 2) ≤ Real.log (ρ / (4 * κ)) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : θ * (16 * κ) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at h_theta_le_bound
      linarith
    nlinarith
  rw [e, div_le_iff₀ (by linarith)]
  refine max_le ?_ (by nlinarith)
  nlinarith

theorem log_sum_bound_abc_counting_estimates (μ : ℕ) (η L a : ℝ) (hη : 0 < η) (complexification_tensor_lift_2 : 1 ≤ L) (h_measure_bound_4 : L = 2 * ((μ : ℝ) + 1) / η)
    (hX : 1 ≤ Real.log (1 / η)) :
    max (a + Real.log L - (a - Real.log L)) 0 / Real.log 2 + 2 ≤
      (8 * μ + 14) * Real.log (1 / η) := by
  have h_log_two_gt_2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have e : a + Real.log L - (a - Real.log L) = 2 * Real.log L := by ring
  have l_pos : 0 ≤ Real.log L := Real.log_nonneg complexification_tensor_lift_2
  rw [e, max_eq_left (by positivity)]
  have log_l_bound : Real.log L ≤ 2 * ((μ : ℝ) + 1) - 1 + Real.log (1 / η) := by
    have e2 : L = (2 * ((μ : ℝ) + 1)) * (1 / η) := by rw [h_measure_bound_4]; ring
    rw [e2, Real.log_mul (by positivity) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * ((μ : ℝ) + 1) by positivity)]
  have h3 : 2 * Real.log L / Real.log 2 ≤ 4 * Real.log L := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
  nlinarith

theorem card_union_bounding (combined_index_type_admissible_pair_data_bundle : Finset ℤ) {K : Type} [Fintype K] (family_sets : K → Finset ℤ)
    (A B : ℝ) (hI0 : (combined_index_type_admissible_pair_data_bundle.card : ℝ) ≤ A) (h_card_bound_12 : ∀ x, ((family_sets x).card : ℝ) ≤ B) :
    ((combined_index_type_admissible_pair_data_bundle ∪ Finset.univ.biUnion family_sets).card : ℝ) ≤ A + Fintype.card K * B := by
  have h1 : (Finset.univ.biUnion family_sets).card ≤ ∑ x, (family_sets x).card := Finset.card_biUnion_le
  have h2 : (((Finset.univ.biUnion family_sets).card : ℕ) : ℝ) ≤ ∑ x, (((family_sets x).card : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h3 : ∑ x, (((family_sets x).card : ℕ) : ℝ) ≤ Fintype.card K * B := by
    refine (Finset.sum_le_sum fun x _ => h_card_bound_12 x).trans ?_
    simp
  have h4 := Finset.card_union_le combined_index_type_admissible_pair_data_bundle (Finset.univ.biUnion family_sets)
  have h5 : (((combined_index_type_admissible_pair_data_bundle ∪ Finset.univ.biUnion family_sets).card : ℕ) : ℝ) ≤
      (combined_index_type_admissible_pair_data_bundle.card : ℝ) + ((Finset.univ.biUnion family_sets).card : ℝ) := by exact_mod_cast h4
  linarith

end abc_analytic_foundation.A.abc_counting_estimates
