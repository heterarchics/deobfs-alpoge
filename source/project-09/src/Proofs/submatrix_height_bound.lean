import Proofs.nonarchimedean_coeff_bounds_2

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
open NumberField Height MvPolynomial Module

namespace final_conjunction_prop

theorem coeff_bound_via_house {F : Type} [Field F] (v : AbsoluteValue F ℝ) {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (p : Polynomial F)
    (hp : ∀ k, p.coeff k = 0 ∨
      ∃ (m : ℕ) (prodLift_x : Fin m → Fin r → Fin (scaled_power_r_n r n + 1))
        (sup_map_matrix : Fin m → (Fin r → Fin (power_r_n r n + 1)) × Fin (power_r_n r n + 1)), m ≤ tau_at_rho r n ∧
        (p.coeff k = ((coefficient_matrix_nonarchimedean_coefficient_bounds f j (power_r_n r n) (scaled_power_r_n r n)).submatrix prodLift_x sup_map_matrix).det ∨
          p.coeff k = -((coefficient_matrix_nonarchimedean_coefficient_bounds f j (power_r_n r n) (scaled_power_r_n r n)).submatrix prodLift_x sup_map_matrix).det))
    (x : ℝ) (hx : 0 ≤ x)
    (h_det_formula : ∀ (m : ℕ) (prodLift_x : Fin m → Fin r → Fin (scaled_power_r_n r n + 1))
      (sup_map_matrix : Fin m → (Fin r → Fin (power_r_n r n + 1)) × Fin (power_r_n r n + 1)), m ≤ tau_at_rho r n →
      v ((coefficient_matrix_nonarchimedean_coefficient_bounds f j (power_r_n r n) (scaled_power_r_n r n)).submatrix prodLift_x sup_map_matrix).det ≤ x) (k : ℕ) :
    v (p.coeff k) ≤ x := by
  rcases hp k with h | ⟨m, prodLift_x, sup_map_matrix, hm, h | h⟩
  · rw [h, map_zero]
    exact hx
  · rw [h]
    exact h_det_formula m prodLift_x sup_map_matrix hm
  · rw [h, AbsoluteValue.map_neg]
    exact h_det_formula m prodLift_x sup_map_matrix hm

theorem height_bound_expression_at_least_one {r n : ℕ} (hn : 1 ≤ n) : 1 ≤ height_bound_expression_nonarchimedean_coefficient_bounds r n := by
  have height_bound_bilinear : 0 < tau_at_rho r n := by unfold tau_at_rho; positivity
  have heq : 0 < coeff_magnitude_bound n := by unfold coeff_magnitude_bound; positivity
  unfold height_bound_expression_nonarchimedean_coefficient_bounds
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem log_height_unit_vector_zero (F : Type) [Field F] [NumberField F] : logHeight ![(1 : F), 1] = 0 := by
  have h : ![(1 : F), 1] = 1 := by
    ext i
    fin_cases i <;> rfl
  rw [h, logHeight_one]

end final_conjunction_prop

open final_conjunction_prop in
theorem final_conjunction_prop_result : final_conjunction_prop := by
  intro sub_equiv_inductive_2 algebraic_input hCoeff h_e_three h_hyp_2 hRoot h_integrality_bounds h_identity_fixes_period h_main_result_3 hLog h_log κ τ F _ _ _ _ _ _ c z n S s hcard hzs hc hD
  set r := Fintype.card {t // t ≠ s} with hr
  let e : Fin r ≃ {t // t ≠ s} := (Fintype.equivFin _).symm
  have closure_bound : r + 1 = Fintype.card τ := by
    rw [hr, Fintype.card_subtype_compl (fun t => t = s), Fintype.card_subtype_eq]
    have : 0 < Fintype.card τ := Fintype.card_pos_iff.mpr ⟨s⟩
    omega
  have h_inductive_result : Fintype.card τ ≤ n := by
    rw [Fintype.card_sum] at hcard
    omega
  have hrn : r + 1 ≤ n := by omega
  have hn : 1 ≤ n := by omega
  set f := substituted_polynomial c s e S.R
  set a : Fin r → F := fun i => z (e i).1
  obtain ⟨house_zero_eq_zero_house_function_and_theta_polynomials, det_ratio_eq⟩ := sub_equiv_inductive_2 κ τ F c z n S s r e hzs hD
  have total_coeff_degree := algebraic_input κ τ F c z n S s r e hD
  set d : ℝ := (finrank ℚ F : ℝ)
  set A : ℝ := (height_bound_expression_nonarchimedean_coefficient_bounds r n : ℝ) with hA
  set E : ℕ := dimension_product_formula r n
  have hA1 : 1 ≤ A := by
    rw [hA]
    exact_mod_cast height_bound_expression_at_least_one hn
  have term_crettw := h_identity_fixes_period F κ c hc
  have hypothesis_name : ∀ i : Fin r, logHeight ![a i, 1] ≤ d * Real.log A + E * logHeight c + d * Real.log 2 := by
    intro i
    obtain ⟨p, hp0, hpa, hpc⟩ := h_e_three F r n f a i hn total_coeff_degree house_zero_eq_zero_house_function_and_theta_polynomials det_ratio_eq
    have bounded_integral_power_and_root := hRoot F p (a i) hp0 hpa
    have hloc := h_integrality_bounds F (Fin (p.natDegree + 1)) κ (fun k => p.coeff k) c A E hA1
      (fun v _ k => by
        have hB : 1 ≤ max 1 (⨆ k, v (c k)) := le_max_left _ _
        refine coeff_bound_via_house v f i p hpc _ (by positivity) (fun m prodLift_x sup_map_matrix hm => ?_) k
        exact (h_hyp_2 F v r n f i _ hn hB total_coeff_degree
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).1) m prodLift_x sup_map_matrix hm).1)
      (fun v boolean_component_weight k => by
        have hB : 1 ≤ max 1 (⨆ k, v (c k)) := le_max_left _ _
        have hna : IsNonarchimedean v := AdmissibleAbsValues.isNonarchimedean v boolean_component_weight
        refine coeff_bound_via_house v f i p hpc _ (by positivity) (fun m prodLift_x sup_map_matrix hm => ?_) k
        exact (h_hyp_2 F v r n f i _ hn hB total_coeff_degree
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).1) m prodLift_x sup_map_matrix hm).2 hna
          (fun i γ => (hCoeff κ τ F c z n S s r e v hcard hD i γ).2 hna))
    rw [term_crettw] at hloc
    linarith
  have hsum : logHeight z ≤ ∑ i : Fin r, logHeight ![a i, 1] := by
    refine (h_main_result_3 F τ z s hzs).trans (le_of_eq ?_)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ s, hzs, log_height_unit_vector_zero, zero_add]
    exact (Equiv.sum_comp e (fun t : {t // t ≠ s} => logHeight ![z t.1, 1])).symm
  have hsum' : logHeight z ≤ r * (d * Real.log A + E * logHeight c + d * Real.log 2) := by
    refine hsum.trans ?_
    refine (Finset.sum_le_sum fun i _ => hypothesis_name i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have height_log_bound := hLog r n hn hrn
  obtain ⟨spectrum_map_comp, implication_chain⟩ := h_log n r hn hrn
  set L : ℕ := tau_at_rho r n * (r * (scaled_power_r_n r n + 1)) + r * power_r_n r n * tau_at_rho r n * (2 * n * (n + 1))
  have h_one_le_c : (r : ℝ) * E ≤ tower_exp_bound_height_bound_growth_functions n := by exact_mod_cast spectrum_map_comp
  have r_mul_height_bound : (r : ℝ) * (L + 1) ≤ tower_exp_bound_height_bound_growth_functions n := by exact_mod_cast implication_chain
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have moller_character_formula : 0 ≤ d := by positivity
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ logHeight c := logHeight_nonneg c
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have h1 : d * Real.log A ≤ d * L := mul_le_mul_of_nonneg_left (by rw [hA]; exact height_log_bound) moller_character_formula
  have h2 : d * Real.log 2 ≤ d * 1 := mul_le_mul_of_nonneg_left h_log_two_nonneg moller_character_formula
  have h3 : (r : ℝ) * (d * Real.log A) ≤ r * (d * L) := mul_le_mul_of_nonneg_left h1 hr0
  have h4 : (r : ℝ) * (d * Real.log 2) ≤ r * (d * 1) := mul_le_mul_of_nonneg_left h2 hr0
  have h5 : (r : ℝ) * (L + 1) * d ≤ tower_exp_bound_height_bound_growth_functions n * d := mul_le_mul_of_nonneg_right r_mul_height_bound moller_character_formula
  have reduction_coordinate_height_dichotomy : (r : ℝ) * E * logHeight c ≤ tower_exp_bound_height_bound_growth_functions n * logHeight c := mul_le_mul_of_nonneg_right h_one_le_c height_bound_with_discriminant_height_and_lattice_definitions
  nlinarith

end bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
