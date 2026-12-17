import Proofs.radical_mahler_measure
import Proofs.pairwise_root_product_bound
import Proofs.shifted_polynomial_homogenization
import Proofs.galois_roots_discriminant_height
import Proofs.vandermonde_divisibility
import Proofs.root_separation_bound
import Proofs.nonarchimedean_absval_divisibility
import Proofs.main_result_2
import Proofs.polynomial_root_approximation
import Proofs.roots_degree_combined
import Proofs.discriminant_height_conj
import Proofs.homogenization_discriminant
import Proofs.nonarchimedean_valuation_bounds_3
import Proofs.split_poly_discriminant
import Proofs.finite_place_valuation_lemma
import Proofs.place_multiplicity_product_formula
import Proofs.different_ideal_norm_bound
import Proofs.valuation_integral_element_2
import Proofs.unramified_valuation_criterion
import Proofs.dixon_vojta_bound
import Proofs.bivariate_poly_bounds
import Proofs.discriminant_ramified_bound
import Proofs.root_separation_lift

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open NumberField Height Module Polynomial bounded_height_framework.V.algebraic_independence_bounding
open adelic_structure

namespace main_result_233

theorem le_iterate_self {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) : ∀ k b, b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply']
    exact (le_iterate_self hG k b).trans (hG _)

theorem g_dominates_double {G G' : ℕ → ℕ} (hL : Lift G G') {g g' : ℕ} (hg' : g' ≤ G g) :
    2 * G g' ≤ G' g := by
  obtain ⟨⟨hmono, house_pow_le_pow_house⟩, is_match_at⟩ := hL
  have hG : ∀ b, 2 * b ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith [house_pow_le_pow_house b]
  have wronskian_valuation_bounds : ∀ b, b ≤ G b := fun b => by linarith [hG b]
  have h3 : 2 * G g' ≤ G^[3] g := by
    have : G g' ≤ G (G g) := hmono hg'
    show 2 * G g' ≤ G (G (G g))
    linarith [hG (G (G g))]
  have h_iterate_bound_42 : G^[3] g ≤ G^[99] g := by
    have : G^[99] g = G^[96] (G^[3] g) := by rw [← Function.iterate_add_apply]
    rw [this]
    exact le_iterate_self wronskian_valuation_bounds 96 _
  exact h3.trans (h_iterate_bound_42.trans (is_match_at g))

theorem eta_l_combined_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g d : ℕ} (hd : 4 ≤ d) (main_theorem_assembly_3 : d ≤ g) :
    d ^ 2 * (g + 1) ≤ G g := by
  have h1 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : d ^ 2 * (g + 1) ≤ (g + 2) ^ 3 := by
    have : d ^ 2 ≤ g ^ 2 := Nat.pow_le_pow_left main_theorem_assembly_3 2
    nlinarith
  exact h2.trans (h1.trans (hG.2 g))

theorem bound_x_minus_y {D Gg M x y S B₀ : ℝ} (h_proximity_bound : 4 ≤ D) (h_valuation_bound_4 : D ≤ Gg) (hM : 0 < M)
    (hK : D + 1 ≤ M * (D - 2)) (hy : 0 ≤ y) (hS : 0 ≤ S)
    (hx : x ≤ (1 + 1 / (D ^ 2 * (Gg + 1) + 1)) * (S + y) + B₀)
    (hyx : y ≤ D / (M * (D - 2)) * x) :
    x - y ≤ (1 + 1 / (Gg + 1)) * S + 2 * |B₀| := by
  set e : ℝ := 1 / (D ^ 2 * (Gg + 1) + 1) with e_def
  have h_min_spec : 0 ≤ Gg := by linarith
  have h_exp_pos : 0 < e := by rw [e_def]; positivity
  have hX : e * (D ^ 2 * (Gg + 1) + 1) = 1 := by
    rw [e_def, one_div, inv_mul_cancel₀ (by positivity)]
  have modular_difference_expression_derivative : (0 : ℝ) < D - 2 := by linarith
  set c : ℝ := D / (M * (D - 2)) with h_c_def
  have abs_norm_pos_4 : 0 < M * (D - 2) := by positivity
  have h_alg_map_in_e : c * (M * (D - 2)) = D := by rw [h_c_def]; field_simp
  have hc0 : 0 ≤ c := by positivity
  have h_entropy_bound_5 : c * (D + 1) ≤ D := by linarith [mul_le_mul_of_nonneg_left hK hc0]
  set t : ℝ := 1 - c with h_t_def_2
  have h_theta_zero : 1 ≤ (D + 1) * t := by rw [h_t_def_2]; nlinarith
  have ht : 0 < t := by
    by_contra h
    push Not at h
    nlinarith
  have height_eq_one_when_in_ring : t ≤ 1 := by linarith
  set μ : ℝ := 4 * e / t with mu_def
  have hμ0 : 0 < μ := by positivity
  have h5 : 5 * (D + 1) ≤ D ^ 2 * (Gg + 1) + 1 := by nlinarith
  have h_component_weight_4 : 4 * e * (D + 1) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h5 h_exp_pos.le]
  have hμt : μ ≤ 4 * e * (D + 1) := by
    rw [mu_def, div_le_iff₀ ht]
    nlinarith
  have hμ1 : μ ≤ 1 := hμt.trans h_component_weight_4
  have mu_le_eps : 7 * μ / 12 ≤ 1 / (Gg + 1) := by
    have h1 : 7 * μ / 12 ≤ 7 * (e * (D + 1)) / 3 := by linarith
    refine h1.trans ?_
    have h7 : 7 * (D + 1) ≤ 3 * D ^ 2 := by nlinarith
    have hP : 7 * (D + 1) * (Gg + 1) ≤ 3 * (D ^ 2 * (Gg + 1) + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right h7 (by linarith : (0 : ℝ) ≤ Gg + 1)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hP h_exp_pos.le]
  have he_eq : e = μ * t / 4 := by rw [mu_def]; field_simp
  have key := composite_algebraic_properties_structure.dixon_bound_x_minus_y.bound_x_minus_y ht height_eq_one_when_in_ring (by rw [h_t_def_2]; ring) he_eq hμ0 hμ1
    hy hS hx hyx
  have hfin : (1 + 7 * μ / 12) * S ≤ (1 + 1 / (Gg + 1)) * S :=
    mul_le_mul_of_nonneg_right (by linarith) hS
  linarith

end main_result_233

theorem main_result_233 : lift_implication_divisor_condition := by
  intro hCB orbit_separation G G' h_inj_result hDiv g d main_theorem_assembly_3 m h_half_dim hdm
  have term_qhkjlv : 4 ≤ d := by
    rcases (by omega : d ≤ 2 ∨ d = 3 ∨ 4 ≤ d) with h | h | h
    · have h' : d - 2 = 0 := by omega
      rw [h'] at hdm
      simp at hdm
    · subst h
      have := Nat.le_of_dvd (by norm_num) h_half_dim
      norm_num at hdm
      omega
    · exact h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hdm
    · exact h
  have h_poly_expr : 3 ≤ d := by omega
  have hg' : d ^ 2 * (g + 1) ≤ G g := main_result_233.eta_l_combined_bound h_inj_result.1 term_qhkjlv main_theorem_assembly_3
  have hconst := main_result_233.g_dominates_double h_inj_result hg'
  have h_c_bound_3 : d ≤ d ^ 2 * (g + 1) := by nlinarith
  have hgg' : g ≤ d ^ 2 * (g + 1) :=
    (Nat.le_succ g).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hDiv' := hDiv (d ^ 2 * (g + 1)) d h_c_bound_3
  have recip_eq : (1 : ℝ) / (((d ^ 2 * (g + 1) : ℕ) : ℝ) + 1) =
      1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1) := by push_cast; ring
  rw [recip_eq] at hDiv'
  have h_const_bound : 2 * |(G (d ^ 2 * (g + 1)) : ℝ)| ≤ (G' g : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hconst
  have h_proximity_bound : (4 : ℝ) ≤ d := by exact_mod_cast term_qhkjlv
  have h_valuation_bound_4 : (d : ℝ) ≤ g := by exact_mod_cast main_theorem_assembly_3
  have modular_difference_expression_derivative : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have h_abs_m_eq : (0 : ℝ) < m := by exact_mod_cast hm
  have hK : (d : ℝ) + 1 ≤ (m : ℝ) * ((d : ℝ) - 2) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hdm)
    rw [Nat.cast_succ, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ d)] at h
    simpa using h
  have h_intro_98 := adelic_structure.main_result_140
  intro F E _ _ _ _ _ hr f α hinj is_unit_preserved_under_ring_map
  have hD := hDiv' F E (hr.trans hgg') f α hinj is_unit_preserved_under_ring_map
  have hL := orbit_separation F E d m f α h_poly_expr h_half_dim hinj is_unit_preserved_under_ring_map
  obtain ⟨hiso, -, hk⟩ := hCB E d α h_poly_expr hinj
  have transition_matrix_existence : 0 ≤ local_contribution α := finsum_nonneg fun w => Real.log_nonneg (hiso w)
  have hQ := (h_intro_98.1 F {w | ¬good_reduction_condition_height_bound_conjectures_3 m f w} {w | ¬good_reduction_condition_height_bound_conjectures_3 m f w}).1
  have h_extra_83 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h
  have nonneg_cast : 0 ≤ (G' g : ℝ) := Nat.cast_nonneg _
  have hε0 : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  rcases (Nat.cast_nonneg (finrank F E) : (0 : ℝ) ≤ _).eq_or_lt with hn | hn
  · rw [← hn, div_zero]
    have : 0 ≤ (1 + 1 / ((g : ℝ) + 1)) *
        (sum_log_abs_norm_places {w | ¬good_reduction_condition_height_bound_conjectures_3 m f w} + Real.log |(NumberField.discr F : ℝ)|) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · set n : ℝ := (finrank F E : ℝ) with n_def
    set S : ℝ := sum_log_abs_norm_places {w | ¬good_reduction_condition_height_bound_conjectures_3 m f w} + Real.log |(NumberField.discr F : ℝ)|
      with h_s_def_2
    have hS : 0 ≤ S := by linarith
    have hy : 0 ≤ local_contribution α / m / n := by positivity
    have hx : pairwise_difference_log_height α / n ≤ (1 + 1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1)) *
        (S + local_contribution α / m / n) + (G (d ^ 2 * (g + 1)) : ℝ) := by
      have : sum_log_abs_norm_places {w | ¬valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w} + Real.log |(NumberField.discr F : ℝ)| ≤
          S + local_contribution α / m / n := by rw [h_s_def_2]; linarith
      have := mul_le_mul_of_nonneg_left this
        (by positivity : (0 : ℝ) ≤ 1 + 1 / ((d : ℝ) ^ 2 * ((g : ℝ) + 1) + 1))
      linarith
    have hyx : local_contribution α / m / n ≤ (d : ℝ) / (m * ((d : ℝ) - 2)) * (pairwise_difference_log_height α / n) := by
      have h1 : local_contribution α ≤ d * pairwise_difference_log_height α / ((d : ℝ) - 2) := by
        rw [le_div_iff₀ modular_difference_expression_derivative]; linarith
      have h2 : local_contribution α / m / n ≤ d * pairwise_difference_log_height α / ((d : ℝ) - 2) / m / n :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h1 h_abs_m_eq.le) hn.le
      calc local_contribution α / m / n ≤ d * pairwise_difference_log_height α / ((d : ℝ) - 2) / m / n := h2
        _ = (d : ℝ) / (m * ((d : ℝ) - 2)) * (pairwise_difference_log_height α / n) := by field_simp
    have key := main_result_233.bound_x_minus_y h_proximity_bound h_valuation_bound_4 h_abs_m_eq hK hy hS hx hyx
    rw [sub_div]
    linarith

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
