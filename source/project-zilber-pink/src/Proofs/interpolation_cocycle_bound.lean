module
public import Proofs.lattice_height_bound
public import Proofs.reduction_map_monotonicity
public import Proofs.reduction_map_congruence
public import Proofs.truncation_ergodic_convergence
public import Proofs.shifted_step_function
public import Proofs.one_point_height_construction
public import Proofs.filtration_step_pairings
public import Proofs.antitone_valuation_integral

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

theorem step_interpolation_preserves_property {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {z : M.F} {n : ℕ}
    (hlo : z.step (-(n : ℝ)) = ⊤) (hhi : z.step (n : ℝ) = ⊥) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    is_step_function_matrix_step_filtration_foundations (shifted_step z θ) n := by
  obtain ⟨h0, h1⟩ := hθ
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [shifted_step_eval, shifted_step_eval, Int.ceil_intCast]
  · rw [shifted_step_eval]
    have hc : ((⌈(-(n : ℝ))⌉ : ℤ) : ℝ) = -(n : ℝ) := by
      rw [show (-(n : ℝ)) = (((-(n : ℤ)) : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    have hle : ((⌈(-(n : ℝ))⌉ : ℤ) : ℝ) - θ ≤ -(n : ℝ) := by rw [hc]; linarith
    have := z.anti hle
    rw [hlo] at this
    exact top_unique this
  · rw [shifted_step_eval]
    have hc : ((⌈((n : ℝ) + 1)⌉ : ℤ) : ℝ) = (n : ℝ) + 1 := by
      rw [show ((n : ℝ) + 1) = (((n + 1 : ℤ)) : ℝ) by push_cast; ring, Int.ceil_intCast]
    have hle : (n : ℝ) ≤ ((⌈((n : ℝ) + 1)⌉ : ℤ) : ℝ) - θ := by rw [hc]; linarith
    have := z.anti hle
    rw [hhi] at this
    exact bot_unique this

theorem interpolated_bilinear_form_integrable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (𝔟 : integral_element_structure M)
    {G : Matrix (Fin 2) (Fin 2) K} (hG : G.det ≠ 0) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.derivation_image G (shifted_step z θ)) MeasureTheory.volume 0 1 := by
  obtain ⟨v, a, boolean_component_weight⟩ : ∃ v : OnePoint K, ∃ a : K, G 0 = a • one_point_matrix_matrix_step_filtration_foundations v 0 := by
    by_cases h0 : G 0 0 = 0
    · refine ⟨OnePoint.infty, G 0 1, ?_⟩
      ext j
      fin_cases j <;> simp [one_point_matrix_matrix_step_filtration_foundations, h0]
    · refine ⟨((-(G 0 1 / G 0 0) : K) : OnePoint K), G 0 0, ?_⟩
      ext j
      fin_cases j <;> simp [one_point_matrix_matrix_step_filtration_foundations]
      field_simp
  have h_forall_k_j : (one_point_matrix_matrix_step_filtration_foundations v).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  have e : (fun θ => 𝔟.derivation_image G (shifted_step z θ)) = fun θ => 𝔟.derivation_image (one_point_matrix_matrix_step_filtration_foundations v) (height_function_weighted_sum_integrability.shifted_step θ z) := by
    funext θ
    exact integral_element_structure.beta_invariant_under_column_scaling h_forall_k_j 𝔟 hG boolean_component_weight _
  rw [e]
  exact height_function_weighted_sum_integrability.interval_integrable_single_term 𝔟 v z

theorem det_one_maps_to_nonzero {O 𝔽 : Type} [CommRing O] [Field 𝔽] [Algebra O 𝔽] {g : Matrix (Fin 2) (Fin 2) O}
    (hg : g.det = 1) : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
  have h := (algebraMap O 𝔽).map_det g
  rw [hg, map_one] at h
  rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
  exact one_ne_zero

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem interpolation_commutes_with_map (z : M.F) (θ : ℝ) : Z.field_map (shifted_step z θ) = shifted_step (Z.field_map z) θ := by
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  rw [red_step_commutes, shifted_step_eval, shifted_step_eval, red_step_commutes]

theorem bilinear_form_bound_via_interpolation {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algebraic_closure_zmod P)} (hgx : g.map ι = one_point_matrix_matrix_step_filtration_foundations x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * n ≤ q) :
    𝔟.derivation_image (toF g) z ≤ (Z.restrict_basis 𝔟).derivation_image (one_point_matrix_matrix_step_filtration_foundations x) (Z.field_map z) + Z.prime_exponent_existence 𝔟 x q := by
  have h_g_bound_2 := det_one_maps_to_nonzero (𝔽 := 𝔽) hg
  have hdx : (one_point_matrix_matrix_step_filtration_foundations x).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  have hi1 := interpolated_bilinear_form_integrable 𝔟 h_g_bound_2 z
  have norm_inv_two_i_complex_le_one := interpolated_bilinear_form_integrable (Z.restrict_basis 𝔟) hdx (Z.field_map z)
  have existence_special_eigenvector : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 𝔟.derivation_image (toF g) (shifted_step z θ) ≤
      (Z.restrict_basis 𝔟).derivation_image (one_point_matrix_matrix_step_filtration_foundations x) (shifted_step (Z.field_map z) θ) + Z.prime_exponent_existence 𝔟 x q := by
    intro θ hθ
    have hz := step_interpolation_preserves_property hlo hhi hθ
    have hz' := Z.preserves_congruence hz
    rw [Z.interpolation_commutes_with_map] at hz'
    have hs := Z.basis_height_bound_det_one h hg hgx hz hq
    rw [Z.interpolation_commutes_with_map] at hs
    rw [integral_element_structure.c_trunc_eq_c_finite h_g_bound_2 𝔟 hz, integral_element_structure.c_trunc_eq_c_finite hdx (Z.restrict_basis 𝔟) hz']
    exact hs
  have hmono := intervalIntegral.integral_mono_on zero_le_one hi1 (norm_inv_two_i_complex_le_one.add intervalIntegrable_const) existence_special_eigenvector
  rw [intervalIntegral.integral_add norm_inv_two_i_complex_le_one intervalIntegrable_const, intervalIntegral.integral_const] at hmono
  rw [integral_element_structure.ergodic_avg_integral_rep h_g_bound_2 𝔟 z, integral_element_structure.ergodic_avg_integral_rep hdx (Z.restrict_basis 𝔟) (Z.field_map z)]
  simpa using hmono

theorem cocycle_bound_via_interpolation (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algebraic_closure_zmod P)} (hgx : g.map ι = one_point_matrix_matrix_step_filtration_foundations x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * (n + 2) ≤ q) :
    c.derivation_image (toF g) z ≤ (Z.field_construction_from_M c).derivation_image (one_point_matrix_matrix_step_filtration_foundations x) (Z.field_map z) + Z.integrated c x q := by
  have h_g_bound_2 := det_one_maps_to_nonzero (𝔽 := 𝔽) hg
  have hdx : (one_point_matrix_matrix_step_filtration_foundations x).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  have hq' : 2 * n ≤ q := by omega
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).derivation_image (toF g) z - if a < 0 then z.step_mean else 0 :=
    filtration_step_bounds_pairings.integrable_step_composition_step_composition_integrability_3 c (fun 𝔟 => 𝔟.derivation_image (toF g) z)
      (by rw [integral_element_structure.beta_const_eq_eval h_g_bound_2, step_integral_minimizer.bottom_valuation_zero])
      (by rw [integral_element_structure.beta_const_eq_eval h_g_bound_2, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm])
  have hG : MeasureTheory.Integrable fun a =>
      ((Z.field_construction_from_M c).step a).derivation_image (one_point_matrix_matrix_step_filtration_foundations x) (Z.field_map z) - if a < 0 then (Z.field_map z).step_mean else 0 :=
    filtration_step_bounds_pairings.integrable_step_composition_step_composition_integrability_3 (Z.field_construction_from_M c) (fun 𝔟 => 𝔟.derivation_image (one_point_matrix_matrix_step_filtration_foundations x) (Z.field_map z))
      (by rw [integral_element_structure.beta_const_eq_eval hdx, step_integral_minimizer.bottom_valuation_zero])
      (by rw [integral_element_structure.beta_const_eq_eval hdx, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm])
  have hO := Z.integrated_integrable c x q
  have hm : (Z.field_map z).step_mean = z.step_mean := (Z.map_preserves_lattice_configuration_box_element_3 z).1
  have existence_special_eigenvector : ∀ a, ((c.step a).derivation_image (toF g) z - if a < 0 then z.step_mean else 0) ≤
      (((Z.field_construction_from_M c).step a).derivation_image (one_point_matrix_matrix_step_filtration_foundations x) (Z.field_map z) - if a < 0 then (Z.field_map z).step_mean else 0) +
        Z.prime_exponent_existence (c.step a) x q := by
    intro a
    have hs := Z.bilinear_form_bound_via_interpolation (c.deg a) hg hgx hlo hhi hq'
    have hst : (Z.field_construction_from_M c).step a = Z.restrict_basis (c.step a) := rfl
    rw [hst, hm]
    split_ifs <;> linarith
  calc c.derivation_image (toF g) z = ∫ a, ((c.step a).derivation_image (toF g) z - if a < 0 then z.step_mean else 0) := rfl
    _ ≤ ∫ a, ((((Z.field_construction_from_M c).step a).derivation_image (one_point_matrix_matrix_step_filtration_foundations x) (Z.field_map z) -
          if a < 0 then (Z.field_map z).step_mean else 0) + Z.prime_exponent_existence (c.step a) x q) :=
        MeasureTheory.integral_mono hF (hG.add hO) existence_special_eigenvector
    _ = (Z.field_construction_from_M c).derivation_image (one_point_matrix_matrix_step_filtration_foundations x) (Z.field_map z) + Z.integrated c x q := by
        rw [MeasureTheory.integral_add hG hO]; rfl

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
