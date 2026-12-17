import Proofs.extended_variable_polynomials
import Proofs.symplectic_bilinear_bound
import Proofs.polynomial_lift_coordinate_ratio
import Proofs.fderiv_polynomial_eval
import Proofs.vandermonde_derivations

noncomputable section

open MvPolynomial Filter Topology

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain

namespace frame_polynomial_evaluation

open bounded_height_framework_2.main_multivariable_approximation.frame_polynomial_evaluation (coordinate_ratio vanishing_transfer_frame_polynomial_evaluation uniform_bound_exists_multivariable_power_series_bounds
  delta_nonvanishing_on_zariski fderiv_component_eq_component_fderiv quotient_diff_at_analytic_set)
open bounded_height_framework_2.main_multivariable_approximation.derivations_vandermonde (exists_nonzero_minor dual_derivations_linearly_independent_derivations_vandermonde)

theorem sum_cons_one_add {n : ℕ} (v : complex_vector_main_multivariable_approximation n) : squared_norm_vector (Fin.cons 1 v : Fin (n + 1) → ℂ) = 1 + squared_norm_vector v := by
  simp [squared_norm_vector, Fin.sum_univ_succ]

theorem opaque_main_theorem (h_weight_bound_8 : weight_bound_properties) (h_cone_regularization : homogeneous_fiber_properties) (h_analytic_solution : covering_space_lift_exists)
    (h_intro_94 : derivation_compatibility_with_analytic_ratio_main_multivariable_approximation_3) (homog_poly_span_dim : bounded_ratio_of_polynomial_evaluations) : nonvanishing_solution_existence := by
  intro k K _ _ _ _ n Y C ω ε ξ D l ζ h hP hN hh
  obtain ⟨hC, σ, θ, u, hσ, hθ, hu, hdc_2⟩ := hP
  obtain ⟨hξ, hD, hζ, decomp_component, hzeta_bound⟩ := hN
  choose c hcx h_c_is_root using fun j => hdc_2 (D j)
  obtain ⟨β, hβ⟩ := exists_nonzero_minor (derivation_extension_main_multivariable_approximation Y.x D) (dual_derivations_linearly_independent_derivations_vandermonde Y hD)
  set s := eval_extended_variable (R := C.R) Y.x ξ D c ζ (aeval Y.x h) (det_update_col_def (derivation_extension_main_multivariable_approximation Y.x D) β) with hs
  obtain ⟨t, Δ, Z, morphism_evaluation_at_points, hS0⟩ := h_analytic_solution k K (extended_variable_index n Y.M C.R) n ξ s ⟨Y⟩ hξ
  choose S₀ h_regulator_bound using hS0
  obtain ⟨S, hS, h_exists_polynomial⟩ : ∃ S : extended_variable_index n Y.M C.R → Polynomial (MvPolynomial (Fin n) k),
      (∀ v, eval_mv_poly_at_transcendence_basis ξ t (S v) = aeval ξ Δ * s v) ∧ S (.frame 0 0) = Polynomial.C Δ := by
    refine ⟨fun v => if v = .frame 0 0 then Polynomial.C Δ else S₀ v, fun v => ?_, by simp⟩
    by_cases ratio_le_sum_cross : v = .frame 0 0
    · subst ratio_le_sum_cross
      simp [hs, eval_extended_variable, derivation_extension_main_multivariable_approximation, Y.x_zero, eval_poly_over_mv_poly_on_C]
    · simp only [ratio_le_sum_cross, ↓reduceIte]
      exact h_regulator_bound v
  have hsx : (fun i => s (.frame 0 i)) = Y.x := by
    funext i
    simp [hs, eval_extended_variable, derivation_extension_main_multivariable_approximation]
  set w := coordinate_ratio Δ S with hw
  have hΔ : ∀ p ∈ Z.matrix_factorization_consequence, eval_complex_poly_over_mv_poly p (Polynomial.C Δ) ≠ 0 := fun p hp => delta_nonvanishing_on_zariski morphism_evaluation_at_points hp
  have hrel : ∀ G : MvPolynomial (extended_variable_index n Y.M C.R) k, aeval s G = 0 → ∀ p ∈ Z.matrix_factorization_consequence,
      aeval (w p) G = 0 :=
    fun G hG p hp => vanishing_transfer_frame_polynomial_evaluation morphism_evaluation_at_points hS hG hp
  have h_ratio_in_oval : ∀ {ι : Type} (e : ι → extended_variable_index n Y.M C.R) (p : complex_vector_main_multivariable_approximation n × ℂ),
      Z.boltzmann_factor (fun i => map_polynomial_to_complex (S (e i))) 1 p = fun i => w p (e i) := by
    intro ι e p
    funext i
    simp only [abelian_variety_data.boltzmann_factor, hw, coordinate_ratio, pow_one]
    rw [morphism_evaluation_at_points.complex_eval_of_constant_delta, complex_eval_eq_map_then_eval]
  have aeval_lift_eq_cons_derivations : (fun b a => aeval s (lift_polynomial_system_bilinear_form_and_weight_bound θ u b a)) = cons_derivations_and_epsilon ω ε D := by
    rw [aeval_lift_decomposition, hsx]
    funext b a
    cases b using Fin.cases with
    | zero => simp [cons_derivations_and_epsilon, (hu a).2]
    | succ j => simp [cons_derivations_and_epsilon, hs, eval_extended_variable, h_c_is_root j a]
  have h_eval_eq_10 : ∀ p, C.eval_variable_type (fun i => w p (.frame 0 i)) (fun j r => w p (.lift j r)) =
      fun b a => aeval (w p) (lift_polynomial_system_bilinear_form_and_weight_bound θ u b a) := by
    intro p
    rw [aeval_lift_decomposition]
    funext b a
    cases b using Fin.cases with
    | zero => simp [Pair.eval_variable_type, (hu a).1, aeval_def]
    | succ j => simp [Pair.eval_variable_type, eval_polynomial_family, hθ, aeval_def]
  have h_val_bound_12 : ∀ p ∈ Z.matrix_factorization_consequence, w p (.frame 0 0) = 1 := fun p hp => by
    simp only [hw, coordinate_ratio, h_exists_polynomial, div_self (hΔ p hp)]
  have hypothesis_name : ∀ p ∈ Z.matrix_factorization_consequence, (fun j => w p (.coord j)) = p.1 := by
    intro p hp
    funext j
    have h1 := morphism_evaluation_at_points.equal_evals_imply_equal_complex_evals (S := S (.coord j)) (S' := Polynomial.C (Δ * X j))
      (by rw [eval_poly_over_mv_poly_eq_alt, eval_poly_over_mv_poly_eq_alt, hS, eval_poly_over_mv_poly_on_C]; simp [hs, eval_extended_variable, mul_comm]) hp
    have h2 := hΔ p hp
    rw [complex_eval_on_C_eq_eval_map] at h2
    simp only [hw, coordinate_ratio, h1, complex_eval_on_C_eq_eval_map, map_mul, map_X, eval_X]
    exact mul_div_cancel_left₀ _ h2
  have existence_special_eigenvector : ∀ p ∈ Z.matrix_factorization_consequence, (fun i => w p (.frame 0 i)) ∈ C.matrix_factorization_consequence := by
    intro p hp
    refine (hC _).2 ⟨fun h0 => by simpa [h_val_bound_12 p hp] using congrFun h0 0, fun G e _ hG => ?_⟩
    have hG' : aeval s (rename (extended_variable_index.frame 0) G) = 0 := by
      rw [aeval_rename]
      exact (congrArg (aeval · G) hsx).trans hG
    have h1 := hrel _ hG' p hp
    rwa [aeval_rename] at h1
  have h_aeval_ne_zero_2 : ∀ p ∈ Z.matrix_factorization_consequence, aeval (fun i => w p (.frame 0 i)) h ≠ 0 := by
    intro p hp h0
    have h1 := hrel (rename (extended_variable_index.frame 0) h * X extended_variable_index.holds_for_tag_elim - 1) (by
      rw [map_sub, map_mul, aeval_rename, aeval_X, map_one]
      rw [show s ∘ extended_variable_index.frame 0 = Y.x from hsx]
      simp [hs, eval_extended_variable, hh]) p hp
    rw [map_sub, map_mul, aeval_rename, aeval_X, map_one] at h1
    rw [show w p ∘ extended_variable_index.frame 0 = fun i => w p (.frame 0 i) from rfl, h0] at h1
    simp at h1
  have h_zeta : ∀ p ∈ Z.matrix_factorization_consequence, w p .zeta ≠ 0 := by
    intro p hp h0
    have h1 := hrel (X extended_variable_index.zeta * X extended_variable_index.term_yigxeu - 1) (by simp [hs, eval_extended_variable, hζ]) p hp
    simp [h0] at h1
  have h_det_formula : ∀ p ∈ Z.matrix_factorization_consequence, det_update_col_def (fun a i => w p (.frame a i)) β ≠ 0 := by
    intro p hp h0
    have h1 := hrel (det_update_col_def (fun a i => X (extended_variable_index.frame a i)) β * X extended_variable_index.eval_var_x - 1) (by
      rw [map_sub, map_mul, map_one, aeval_X]
      rw [aeval_commutes_with_determinant]
      simp [hs, eval_extended_variable, hβ]) p hp
    rw [map_sub, map_mul, map_one, aeval_X] at h1
    rw [aeval_commutes_with_determinant] at h1
    simp [h0] at h1
  have hdx : ∀ p ∈ Z.matrix_factorization_consequence, ∀ j i, w p (.frame j.succ i) =
      eval_polynomial_family C.field (fun i => w p (.frame 0 i)) (fun r => w p (.lift j r)) i := by
    intro p hp j i
    have h1 := hrel (X (extended_variable_index.frame j.succ i) -
        ∑ r, X (extended_variable_index.lift j r) * rename (extended_variable_index.frame 0) (σ r i)) (by
      simp only [map_sub, map_sum, map_mul, aeval_X, aeval_rename]
      rw [show s ∘ extended_variable_index.frame 0 = Y.x from hsx]
      simp [hs, eval_extended_variable, derivation_extension_main_multivariable_approximation, hcx j i]) p hp
    simp only [map_sub, map_sum, map_mul, aeval_X, aeval_rename, sub_eq_zero] at h1
    rw [h1]
    simp [eval_polynomial_family, hσ, aeval_def, Function.comp_def]
  have h_lift_preserves_pair : ∀ p ∈ Z.matrix_factorization_consequence, ∀ i, swap_properties (fun a α => algebraMap k ℂ (l i a α))
      (fun a => w p (.frame 0 a))
        (C.eval_variable_type (fun a => w p (.frame 0 a)) fun j r => w p (.lift j r)) =
        (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro p hp i
    have h1 := hrel (swap_properties (fun a α => MvPolynomial.C (l i a α)) (fun a => X (extended_variable_index.frame 0 a))
        (lift_polynomial_system_bilinear_form_and_weight_bound θ u) - frame_polynomials k i * X extended_variable_index.zeta) (by
      rw [map_sub, map_mul, aeval_X, aeval_cons_coord_identity, sub_eq_zero]
      rw [aeval_commutes_with_bilinear_form_and_weight_bound]
      simp only [aeval_C, aeval_X]
      rw [hsx, aeval_lift_eq_cons_derivations]
      simpa [hs, eval_extended_variable] using decomp_component i) p hp
    rw [map_sub, map_mul, aeval_X, aeval_cons_coord_identity, sub_eq_zero] at h1
    rw [aeval_commutes_with_bilinear_form_and_weight_bound] at h1
    simp only [aeval_C, aeval_X] at h1
    rw [h_eval_eq_10, ← hypothesis_name p hp]
    exact h1
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ a α, ∃ B : ℝ, ∀ p ∈ Z.matrix_factorization_consequence,
      ‖w p (.frame 0 a) * det_update_col_def (C.eval_variable_type (fun a => w p (.frame 0 a))
        fun j r => w p (.lift j r)) α‖ ^ 2 ≤
        B * squared_norm_vector fun i => (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro a α
    obtain ⟨B, hB⟩ := uniform_bound_exists_multivariable_power_series_bounds morphism_evaluation_at_points homog_poly_span_dim hS (X (extended_variable_index.frame 0 a) * det_update_col_def (lift_polynomial_system_bilinear_form_and_weight_bound θ u) α)
      (fun i => frame_polynomials k i * X extended_variable_index.zeta) (by
        simp only [map_mul, aeval_X, aeval_cons_coord_identity]
        rw [aeval_commutes_with_determinant]
        rw [aeval_lift_eq_cons_derivations]
        simpa [hs, eval_extended_variable, derivation_extension_main_multivariable_approximation] using hzeta_bound a α)
    refine ⟨B, fun p hp => ?_⟩
    have h1 := hB p hp
    simp only [map_mul, aeval_X, aeval_cons_coord_identity] at h1
    rw [aeval_commutes_with_determinant] at h1
    rw [h_eval_eq_10, ← hypothesis_name p hp]
    exact h1
  choose B hB using homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  obtain ⟨B', hB'⟩ := bounded_coefficient_product_inequality h_weight_bound_8 (fun i a α => algebraMap k ℂ (l i a α)) B
  have hinner : ∀ p ∈ Z.matrix_factorization_consequence, (fun i => w p (.frame 0 i)) ∈ C.nondegenerate_locus := by
    intro p hp
    have hy := existence_special_eigenvector p hp
    obtain ⟨h_fibre_witness, -, -, ⟨pi_form_sum, h_ce_upper, -⟩, imag_part_bound⟩ := C.fibre _ hy
    have hB : ∀ a, ∃ c', eval_polynomial_family C.field (fun i => w p (.frame 0 i)) c' =
        fun i => w p (.frame a i) := by
      intro a
      cases a using Fin.cases with
      | zero => exact ⟨pi_form_sum, h_ce_upper⟩
      | succ j => exact ⟨fun r => w p (.lift j r), funext fun i => (hdx p hp j i).symm⟩
    have hframe : C.matrix_submodule_retraction (fun i => w p (.frame 0 i)) fun a i => w p (.frame a i) := by
      refine ⟨hy, fun a => ?_, nonzero_column_implies_independence h_weight_bound_8 (h_det_formula p hp)⟩
      obtain ⟨c', hc'⟩ := hB a
      change C.busemann_retraction_structure _ (fun i => w p (.frame a i))
      rw [← hc']
      exact h_fibre_witness c'
    refine ⟨hy, imag_part_bound.1 fun V hV => ?_⟩
    exact span_membership_via_polynomial C.field _ _ hB
      ((((h_cone_regularization _ _ C.toCone).2.2 _ hy).2.2.1) _ hframe V hV)
  refine ⟨t, Δ, Z, ⟨fun i => map_polynomial_to_complex (S (.frame 0 i)), fun j r => map_polynomial_to_complex (S (.lift j r)),
      fun i α => algebraMap k ℂ (l 0 i α), ?_, ?_, ?_, ?_⟩,
    ⟨morphism_evaluation_at_points, fun i => ⟨S (.frame 0 i), rfl, by rw [hS]; simp [hs, eval_extended_variable, derivation_extension_main_multivariable_approximation]⟩⟩, ?_⟩
  · rw [h_exists_polynomial, map_polynomial_to_complex, Polynomial.map_C, ← morphism_evaluation_at_points.1, pow_one]
  · intro p hp
    rw [h_ratio_in_oval (extended_variable_index.frame 0) p]
    simp only [h_ratio_in_oval]
    refine ⟨hinner p hp, existence_special_eigenvector p hp, linear_independent_from_nonvanishing h_weight_bound_8
      (c := fun i α => algebraMap k ℂ (l 0 i α)) (y := fun a => w p (.frame 0 a)) ?_⟩
    rw [h_lift_preserves_pair p hp 0]
    simpa using h_zeta p hp
  · intro U τ hU y hy j
    have hq : (y, τ y) ∈ Z.matrix_factorization_consequence := hU.2.2 y hy
    funext i
    have hd := h_intro_94 k K n ξ t Δ Z (D j) j (Y.x i) (S (.frame 0 i)) (S (.frame j.succ i)) morphism_evaluation_at_points
      (fun i' => hD i' j) (by rw [hS]; simp [hs, eval_extended_variable, derivation_extension_main_multivariable_approximation])
      (by rw [hS]; simp [hs, eval_extended_variable, derivation_extension_main_multivariable_approximation]) U τ hU y hy
    have e0 : (fun z => Z.boltzmann_factor (fun i => map_polynomial_to_complex (S (.frame 0 i))) 1 (z, τ z) i) =
        fun z => ring_hom_from_pq (map_polynomial_to_complex (S (.frame 0 i))) (z, τ z) / eval z Z.field_sum_sq_bound := by
      funext z
      simp [abelian_variety_data.boltzmann_factor]
    have e1 : ring_hom_from_pq (map_polynomial_to_complex (S (.frame j.succ i))) (y, τ y) / eval y Z.field_sum_sq_bound =
        w (y, τ y) (.frame j.succ i) := by
      simpa [abelian_variety_data.boltzmann_factor] using congrFun (h_ratio_in_oval (extended_variable_index.frame j.succ) (y, τ y)) i
    rw [fderiv_component_eq_component_fderiv (fun i' => by
      simpa [abelian_variety_data.boltzmann_factor] using quotient_diff_at_analytic_set Z (map_polynomial_to_complex (S (.frame 0 i'))) hU hy)]
    rw [e0, hd, e1, h_ratio_in_oval (extended_variable_index.frame 0), h_ratio_in_oval (extended_variable_index.lift j), hdx _ hq]
  · refine ⟨B', fun p hp W hW => ?_⟩
    subst hW
    rw [h_ratio_in_oval (extended_variable_index.frame 0) p]
    simp only [h_ratio_in_oval]
    rw [← sum_cons_one_add]
    exact hB' _ _ _ _ (by simp) (h_lift_preserves_pair p hp) fun a α => hB a α p hp
  · intro p hp
    rw [h_ratio_in_oval (extended_variable_index.frame 0) p]
    exact h_aeval_ne_zero_2 p hp

end frame_polynomial_evaluation

theorem main_theorem_nonvanishing_cone_solution : main_implication_chain_e :=
  fun h_weight_bound_8 h_cone_regularization _ h_analytic_solution h_intro_94 homog_poly_span_dim =>
    frame_polynomial_evaluation.opaque_main_theorem h_weight_bound_8 h_cone_regularization h_analytic_solution h_intro_94 homog_poly_span_dim

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain
