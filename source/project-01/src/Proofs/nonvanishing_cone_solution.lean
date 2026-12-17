import Proofs.ideal_sheaf_implication_chain
import Proofs.frame_polynomial_eval
import Proofs.polynomial_lift_coordinate_ratio
import Proofs.fderiv_polynomial_eval
import Proofs.cauchy_schwarz_frame_evaluation

noncomputable section

open MvPolynomial Filter Topology

namespace bounded_height_framework_2.main_multivariable_approximation

namespace frame_polynomial_evaluation

theorem sum_cons_one_add {n : ℕ} (v : complex_vector_main_multivariable_approximation n) : squared_norm_vector (Fin.cons 1 v : Fin (n + 1) → ℂ) = 1 + squared_norm_vector v := by
  simp [squared_norm_vector, Fin.sum_univ_succ]

theorem opaque_main_theorem (h_weight_bound_8 : weight_bound_properties) (dyn_data : symbolic_dynamics_data) (h_analytic_solution : covering_space_lift_exists)
    (h_intro_94 : derivation_compatibility_with_analytic_ratio_main_multivariable_approximation_3) (homog_poly_span_dim : bounded_ratio_of_polynomial_evaluations) : nonvanishing_solution_existence := by
  intro k K _ _ _ _ n Y C ξ D l ζ h h_regularization hN hh
  obtain ⟨hξ, hD, hζ, decomp_component, hzeta_bound⟩ := hN
  obtain ⟨t, Δ, Z, morphism_evaluation_at_points, hS0⟩ := h_analytic_solution k K (extended_variable_index n Y.M) n ξ (eval_extended_variable Y.x ξ D ζ (aeval Y.x h))
      ⟨Y⟩ hξ
  choose S₀ h_regulator_bound using hS0
  obtain ⟨S, hS, h_exists_polynomial⟩ : ∃ S : extended_variable_index n Y.M → Polynomial (MvPolynomial (Fin n) k),
      (∀ v, eval_mv_poly_at_transcendence_basis ξ t (S v) = aeval ξ Δ * eval_extended_variable Y.x ξ D ζ (aeval Y.x h) v) ∧
        S (.frame 0 0) = Polynomial.C Δ := by
    refine ⟨fun v => if v = .frame 0 0 then Polynomial.C Δ else S₀ v, fun v => ?_, by simp⟩
    by_cases ratio_le_sum_cross : v = .frame 0 0
    · subst ratio_le_sum_cross
      simp [eval_extended_variable, derivation_extension_main_multivariable_approximation, Y.x_zero, eval_poly_over_mv_poly_on_C]
    · simp only [ratio_le_sum_cross, ↓reduceIte]
      exact h_regulator_bound v
  set s := eval_extended_variable Y.x ξ D ζ (aeval Y.x h) with hs
  have hsx : (fun i => s (.frame 0 i)) = Y.x := by
    funext i
    simp [hs, eval_extended_variable, derivation_extension_main_multivariable_approximation]
  set w := coordinate_ratio Δ S with hw
  have hΔ : ∀ p ∈ Z.matrix_factorization_consequence, eval_complex_poly_over_mv_poly p (Polynomial.C Δ) ≠ 0 := fun p hp => delta_nonvanishing_on_zariski morphism_evaluation_at_points hp
  have hrel : ∀ G : MvPolynomial (extended_variable_index n Y.M) k, aeval s G = 0 → ∀ p ∈ Z.matrix_factorization_consequence, aeval (w p) G = 0 :=
    fun G hG p hp => vanishing_transfer_frame_polynomial_evaluation morphism_evaluation_at_points hS hG hp
  have h_ratio_in_oval : ∀ (a : Fin (n + 1)) (p : complex_vector_main_multivariable_approximation n × ℂ),
      Z.boltzmann_factor (fun i => map_polynomial_to_complex (S (.frame a i))) 1 p = fun i => w p (.frame a i) := by
    intro a p
    funext i
    simp only [abelian_variety_data.boltzmann_factor, hw, coordinate_ratio, pow_one]
    rw [morphism_evaluation_at_points.complex_eval_of_constant_delta, complex_eval_eq_map_then_eval]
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
    refine (h_regularization _).2 ⟨fun h0 => by simpa [h_val_bound_12 p hp] using congrFun h0 0, fun G e _ hG => ?_⟩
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
  have h_lift_preserves_pair : ∀ p ∈ Z.matrix_factorization_consequence, ∀ i, swap_properties (fun a α => algebraMap k ℂ (l i a α)) (fun a => w p
      (.frame 0 a))
      (fun a b => w p (.frame a b)) = (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro p hp i
    have h1 := hrel (linear_entry_poly (l i) - frame_polynomials k i * X extended_variable_index.zeta) (by
      rw [map_sub, map_mul, cone_relation_eval_eq, aeval_cons_coord_identity, aeval_X, sub_eq_zero, hsx]
      simpa [hs, eval_extended_variable] using decomp_component i) p hp
    rw [map_sub, map_mul, cone_relation_eval_eq, aeval_cons_coord_identity, aeval_X, sub_eq_zero, hypothesis_name p hp] at h1
    exact h1
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ a α, ∃ B : ℝ, ∀ p ∈ Z.matrix_factorization_consequence,
      ‖w p (.frame 0 a) * det_update_col_def (fun b c => w p (.frame b c)) α‖ ^ 2 ≤
        B * squared_norm_vector fun i => (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro a α
    obtain ⟨B, hB⟩ := uniform_bound_exists_multivariable_power_series_bounds morphism_evaluation_at_points homog_poly_span_dim hS (X (extended_variable_index.frame 0 a) * determinant_matrix_poly k α)
      (fun i => frame_polynomials k i * X extended_variable_index.zeta) (by
        simp only [map_mul, aeval_X, aeval_determinant_eq, aeval_cons_coord_identity]
        exact hzeta_bound a α)
    refine ⟨B, fun p hp => ?_⟩
    have h1 := hB p hp
    simp only [map_mul, aeval_X, aeval_determinant_eq, aeval_cons_coord_identity] at h1
    rwa [hypothesis_name p hp] at h1
  choose B hB using homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  obtain ⟨B', hB'⟩ := bounded_coefficient_product_inequality h_weight_bound_8 (fun i a α => algebraMap k ℂ (l i a α)) B
  obtain ⟨-, -, aeval_homogeneous_scaling_independence_valuation⟩ := dyn_data n 0 0 Z (fun i => i.elim0)
  obtain ⟨a₀, ha₀⟩ := aeval_homogeneous_scaling_independence_valuation.exists
  have threshold_bound_3 : ∀ p ∈ Z.matrix_factorization_consequence, ∃ (U : Set (complex_vector_main_multivariable_approximation n)) (τ : complex_vector_main_multivariable_approximation n → ℂ), Z.valid_local_branch U τ ∧ p.1 ∈ U ∧ τ
      p.1 = p.2 := by
    intro p hp
    obtain ⟨-, -, τ, hτ, tau_norm_pos, -⟩ := ha₀ p hp
    refine ⟨_, τ, hτ, Metric.mem_ball_self ?_, tau_norm_pos⟩
    have h0 : 0 ≤ squared_norm_vector p.1 := Finset.sum_nonneg fun _ _ => by positivity
    exact pow_pos (div_pos (norm_pos_iff.2 hp.2) (pow_pos (by linarith) _)) _
  have hdiff : ∀ U τ, Z.valid_local_branch U τ → ∀ y ∈ U, ∀ a i,
      DifferentiableAt ℂ (fun z => Z.boltzmann_factor (fun i => map_polynomial_to_complex (S (.frame a i))) 1 (z, τ z) i) y
          := by
    intro U τ hU y hy a i
    simpa [abelian_variety_data.boltzmann_factor, pow_one] using quotient_diff_at_analytic_set Z (map_polynomial_to_complex (S (.frame a i))) hU hy
  have h_sum_eq_6 : ∀ U τ, Z.valid_local_branch U τ → ∀ y ∈ U,
      analytic_jacobian_extension (fun z => Z.boltzmann_factor (fun i => map_polynomial_to_complex (S (.frame 0 i))) 1 (z, τ z)) y =
        fun a => Z.boltzmann_factor (fun i => map_polynomial_to_complex (S (.frame a i))) 1 (y, τ y) := by
    intro U τ hU y hy
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [analytic_jacobian_extension]
    · simp only [analytic_jacobian_extension, Fin.cons_succ]
      funext i
      rw [fderiv_component_eq_component_fderiv (hdiff U τ hU y hy 0)]
      simp only [abelian_variety_data.boltzmann_factor, pow_one]
      exact h_intro_94 k K n ξ t Δ Z (D j) j (Y.x i) (S (.frame 0 i)) (S (.frame j.succ i)) morphism_evaluation_at_points (fun i'
          => hD i' j)
        (by rw [hS]; simp [hs, eval_extended_variable, derivation_extension_main_multivariable_approximation]) (by rw [hS]; simp [hs, eval_extended_variable,
            derivation_extension_main_multivariable_approximation]) U τ hU y hy
  have htan : ∀ p ∈ Z.matrix_factorization_consequence, ∀ a, C.busemann_retraction_structure (fun i => w p (.frame 0 i)) fun i => w p (.frame a i)
      := by
    intro p hp a m
    refine Fin.cases ?_ (fun j => ?_) a
    · obtain ⟨e, he⟩ := C.homogeneous m
      rw [euler_homogeneous_polynomial he, (existence_special_eigenvector p hp).2 m, mul_zero]
    · obtain ⟨U, τ, hU, hpU, hτ⟩ := threshold_bound_3 p hp
      have hχ : DifferentiableAt ℂ (fun z => Z.boltzmann_factor (fun i => map_polynomial_to_complex (S (.frame 0 i))) 1 (z,
          τ z)) p.1 :=
        differentiableAt_pi.2 (hdiff U τ hU p.1 hpU 0)
      have h_homogeneous_in_set : ∀ᶠ z in 𝓝 p.1,
          eval (Z.boltzmann_factor (fun i => map_polynomial_to_complex (S (.frame 0 i))) 1 (z, τ z)) (C.eqn m) = 0 := by
        filter_upwards [hU.1.mem_nhds hpU] with z hz
        rw [h_ratio_in_oval]
        exact (existence_special_eigenvector _ (hU.2.2 z hz)).2 m
      have h1 := fderiv_zero_on_vanishing_composition (C.eqn m) hχ h_homogeneous_in_set (pigeonhole_large_coordinate j)
      have h2 := congrFun (h_sum_eq_6 U τ hU p.1 hpU) j.succ
      simp only [analytic_jacobian_extension, Fin.cons_succ] at h2
      rw [h2, hτ, h_ratio_in_oval, h_ratio_in_oval] at h1
      exact h1
  refine ⟨t, Δ, Z, ⟨1, fun a i => map_polynomial_to_complex (S (.frame a i)), fun i α => algebraMap k ℂ (l 0 i α),
      ?_, ?_, ?_, ?_⟩,
    ⟨morphism_evaluation_at_points, rfl, fun i => ⟨S (.frame 0 i), rfl, by rw [hS]; simp [hs, eval_extended_variable, derivation_extension_main_multivariable_approximation]⟩⟩, ?_⟩
  · rw [h_exists_polynomial, map_polynomial_to_complex, Polynomial.map_C, ← morphism_evaluation_at_points.1, pow_one]
  · intro p hp
    simp only [h_ratio_in_oval]
    refine ⟨existence_special_eigenvector p hp, htan p hp, linear_independent_from_nonvanishing h_weight_bound_8
      (c := fun i α => algebraMap k ℂ (l 0 i α)) (y := fun a => w p (.frame 0 a)) ?_⟩
    rw [h_lift_preserves_pair p hp 0]
    simpa using h_zeta p hp
  · intro U τ hU y hy
    exact h_sum_eq_6 U τ hU y hy
  · refine ⟨B', fun p hp => ?_⟩
    simp only [h_ratio_in_oval]
    rw [← sum_cons_one_add]
    exact hB' _ _ _ _ (by simp) (h_lift_preserves_pair p hp) fun a α => hB a α p hp
  · intro p hp
    simp only [cone_comparison_data.evaluation_2, h_ratio_in_oval]
    exact h_aeval_ne_zero_2 p hp

end frame_polynomial_evaluation

open frame_polynomial_evaluation in
theorem main_theorem_nonvanishing_cone_solution : main_implication_chain_e :=
  fun h_weight_bound_8 dyn_data h_analytic_solution h_intro_94 homog_poly_span_dim => opaque_main_theorem h_weight_bound_8 dyn_data h_analytic_solution h_intro_94 homog_poly_span_dim

end bounded_height_framework_2.main_multivariable_approximation
