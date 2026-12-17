module
public import Proofs.module_map_teichmuller
public import Proofs.weight_majorant_approximation
import Proofs.two_generator_span_complement
import Proofs.weighted_energy_bound
import Proofs.finite_sum_identities

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime]

theorem zeta_modular_properties.matroid_distance_bounds {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} {ζ : cost_structure p m → M.F} (h : zeta_modular_properties m κ ζ) (g : transfer_structure_congruence p m) :
    norm_from_origin (limit_under_at_top_construction p (three_point_finset p) (one_point_case_split_module_map_teichmuller (ζ (.span _ {probabilistic_independence_bounds.step_update g 0})) (ζ (span_two_element_submodule g 1)) (ζ (.span _ {probabilistic_independence_bounds.step_update g 1})))) ^ 2 ≤
      (8 * m + 5) * κ ∧
    norm_from_origin (limit_under_at_top_construction p (three_point_finset p) (one_point_case_split_module_map_teichmuller (ζ (span_two_element_submodule g 0)) (ζ (.span _ {probabilistic_independence_bounds.step_update g 0 + probabilistic_independence_bounds.step_update g 1})) (ζ (.span _ {probabilistic_independence_bounds.step_update g 1})))) ^ 2 ≤
      (8 * m + 5) * κ ∧
    ∀ s, norm_from_origin (ζ (.span _ {probabilistic_independence_bounds.step_update g 0, probabilistic_independence_bounds.step_update g 1}) ⊞₂ ζ (span_two_element_submodule g s)) ^ 2 = (8 * m + 5) * κ :=
  ⟨norm_interpolation_bounds.quadratic_form_bound_case1 g h, norm_interpolation_bounds.quadratic_form_bound_case2 g h, norm_interpolation_bounds.zeta_sum_squared_bound g h⟩

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : zeta_function_structure D) {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ support_interval p)
include hU hI

theorem zeta_function_structure.sieve_step_modular {X Y : product_finite_type → ZMod (p ^ (m + 1))} (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 X Y)) (s : ZMod p) :
    let x := S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1)
    let y := S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) m
    let h := limit_under_at_top_construction p (three_point_finset p) (def_a x y X Y)
    let h' := limit_under_at_top_construction p (three_point_finset p) (def_b x y X Y)
    ∀ ξ, ξ = h ∨ ξ = h' ∨ ξ = katet_metric_space.mid h h' →
      (8 * m + 5) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) ≤ inner_product_form (matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.ef ξ (onepoint_embedding_zmodp_to_k p s)) (def_c x y X Y s) := by
  intro x y h h' ξ hξ
  refine norm_interpolation_bounds.main_inequality_bound_measure_interpolation_bounds hE S s hU hI fun η l par sub => ?_
  obtain ⟨first, second⟩ := norm_interpolation_bounds.monotone_norm_bound S hE ((integrable_charfunc (sub.trans hI)).smul _) (integrable_indicator_set hU.measurableSet hI)
    (norm_interpolation_bounds.scaled_indicator_bound sub)
  rw [← (norm_interpolation_bounds.approximation_distance_bound_measure_interpolation_bounds_2 hE S par (sub.trans hI)).1] at second
  rcases hξ with rfl | rfl | rfl
  exacts [first, second, norm_interpolation_bounds.midpoint_inner_product_bound first second]

omit hU hI in
private theorem zeta_function_structure.sieve_span_single_element {γ : ℝ → ℝ≥0} (hγ : approximation_transfer_3 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {a : finsupp_zmod_p_pow p m} (ha : is_initial_value a) :
    S.shifted_embedding_minus γ lam ι (.span _ {a}) = S.G γ (m + 1) (m + 1) (teichmuller_rep_eval ι a) := by
  rw [← succ_eq_span_singleton_module_map_teichmuller_2, S.fg_s_implies_s_eq (component_is_fg _ _), S.lift_of_component hγ ha le_rfl]

omit hU hI in
private theorem zeta_function_structure.sieve_pair_decomposition {γ : ℝ → ℝ≥0} (hγ : approximation_transfer_3 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p m) {j : ℕ}
    (hj : j ≤ m + 1) : S.shifted_embedding_minus γ lam ι (const_map_witt_vector_valuation_filtration_2 g ![m + 1, j]) =
      S.G γ (m + 1) (m + 1) (teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 0)) ⊞₂ S.G γ (m + 1) j (teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 1)) := by
  rw [S.fg_s_implies_s_eq (is_fg_module_map_teichmuller_2 _ _), S.lift_agrees_with_construction hγ (Fin.forall_fin_two.2 ⟨le_rfl, hj⟩), zeta_function_structure.g_function_construction, sum_fin_two]
  rfl

omit hU hI in
private theorem zeta_function_structure.sieve_linear_combination {γ : ℝ → ℝ≥0} (hγ : approximation_transfer_3 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p m)
    (s : ZMod (p ^ (m + 1))) :
    S.shifted_embedding_minus γ lam ι (span_two_element_submodule g s) = S.G γ (m + 1) (m + 1) (fun ω => teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 0) ω + s * teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 1) ω) ⊞₂
      S.G γ (m + 1) m (teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 1)) ∧
    S.shifted_embedding_minus γ lam ι (.span _ {probabilistic_independence_bounds.step_update g 0 + s • probabilistic_independence_bounds.step_update g 1}) =
      S.G γ (m + 1) (m + 1) fun ω => teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 0) ω + s * teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 1) ω := by
  obtain ⟨g', e₀, e, diag⟩ := exists_row_operation g s
  have form : teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 0 + s • probabilistic_independence_bounds.step_update g 1) = fun ω => teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 0) ω + s * teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 1) ω := by
    rw [teichmuller_rep_eval, eval_poly_add_gl2_transform_polynomials, eval_smul_probabilistic_independence_bounds_2]
  exact ⟨by rw [diag, S.sieve_pair_decomposition hγ lam ι g' m.le_succ, e₀, e 1 one_ne_zero, form],
    by rw [S.sieve_span_single_element hγ lam ι ⟨g', e₀⟩, form]⟩

theorem zeta_function_structure.pair_def {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam) (g : transfer_structure_congruence p m) :
    let ζ := S.shifted_embedding_minus (m := m) (indicator_nnreal_module_map_teichmuller U) lam ι
    limit_under_at_top_construction p (three_point_finset p) (one_point_case_split_module_map_teichmuller (ζ (.span _ {probabilistic_independence_bounds.step_update g 0})) (ζ (span_two_element_submodule g 1)) (ζ (.span _ {probabilistic_independence_bounds.step_update g 1}))) =
      limit_under_at_top_construction p (three_point_finset p) (one_point_case_split_module_map_teichmuller (ζ (span_two_element_submodule g 0)) (ζ (.span _ {probabilistic_independence_bounds.step_update g 0 + probabilistic_independence_bounds.step_update g 1})) (ζ (.span _ {probabilistic_independence_bounds.step_update g 1}))) ∧
    ∀ s : ZMod p,
      limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller (ζ (.span _ {probabilistic_independence_bounds.step_update g 0})) (ζ (span_two_element_submodule g 1)) (ζ (.span _ {probabilistic_independence_bounds.step_update g 1}))) (onepoint_embedding_zmodp_to_k p s) =
        ζ (.span _ {probabilistic_independence_bounds.step_update g 0, probabilistic_independence_bounds.step_update g 1}) ⊞₂ ζ (span_two_element_submodule g s.val) := by
  intro ζ
  obtain ⟨first, second, norm⟩ := (S.mass_instance_construction (m := m) (ι := ι) ok).matroid_distance_bounds g
  have hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 (teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 0)) (teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 1))) :=
    (coordinate_eval_is_measurable g 2).comp (equiv_preserves_independence_probabilistic_independence_bounds (finTwoArrowEquiv _))
  have test := S.sieve_step_modular hU hI hE
  have one := S.sieve_linear_combination ok.pf lam ι g 1
  have zero := (S.sieve_linear_combination ok.pf lam ι g 0).1
  simp only [one_mul, one_smul] at one
  simp only [zero_mul, add_zero] at zero
  have eA : one_point_case_split_module_map_teichmuller (ζ (.span _ {probabilistic_independence_bounds.step_update g 0})) (ζ (span_two_element_submodule g 1)) (ζ (.span _ {probabilistic_independence_bounds.step_update g 1})) =
      norm_interpolation_bounds.one_point_measure_def S (indicator_nnreal_module_map_teichmuller U) (teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 0)) (teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 1)) := by
    simp only [ζ, S.sieve_span_single_element ok.pf lam ι (unnamed_module_map_teichmuller g _), one.1, norm_interpolation_bounds.one_point_measure_def, def_a]
  have eB : one_point_case_split_module_map_teichmuller (ζ (span_two_element_submodule g 0)) (ζ (.span _ {probabilistic_independence_bounds.step_update g 0 + probabilistic_independence_bounds.step_update g 1})) (ζ (.span _ {probabilistic_independence_bounds.step_update g 1})) =
      norm_interpolation_bounds.choose_good_lift S (indicator_nnreal_module_map_teichmuller U) (teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 0)) (teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 1)) := by
    simp only [ζ, S.sieve_span_single_element ok.pf lam ι (unnamed_module_map_teichmuller g _), one.2, zero, norm_interpolation_bounds.choose_good_lift, def_b]
  have eval_at_point_derivation_wronskian_galois_invariance : ∀ s : ZMod p, ζ (.span _ {probabilistic_independence_bounds.step_update g 0, probabilistic_independence_bounds.step_update g 1}) ⊞₂ ζ (span_two_element_submodule g s.val) =
      norm_interpolation_bounds.fiber_measure_def S (indicator_nnreal_module_map_teichmuller U) (teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 0)) (teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 1)) s := fun s => by
    simp only [ζ, span_pair_eq, S.sieve_pair_decomposition ok.pf lam ι g le_rfl, (S.sieve_linear_combination ok.pf lam ι g _).1, norm_interpolation_bounds.fiber_measure_def, def_c]
  rw [eA] at first ⊢
  rw [eB] at second ⊢
  have fib : ∀ {ξ : linear_recurrence_and_polynomial_bounds p W.M} (s : ZMod p), norm_from_origin ξ ^ 2 ≤ (8 * m + 5) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) →
      (8 * m + 5) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) ≤
        inner_product_form (ξ.ef (onepoint_embedding_zmodp_to_k p s)) (norm_interpolation_bounds.fiber_measure_def S (indicator_nnreal_module_map_teichmuller U) (teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 0)) (teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 1)) s) →
      ξ.ef (onepoint_embedding_zmodp_to_k p s) = norm_interpolation_bounds.fiber_measure_def S (indicator_nnreal_module_map_teichmuller U) (teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 0)) (teichmuller_rep_eval ι (probabilistic_independence_bounds.step_update g 1)) s := fun s short le =>
    norm_interpolation_bounds.norm_eq_of_sandwich (by rwa [matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3, norm_interpolation_bounds.self_pairing_formula S hE ok.pf]) (by rwa [norm_interpolation_bounds.self_pairing_formula S hE ok.pf])
  refine ⟨norm_interpolation_bounds.midpoint_eq_of_norm_bound first second ?_, fun s => ?_⟩
  · rw [← matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 _ (onepoint_embedding_zmodp_to_k p (0 : ZMod p)),
      fib 0 (norm_interpolation_bounds.midpoint_norm_bound_measure_interpolation_bounds first second) (test 0 _ (.inr (.inr rfl))), norm_interpolation_bounds.self_pairing_formula S hE ok.pf]
  · rw [eval_at_point_derivation_wronskian_galois_invariance, ← eval_at_point_probabilistic_independence_bounds, fib s first (test s _ (.inl rfl))]

end entropy_decomposition_determinant.module_map_teichmuller
