module
public import Proofs.spectrum_truncation
public import Proofs.lift_decomposition
public import Proofs.lift_extension_structure
public import Proofs.zmod_reduction_lift
public import Proofs.measure_interpolation_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime]

theorem cone_truncation_composition {n j : ℕ} (hj : j ≤ n) (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    residual_map p j ∘ one_point_linear_combo E₁ E₂ v = one_point_linear_combo (residual_map p j ∘ E₁) (residual_map p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s =>
    funext ω
    simp only [Function.comp, one_point_linear_combo]
    rw [reduction_additive hj, reduction_multiplicative_probabilistic_independence_bounds hj]
    congr 2
    unfold residual_map
    rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)]

theorem cone_truncation_composition_alt {n j : ℕ} (E₁ E₂ : product_finite_type → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    residual_map p j ∘ one_point_swap_combo E₁ E₂ v = one_point_swap_combo (p := p) (residual_map p j ∘ E₁) (residual_map p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => rfl

theorem cone_measure_properties {η l : ℝ} (h_ball_bound_2 : shift_join η l ⊆ open_interval_one_to_p p) :
    Measurable ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) ∧ (∀ μ, ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) μ ≤ (lo η l).toNNReal) ∧
      ∀ μ ∉ open_interval_one_to_p p, ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) μ = 0 := by
  refine ⟨(measurable_const.indicator measurableSet_Ioo).const_smul _, fun μ => ?_, fun μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, interval_indicator_probabilistic_independence_bounds_3]
    by_cases h : μ ∈ shift_join η l
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · have : μ ∉ shift_join η l := fun h => hμ (h_ball_bound_2 h)
    simp [interval_indicator_probabilistic_independence_bounds_3, Set.indicator_of_notMem this]

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

theorem cone_step_function_decomposition {η l : ℝ} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h_ball_bound_2 : shift_join η l ⊆ open_interval_one_to_p p) (L : step_finite_decomposition D η l) {m : ℕ}
    (hm : m < n) (hE : uniform_random_variable (shifted_pair E₁ E₂)) (v : OnePoint (ZMod p)) :
    cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l)) (truncate_at_j m ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l)) E₁ E₂ v =
      (lo η l).toNNReal • approximation_step_frobenius_approximation_convergence (L.G (m + 1)) ((L.G m).up (m + 1)) (residual_map p (m + 1) ∘ E₁) (residual_map p (m + 1) ∘ E₂) v := by
  obtain ⟨hmeas, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, h_homogeneous_in_set⟩ := cone_measure_properties h_ball_bound_2
  have hU := (single_update_comb_eq (p := p) hE v).1
  have h1 : uniform_random_variable (one_point_linear_combo E₁ E₂ v) := uniform_random_variable.fst_2 hU
  have h2 : uniform_random_variable (one_point_swap_combo E₁ E₂ v) := uniform_random_variable.snd hU
  unfold cone_construction_cone_evaluation_decomposition_2 approximation_step_frobenius_approximation_convergence
  rw [cone_measurable_function_identity S hmeas ⟨_, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ hm h1, cone_measurable_function_identity S hmeas ⟨_, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ hm.le h2, restriction_of_vanishing_function h_homogeneous_in_set,
    S.g_homogeneous_in_gamma (property_of_transformed_function h_ball_bound_2) _ hm h1, S.g_homogeneous_in_gamma (property_of_transformed_function h_ball_bound_2) _ hm.le h2, smul_dist_add]
  congr 2
  · show S.Z (interval_indicator_probabilistic_independence_bounds_3 η l) (m + 1) (residual_map p (m + 1) ∘ one_point_linear_combo E₁ E₂ v) = _
    rw [cone_truncation_composition hm, S.link η l h h_ball_bound_2 L (m + 1) _ (by rw [← cone_truncation_composition hm]; exact lift_reduction_interpolation.zmod_reduction_preserves_property hm h1)]
  · show S.Z (interval_indicator_probabilistic_independence_bounds_3 η l) m (residual_map p m ∘ one_point_swap_combo E₁ E₂ v) = L.G m (residual_map p m ∘ one_point_swap_combo (residual_map p (m + 1) ∘ E₁) (residual_map p (m + 1) ∘ E₂) v)
    rw [S.link η l h h_ball_bound_2 L m _ (lift_reduction_interpolation.zmod_reduction_preserves_property hm.le h2)]
    congr 1
    induction v using OnePoint.rec with
    | infty => funext ω; exact (reduction_transitive_probabilistic_independence_bounds (Nat.le_succ m) hm _).symm
    | coe s => funext ω; exact (reduction_transitive_probabilistic_independence_bounds (Nat.le_succ m) hm _).symm

end additive_combinatorics_sieve.Cone
