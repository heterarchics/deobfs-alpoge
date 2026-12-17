module

public import Proofs.truncated_counting_estimate
public import Proofs.joint_measure_shifts

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem dist_to_truncation_depends_only_on_norm {L L' : Type*} [valued_complete_lattice L] [valued_complete_lattice L'] {x : step_function_structure_entropy_decomposition_determinant L} {y : step_function_structure_entropy_decomposition_determinant L'}
    (h : x.measure_m_equals_opaque_constant = y.measure_m_equals_opaque_constant) (A : ℝ≥0) :
    dist x (x.is_rat_trunc A) = dist y (y.is_rat_trunc A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared, step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared, h]

theorem step_b_monotone_bound_on_finite_set (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (R : ℕ)
    (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (hu : ∀ v ∈ T, ∀ a, ((z v).step a).sub_map_by_endomorphism u ≤ (z v).step a) (a : ℝ)
    (q : ℕ) : (((construct_structured_object_probabilistic_independence_bounds T z R).prime_power_vanishing.step a).b q).sub_map_by_endomorphism u ≤ ((construct_structured_object_probabilistic_independence_bounds T z R).prime_power_vanishing.step a).b q := by
  refine (step_bound_matrix_step_filtration_foundations _ u fun v b => ?_).2.1 _ q
  simp only [construct_structured_object_probabilistic_independence_bounds, trunc_id_of_bounded, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  exacts [le_top, hu _ (T.equivFin.symm v).2 _, (matroid_structure_entropy_decomposition_determinant_4.Sub.gc_map_comap_algEndo u).l_bot.le]

theorem step_b_monotone_bound_on_finite_set_variant (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ)
    (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (hu : ∀ v ∈ T, ∀ a, ((z v).step a).sub_map_by_endomorphism u ≤ (z v).step a) (a : ℝ)
    (q : ℕ) : (((construct_twisted_object (chain_threshold_structure.main_conclusion_under_induction K p) T z f).prime_power_vanishing.step a).b q).sub_map_by_endomorphism u ≤
      ((construct_twisted_object (chain_threshold_structure.main_conclusion_under_induction K p) T z f).prime_power_vanishing.step a).b q := by
  classical
  refine step_b_monotone_bound_on_finite_set _ _ _ u (fun v boolean_component_weight b => ?_) a q
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 boolean_component_weight
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (chain_threshold_structure.q_positive _ f).ne', chain_threshold_structure.up_then_down_is_id]
  exact hu s hs _

theorem asymptotic_distance_bound_under_approximation (hM : M.lift_sum_formula = 1) {α α' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair α α') (ϱ f : ℕ) (b : step_function_structure_matrix_step_filtration_foundations M)
    {t : ℝ≥0} (ht : t ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (e c : matrix_step_filtration_foundations.pair_with_step_bound M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra, (∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S → S.sub_map_by_endomorphism u ≤ S) →
        ∀ a q, ((b.step a).b q).sub_map_by_endomorphism u ≤ (b.step a).b q) →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' α' →
      compatible_triple e c (fun m => choose_valuation_data p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        dist (martingale_type_via_monotone_linear_growth.proj_map_x (t • b.martingale_from_chain (chain_threshold_structure.main_conclusion_under_induction K p) f) j' (0 : K) (choose_valuation_data p h j' 0 ϱ))
          ((choose_valuation_data p h j' 0 ϱ).map_gen_x.to_module_map
            (martingale_type_via_monotone_linear_growth.proj_map_x (t • b.martingale_from_chain (chain_threshold_structure.main_conclusion_under_induction K p) f) j (0 : K) c)) ≤ ε := by
  set ξ := t • b.martingale_from_chain (chain_threshold_structure.main_conclusion_under_induction K p) f
  obtain ⟨A, hA⟩ := ((step_function_structure_entropy_decomposition_determinant.scale_tendsto_identity ξ).eventually
    (Metric.closedBall_mem_nhds ξ (show 0 < ε / 4 by positivity))).exists
  have hη : 0 < (ε / (4 * (A + 1))) ^ 2 := by positivity
  have := b.fin.to_subtype
  filter_upwards [Filter.eventually_all.2 fun B : Set.range b.step =>
    eventual_small_difference h ϱ f (X := B) (by obtain ⟨_, a, rfl⟩ := B; exact b.deg a) hη]
    with j hj e c τ hτ hu h₁ h₂ hc
  filter_upwards [Filter.eventually_all.2 fun B : Set.range b.step => hj B e c τ hτ
    (fun u hu' q => by obtain ⟨_, a, rfl⟩ := B; exact hu u hu' a q) h₁ h₂ hc] with j' hj'
  refine (triangle_inequality_with_steps hM (η := (ε / (4 * (A + 1))) ^ 2) (fun s => ?_) A).trans ?_
  · rw [martingale_type_via_monotone_linear_growth.proj_map_smul, martingale_type_via_monotone_linear_growth.proj_map_smul, finite_strict_complete_distance.chain_transfer_class.equivariant_map_smul, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ht]
    exact hj' ⟨_, s / t, rfl⟩
  rw [dist_to_truncation_depends_only_on_norm (martingale_type_via_monotone_linear_growth.proj_map_norm_preserved _ _ _ _) A, dist_to_truncation_depends_only_on_norm ((finite_strict_complete_distance.chain_transfer_class.determinant_preserves_first_component _ _).trans
    (martingale_type_via_monotone_linear_growth.proj_map_norm_preserved _ _ _ _)) A, Real.sqrt_sq (by positivity), dist_comm]
  have : 2 * (A : ℝ) * (ε / (4 * (A + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith [A.2]
  linarith [Metric.mem_closedBall.1 hA]

end entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
