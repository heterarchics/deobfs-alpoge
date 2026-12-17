module

public import Proofs.covering_distance_bound
public import Proofs.shift_measure_integrability

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
open normed_smul_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem dist_truncation_invariant_submodule_filtration_floor_decomposition {L L' : Type*} [valued_complete_lattice L] [valued_complete_lattice L'] {x : step_function_structure_entropy_decomposition_determinant L} {y : step_function_structure_entropy_decomposition_determinant L'} (h : x.C_measure_equals = y.C_measure_equals) (A : ℝ≥0) :
    dist x (x.is_unit_dilation A) = dist y (y.is_unit_dilation A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, step_function_structure_entropy_decomposition_determinant.clamp_operator_dist_sq, step_function_structure_entropy_decomposition_determinant.clamp_operator_dist_sq, h]

theorem step_b_van_der_corput_inequality (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (R : ℕ) (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra)
    (hu : ∀ v ∈ T, ∀ a, ((z v).step a).map_algEndo u ≤ (z v).step a) (a : ℝ) (q : ℕ) :
    (((construct_structured_object_probabilistic_independence_bounds T z R).mk_step_function_data.step a).b q).map_algEndo u ≤ ((construct_structured_object_probabilistic_independence_bounds T z R).mk_step_function_data.step a).b q := by
  refine (step_preserves_subspace_bound _ u fun v b => ?_).2.1 _ q
  simp only [construct_structured_object_probabilistic_independence_bounds, step_function_truncate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  · exact le_top
  · exact hu _ (T.equivFin.symm v).2 _
  · exact sub_mem_iff_le.1 fun _ hx =>
      matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff.2 (funext fun i => by rw [matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff.1 hx]; exact map_zero _)
theorem step_b_van_der_corput_inequality_variant (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra)
    (hu : ∀ v ∈ T, ∀ a, ((z v).step a).map_algEndo u ≤ (z v).step a) (a : ℝ) (q : ℕ) :
    (((construct_twisted_object (chain_threshold_structure.iterated_frobenius K p) T z f).mk_step_function_data.step a).b q).map_algEndo u ≤ ((construct_twisted_object (chain_threshold_structure.iterated_frobenius K p) T z f).mk_step_function_data.step a).b q := by
  refine step_b_van_der_corput_inequality _ _ _ u (fun v frame_derivative_formula b => ?_) a q
  simp only [Finset.mem_image] at frame_derivative_formula
  obtain ⟨w, hw, rfl⟩ := frame_derivative_formula
  rw [chain_threshold_structure.up_down_id_one_point, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ((chain_threshold_structure.iterated_frobenius K p).q_positive f).ne']
  exact hu w hw _

theorem asymptotic_distance_bound_submodule_filtration_floor_decomposition (hM : M.top_val = 1) {α α' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair α α') (ϱ f : ℕ) (b : step_function_structure_matrix_step_filtration_foundations M) {t : ℝ≥0} (ht : t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ (e c : matrix_step_filtration_foundations.pair_with_step_bound M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra, (∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level e.z e.z' S → S.map_algEndo u ≤ S) →
        ∀ a q, ((b.step a).b q).map_algEndo u ≤ (b.step a).b q) →
      step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element e.z e.z' α → step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element e.z e.z' α' → compatible_triple e c (fun m => choose_valuation_data p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        dist (transcendental_extension_transcendental_valuation_approximation_2.proj_map_2 (t • b.martingale_from_chain (chain_threshold_structure.iterated_frobenius K p) f) j' (0 : K) (choose_valuation_data p h j' 0 ϱ))
          ((choose_valuation_data p h j' 0 ϱ).map_gen_x.to_module_map (transcendental_extension_transcendental_valuation_approximation_2.proj_map_2 (t • b.martingale_from_chain (chain_threshold_structure.iterated_frobenius K p) f) j (0 : K) c)) ≤ ε := by
  obtain ⟨A, hA⟩ := ((step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps (t • b.martingale_from_chain (chain_threshold_structure.iterated_frobenius K p) f)).eventually_le_const
    (show 0 < ε / 4 by positivity)).exists
  have hη : 0 < ε / (4 * (A + 1)) := by positivity
  have := b.fin.to_subtype
  have all := eventually_all.2 fun X : Set.range b.step =>
    eventually_small_distance (p := p) h ϱ f (X := X) (X.2.elim fun a ha => ha ▸ b.deg a) (pow_pos hη 2)
  filter_upwards [all] with j hj e c τ hτ hb h₁ h₂ hc
  have all' := eventually_all.2 fun X : Set.range b.step =>
    hj X e c τ hτ (fun u hu => X.2.elim fun a ha => ha ▸ hb u hu a) h₁ h₂ hc
  filter_upwards [all'] with j' hj'
  refine (triangle_inequality_with_truncation hM (η := (ε / (4 * (A + 1))) ^ 2) (fun a => ?_) A).trans ?_
  · have step : (t • b.martingale_from_chain (chain_threshold_structure.iterated_frobenius K p) f).step a = type_c.gen _ f (b.step (a / t)) (b.deg _) := step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ht _ a
    have := hj' ⟨_, a / t, rfl⟩
    rw [← step] at this
    exact this
  · rw [dist_truncation_invariant_submodule_filtration_floor_decomposition (transcendental_extension_transcendental_valuation_approximation_2.proj_map_norm_preserved ..),
      dist_truncation_invariant_submodule_filtration_floor_decomposition (x := finite_strict_complete_distance.submodule_morphism.to_module_map ..) ((step_function_structure_entropy_decomposition_determinant.map_measure_preserved ..).trans (transcendental_extension_transcendental_valuation_approximation_2.proj_map_norm_preserved ..)),
      Real.sqrt_sq hη.le]
    have : 2 * (A : ℝ) * (ε / (4 * (A + 1))) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    simp only [NNReal.coe_natCast]
    linarith
end entropy_decomposition_determinant.probabilistic_independence_bounds.submodule_filtration_floor_decomposition
