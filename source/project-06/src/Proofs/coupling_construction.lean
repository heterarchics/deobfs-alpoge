module

public import Proofs.projection_atom_decomposition
public import Proofs.telescoping_integral_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K}

structure coupling_condition (n n' : M.F) (κ : ℝ≥0) (θ : ℝ) (R : ℕ) (c : matrix_step_filtration_foundations.pair_with_step_bound M) : Prop where
  H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n'
  range : c.R = R
  z : c.z = step_function_truncate R ((κ • n).is_unit_translation θ)
  mem_map_sub : ∀ S, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' S → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' S

theorem coupling_exists {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {κ : ℝ≥0} (hκ : κ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c, coupling_condition n n' κ θ R c := by
  obtain ⟨c, h₁, h₂, h₃⟩ := pairing_extension h (inv_ne_zero hκ) θ R
  exact ⟨c, h, h₁, by rwa [inv_inv] at h₂, h₃⟩

theorem p_power_coupling_exists (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) :
    coupling_condition n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (choose_valuation_data p h j θ ϱ) := by
  obtain ⟨h₁, h₂, h₃⟩ := (pairing_extension h (inverse_power_nonzero_probabilistic_independence_bounds_2 p j) θ (ϱ * p ^ j)).choose_spec
  exact ⟨h, h₁, h₂.trans (by rw [inv_inv]), h₃⟩

theorem map_commutes_with_coupling_construction (f : M.Sub Unit →o N.Sub Unit) (boolean_component_weight ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ) (n : M.F) :
    step_function_structure_entropy_decomposition_determinant.ball_map f boolean_component_weight ht (step_function_truncate R ((κ • n).is_unit_translation θ)) = step_function_truncate R ((κ • step_function_structure_entropy_decomposition_determinant.ball_map f boolean_component_weight ht n).is_unit_translation θ) := by
  rw [← step_function_structure_entropy_decomposition_determinant.projection_smul]
  exact congrArg (step_function_structure_entropy_decomposition_determinant.is_unit_modulation 1 0 one_pos) (step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_4 f boolean_component_weight ht R ((κ • n).is_unit_translation θ))

namespace coupling_condition
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : matrix_step_filtration_foundations.pair_with_step_bound M} (h : coupling_condition n n' κ θ R c)
include h
theorem step_bound_transfer {x} (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' x) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' x := fun a => h.mem_map_sub _ (hx a)

theorem eval_with_bound : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' c.z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' c.z' :=
  h.H_dominates_image.relation_symmetry_transfer c.H_dominates_image (h.step_bound_transfer h.H_dominates_image.mirror_point_n) (h.step_bound_transfer h.H_dominates_image.mirror_point_n_prime)

theorem relation_from_ordered_pair {u u'} (hu : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u') (h₁ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' n) (h₂ : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' n') :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' c.z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' c.z' :=
  have := h.H_dominates_image.relation_symmetry_transfer hu h₁ h₂
  hu.relation_symmetry_transfer c.H_dominates_image (h.step_bound_transfer this.1) (h.step_bound_transfer this.2)

theorem component_equality_from_relation {y} (hy : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair c.z y) (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' y) : c.z' = y := (c.H_dominates_image.relation_unique_step hy (h.step_bound_transfer hk)).symm

theorem step_trichotomy (hκ : κ ≠ 0) (a : ℝ) : c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, step_function_truncate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hκ _ _⟩), .inr (.inl rfl)]

theorem tree_dist_le_step_dist (hM : M.top_val = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.is_unit_dilation ϱ) + 2 / κ ∧ dist (κ⁻¹ • c.z') n' ≤ dist n (n.is_unit_dilation ϱ) + 2 / κ := by
  have hM' : top_val (M.Sub Unit) = 1 := hM
  have e : dist (κ⁻¹ • c.z') n' = dist (κ⁻¹ • c.z) n := by
    refine step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.lift_dist_eq_dist (dist_zero_scalar_mul c.H_dominates_image _) h.H_dominates_image ((h.H_dominates_image.step_decomposition_iff _).2 ?_) fun a => ?_
    · exact sieve_parameter_conditions.smul ((h.H_dominates_image.step_decomposition_iff _).1 h.eval_with_bound.2) _
    · exact (h.step_bound_transfer h.H_dominates_image.mirror_point_n a).smul _
  rw [e, and_self]
  have h₁ : dist c.z (((κ • n).is_unit_translation θ).is_unit_dilation R) ≤ 1 := by
    simpa only [h.z, step_function_truncate, hM', Real.sqrt_one, mul_one, dist_comm] using
      step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := 0) one_pos (((κ • n).is_unit_translation θ).is_unit_dilation R)
  have h₂ : dist (((κ • n).is_unit_translation θ).is_unit_dilation R) ((κ • n).is_unit_dilation R) ≤ 1 := by
    refine ((step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz _).dist_le_mul _ _).trans ?_
    rwa [step_function_structure_entropy_decomposition_determinant.dist_translate_eq_abs_orthogonal_pair_lattice_steps_2 hM', NNReal.coe_one, one_mul]
  have h₃ : dist ((κ • n).is_unit_dilation R) (κ • n) = κ * dist n (n.is_unit_dilation ϱ) := by
    rw [hR, step_function_structure_entropy_decomposition_determinant.smul_commute_orthogonal_pair_lattice_steps_2 hκ, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, dist_comm]
  have h₄ := dist_triangle4 c.z (((κ • n).is_unit_translation θ).is_unit_dilation R) ((κ • n).is_unit_dilation R) (κ • n)
  have hκ' : (0 : ℝ) < κ := by positivity
  calc dist (κ⁻¹ • c.z) n = dist (κ⁻¹ • c.z) (κ⁻¹ • κ • n) := by rw [← mul_smul, inv_mul_cancel₀ hκ, one_smul]
    _ = dist c.z (κ • n) / κ := by rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_inv, inv_mul_eq_div]
    _ ≤ (κ * dist n (n.is_unit_dilation ϱ) + 2) / κ := by gcongr; linarith
    _ = _ := by field_simp
end coupling_condition

section section_name_19
variable (e : matrix_step_filtration_foundations.pair_with_step_bound M) {x : ℤ → M.F} {R : ℕ}

private theorem exists_compatible_element_probabilistic_independence_bounds (hx : ∀ m, is_step_function_matrix_step_filtration_foundations (x m) R) : ∃ y : M.F, is_step_function_matrix_step_filtration_foundations y R ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' y ∧
    ∀ m t, y.step t ⊓ meet_step_sub e m = (x m).step t ⊓ meet_step_sub e m := by
  have int : ∀ a : ℝ, ((scaled_lambda_ceil e).sup fun m => (x m).step a ⊓ meet_step_sub e m) =
      (scaled_lambda_ceil e).sup fun m => (x m).step (⌈a⌉ : ℤ) ⊓ meet_step_sub e m := fun a => by simp only [← (hx _).1 a]
  have low : ((scaled_lambda_ceil e).sup fun m => (x m).step (-R) ⊓ meet_step_sub e m) = ⊤ := by
    simp only [(hx _).2.1, top_inf_eq]
    exact atoms_cover_top e
  have high : ((scaled_lambda_ceil e).sup fun m => (x m).step (R + 1) ⊓ meet_step_sub e m) = ⊥ := by simp [(hx _).2.2]
  have to_module_map : step_function_props fun a : ℝ => (scaled_lambda_ceil e).sup fun m => (x m).step a ⊓ meet_step_sub e m := by
    refine .bounded_monotone_is_lipschitz (fun a b h => Finset.sup_mono_fun fun m _ => inf_le_inf_right _ ((x m).anti h))
      (fun a => ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩) ⟨-R, low⟩ ⟨R + 1, high⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    rw [int s, int a, this]
  refine ⟨to_module_map.to_module_map, ⟨int, low, high⟩, fun a => ?_, fun m t => ?_⟩
  · rw [step_function_props.smul_step_commutes]
    exact sup_is_supported _ fun m => inf_le_right
  rw [step_function_props.smul_step_commutes, meet_atom_isolate _ fun m => inf_le_right]
  split_ifs with hm
  · rfl
  · rw [atom_outside_support_is_bot hm, inf_bot_eq]

theorem exists_glued_object (cs : ℤ → matrix_step_filtration_foundations.pair_with_step_bound M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (cs m).z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (cs m).z') : ∃ c, compatible_triple e c cs := by
  obtain ⟨y, int, span_decomposition_modular, hy⟩ := exists_compatible_element_probabilistic_independence_bounds e fun m => (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', hy'⟩ := exists_compatible_element_probabilistic_independence_bounds e fun m => (cs m).pair_snd_has_int_bound.mono (hR m)
  refine ⟨⟨y, y', R, step_function_structure_entropy_decomposition_determinant.relation_of_step_inf_bot (fun a b hab => ?_) ?_, int⟩, ⟨span_decomposition_modular, ky'⟩, fun m t => ⟨hy m t, hy' m t⟩⟩
  · refine supported_element_uniqueness (e.H_dominates_image.equiv_congruent_sup_inf (span_decomposition_modular a) (ky' b)).2 (step_function_structure_entropy_decomposition_determinant.step_function_congruent_at_bottom _ _) fun m _ => ?_
    rw [inf_inf_distrib_right, hy, hy', ← inf_inf_distrib_right, (cs m).H_dominates_image.inf_step_distrib hab]
  · have mean : ∀ {u : M.F}, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' u → u.step_mean = ∑ m ∈ scaled_lambda_ceil e, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (meet_step_sub e m)) u := fun hu => by
      simpa [step_function_structure_entropy_decomposition_determinant.step_fun_top_equals_const_one, step_function_structure_entropy_decomposition_determinant.pairing_const_left] using evaluation_decomposition_probabilistic_independence_bounds e.H_dominates_image.orthogonal_pair_congruent_at_top hu
    rw [mean span_decomposition_modular, mean ky', ← Finset.sum_add_distrib]
    refine (Finset.sum_eq_zero fun m _ => ?_).ge
    have swap := (cs m).H_dominates_image.relation_symmetry_transfer e.H_dominates_image (hk m).1 (hk m).2
    rw [evaluation_agrees_on_meets (hy m), evaluation_agrees_on_meets (hy' m)]
    exact atom_preserves_relation (cs m).H_dominates_image swap.1 swap.2 m
end section_name_19

def shift_by_integer_probabilistic_independence_bounds (c : matrix_step_filtration_foundations.pair_with_step_bound M) (k : ℤ) : matrix_step_filtration_foundations.pair_with_step_bound M :=
  ⟨c.z.is_unit_translation k, c.z'.is_unit_translation (-k), c.R + k.natAbs, c.H_dominates_image.is_unit_translation k, c.int.is_unit_translation k⟩

theorem shift_preserves_relation_probabilistic_independence_bounds {c : matrix_step_filtration_foundations.pair_with_step_bound M} {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' c.z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' c.z') (k : ℤ) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (shift_by_integer_probabilistic_independence_bounds c k).z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (shift_by_integer_probabilistic_independence_bounds c k).z' :=
  ⟨fun _ => h.1 _, fun _ => h.2 _⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
