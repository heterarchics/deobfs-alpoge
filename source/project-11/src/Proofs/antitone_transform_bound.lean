module

public import Proofs.symmetric_excess_invariance
public import Proofs.matrix_span_bounds

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.symmetric_excess_distance

variable (Z : normalization_structure) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : valuation_data_entropy_decomposition_determinant_2 path_x.is_admissible_path_admissible_path_inner_product (Z.Δ ℓ)) (hp : additive_on_segments path_x.is_admissible_path_admissible_path_inner_product (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ]
include hℓ hp

theorem transform_holds {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (β : ℝ) : R.T.is_admissible_sub (R.upper_set x β) :=
  (R.transform_holds is_closed_entropy_decomposition_determinant_3 (Z.model.limit_of_primewise_limit.f_is_additive ℓ hℓ) hp hx β).1

theorem matrix_transform_bounded_in_cone (v : Matrix ρ κ ℤ) {x : κ → path_x pair_index_type_entropy_decomposition_determinant} (hx : ∀ i, (x i).is_admissible_path_admissible_path_inner_product) (b : κ → ℝ) :
    matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v (fun i => R.upper_set (x i) (b i)) ∈ R.T.C ρ ∧
      matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v (fun i => R.upper_set (x i) (b i)) ≤ R.T.o.pow ρ :=
  ⟨ring_like_structure_on_relation.matrix_sub_cone_member_in_cone v fun i => (transform_holds Z hℓ R hp (hx i) _).1,
    matrix_span_le_pow v fun i => (transform_holds Z hℓ R hp (hx i) _).2.1.trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id _).le⟩

theorem integral_of_convex_function_equals_ZJ [DecidableEq ρ] {s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ} (hs : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product) :
    ∫ b, (R.T.rank_in_subset (R.T.saturation_2 (R.step_matrix_sub s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  obtain ⟨int, liouville_type_bound⟩ := R.integral_bounds_for_witt_vector_function is_closed_entropy_decomposition_determinant_3 (Z.model.limit_of_primewise_limit.f_is_additive ℓ hℓ) hp s hs
  have valid : ∀ {ξ : ℝ}, 0 < ξ → (s.loc_scale ξ).is_basis_x path_x.is_admissible_path_admissible_path_inner_product :=
    fun hξ => ⟨fun i => is_closed_entropy_decomposition_determinant_3.scale (hs.1 i) hξ, hs.2⟩
  refine le_antisymm ?_ ?_
  ·
    have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => n.cast_add_one_pos
    have mem := fun b => matrix_transform_bounded_in_cone Z hℓ R hp s.v hs.1 fun i => b - s.β i
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone (fun n : ℕ => (liouville_type_bound _ 1 (pos n) one_pos).1) int
      (.of_forall fun b n n' h => ?_) (.of_forall fun b => ?_)) fun n => linear_inequality_implies_coefficient_ordering fun ξ hξ =>
        (liouville_type_bound _ ξ (pos n) hξ).2.1.trans ((Z.model.limit_of_primewise_limit.le ℓ hℓ _ (valid hξ)).trans (Z.model.scale s ξ hξ hs).le)
    · exact sub_le_sub_right (div_monotone_on_positive (mem b).1 (mem b).2 (pos n) (pos n') (by simpa using h)) _
    · exact ((ring_like_structure_on_relation.projection_properties_shift_lift_convexity (mem b).1 (mem b).2).2.2.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).sub_const _
  ·
    obtain ⟨C, hC⟩ := matrix_log_det_bound s.v
    refine linear_inequality_implies_coefficient_ordering (C := C / Real.log ℓ) fun ξ hξ => le_trans ?_ (liouville_type_bound 1 ξ one_pos hξ).2.2
    rw [← Z.model.scale s ξ hξ hs, sub_le_comm, le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))]
    exact log_bound_j_minus_delta Z hℓ (valid hξ) hC

variable (v : Matrix ρ κ ℤ) {x : κ → path_x pair_index_type_entropy_decomposition_determinant} (hx : ∀ i, (x i).is_admissible_path_admissible_path_inner_product) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
def continuous_composed_function (t : ℝ) : ℝ := R.T.rank_in_subset (R.T.saturation_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => R.upper_set (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def discrete_step_function (t : ℝ) : ℝ := finite_strict_complete_distance.log_cubed_bound (M := Z.M) (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image (matrix_map_int_to_ring ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem continuous_function_is_antitone : Antitone (continuous_composed_function Z R v x b) := fun _ _ h =>
  monotone_symmetric_excess_distance (matrix_transform_bounded_in_cone Z hℓ R hp v hx _).1 (matrix_transform_bounded_in_cone Z hℓ R hp v hx _).1 (matrix_transform_bounded_in_cone Z hℓ R hp v hx _).2
    (matrix_span_monotone v fun i => R.rate_antitone is_closed_entropy_decomposition_determinant_3 (Z.model.limit_of_primewise_limit.f_is_additive ℓ hℓ) hp (hx i) (add_le_add h le_rfl))

omit hℓ hp hx in
theorem discrete_function_is_antitone : Antitone (discrete_step_function Z v x b) := fun _ _ h =>
  finite_strict_complete_distance.rank_mono_x (matrix_span_monotone _ fun i => (Z.F (x i)).anti (add_le_add h le_rfl))

theorem continuous_function_difference_bound {ε : ℝ} (hε : 0 < ε) : continuous_composed_function Z R v x b (-ε) - continuous_composed_function Z R v x b 0 ≤
    ∑ i, (gaussian_tail_probability_entropy_decomposition_determinant (x i).norm (b i - ε) - gaussian_tail_probability_entropy_decomposition_determinant (x i).norm (b i)) := by
  have hf := Z.model.limit_of_primewise_limit.f_is_additive ℓ hℓ
  refine (length_matrix_span_integer_bound v (fun i => transform_holds Z hℓ R hp (hx i) _) (fun i => transform_holds Z hℓ R hp (hx i) _)
    fun i => R.rate_antitone is_closed_entropy_decomposition_determinant_3 hf hp (hx i) (by linarith)).trans_eq ?_
  simp only [(R.transform_holds is_closed_entropy_decomposition_determinant_3 hf hp (hx _) _).2, zero_add, neg_add_eq_sub]

omit hℓ hp in
theorem discrete_function_difference_bound {ε : ℝ} (hε : 0 < ε) : discrete_step_function Z v x b (-ε) - discrete_step_function Z v x b 0 ≤
    ∑ i, (gaussian_tail_probability_entropy_decomposition_determinant (x i).norm (b i - ε) - gaussian_tail_probability_entropy_decomposition_determinant (x i).norm (b i)) := by
  refine (length_matrix_span_difference_bound _ fun i => (Z.F (x i)).anti (by linarith)).trans_eq ?_
  simp only [Z.rep.step_norm_identity is_closed_entropy_decomposition_determinant_3 Z.model (hx _), zero_add, neg_add_eq_sub]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def step_indicator_diff_orthogonal_pair_lattice_steps (δ : ℝ) : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => path_x.zero_2, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem extended_configuration_satisfies_property (δ : ℝ) : (step_indicator_diff_orthogonal_pair_lattice_steps v x b δ).is_basis_x path_x.is_admissible_path_admissible_path_inner_product :=
  ⟨by rintro (i | j); exacts [hx i, is_closed_entropy_decomposition_determinant_3.zero], fun j => ⟨.inr j, fun _ => Matrix.one_apply⟩⟩

theorem continuous_function_with_threshold (δ t : ℝ) : R.T.rank_in_subset (R.T.saturation_2 (R.step_matrix_sub (step_indicator_diff_orthogonal_pair_lattice_steps v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else continuous_composed_function Z R v x b t := by
  rw [valuation_data_entropy_decomposition_determinant_2.step_matrix_sub, step_indicator_diff_orthogonal_pair_lattice_steps, matrix_span_fromCols_decompose v fun _ => R.rate_of_zero_element is_closed_entropy_decomposition_determinant_3 (Z.model.limit_of_primewise_limit.f_is_additive ℓ hℓ) hp (t - δ)]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  split_ifs
  · rw [sup_eq_right.2 (matrix_transform_bounded_in_cone Z hℓ R hp v hx _).2, pow_eq_card]
  · rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_bot, sup_bot_eq, continuous_composed_function]

omit hℓ hp hx in
theorem discrete_function_with_threshold (δ t : ℝ) : counting_function_with_offset (step_indicator_diff_orthogonal_pair_lattice_steps v x b δ).v (fun i => Z.F ((step_indicator_diff_orthogonal_pair_lattice_steps v x b δ).x i)) (step_indicator_diff_orthogonal_pair_lattice_steps v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else discrete_step_function Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  have e : matrix_map_int_to_ring ℚ (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) = Matrix.fromCols (matrix_map_int_to_ring ℚ v) 1 := by
    rw [matrix_map_int_to_ring, Matrix.fromCols_map, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [counting_function_with_offset, matrix_sub_unit_commutes, step_indicator_diff_orthogonal_pair_lattice_steps, e, matrix_span_fromCols_decompose (V := (Z.F path_x.zero_2).step (t - δ)) _ fun _ => rfl,
    Z.rep.zero, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  congr 1
  split_ifs
  · rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_top, sup_top_eq, finite_strict_complete_distance.val_top_formula, Z.rep.mass, mul_one]
  · rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_unit_pow_bot, sup_bot_eq, discrete_step_function]

theorem integrals_of_continuous_and_discrete_equal {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, continuous_composed_function Z R v x b r = ∫ r in s..t, discrete_step_function Z v x b r := by
  refine integral_equality_from_truncated_equality (e := fun t => if t < 0 then (Fintype.card ρ : ℝ) else 0) (m := Fintype.card ρ)
    (continuous_function_is_antitone Z hℓ R hp v hx b) (discrete_function_is_antitone Z v b) (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h
  · simpa only [continuous_function_with_threshold Z hℓ R hp v hx] using
      (R.integral_bounds_for_witt_vector_function is_closed_entropy_decomposition_determinant_3 (Z.model.limit_of_primewise_limit.f_is_additive ℓ hℓ) hp _ (extended_configuration_satisfies_property v hx b δ)).1
  · simp only [← discrete_function_with_threshold]
    exact integrable_weighted_sum Z.rep.mass (extended_configuration_satisfies_property v hx b δ).2 _ _
  · simp only [← discrete_function_with_threshold, ← continuous_function_with_threshold Z hℓ R hp v hx]
    rw [integral_of_convex_function_equals_ZJ Z hℓ R hp (extended_configuration_satisfies_property v hx b δ), ← Z.rep.deg _ (extended_configuration_satisfies_property v hx b δ), integral_equiv_reindex, integrated_counting_function]
end Cut

theorem continuous_and_discrete_agree_at_zero : continuous_composed_function Z R v x b 0 = discrete_step_function Z v x b 0 := by
  classical
  have tail := tendsto_finsetSum Finset.univ fun i _ =>
    (right_continuity_of_opaque_function (x i).norm (b i)).sub_const (gaussian_tail_probability_entropy_decomposition_determinant (x i).norm (b i))
  simp only [sub_self, Finset.sum_const_zero] at tail
  exact le_antisymm
    (value_at_zero_inequality_from_integral_equality (continuous_function_is_antitone Z hℓ R hp v hx b) (discrete_function_is_antitone Z v b)
      (integrals_of_continuous_and_discrete_equal Z hℓ R hp v hx b) tail fun _ => discrete_function_difference_bound Z v hx b)
    (value_at_zero_inequality_from_integral_equality (discrete_function_is_antitone Z v b) (continuous_function_is_antitone Z hℓ R hp v hx b)
      (fun h => (integrals_of_continuous_and_discrete_equal Z hℓ R hp v hx b h).symm) tail fun _ => continuous_function_difference_bound Z hℓ R hp v hx b)

end entropy_decomposition_determinant.symmetric_excess_distance
