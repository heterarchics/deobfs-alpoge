module
public import Proofs.interpolation_crossing
public import Proofs.matrix_subobject_bounds

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.symmetric_excess_distance

variable (Z : normalization_structure) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : valuation_data_entropy_decomposition_determinant_2 path_x.is_admissible_path_admissible_path_inner_product (Z.Δ ℓ)) (hp : additive_on_segments path_x.is_admissible_path_admissible_path_inner_product (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ]
include hℓ hp

theorem limit_norm_characterization {x : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (β : ℝ) : R.T.is_admissible_sub (R.upper_set x β) :=
  (R.limit_norm_characterization is_entropy_decomposition_determinant_3 (Z.model.relation_Q_J_Delta_prime_holds hℓ).f_prime_additive hp hx β).1

theorem shifted_matrix_bound (v : Matrix ρ κ ℤ) {x : κ → path_x pair_index_type_entropy_decomposition_determinant} (hx : ∀ i, (x i).is_admissible_path_admissible_path_inner_product) (b : κ → ℝ) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v (fun i => R.upper_set (x i) (b i)) ∈ R.T.C ρ ∧
      matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v (fun i => R.upper_set (x i) (b i)) ≤ R.T.o.pow ρ := by
  have hr := fun i => limit_norm_characterization Z hℓ R hp (hx i) (b i)
  refine ⟨?_, matrix_sub_le_pow v fun i => by simpa only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id] using (hr i).2.1⟩
  exact Finset.sup_induction (R.T.bot_mem' ρ) (fun _ h _ h' => (R.T.C ρ).supClosed h h')
    fun i _ => R.T.map_preserves _ _ (hr i).1

theorem integral_formula_for_J_symmetric_excess_distance [DecidableEq ρ] {s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ} (hs : s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product) :
    ∫ b, (R.T.rank_in_subset (R.T.base_sum_embedding (R.step_matrix_sub s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  have hΔ := Z.model.relation_Q_J_Delta_prime_holds hℓ
  have hB := R.integrability_and_integral_bounds is_entropy_decomposition_determinant_3 hΔ.f_prime_additive hp s hs
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ ξ, 0 < ξ → (s.scaling ξ).is_basis_x path_x.is_admissible_path_admissible_path_inner_product := fun ξ hξ =>
    ⟨fun i => is_entropy_decomposition_determinant_3.scale (hs.1 i) hξ, hs.2⟩
  have hm := fun r : ℝ => shifted_matrix_bound Z hℓ R hp s.v hs.1 fun i => r - s.β i
  apply le_antisymm
  ·
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone
      (fun n : ℕ => (hB.2 (n + 1) 1 (by positivity) one_pos).1) hB.1
      (.of_forall fun r n m hnm => sub_le_sub_right (monotone_ratio_on_positive (hm r).1 (hm r).2
        (Nat.cast_add_one_pos n) (Nat.cast_add_one_pos m) (by simpa)) _)
      (.of_forall fun r => ((ring_like_structure_on_relation.extreme_closure_properties (hm r).1 (hm r).2).2.2.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub_const _)) fun n =>
      linear_inequality_implies_le fun ξ hξ => (hB.2 _ ξ (by positivity) hξ).2.1.trans
        ((hΔ.le _ (eval2_homogeneous_scaling_compatible_embedding_lifting ξ hξ)).trans_eq (Z.model.scale s ξ hξ hs))
  ·
    obtain ⟨C, hC⟩ := cost_function_bounded_above s.v
    refine linear_inequality_implies_le (C := C / Real.log ℓ) fun ξ hξ => ?_
    have h := entropy_delta_bound Z hℓ (eval2_homogeneous_scaling_compatible_embedding_lifting ξ hξ) hC
    rw [Z.model.scale s ξ hξ hs, ← le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))] at h
    linarith [(hB.2 1 ξ one_pos hξ).2.2]

variable (v : Matrix ρ κ ℤ) {x : κ → path_x pair_index_type_entropy_decomposition_determinant} (hx : ∀ i, (x i).is_admissible_path_admissible_path_inner_product) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
def continuous_composed_function (t : ℝ) : ℝ := R.T.rank_in_subset (R.T.base_sum_embedding (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => R.upper_set (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def discrete_step_function (t : ℝ) : ℝ := finite_strict_complete_distance.is_pow_of_succ (M := Z.M) (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image (matrix_map_int_to_ring ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem antitone_symmetric_excess_distance_2 : Antitone (continuous_composed_function Z R v x b) := fun t t' h => by
  have m := fun t : ℝ => shifted_matrix_bound Z hℓ R hp v hx fun i => t + b i
  exact monotone_normalized_measure (m t').1 (m t).1 (m t).2 (monotone_matrix_sub v fun i =>
    R.limit_antitone_in_beta is_entropy_decomposition_determinant_3 (Z.model.relation_Q_J_Delta_prime_holds hℓ).f_prime_additive hp (hx i) (by linarith))

omit hℓ hp hx in
theorem antitone_matrix_rank_step_function : Antitone (discrete_step_function Z v x b) := fun t t' h =>
  finite_strict_complete_distance.rank_monotone_in_naturals (monotone_matrix_sub _ fun i => (Z.F (x i)).anti (by linarith))

theorem drop_bound_symmetric_excess_distance_2 {ε : ℝ} (hε : 0 < ε) : continuous_composed_function Z R v x b (-ε) - continuous_composed_function Z R v x b 0 ≤
    ∑ i, (gaussian_tail_probability_entropy_decomposition_determinant (x i).norm (b i - ε) - gaussian_tail_probability_entropy_decomposition_determinant (x i).norm (b i)) := by
  have hr := fun i t => R.limit_norm_characterization is_entropy_decomposition_determinant_3 (Z.model.relation_Q_J_Delta_prime_holds hℓ).f_prime_additive hp (hx i) t
  refine (integer_matrix_length_difference v (fun i => (hr i _).1) (fun i => (hr i _).1) fun i =>
    R.limit_antitone_in_beta is_entropy_decomposition_determinant_3 (Z.model.relation_Q_J_Delta_prime_holds hℓ).f_prime_additive hp (hx i) (by linarith)).trans_eq
      (Finset.sum_congr rfl fun i _ => ?_)
  rw [(hr i _).2, (hr i _).2, neg_add_eq_sub, zero_add]

omit hℓ hp in
theorem drop_bound_symmetric_excess_distance_3 {ε : ℝ} (hε : 0 < ε) : discrete_step_function Z v x b (-ε) - discrete_step_function Z v x b 0 ≤
    ∑ i, (gaussian_tail_probability_entropy_decomposition_determinant (x i).norm (b i - ε) - gaussian_tail_probability_entropy_decomposition_determinant (x i).norm (b i)) := by
  refine (length_difference_bound (M := Z.M) (matrix_map_int_to_ring ℚ v) fun i => (Z.F (x i)).anti (by linarith)).trans_eq
    (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Z.rep.step_norm_identity is_entropy_decomposition_determinant_3 Z.model (hx i), neg_add_eq_sub, zero_add]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def step_indicator_diff_orthogonal_pair_lattice_steps (δ : ℝ) : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => path_x.zero_2, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem truncated_object_has_property (δ : ℝ) : (step_indicator_diff_orthogonal_pair_lattice_steps v x b δ).is_basis_x path_x.is_admissible_path_admissible_path_inner_product :=
  ⟨fun | .inl i => hx i | .inr _ => is_entropy_decomposition_determinant_3.zero,
    fun j => ⟨.inr j, fun j' => by simp [step_indicator_diff_orthogonal_pair_lattice_steps, Matrix.one_apply]⟩⟩

theorem counting_function_truncated (δ t : ℝ) : R.T.rank_in_subset (R.T.base_sum_embedding (R.step_matrix_sub (step_indicator_diff_orthogonal_pair_lattice_steps v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else continuous_composed_function Z R v x b t := by
  simp only [valuation_data_entropy_decomposition_determinant_2.step_matrix_sub, step_indicator_diff_orthogonal_pair_lattice_steps]
  rw [from_cols_sub_decomposition (V := R.upper_set path_x.zero_2 (t - δ)) v fun _ => rfl,
    R.shift_zero_or_bottom is_entropy_decomposition_determinant_3 (Z.model.relation_Q_J_Delta_prime_holds hℓ).f_prime_additive hp]
  by_cases h : t ≤ δ
  · simp [h, sup_eq_right.2 (shifted_matrix_bound Z hℓ R hp v hx _).2, normalized_measure_of_full_pow]
  · simp [h, show ¬t - δ ≤ 0 by linarith]
    rfl

omit hℓ hp hx in
theorem truncated_formula (δ t : ℝ) : counting_function_with_offset (step_indicator_diff_orthogonal_pair_lattice_steps v x b δ).v (fun i => Z.F ((step_indicator_diff_orthogonal_pair_lattice_steps v x b δ).x i)) (step_indicator_diff_orthogonal_pair_lattice_steps v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else discrete_step_function Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  simp only [counting_function_with_offset, weighted_sup_submodule_matrix_identity, step_indicator_diff_orthogonal_pair_lattice_steps, matrix_map_int_to_ring, Matrix.fromCols_map,
    Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [from_cols_sub_decomposition (V := (Z.F path_x.zero_2).step (t - δ)) _ fun _ => rfl, Z.rep.zero,
    step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  by_cases h : t ≤ δ
  · simp [h, finite_strict_complete_distance.rank_top_formula, Z.rep.mass]
  · simp [h, show ¬t - δ ≤ 0 by linarith]
    rfl

theorem integral_continuous_equals_step_composite {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, continuous_composed_function Z R v x b r = ∫ r in s..t, discrete_step_function Z v x b r := by
  have boolean_component_weight := truncated_object_has_property v hx b
  refine antitone_integral_equality_via_shift (m := Fintype.card ρ)
    (e := fun r => if r < 0 then (Fintype.card ρ : ℝ) else 0)
    (antitone_symmetric_excess_distance_2 Z hℓ R hp v hx b) (antitone_matrix_rank_step_function Z v b)
    (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h <;>
    simp only [← counting_function_truncated Z hℓ R hp v hx b, ← truncated_formula Z v b]
  · exact (R.integrability_and_integral_bounds is_entropy_decomposition_determinant_3 (Z.model.relation_Q_J_Delta_prime_holds hℓ).f_prime_additive hp _ (boolean_component_weight δ)).1
  · exact integrable_of Z.rep.mass (boolean_component_weight δ).2 _ _
  · rw [integral_formula_for_J_symmetric_excess_distance Z hℓ R hp (boolean_component_weight δ), ← Z.rep.deg _ (boolean_component_weight δ), integrated_step_function]
    simp only [Finite.of_fintype, ↓reduceDIte, counting_function_with_offset]
    convert rfl
end Cut

theorem continuous_equals_step_composite_at_zero : continuous_composed_function Z R v x b 0 = discrete_step_function Z v x b 0 := by
  classical
  have hu : Tendsto (fun ε => ∑ i, (gaussian_tail_probability_entropy_decomposition_determinant (x i).norm (b i - ε) - gaussian_tail_probability_entropy_decomposition_determinant (x i).norm (b i)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      (right_limit_of (x i).norm (b i)).sub_const (gaussian_tail_probability_entropy_decomposition_determinant (x i).norm (b i))
  have hf := antitone_symmetric_excess_distance_2 Z hℓ R hp v hx b
  have hg := antitone_matrix_rank_step_function Z v (x := x) b
  exact le_antisymm (antitone_zero_value_inequality hf hg (integral_continuous_equals_step_composite Z hℓ R hp v hx b) hu
      fun _ => drop_bound_symmetric_excess_distance_3 Z v hx b)
    (antitone_zero_value_inequality hg hf (fun h => (integral_continuous_equals_step_composite Z hℓ R hp v hx b h).symm) hu
      fun _ => drop_bound_symmetric_excess_distance_2 Z hℓ R hp v hx b)

end entropy_decomposition_determinant.symmetric_excess_distance
