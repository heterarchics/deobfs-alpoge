module

public import Proofs.bounded_measurable_functions
public import Proofs.mobius_one_point_embedding

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space full_equivalence_data combined_element_construction
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem bounded_measurable_function.mem_lp (γ : bounded_measurable_function (p := p)) {m : Measure ℝ} [IsFiniteMeasure m]
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : MemLp (fun μ => (γ.1 μ : ℝ)) 2 m := by
  obtain ⟨C, hC⟩ := γ.2.2
  have on : ∀ᵐ μ ∂m, μ ∈ Set.Ico (1 : ℝ) p := h
  exact .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C
    (on.mono fun μ hμ => by rw [Real.norm_eq_abs, NNReal.abs_eq]; exact hC ⟨μ, hμ, rfl⟩)

variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
theorem full_equivalence_data.all_four_evals_vanish.dist_squared_halved {X Y : full_equivalence_data a} (h : all_four_evals_vanish X Y) (s) :
    dist (X.half_sum_def s) (Y.half_sum_def s) ^ 2 = dist (X.f 0) (Y.f 0) ^ 2 / 2 := by
  simp only [dist_sq_expansion_normed_cone_structure, norm_squared_half_of_f_zero, h.inner_product_half_of]; ring

namespace hilbert_space_like_structure
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : full_equivalence_data a}
  (B : hilbert_space_like_structure X)
def bilinear_pair_def (γ γ' : bounded_measurable_function (p := p)) (s t : OnePoint (ZMod p)) : M.F :=
  (B.is_orthogonal_to_span_generalized γ).half_sum_def s ⊞₂ (B.is_orthogonal_to_span_generalized γ').half_sum_def t
variable {s t u : OnePoint (ZMod p)}
theorem evaluation_additive_pairwise_distance_and_global_maps (γ δ : bounded_measurable_function) (s) :
    (B.is_orthogonal_to_span_generalized (γ.add δ)).half_sum_def s = (B.is_orthogonal_to_span_generalized γ).half_sum_def s ⊞₂ (B.is_orthogonal_to_span_generalized δ).half_sum_def s :=
  (B.add γ δ (γ.add δ) fun _ => rfl).half_sum_def s
theorem smul_measure_commute (c : ℝ≥0) (γ : bounded_measurable_function) (s) : (B.is_orthogonal_to_span_generalized (γ.smul c)).half_sum_def s = c • (B.is_orthogonal_to_span_generalized γ).half_sum_def s :=
  ((B.smul c γ (γ.smul c) fun _ => rfl).half_sum_def s).trans (full_equivalence_data.smul_measure_commute c _ s)
theorem bilinear_pair_zero_right (γ : bounded_measurable_function) (s t) : B.bilinear_pair_def γ (.const 0) s t = (B.is_orthogonal_to_span_generalized γ).half_sum_def s := by
  simp only [bilinear_pair_def, (B.const_smul_eqv 0).half_sum_def t, full_equivalence_data.smul_measure_commute, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_zero_right]
theorem pairwise_distance_symm (γ γ' : bounded_measurable_function) (s t) : B.bilinear_pair_def γ' γ s t = B.bilinear_pair_def γ γ' t s := op_commutativity _ _
theorem bilinear_pair_smul (c : ℝ≥0) (γ γ' : bounded_measurable_function) (s t) :
    B.bilinear_pair_def (γ.smul c) (γ'.smul c) s t = c • B.bilinear_pair_def γ γ' s t := by
  simp only [bilinear_pair_def, smul_measure_commute, box_equivariant]
theorem bilinear_pair_add_left_right (h : s ≠ t) (γ γ' δ δ' : bounded_measurable_function) :
    B.bilinear_pair_def (γ.add δ) (γ'.add δ') s t = B.bilinear_pair_def γ γ' s t ⊞₂ B.bilinear_pair_def δ δ' s t := by
  have c := B.sub_right_in
  simp only [bilinear_pair_def, evaluation_additive_pairwise_distance_and_global_maps]
  exact valid_params_probabilistic_independence_bounds.parallelogram_law_multilinear_form_constructions ((B.is_orthogonal_to_span_generalized δ).distinct_index_orthogonality h) ((B.is_orthogonal_to_span_generalized δ').distinct_index_orthogonality h.symm) (triple_product_same_index_combined_element_construction (c γ δ) h)
    (triple_product_cross_index (c γ' δ) h) (triple_product_cross_index (c γ δ') h.symm) (triple_product_same_index_combined_element_construction (c γ' δ') h.symm)
    (triple_product_cross_index (c δ δ') h.symm)
private theorem barycenter_add_shift_identity (h : s ≠ t) (γ γ' δ' : bounded_measurable_function) :
    B.bilinear_pair_def γ γ' s t ⊞₂ ((B.is_orthogonal_to_span_generalized δ').half_sum_def s ⊞₂ (B.is_orthogonal_to_span_generalized γ').half_sum_def s) = (B.is_orthogonal_to_span_generalized (γ.add δ')).half_sum_def s := by
  have c := B.sub_right_in
  rw [evaluation_additive_pairwise_distance_and_global_maps, bilinear_pair_def]
  exact valid_params_probabilistic_independence_bounds.inverse_cotorsion_cancellation ((B.is_orthogonal_to_span_generalized γ').distinct_index_orthogonality h.symm) (triple_product_cross_index (c γ γ') h.symm)
    (triple_product_cross_index (c δ' γ') h.symm)
theorem barycenter_squared_distance_formula (h : s ≠ t) (γ γ' δ δ' : bounded_measurable_function) : dist (B.bilinear_pair_def γ γ' s t) (B.bilinear_pair_def δ δ' s t) ^ 2 =
    (∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂B.m) / 2 := by
  set N := B.is_orthogonal_to_span_generalized (δ'.add γ')
  have weight_inverse_exists := N.distinct_index_orthogonality h
  have par : ∀ η η', valid_params_probabilistic_independence_bounds (N.half_sum_def s) (N.half_sum_def t) (B.bilinear_pair_def η η' s t) := fun η η' =>
    valid_params_probabilistic_independence_bounds.box weight_inverse_exists (triple_product_same_index_combined_element_construction (B.sub_right_in _ _) h) (triple_product_cross_index (B.sub_right_in _ _) h)
  have e := valid_params_probabilistic_independence_bounds.shift_preserves_distance_orthogonal_shift_algebra weight_inverse_exists (par γ γ') (par δ δ')
  rw [evaluation_additive_pairwise_distance_and_global_maps, B.barycenter_add_shift_identity h, op_commutativity ((B.is_orthogonal_to_span_generalized δ').half_sum_def s), B.barycenter_add_shift_identity h] at e
  rw [← e, (B.sub_right_in _ _).dist_squared_halved, (B.integral_distance_squared_formula _ _).1]
  congr 2 with μ
  simp only [bounded_measurable_function.add, NNReal.coe_add]
  ring
theorem barycenter_distance_bound_pairwise_distance_and_global_maps (h : s ≠ t) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (le : B.m ≤ m) {γ γ' δ δ' : bounded_measurable_function} {ε : ℝ} (hε : 0 < ε)
    (Z_satisfies_relation : ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε ^ 2) :
    dist (B.bilinear_pair_def γ γ' s t) (B.bilinear_pair_def δ δ' s t) < ε := by
  have int := (((γ.mem_lp hm).sub (γ'.mem_lp hm)).sub ((δ.mem_lp hm).sub (δ'.mem_lp hm))).integrable_sq
  have mono := integral_mono_measure le (.of_forall fun _ => sq_nonneg _) int
  simp only [Pi.sub_apply] at mono
  exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1
    (by rw [B.barycenter_squared_distance_formula h]; linarith [sq_nonneg ε])
theorem barycenter_equality_from_sum_condition (h : s ≠ t) {γ γ' δ δ' : bounded_measurable_function} (e : ∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) :
    B.bilinear_pair_def γ γ' s t = B.bilinear_pair_def δ δ' s t := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, B.barycenter_squared_distance_formula h, div_eq_zero_iff]
  refine .inl (integral_eq_zero_of_ae (.of_forall fun μ => ?_))
  have : (γ.1 μ + δ'.1 μ : ℝ) = δ.1 μ + γ'.1 μ := by exact_mod_cast e μ
  simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero]
  linarith
theorem barycenter_triangle_sum_identity (hst : s ≠ t) (transcendence_basis_implies_intermediate_field_generation : s ≠ u) (htu : t ≠ u) (γ γ' : bounded_measurable_function) :
    B.bilinear_pair_def γ γ' s t ⊞₂ B.bilinear_pair_def γ γ' s u = (2 : ℝ≥0) • (B.is_orthogonal_to_span_generalized (γ.sub_bounded_measurable_valuations γ')).half_sum_def s := by
  set P := B.is_orthogonal_to_span_generalized (γ.sub_bounded_measurable_valuations γ')
  set N := B.is_orthogonal_to_span_generalized (γ'.sub_bounded_measurable_valuations γ)
  have e : ∀ μ, γ.1 μ + (γ'.sub_bounded_measurable_valuations γ).1 μ = (γ.sub_bounded_measurable_valuations γ').1 μ + γ'.1 μ := fun μ =>
    add_tsub_eq_max.trans tsub_add_eq_max.symm
  have multidim_character_sum : f_zero_distance P N = 0 := by
    rw [B.invariant_2]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) * (γ'.1 μ - γ.1 μ : ℝ≥0) = 0
    rcases le_total (γ.1 μ) (γ'.1 μ) with le | le <;> simp [tsub_eq_zero_of_le le]
  have par : valid_params_probabilistic_independence_bounds (N.half_sum_def t) (N.half_sum_def u) (P.half_sum_def s) := by
    show fin_sum_inclusion _ _ + fin_sum_inclusion _ _ = 0
    rw [(B.sub_right_in _ _).midpoint_pairing_vanishes multidim_character_sum, (B.sub_right_in _ _).midpoint_pairing_vanishes multidim_character_sum, add_zero]
  rw [B.barycenter_equality_from_sum_condition hst e, B.barycenter_equality_from_sum_condition transcendence_basis_implies_intermediate_field_generation e, bilinear_pair_def, bilinear_pair_def,
    valid_params_probabilistic_independence_bounds.inverse_cotorsion_cancellation (N.distinct_index_orthogonality htu) par par, ← one_add_one_eq_two, ← op_smul_add,
    _root_.one_smul]
end hilbert_space_like_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
