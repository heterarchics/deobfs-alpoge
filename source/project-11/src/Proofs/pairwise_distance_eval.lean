module

public import Proofs.bounded_measurable_valuations
public import Proofs.one_point_mobius_interp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space full_equivalence_data combined_element_construction
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem bounded_measurable_function.X_memLp_two (γ : bounded_measurable_function (p := p)) {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    MemLp (fun μ => (γ.1 μ : ℝ)) 2 m := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine MemLp.of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (mem_of_superset h fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩

variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
theorem full_equivalence_data.all_four_evals_vanish.squared_distance_halved_at_midpoint {X Y : full_equivalence_data a} (h : all_four_evals_vanish X Y) (s) :
    dist (X.midpoint_def s) (Y.midpoint_def s) ^ 2 = dist (X.f 0) (Y.f 0) ^ 2 / 2 := by
  rw [dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, norm_at_s_squared_formula, norm_at_s_squared_formula, h.inner_product_halved]
  ring

namespace measure_supported_on_interval_with_add_smul_inner_product_axioms
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : full_equivalence_data a} (B : measure_supported_on_interval_with_add_smul_inner_product_axioms X)
def pairwise_distance (γ γ' : bounded_measurable_function (p := p)) (s t : OnePoint (ZMod p)) : M.F := (B.invariant_extends_to_all_levels γ).midpoint_def s ⊞₂ (B.invariant_extends_to_all_levels γ').midpoint_def t
variable {s t u : OnePoint (ZMod p)}
theorem eval_add_distrib (γ δ : bounded_measurable_function) (s) : (B.invariant_extends_to_all_levels (γ.add δ)).midpoint_def s = (B.invariant_extends_to_all_levels γ).midpoint_def s ⊞₂ (B.invariant_extends_to_all_levels δ).midpoint_def s :=
  (B.add γ δ _ fun _ => rfl).midpoint_def s
theorem eval_smul_distrib (c : ℝ≥0) (γ : bounded_measurable_function) (s) : (B.invariant_extends_to_all_levels (γ.smul c)).midpoint_def s = c • (B.invariant_extends_to_all_levels γ).midpoint_def s := by
  rw [(B.smul c γ _ fun _ => rfl).midpoint_def, full_equivalence_data.eval_smul_distrib]
theorem pairwise_distance_const_zero (γ : bounded_measurable_function) (s t) : B.pairwise_distance γ (.const 0) s t = (B.invariant_extends_to_all_levels γ).midpoint_def s := by
  rw [pairwise_distance, (B.const_smul_eqv 0).midpoint_def, full_equivalence_data.eval_smul_distrib, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, infop_zero_right]
theorem pairwise_distance_symm (γ γ' : bounded_measurable_function) (s t) : B.pairwise_distance γ' γ s t = B.pairwise_distance γ γ' t s := add2_comm _ _
theorem pairwise_distance_smul (c : ℝ≥0) (γ γ' : bounded_measurable_function) (s t) : B.pairwise_distance (γ.smul c) (γ'.smul c) s t = c • B.pairwise_distance γ γ' s t := by
  rw [pairwise_distance, eval_smul_distrib, eval_smul_distrib, ← smul_sup_x, pairwise_distance]
theorem pairwise_distance_add_distrib (h : s ≠ t) (γ γ' δ δ' : bounded_measurable_function) :
    B.pairwise_distance (γ.add δ) (γ'.add δ') s t = B.pairwise_distance γ γ' s t ⊞₂ B.pairwise_distance δ δ' s t := by
  rw [pairwise_distance, eval_add_distrib, eval_add_distrib, sieve_parameter_conditions.add_add_comm_cone ((B.invariant_extends_to_all_levels δ).point_subspaces_orthogonal h) ((B.invariant_extends_to_all_levels δ').point_subspaces_orthogonal h.symm)
    (triple_product_same_index_combined_element_construction (B.Le_implies_mem _ _) h) (triple_product_cross_index (B.Le_implies_mem _ _) h) (triple_product_cross_index (B.Le_implies_mem _ _) h.symm)
    (triple_product_same_index_combined_element_construction (B.Le_implies_mem _ _) h.symm) (triple_product_cross_index (B.Le_implies_mem _ _) h.symm), pairwise_distance, pairwise_distance]
private theorem pairwise_distance_add_lemma (h : s ≠ t) (γ γ' δ' : bounded_measurable_function) :
    B.pairwise_distance γ γ' s t ⊞₂ ((B.invariant_extends_to_all_levels δ').midpoint_def s ⊞₂ (B.invariant_extends_to_all_levels γ').midpoint_def s) = (B.invariant_extends_to_all_levels (γ.add δ')).midpoint_def s := by
  rw [pairwise_distance, eval_add_distrib, sieve_parameter_conditions.equiv_addition_cancel ((B.invariant_extends_to_all_levels γ').point_subspaces_orthogonal h.symm) (triple_product_cross_index (B.Le_implies_mem _ _) h.symm)
    (triple_product_cross_index (B.Le_implies_mem _ _) h.symm)]
theorem pairwise_distance_squared_integral (h : s ≠ t) (γ γ' δ δ' : bounded_measurable_function) : dist (B.pairwise_distance γ γ' s t) (B.pairwise_distance δ δ' s t) ^ 2 =
    (∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂B.m) / 2 := by
  have H_dominates_image := (B.invariant_extends_to_all_levels (δ'.add γ')).point_subspaces_orthogonal h
  have par : ∀ η η', sieve_parameter_conditions ((B.invariant_extends_to_all_levels (δ'.add γ')).midpoint_def s) ((B.invariant_extends_to_all_levels (δ'.add γ')).midpoint_def t) (B.pairwise_distance η η' s t) :=
    fun η η' => sieve_parameter_conditions.box H_dominates_image (triple_product_same_index_combined_element_construction (B.Le_implies_mem _ _) h) (triple_product_cross_index (B.Le_implies_mem _ _) h)
  rw [← sieve_parameter_conditions.shift_isometry H_dominates_image (par γ γ') (par δ δ'), eval_add_distrib, B.pairwise_distance_add_lemma h, add2_comm ((B.invariant_extends_to_all_levels δ').midpoint_def s),
    B.pairwise_distance_add_lemma h, (B.Le_implies_mem _ _).squared_distance_halved_at_midpoint, (B.rep_distance_squared _ _).1]
  congr 2 with μ
  simp only [bounded_measurable_function.add, NNReal.coe_add]
  ring
theorem pairwise_distance_epsilon_bound (h : s ≠ t) {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (le : B.m ≤ m)
    {γ γ' δ δ' : bounded_measurable_function} {ε : ℝ} (hε : 0 < ε)
    (of_target : ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε ^ 2) :
    dist (B.pairwise_distance γ γ' s t) (B.pairwise_distance δ δ' s t) < ε := by
  have mono := integral_mono_measure le (.of_forall fun _ => sq_nonneg _)
    (((γ.X_memLp_two hm).sub (γ'.X_memLp_two hm)).sub ((δ.X_memLp_two hm).sub (δ'.X_memLp_two hm))).integrable_sq
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [B.pairwise_distance_squared_integral h]
  exact (div_lt_iff₀ two_pos).2 ((mono.trans_lt of_target).trans (by nlinarith [sq_pos_of_pos hε]))
theorem pairwise_distance_eq_of_sum_eq (h : s ≠ t) {γ γ' δ δ' : bounded_measurable_function} (e : ∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) :
    B.pairwise_distance γ γ' s t = B.pairwise_distance δ δ' s t := by
  have zero : ∀ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 = 0 := fun μ => by
    have : (γ.1 μ + δ'.1 μ : ℝ) = δ.1 μ + γ'.1 μ := by exact_mod_cast e μ
    exact pow_eq_zero_iff two_ne_zero |>.2 (by linarith)
  have := B.pairwise_distance_squared_integral h γ γ' δ δ'
  simp only [zero, integral_zero, zero_div] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
theorem pairwise_distance_triangle_identity (hst : s ≠ t) (transcendence_basis_implies_intermediate_field_generation : s ≠ u) (htu : t ≠ u) (γ γ' : bounded_measurable_function) :
    B.pairwise_distance γ γ' s t ⊞₂ B.pairwise_distance γ γ' s u = (2 : ℝ≥0) • (B.invariant_extends_to_all_levels (γ.sub_bounded_measurable_valuations γ')).midpoint_def s := by
  have diff : ∀ μ, γ.1 μ + (γ'.sub_bounded_measurable_valuations γ).1 μ = (γ.sub_bounded_measurable_valuations γ').1 μ + γ'.1 μ := fun μ => by
    change γ.1 μ + (γ'.1 μ - γ.1 μ) = γ.1 μ - γ'.1 μ + γ'.1 μ
    rw [add_tsub_eq_max, tsub_add_eq_max]
  have greedy_orthogonal_outside : f_zero_distance (B.invariant_extends_to_all_levels (γ.sub_bounded_measurable_valuations γ')) (B.invariant_extends_to_all_levels (γ'.sub_bounded_measurable_valuations γ)) = 0 := by
    rw [B.up_n_eq_low_iff]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) * (γ'.1 μ - γ.1 μ : ℝ≥0) = 0
    rcases le_total (γ.1 μ) (γ'.1 μ) with le | le <;> simp [tsub_eq_zero_of_le le]
  have par : sieve_parameter_conditions ((B.invariant_extends_to_all_levels (γ'.sub_bounded_measurable_valuations γ)).midpoint_def t) ((B.invariant_extends_to_all_levels (γ'.sub_bounded_measurable_valuations γ)).midpoint_def u) ((B.invariant_extends_to_all_levels (γ.sub_bounded_measurable_valuations γ')).midpoint_def s) := by
    rw [sieve_parameter_conditions, (B.Le_implies_mem _ _).functional_vanishes_on_flow greedy_orthogonal_outside, (B.Le_implies_mem _ _).functional_vanishes_on_flow greedy_orthogonal_outside, add_zero]
  rw [B.pairwise_distance_eq_of_sum_eq hst diff, B.pairwise_distance_eq_of_sum_eq transcendence_basis_implies_intermediate_field_generation diff, pairwise_distance, pairwise_distance,
    sieve_parameter_conditions.equiv_addition_cancel ((B.invariant_extends_to_all_levels _).point_subspaces_orthogonal htu) par par, ← one_add_one_eq_two, ← midpoint_smul_add, _root_.one_smul]
end measure_supported_on_interval_with_add_smul_inner_product_axioms

end entropy_decomposition_determinant.probabilistic_independence_bounds
