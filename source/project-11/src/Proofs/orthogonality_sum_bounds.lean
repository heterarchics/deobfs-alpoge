module

public import Proofs.interval_endpoint_defs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)}

section higher_structure_transfer
variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))
private theorem inv_fun_zmod_one_point (v : OnePoint (ZMod p)) : Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) (onepoint_embedding_zmodp_to_k p v) = v :=
  Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective v
theorem sum_congr_left (h : ∀ v ∈ C, z v = z' v) : map_fiber_function p C z s = map_fiber_function p C z' s :=
  congr_valuation_probabilistic_independence_bounds p _ _ _ _ fun v boolean_component_weight => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    rw [inv_fun_zmod_one_point, h w hw]
theorem distance_triangle_inequality_sum : dist (map_fiber_function p C z s) (map_fiber_function p C z' s) ≤ ∑ v ∈ C, dist (z v) (z' v) := by
  refine (dist_agg_le_sum_dist p _ _ _ _).trans_eq ?_
  simp only [Finset.sum_map, inv_fun_zmod_one_point]
theorem sum_le_total (u : M.F) : ∑ v ∈ C, inner_product_form (z v) u ≤ inner_product_form (map_fiber_function p C z s) u := by
  refine (sum_eval_le_agg_eval p _ _ _ u).trans_eq' ?_
  simp only [Finset.sum_map, inv_fun_zmod_one_point]
private theorem orthogonality_preserved_under_invFun_map {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, normed_smul_metric_space.sieve_parameter_conditions n n' (z v)) :
    ∀ v ∈ C.map (onepoint_embedding_zmodp_to_k p), step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (z (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) v)) := fun v boolean_component_weight => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  rw [inv_fun_zmod_one_point]
  exact (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_decomposition_iff hn _).2 (hk w hw)
theorem orthogonality_of_sum {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, normed_smul_metric_space.sieve_parameter_conditions n n' (z v)) :
    normed_smul_metric_space.sieve_parameter_conditions n n' (map_fiber_function p C z s) :=
  (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.step_decomposition_iff hn _).1 (distance_preserved_under_construction p _ _ _ hn (orthogonality_preserved_under_invFun_map C hn hk))
theorem sum_shift_by_scalar {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, normed_smul_metric_space.sieve_parameter_conditions n n' (z v)) (c : ℝ≥0) :
    map_fiber_function p C (fun v => z v ⊞₂ c • n) s = map_fiber_function p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  refine (shift_linearity_of_construction p _ _ _ hn (orthogonality_preserved_under_invFun_map C hn hk) fun _ => c).trans ?_
  rw [Finset.sum_const, Finset.card_map, nsmul_eq_mul]
  rfl
end higher_structure_transfer

structure paired_orthogonality (n₀ n₀' n₁ n₁' : M.F) : Prop where
  teichmuller_orthogonality : n₀ ⊞₂ n₀' = 0
  orthogonality_pair : n₁ ⊞₂ n₁' = 0
  keep : normed_smul_metric_space.sieve_parameter_conditions n₀ n₀' n₁
def common_orthogonal (n₀ n₀' n₁ n₁' x : M.F) : Prop := normed_smul_metric_space.sieve_parameter_conditions n₀ n₀' x ∧ normed_smul_metric_space.sieve_parameter_conditions n₁ n₁' x

namespace paired_orthogonality
variable {n₀ n₀' n₁ n₁' x y : M.F} (T : paired_orthogonality n₀ n₀' n₁ n₁')
include T
theorem common_orthogonal_add (hx : common_orthogonal n₀ n₀' n₁ n₁' x) (hy : common_orthogonal n₀ n₀' n₁ n₁' y) : common_orthogonal n₀ n₀' n₁ n₁' (x ⊞₂ y) :=
  ⟨.box T.teichmuller_orthogonality hx.1 hy.1, .box T.orthogonality_pair hx.2 hy.2⟩
theorem common_orthogonal_sum {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, common_orthogonal n₀ n₀' n₁ n₁' (z v)) (s) : common_orthogonal n₀ n₀' n₁ n₁' (map_fiber_function p C z s) :=
  ⟨orthogonality_of_sum C s T.teichmuller_orthogonality fun v boolean_component_weight => (hz v boolean_component_weight).1, orthogonality_of_sum C s T.orthogonality_pair fun v boolean_component_weight => (hz v boolean_component_weight).2⟩
private theorem orthogonality_shift_by_n1 (hx : normed_smul_metric_space.sieve_parameter_conditions n₀ n₀' x) (c : ℝ≥0) : normed_smul_metric_space.sieve_parameter_conditions n₀ n₀' (x ⊞₂ c • n₁) :=
  .box T.teichmuller_orthogonality hx (T.keep.smul c)
theorem shift (hx : normed_smul_metric_space.sieve_parameter_conditions n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [smul_sup_x, add2_comm (c • n₀), sieve_parameter_conditions.shift_assoc (dist_zero_scalar_mul T.teichmuller_orthogonality c) (hx.subrelation_scalar_mult c) ((T.keep.smul c).subrelation_scalar_mult c)]
theorem shift_assoc (hx : common_orthogonal n₀ n₀' n₁ n₁' x) (hy : common_orthogonal n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (T.common_orthogonal_add hx hy).1, T.shift hy.1, sieve_parameter_conditions.shift_assoc (dist_zero_scalar_mul T.orthogonality_pair c) (hx.2.subrelation_scalar_mult c) (hy.2.subrelation_scalar_mult c),
    sieve_parameter_conditions.shift_assoc (dist_zero_scalar_mul T.teichmuller_orthogonality c) (hx.1.subrelation_scalar_mult c) ((T.orthogonality_shift_by_n1 hy.1 c).subrelation_scalar_mult c)]
theorem shift_isometry (hx : common_orthogonal n₀ n₀' n₁ n₁' x) (hy : common_orthogonal n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1,
    sieve_parameter_conditions.shift_isometry (dist_zero_scalar_mul T.teichmuller_orthogonality c) ((T.orthogonality_shift_by_n1 hx.1 c).subrelation_scalar_mult c) ((T.orthogonality_shift_by_n1 hy.1 c).subrelation_scalar_mult c),
    sieve_parameter_conditions.shift_isometry (dist_zero_scalar_mul T.orthogonality_pair c) (hx.2.subrelation_scalar_mult c) (hy.2.subrelation_scalar_mult c)]
theorem shift_rearrange (hx : common_orthogonal n₀ n₀' n₁ n₁' x) (hy : common_orthogonal n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (T.common_orthogonal_add hx hy).1, sieve_parameter_conditions.shift_assoc (dist_zero_scalar_mul T.orthogonality_pair c) (hx.2.subrelation_scalar_mult c) (hy.2.subrelation_scalar_mult c),
    add2_comm x (y ⊞₂ c • n₁),
    sieve_parameter_conditions.shift_assoc (dist_zero_scalar_mul T.teichmuller_orthogonality c) ((T.orthogonality_shift_by_n1 hy.1 c).subrelation_scalar_mult c) (hx.1.subrelation_scalar_mult c), add2_comm (c • n₀) x,
    add2_comm (c • n₁) y, add2_comm]
theorem quadratic_form_and_relation (hx : normed_smul_metric_space.sieve_parameter_conditions n₀ n₀' x) : inner_product_form x (n₀ ⊞₂ n₁) = inner_product_form x n₀ + inner_product_form x n₁ := by
  rw [add2_comm, sieve_parameter_conditions.inner_add_le_right T.teichmuller_orthogonality T.keep hx, add_comm]
theorem sum_shift_by_pair {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, common_orthogonal n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    map_fiber_function p C (fun v => z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = map_fiber_function p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [sum_congr_left C s fun v boolean_component_weight => T.shift (hz v boolean_component_weight).1 c, sum_shift_by_scalar C s T.teichmuller_orthogonality fun v boolean_component_weight => T.orthogonality_shift_by_n1 (hz v boolean_component_weight).1 c,
    sum_shift_by_scalar C s T.orthogonality_pair fun v boolean_component_weight => (hz v boolean_component_weight).2, T.shift (T.common_orthogonal_sum hz s).1]
end paired_orthogonality

theorem eval_sum_zero_on_orthogonal {n n' : M.F} (hn : n ⊞₂ n' = 0) {C : Finset (OnePoint (ZMod p))}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, inner_product_form (z v) n = 0 ∧ inner_product_form (z v) n' = 0) (s) : inner_product_form (map_fiber_function p C z s) n = 0 := by
  have a := sum_le_total (z := z) C s n
  have b := sum_le_total (z := z) C s n'
  rw [Finset.sum_eq_zero fun v boolean_component_weight => (h v boolean_component_weight).1] at a
  rw [Finset.sum_eq_zero fun v boolean_component_weight => (h v boolean_component_weight).2] at b
  linarith [dist_zero_pairing_nonpos hn (map_fiber_function p C z s)]

theorem zero_orthogonal_lift_decomposition : measurable_bdd_above_condition p 0 := measurable_bdd_above_condition.const 0
theorem linear_gaussian_integrable {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (h : measurable_bdd_above_condition p γ) (h' : measurable_bdd_above_condition p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨lp_element_measurable, c, hc⟩ := h.mul h'
  refine Integrable.of_bound (C := c) (measurable_coe_nnreal_real.comp lp_element_measurable).aestronglyMeasurable ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae m from hm] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hc ⟨μ, hμ, rfl⟩

section admissible_data_probabilistic_independence_bounds
variable (B : admissible_data_probabilistic_independence_bounds p M) {d d' : finsupp_zmod_p p} {a b a' b' : ℝ → ℝ≥0}
theorem B_F_zero (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.F_nnreal_smul zero_orthogonal_lift_decomposition 0 hd
theorem dist_B_F_squared_integral (ha : measurable_bdd_above_condition p a) (ha' : measurable_bdd_above_condition p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i := fun {a b} (ha : measurable_bdd_above_condition p a) (hb : measurable_bdd_above_condition p b) => linear_gaussian_integrable B.complement_Ico_measure_zero ha hb
  rw [dist_sq_formula_geodesic_square_embedding, ← inner_self_eq_norm_sq_normed_cone_structure_2, ← inner_self_eq_norm_sq_normed_cone_structure_2, B.f_f_invariant_under_relation ha ha hd, B.f_f_invariant_under_relation ha' ha' hd, B.f_f_invariant_under_relation ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul]
  exact (integral_sub ((i ha ha).add (i ha' ha')) ((i ha ha').const_mul 2)).symm.trans
    (integral_congr_ae (.of_forall fun μ => by simp only [Pi.add_apply]; ring))
private theorem range_B_F_submodule (hd : d ≠ 0) : cone_structure_probabilistic_independence_bounds {x | ∃ a, measurable_bdd_above_condition p a ∧ B.F a d = x} where
  zero := ⟨0, zero_orthogonal_lift_decomposition, B_F_zero B hd⟩
  smul := by rintro c _ ⟨a, ha, rfl⟩; exact ⟨_, ha.smul c, B.F_nnreal_smul ha c hd⟩
  box := by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨_, ha.add hb, B.indicator_add_union ha hb hd⟩
theorem dist_B_F_product_orthogonal (hd : LinearIndependent (ZMod p) ![d, d']) (ha : measurable_bdd_above_condition p a) (hb : measurable_bdd_above_condition p b)
    (ha' : measurable_bdd_above_condition p a') (hb' : measurable_bdd_above_condition p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 :=
  (orthogonal_decomposition_properties_probabilistic_independence_bounds (range_B_F_submodule B (hd.ne_zero 0)) (range_B_F_submodule B (hd.ne_zero 1))
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact B.pairing_f_f_orthogonal ha hb hd)
    ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩).1
end admissible_data_probabilistic_independence_bounds

end entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
