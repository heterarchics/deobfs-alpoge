module

public import Proofs.depth_height_properties
public import Proofs.orthogonal_pair_projection

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

namespace monotonicity_and_action_preservation
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {y : M.F} {ρ ρ' : ℕ}

theorem rho_bound_monotone (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (hρ : ρ ≤ ρ') : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ' := by
  have h_one_le_rho : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  refine ⟨h.1, top_le_iff.1 (h.2.1 ▸ y.anti (neg_le_neg h_one_le_rho)), le_bot_iff.1 (h.2.2 ▸ y.anti ?_)⟩
  linarith

theorem group_action_preserves_predicate {A : admissible_structure_entropy_decomposition_determinant K} {y : A.M.F} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (g : exists_renaming_subgroup) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (A.map_4 g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [A.admissible_smul_step_commutes, A.admissible_smul_step_commutes, ← h.1 a]
  · rw [A.admissible_smul_step_commutes, h.2.1]; exact map_top _
  · rw [A.admissible_smul_step_commutes, h.2.2]; exact map_bot _

theorem filtration_monotone_in_degree {A : adelic_structure} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.cubic_dominated lam c y) (hc : c ≤ c') :
    A.cubic_dominated lam c' y := fun i => ⟨(h i).1, rho_bound_monotone (h i).2 (Nat.mul_le_mul_right _ hc)⟩

theorem filtration_preserved_under_pointwise_group_action {A : adelic_structure} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.cubic_dominated lam c y) (g : ideal_saturation_main_theorems) :
    A.cubic_dominated lam c fun i => A.toadmissible_structure_entropy_decomposition_determinant.map_4 (g i) (y i) := fun i => ⟨(h i).1.map_4 _, group_action_preserves_predicate (h i).2 _⟩
end monotonicity_and_action_preservation

namespace ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} (S : ramification_data_hahn_series_order_ramification R)

theorem lam_tendsto_at_top_sieve_tower_construction : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.lam_tendsto_at_top_asymptotic_bounds_and_scaling.mono_left R.hU)

theorem lam_ge_one_parameter_bounds_inequalities : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.lam_tendsto_at_top_sieve_tower_construction.eventually_ge_atTop 1

theorem lam_squared_le_J_eventually : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.lam_bound_exp, ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1] with i hi left_kernel_of_one_minus_eps
  constructor
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  · simpa using Real.rpow_le_rpow_of_exponent_le left_kernel_of_one_minus_eps (show (1 / 10 : ℝ) ≤ 1 by norm_num)

variable {S}
theorem homogeneous_eval_membership_relation.exists_filtration_extension {x : S.weighted_l1_ball} {y : ℕ → S.A.M.F} (h : S.homogeneous_eval_membership_relation y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.homogeneous_eval_membership_relation y' x ∧ (∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (ρ i)) ∧ S.A.cubic_dominated S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have sigma_tendsto_at_top : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine IsBigO.of_bound c ?_
    filter_upwards [S.lam_squared_le_J_eventually, S.lam_ge_one_parameter_bounds_inequalities] with i hi h1
    have h₁ : (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
    have h₂ : (S.lam i : ℝ) ≤ ‖R.J i ^ (1 / 10 : ℝ)‖ := le_trans (by nlinarith) (hi.1.trans (le_abs_self _))
    rw [Real.norm_natCast]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  obtain ⟨y', adm, approximation_step_frobenius_approximation_convergence, e⟩ := modification_preserving_limit_class y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) sigma_tendsto_at_top h.1.mean h.1.height
  refine ⟨y', h.approximable_implies_cauchy adm (tendsto_const_nhds.congr' ?_), approximation_step_frobenius_approximation_convergence,
    fun i => ⟨adm.fin i, monotonicity_and_action_preservation.rho_bound_monotone (approximation_step_frobenius_approximation_convergence i) (hρ i)⟩, e⟩
  filter_upwards [e] with i hi
  rw [hi, dist_self, zero_div]

theorem exists_filtration_witness_in_ball {a : ℝ≥0} {x : S.X} (hx : x ∈ S.bounded_function_subalgebra a) :
    ∃ y, S.homogeneous_eval_membership_relation y x.1 ∧ S.ht y = S.D x ∧ S.A.cubic_dominated S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, h, hD, approximation_step_frobenius_approximation_convergence⟩ := S.depth_witness_with_bound hx
  refine ⟨y, h, hD, fun i => ⟨h.1.fin i, monotonicity_and_action_preservation.rho_bound_monotone (approximation_step_frobenius_approximation_convergence i) (Nat.ceil_le.2 ?_)⟩⟩
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)

theorem pair_filtration_witness {x z : S.X} (hx : x ∈ ⋃ a, S.bounded_function_subalgebra a) (hz : z ∈ ⋃ a, S.bounded_function_subalgebra a) :
    ∃ c y y', 1 ≤ c ∧ S.homogeneous_eval_membership_relation y x.1 ∧ S.homogeneous_eval_membership_relation y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.cubic_dominated S.lam c y ∧ S.A.cubic_dominated S.lam c y' := by
  obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, h, hD, sl⟩ := exists_filtration_witness_in_ball hx
  obtain ⟨y', h', hD', sl'⟩ := exists_filtration_witness_in_ball hz
  exact ⟨⌈(a : ℝ)⌉₊ + ⌈(a' : ℝ)⌉₊ + 1, y, y', by omega, h, h', hD, hD', monotonicity_and_action_preservation.filtration_monotone_in_degree sl (by omega),
    monotonicity_and_action_preservation.filtration_monotone_in_degree sl' (by omega)⟩

theorem filtration_witness_implies_membership {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.homogeneous_eval_membership_relation y x.1) (sl : S.A.cubic_dominated S.lam c y) :
    x ∈ ⋃ a, S.bounded_function_subalgebra a := by
  refine Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => ?_⟩
  have := (sl i).2
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast]

theorem continuous_functions_agree_via_filtration {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.homogeneous_eval_membership_relation y x.1 → S.A.cubic_dominated S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  refine congrFun (Continuous.ext_on S.union_of_sets_is_dense hf hg fun x hx => ?_) x
  obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := pair_filtration_witness hx hx
  exact h x c y hy sl

theorem continuous_pair_functions_agree_via_filtration {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.homogeneous_eval_membership_relation y x.1 → S.homogeneous_eval_membership_relation y' z.1 → S.A.cubic_dominated S.lam c y →
      S.A.cubic_dominated S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  refine congrFun (Continuous.ext_on (S.union_of_sets_is_dense.prod S.union_of_sets_is_dense) hf hg fun p hp => ?_) (x, z)
  obtain ⟨c, y, y', -, hy, hy', -, -, sl, sl'⟩ := pair_filtration_witness hp.1 hp.2
  exact h p.1 p.2 c y y' hy hy' sl sl'

theorem group_action_is_isometry_witness_weighted_valuation (g : ideal_saturation_main_theorems) : Isometry fun x : S.X => g • x := Isometry.of_dist_eq fun x z => by
  have e : ∀ x z : S.X, normed_lattice_class.inner_product_form (g • x) (g • z) = normed_lattice_class.inner_product_form x z := fun x z => S.action_preserves_inner_product_witness_weighted_valuation g x.1 z.1
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, normed_lattice_class.rep_distance_squared, normed_lattice_class.rep_distance_squared, e, e, e]

theorem embedding_data_witness_weighted_valuation_2.entropy_admissibility.continuous_under_condition {v : S.embedding_data_witness_weighted_valuation_2} (h : v.entropy_admissibility) : Continuous v.ν :=
  (LipschitzWith.of_dist_le' (K := 1) fun x y => by simpa using h.lipschitz_2 x y).continuous
end ramification_data_hahn_series_order_ramification

end entropy_decomposition_determinant.measure_minkowski_constructions
