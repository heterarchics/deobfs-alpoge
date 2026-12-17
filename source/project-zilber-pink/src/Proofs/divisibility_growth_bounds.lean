module
public import Proofs.depth_function_bounds
public import Proofs.projection_orth_decomp

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

namespace monotonicity_and_action_preservation
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {y : M.F} {ρ ρ' : ℕ}

theorem divisibility_monotone_up (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (hρ : ρ ≤ ρ') : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ' := by
  have hc : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  exact ⟨h.1, top_le_iff.1 (h.2.1.ge.trans (y.anti (by linarith))),
    le_bot_iff.1 ((y.anti (by linarith)).trans h.2.2.le)⟩

theorem group_action_preserves_bounded {A : admissible_structure_entropy_decomposition_determinant K} {y : A.M.F} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (g : exists_renaming_subgroup) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (A.map_submodule_by_linear g y) ρ :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), (congrArg _ h.2.1).trans (matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_top_hom_submodule_lattice_action_3 _),
    (congrArg _ h.2.2).trans (matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_bot_hom_submodule_lattice_action_3 _)⟩

theorem bound_monotonicity_monotonicity_and_action_preservation {A : matroid_structure_entropy_decomposition_determinant_3} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) (hc : c ≤ c') :
    A.cubic_dominated_by_u_approximate_embedding_pairing lam c' y :=
  fun J => ⟨(h J).1, divisibility_monotone_up (h J).2 (Nat.mul_le_mul_right _ hc)⟩

theorem action_preserves_bound_monotonicity_and_action_preservation {A : matroid_structure_entropy_decomposition_determinant_3} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.cubic_dominated_by_u_approximate_embedding_pairing lam c y) (g : ideal_saturation_main_theorems) :
    A.cubic_dominated_by_u_approximate_embedding_pairing lam c fun i => A.toadmissible_structure_entropy_decomposition_determinant.map_submodule_by_linear (g i) (y i) :=
  fun J => ⟨(h J).1.map_submodule_by_linear _, group_action_preserves_bounded (h J).2 (g J)⟩
end monotonicity_and_action_preservation

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)

theorem tendsto_lambda_real_valued : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.lam_tendsto_atTop_asymptotic_bounds_and_scaling.mono_left R.hU)

theorem lam_ge_one_parameter_bounds_inequalities : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.tendsto_lambda_real_valued.eventually_ge_atTop 1

theorem lam_sq_bounded_by_J : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.lambda_bounded_by_D, (R.left_kernel_of_one_minus_eps.mono_left R.hU).eventually_ge_atTop 1] with i hi left_kernel_of_one_minus_eps
  refine ⟨?_, by
    simpa using Real.rpow_le_rpow_of_exponent_le left_kernel_of_one_minus_eps (show (1 / 10 : ℝ) ≤ 1 by norm_num)⟩
  calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
    _ = R.J i ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num

variable {S}
theorem structure_lt_m.modify_sequence_preserving_bound {x : S.weighted_l1_ball} {y : ℕ → S.A.M.F} (h : S.structure_lt_m y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.structure_lt_m y' x ∧ (∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' i) (ρ i)) ∧ S.A.cubic_dominated_by_u_approximate_embedding_pairing S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have tower_one_lower_bound : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine .of_bound (c : ℝ) ?_
    filter_upwards [S.lam_sq_bounded_by_J, S.lam_ge_one_parameter_bounds_inequalities] with i hi h1
    rw [Real.norm_natCast, Real.norm_eq_abs]
    calc (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
      _ ≤ c * (S.lam i : ℝ) ^ 2 := by gcongr; nlinarith
      _ ≤ c * |R.J i ^ (1 / 10 : ℝ)| := by gcongr; exact hi.1.trans (le_abs_self _)
  obtain ⟨y', adm, scaled_ker_projection, joint_condition_transfer⟩ :=
    S.modification_to_admissible y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) tower_one_lower_bound h.1.mean h.1.height
  refine ⟨y', h.bounded_of_approximable adm ?_, scaled_ker_projection,
    fun i => ⟨adm.fin i, monotonicity_and_action_preservation.divisibility_monotone_up (scaled_ker_projection i) (hρ i)⟩, joint_condition_transfer⟩
  exact tendsto_const_nhds.congr' (joint_condition_transfer.mono fun i hi => by simp only [hi, dist_self, zero_div])

theorem exists_approximation_with_bound_witness_weighted_valuation {a : ℝ≥0} {x : S.X} (hx : x ∈ S.bounded_on a) :
    ∃ y, S.structure_lt_m y x.1 ∧ S.ht y = S.D x ∧ S.A.cubic_dominated_by_u_approximate_embedding_pairing S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, rep, ht, scaled_ker_projection⟩ := S.witness_bounded_by_ceiling hx
  refine ⟨y, rep, ht, fun i => ⟨rep.1.fin i, monotonicity_and_action_preservation.divisibility_monotone_up (scaled_ker_projection i) (Nat.ceil_le.2 ?_)⟩⟩
  exact_mod_cast mul_le_mul_of_nonneg_right (Nat.le_ceil (a : ℝ)) (Nat.cast_nonneg (S.lam i))

theorem pair_approximation_same_bound {x z : S.X} (hx : x ∈ ⋃ a, S.bounded_on a) (hz : z ∈ ⋃ a, S.bounded_on a) :
    ∃ c y y', 1 ≤ c ∧ S.structure_lt_m y x.1 ∧ S.structure_lt_m y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.cubic_dominated_by_u_approximate_embedding_pairing S.lam c y ∧ S.A.cubic_dominated_by_u_approximate_embedding_pairing S.lam c y' := by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, ry, hy, witt_trunc_lift⟩ := exists_approximation_with_bound_witness_weighted_valuation ha
  obtain ⟨y', filtration_witness_mem, hy', h_sym_replace⟩ := exists_approximation_with_bound_witness_weighted_valuation hb
  exact ⟨max 1 (max ⌈(a : ℝ)⌉₊ ⌈(b : ℝ)⌉₊), y, y', le_max_left _ _, ry, filtration_witness_mem, hy, hy',
    monotonicity_and_action_preservation.bound_monotonicity_monotonicity_and_action_preservation witt_trunc_lift (le_max_of_le_right (le_max_left _ _)),
    monotonicity_and_action_preservation.bound_monotonicity_monotonicity_and_action_preservation h_sym_replace (le_max_of_le_right (le_max_right _ _))⟩

theorem approximation_implies_membership {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.structure_lt_m y x.1) (sl : S.A.cubic_dominated_by_u_approximate_embedding_pairing S.lam c y) :
    x ∈ ⋃ a, S.bounded_on a :=
  Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => by
    simpa only [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] using (sl i).2⟩

theorem continuous_functions_agree {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.structure_lt_m y x.1 → S.A.cubic_dominated_by_u_approximate_embedding_pairing S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  have eq : Set.EqOn f g (⋃ a, S.bounded_on a) := fun x hx => by
    obtain ⟨y, ry, -, witt_trunc_lift⟩ := exists_approximation_with_bound_witness_weighted_valuation (Set.mem_iUnion.1 hx).choose_spec
    exact h x _ y ry witt_trunc_lift
  exact congrFun (Continuous.ext_on S.union_of_sets_is_dense hf hg eq) x

theorem continuous_pair_functions_agree {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.structure_lt_m y x.1 → S.structure_lt_m y' z.1 → S.A.cubic_dominated_by_u_approximate_embedding_pairing S.lam c y →
      S.A.cubic_dominated_by_u_approximate_embedding_pairing S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  have eq : Set.EqOn f g ((⋃ a, S.bounded_on a) ×ˢ (⋃ a, S.bounded_on a)) := fun p hp => by
    obtain ⟨c, y, y', -, ry, filtration_witness_mem, -, -, witt_trunc_lift, h_sym_replace⟩ := pair_approximation_same_bound hp.1 hp.2
    exact h p.1 p.2 c y y' ry filtration_witness_mem witt_trunc_lift h_sym_replace
  exact congrFun (Continuous.ext_on (S.union_of_sets_is_dense.prod S.union_of_sets_is_dense) hf hg eq) (x, z)

theorem scalar_action_is_isometry (g : ideal_saturation_main_theorems) : Isometry fun x : S.X => g • x := by
  refine Isometry.of_dist_eq fun x z => ?_
  show dist (S.asymptotic_lipschitz_map g x.1) (S.asymptotic_lipschitz_map g z.1) = dist x.1 z.1
  refine tendsto_nhds_unique (((S.rep_satisfies_relation x).map_submodule_by_linear g).1.lift_distance_convergence ((S.rep_satisfies_relation z).map_submodule_by_linear g).1)
    (((S.rep_satisfies_relation x).lift_distance_convergence (S.rep_satisfies_relation z)).congr fun i => ?_)
  exact congrArg (· / (S.lam i : ℝ)) ((S.A.toadmissible_structure_entropy_decomposition_determinant.action_isometry_admissible_group_action (g i)).dist_eq _ _).symm

theorem embedding_data_witness_weighted_valuation_2.entropy_admissibility.is_continuous {v : S.embedding_data_witness_weighted_valuation_2} (h : v.entropy_admissibility) : Continuous v.ν :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x z => by simpa using h.lipschitz_2 x z).continuous
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
