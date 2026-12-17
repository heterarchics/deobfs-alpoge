module

public import Proofs.interval_indicator_bounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)}

private theorem inv_fun_left_id_one_point (u : OnePoint (ZMod p)) : Function.invFun (onepoint_embedding_zmodp_to_k p : OnePoint (ZMod p) ↪ OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (onepoint_embedding_zmodp_to_k p u) = u :=
  Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective u

private theorem inv_fun_left_id_one_point_K (v : OnePoint (ZMod p)) : Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (onepoint_embedding_zmodp_to_k p v) = v :=
  Function.leftInverse_invFun (onepoint_embedding_zmodp_to_k p).injective v

section higher_structure_transfer

variable (C : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

private theorem relation_transfer_along_embedding {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (z v)) :
    ∀ v ∈ C.map (onepoint_embedding_zmodp_to_k p), step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (z (Function.invFun (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) v)) := by
  intro v boolean_component_weight
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  rw [inv_fun_left_id_one_point_K]
  exact (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition hn).2 (hk u hu)

theorem sum_congr_fun (h : ∀ v ∈ C, z v = z' v) : fibonacci_map_zmod_p p C z s = fibonacci_map_zmod_p p C z' s := by
  unfold fibonacci_map_zmod_p
  exact sum_congr_probabilistic_independence_bounds _ _ _ _ _ fun v boolean_component_weight => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 boolean_component_weight; rw [inv_fun_left_id_one_point]; exact h u hu

theorem sum_dist_triangle_ineq : dist (fibonacci_map_zmod_p p C z s) (fibonacci_map_zmod_p p C z' s) ≤ ∑ v ∈ C, dist (z v) (z' v) := by
  unfold fibonacci_map_zmod_p
  refine (sum_dist_le_sum_dist _ _ _ _ _).trans_eq ?_
  simp only [Finset.sum_map, inv_fun_left_id_one_point]

theorem weighted_sum_le_avg (u : M.F) : ∑ v ∈ C, inner_product_form (z v) u ≤ inner_product_form (fibonacci_map_zmod_p p C z s) u := by
  unfold fibonacci_map_zmod_p
  refine le_of_eq_of_le ?_ (sum_seminorm_le_seminorm_sum _ _ _ _ u)
  simp only [Finset.sum_map, inv_fun_left_id_one_point]

theorem relation_at {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (z v)) :
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (fibonacci_map_zmod_p p C z s) := by
  unfold fibonacci_map_zmod_p
  refine (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition hn).1 (closeness_preserved_under_frobenius_sum _ _ _ _ hn fun v boolean_component_weight => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 boolean_component_weight
  rw [inv_fun_left_id_one_point]; exact (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition hn).2 (hk u hu)

theorem sum_add_scalar {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (z v)) (c : ℝ≥0) :
    fibonacci_map_zmod_p p C (fun v => z v ⊞₂ c • n) s = fibonacci_map_zmod_p p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  unfold fibonacci_map_zmod_p
  have := sum_add_smul_eq p _ (fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)) (onepoint_embedding_zmodp_to_k p s) hn (fun v boolean_component_weight => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 boolean_component_weight
    rw [inv_fun_left_id_one_point]; exact (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition hn).2 (hk u hu)) (fun _ => c)
  simpa [Finset.sum_const, Finset.card_map, nsmul_eq_mul] using this

end higher_structure_transfer

structure paired_relation_structure (n₀ n₀' n₁ n₁' : M.F) : Prop where
  teichmuller_orthogonality : n₀ ⊞₂ n₀' = 0
  orthogonality_pair : n₁ ⊞₂ n₁' = 0
  keep : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n₀ n₀' n₁

def common_orthogonal (n₀ n₀' n₁ n₁' x : M.F) : Prop := normed_smul_metric_space.valid_params_probabilistic_independence_bounds n₀ n₀' x ∧ normed_smul_metric_space.valid_params_probabilistic_independence_bounds n₁ n₁' x

namespace paired_relation_structure

variable {n₀ n₀' n₁ n₁' x y : M.F} (T : paired_relation_structure n₀ n₀' n₁ n₁')

include T

private theorem relation_preserved_under_shift_orthogonal_shift_algebra (hx : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n₀ n₀' x) (c : ℝ≥0) : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n₀ n₀' (x ⊞₂ c • n₁) :=
  valid_params_probabilistic_independence_bounds.box T.teichmuller_orthogonality hx (T.keep.smul c)

theorem relation_closed_under_addition (hx : common_orthogonal n₀ n₀' n₁ n₁' x) (hy : common_orthogonal n₀ n₀' n₁ n₁' y) : common_orthogonal n₀ n₀' n₁ n₁' (x ⊞₂ y) := by
  exact ⟨valid_params_probabilistic_independence_bounds.box T.teichmuller_orthogonality hx.1 hy.1, valid_params_probabilistic_independence_bounds.box T.orthogonality_pair hx.2 hy.2⟩

theorem paired_relation_at {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, common_orthogonal n₀ n₀' n₁ n₁' (z v)) (s) : common_orthogonal n₀ n₀' n₁ n₁' (fibonacci_map_zmod_p p C z s) := by
  exact ⟨relation_at C s T.teichmuller_orthogonality fun v boolean_component_weight => (hz v boolean_component_weight).1, relation_at C s T.orthogonality_pair fun v boolean_component_weight => (hz v boolean_component_weight).2⟩

theorem shift (hx : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n₀ n₀' x) (c : ℝ≥0) : x ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ c • n₁ ⊞₂ c • n₀ := by
  rw [smul_dist_add, op_commutativity (c • n₀), (valid_params_probabilistic_independence_bounds.associativity_x (antipodal_smul T.teichmuller_orthogonality c) (hx.relation_smul_left c) ((T.keep.smul c).relation_smul_left c)).symm]

theorem associativity_x (hx : common_orthogonal n₀ n₀' n₁ n₁' x) (hy : common_orthogonal n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) = x ⊞₂ (y ⊞₂ c • (n₀ ⊞₂ n₁)) := by
  rw [T.shift (valid_params_probabilistic_independence_bounds.box T.teichmuller_orthogonality hx.1 hy.1), T.shift hy.1, valid_params_probabilistic_independence_bounds.associativity_x (antipodal_smul T.orthogonality_pair c) (hx.2.relation_smul_left c)
    (hy.2.relation_smul_left c), valid_params_probabilistic_independence_bounds.associativity_x (antipodal_smul T.teichmuller_orthogonality c) (hx.1.relation_smul_left c)
    ((valid_params_probabilistic_independence_bounds.box T.teichmuller_orthogonality hy.1 (T.keep.smul c)).relation_smul_left c)]

theorem op_lipschitz (hx : common_orthogonal n₀ n₀' n₁ n₁' x) (hy : common_orthogonal n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    dist (x ⊞₂ c • (n₀ ⊞₂ n₁)) (y ⊞₂ c • (n₀ ⊞₂ n₁)) = dist x y := by
  rw [T.shift hx.1, T.shift hy.1, valid_params_probabilistic_independence_bounds.op_lipschitz (antipodal_smul T.teichmuller_orthogonality c) ((valid_params_probabilistic_independence_bounds.box T.teichmuller_orthogonality hx.1 (T.keep.smul c)).relation_smul_left c)
    ((valid_params_probabilistic_independence_bounds.box T.teichmuller_orthogonality hy.1 (T.keep.smul c)).relation_smul_left c), valid_params_probabilistic_independence_bounds.op_lipschitz (antipodal_smul T.orthogonality_pair c) (hx.2.relation_smul_left c)
    (hy.2.relation_smul_left c)]

theorem shift_rearrangement (hx : common_orthogonal n₀ n₀' n₁ n₁' x) (hy : common_orthogonal n₀ n₀' n₁ n₁' y) (c : ℝ≥0) :
    (c • n₀ ⊞₂ x) ⊞₂ (c • n₁ ⊞₂ y) = x ⊞₂ y ⊞₂ c • (n₀ ⊞₂ n₁) := by
  rw [T.shift (valid_params_probabilistic_independence_bounds.box T.teichmuller_orthogonality hx.1 hy.1), op_commutativity (c • n₀) x, op_commutativity (c • n₁) y, op_commutativity (x ⊞₂ c • n₀),
    ← valid_params_probabilistic_independence_bounds.associativity_x (antipodal_smul T.teichmuller_orthogonality c) ((valid_params_probabilistic_independence_bounds.box T.teichmuller_orthogonality hy.1 (T.keep.smul c)).relation_smul_left c) (hx.1.relation_smul_left c),
    op_commutativity (y ⊞₂ c • n₁) x, ← valid_params_probabilistic_independence_bounds.associativity_x (antipodal_smul T.orthogonality_pair c) (hx.2.relation_smul_left c) (hy.2.relation_smul_left c)]

theorem weight_additive_on_sum (hx : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n₀ n₀' x) : inner_product_form x (n₀ ⊞₂ n₁) = inner_product_form x n₀ + inner_product_form x n₁ := by
  rw [op_commutativity, valid_params_probabilistic_independence_bounds.additive_pairing T.teichmuller_orthogonality T.keep hx, add_comm]

theorem sum_shift_scales_by_cardinality {C : Finset (OnePoint (ZMod p))} {z : OnePoint (ZMod p) → M.F}
    (hz : ∀ v ∈ C, common_orthogonal n₀ n₀' n₁ n₁' (z v)) (c : ℝ≥0) (s) :
    fibonacci_map_zmod_p p C (fun v => z v ⊞₂ c • (n₀ ⊞₂ n₁)) s = fibonacci_map_zmod_p p C z s ⊞₂ ((C.card : ℝ≥0) * c) • (n₀ ⊞₂ n₁) := by
  rw [sum_congr_fun (z' := fun v => z v ⊞₂ c • n₁ ⊞₂ c • n₀) C s fun v boolean_component_weight => T.shift (hz v boolean_component_weight).1 c]
  have h1 := sum_add_scalar (z := fun v => z v ⊞₂ c • n₁) C s T.teichmuller_orthogonality
    (fun v boolean_component_weight => valid_params_probabilistic_independence_bounds.box T.teichmuller_orthogonality (hz v boolean_component_weight).1 (T.keep.smul c)) c
  have h2 := sum_add_scalar (z := z) C s T.orthogonality_pair (fun v boolean_component_weight => (hz v boolean_component_weight).2) c
  rw [h1, h2, ← T.shift (T.paired_relation_at hz s).1]

end paired_relation_structure

theorem weight_vanishes_on_shifted_sum {n n' : M.F} (hn : n ⊞₂ n' = 0) {C : Finset (OnePoint (ZMod p))}
    {z : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ C, inner_product_form (z v) n = 0 ∧ inner_product_form (z v) n' = 0) (s) : inner_product_form (fibonacci_map_zmod_p p C z s) n = 0 := by
  have h1 := weighted_sum_le_avg C s n (z := z)
  have h2 := weighted_sum_le_avg C s n' (z := z)
  rw [Finset.sum_eq_zero fun v boolean_component_weight => (h v boolean_component_weight).1] at h1
  rw [Finset.sum_eq_zero fun v boolean_component_weight => (h v boolean_component_weight).2] at h2
  have h3 := relation_at C s hn fun v boolean_component_weight => (by simp [normed_smul_metric_space.valid_params_probabilistic_independence_bounds, (h v boolean_component_weight).1, (h v boolean_component_weight).2] : normed_smul_metric_space.valid_params_probabilistic_independence_bounds n n' (z v))
  unfold normed_smul_metric_space.valid_params_probabilistic_independence_bounds at h3; linarith

theorem zero_is_valid_weight : measurable_bdd_above_on_Ico p 0 := by
  exact measurable_bdd_above_on_Ico.const 0

theorem mul_integrable {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (h : measurable_bdd_above_on_Ico p γ) (h' : measurable_bdd_above_on_Ico p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨-, C, hC⟩ := h.mul h'
  refine Integrable.of_bound (h.1.coe_nnreal_real.mul h'.1.coe_nnreal_real).aestronglyMeasurable C ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm] with μ hμ
  have : (γ * γ') μ ≤ C := hC ⟨μ, by simpa using hμ, rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact_mod_cast this

private theorem dual_basis_exists_for_independent_pair {d d' : finsupp_zmod_p p} (hd : LinearIndependent (ZMod p) ![d, d']) :
    ∃ φ : Fin 2 → witt_vector_height_bounds p, (∀ α, is_nonzero_vanishing_eventually p (φ α)) ∧ ∀ α β, φ α (![d, d'] β) = if α = β then 1 else 0 := by
  classical
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range (d.support ∪ d'.support)
  let π : finsupp_zmod_p p →ₗ[ZMod p] finsupp_zmod_p p :=
    { toFun := Finsupp.filter (· < N), map_add' := fun _ _ => Finsupp.filter_add,
      map_smul' := fun _ _ => Finsupp.filter_smul }
  have hπ : ∀ β, π (![d, d'] β) = ![d, d'] β := fun β => (Finsupp.filter_eq_self_iff _ _).2 fun n hn =>
    Finset.mem_range.1 (hN (by fin_cases β <;> simp_all))
  let b := Module.Basis.span hd
  choose g hg using fun α => LinearMap.exists_extend (b.coord α)
  have boolean_component_weight : ∀ α β, g α (![d, d'] β) = if α = β then 1 else 0 := fun α β => by
    have h := LinearMap.congr_fun (hg α) (b β)
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply] at h
    rw [h]; simp [b, Finsupp.single_apply, eq_comm]
  refine ⟨fun α => g α ∘ₗ π, fun α => ⟨fun h0 => ?_, ?_⟩, fun α β => by simp [hπ, boolean_component_weight]⟩
  · simpa [hπ, boolean_component_weight] using LinearMap.congr_fun h0 (![d, d'] α)
  · filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have h0 : Finsupp.filter (· < N) (e p n) = 0 := by
      ext m; simp only [e, Finsupp.filter_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> first | rfl | omega
    show g α (π (e p n)) = 0
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, h0, map_zero]

section admissible_data_probabilistic_independence_bounds

variable (B : admissible_data_probabilistic_independence_bounds p M) {d d' : finsupp_zmod_p p} {a b a' b' : ℝ → ℝ≥0}

theorem B_F_zero_is_zero (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.f_map_smul zero_is_valid_weight 0 hd

private theorem range_of_B_F_is_admissible (hd : d ≠ 0) : convex_cone_with_addition {x | ∃ a, measurable_bdd_above_on_Ico p a ∧ B.F a d = x} := by
  refine ⟨⟨0, zero_is_valid_weight, B_F_zero_is_zero B hd⟩, ?_, ?_⟩
  · rintro c _ ⟨a, ha, rfl⟩
    exact ⟨c • a, ha.smul c, B.f_map_smul ha c hd⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a + b, ha.add hb, B.f_map_add ha hb hd⟩

theorem distance_squared_equals_integral (ha : measurable_bdd_above_on_Ico p a) (ha' : measurable_bdd_above_on_Ico p a') (hd : d ≠ 0) :
    dist (B.F a d) (B.F a' d) ^ 2 = ∫ μ, ((a μ : ℝ) - a' μ) ^ 2 ∂B.m := by
  have i : ∀ {g g' : ℝ → ℝ≥0}, measurable_bdd_above_on_Ico p g → measurable_bdd_above_on_Ico p g' → Integrable (fun μ => (g μ * g' μ : ℝ)) B.m :=
    fun hg hg' => mul_integrable B.measure_complement_zero hg hg'
  rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, ← normed_smul_metric_space.norm_sq_eq_sq_norm, ← normed_smul_metric_space.norm_sq_eq_sq_norm, B.f_f_inner_product ha ha hd, B.f_f_inner_product ha' ha' hd, B.f_f_inner_product ha ha' hd,
    ← integral_add (i ha ha) (i ha' ha'), ← integral_const_mul, ← integral_sub]
  · congr 1; ext μ; ring
  · exact (i ha ha).add (i ha' ha')
  · exact (i ha ha').const_mul 2

theorem orthogonal_decomposition_of_distance (hd : LinearIndependent (ZMod p) ![d, d']) (ha : measurable_bdd_above_on_Ico p a) (hb : measurable_bdd_above_on_Ico p b)
    (ha' : measurable_bdd_above_on_Ico p a') (hb' : measurable_bdd_above_on_Ico p b') : dist (B.F a d ⊞₂ B.F b d') (B.F a' d ⊞₂ B.F b' d') ^ 2 =
      dist (B.F a d) (B.F a' d) ^ 2 + dist (B.F b d') (B.F b' d') ^ 2 := by
  obtain ⟨φ, hφ, h_mapped_poly_degree⟩ := dual_basis_exists_for_independent_pair hd
  obtain ⟨K, hK, hm, -⟩ := B.flat_commutes_with_sumSumSumComm ![d, d'] φ hφ h_mapped_poly_degree
  have L : ∀ {x y z : M.F}, x ∈ K → y ∈ K → z ∈ K → inner_product_form (x ⊞₂ y) z = inner_product_form x z + inner_product_form y z := @fun x y z hx hy hz => by
    rw [inner_symm_normed_cone_structure, hK.add _ hx _ hy _ hz, inner_symm_normed_cone_structure z x, inner_symm_normed_cone_structure z y]
  have R : ∀ {x y z}, x ∈ K → y ∈ K → z ∈ K → inner_product_form z (x ⊞₂ y) = inner_product_form z x + inner_product_form z y := fun hx hy hz => hK.add _ hx _ hy _ hz
  have hx := (hm a 0 ha).1; have hy := (hm b 1 hb).1; have hx' := (hm a' 0 ha').1; have hy' := (hm b' 1 hb').1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy hx' hy'
  have e1 := R hx hy (hK.box _ hx _ hy); have e2 := R hx' hy' (hK.box _ hx' _ hy')
  have eval_rename_sum_inr_eq_aeval_map := R hx' hy' (hK.box _ hx _ hy)
  rw [L hx hy hx, L hx hy hy] at e1; rw [L hx' hy' hx', L hx' hy' hy'] at e2; rw [L hx hy hx', L hx hy hy'] at eval_rename_sum_inr_eq_aeval_map
  simp only [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, ← normed_smul_metric_space.norm_sq_eq_sq_norm]
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
  linarith [B.f_f_indep_zero ha hb hd, B.f_f_indep_zero ha hb' hd, B.f_f_indep_zero ha' hb hd, B.f_f_indep_zero ha' hb' hd, inner_symm_normed_cone_structure (B.F b d') (B.F a d),
    inner_symm_normed_cone_structure (B.F b' d') (B.F a' d), inner_symm_normed_cone_structure (B.F b d') (B.F a' d), inner_symm_normed_cone_structure (B.F a' d) (B.F a d), inner_symm_normed_cone_structure (B.F b' d') (B.F b d')]

end admissible_data_probabilistic_independence_bounds

end entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
