module

public import Proofs.independence_factorization

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {σ : Type} [Fintype σ] {n : ℕ}

abbrev reduce_mod_n (i : ℕ) (E : σ → product_finite_type → ZMod (p ^ n)) : product_finite_type → σ → ZMod (p ^ i) := fun ω α => residual_map p i (E α ω)

abbrev truncation_mod_p_restricted (i : ℕ) (E : σ → product_finite_type → ZMod (p ^ n)) : product_finite_type → {a : σ × Fin n // i ≤ a.2} → ZMod p :=
  fun ω a => tensor_decomposition_constrained p a.1.2 (E a.1.1 ω)

structure filtration_structure_probabilistic_independence_bounds (D : dense_data_structure W) (E : σ → product_finite_type → ZMod (p ^ n)) (𝒦 : Set W.M.F) : Prop where
  flat : convex_hull_like_set 𝒦
  filter_set_def : ∀ {γ}, measurable_bdd_above_on_Ico p γ → ∀ α, ∀ i < n, D.filter_set_def γ (tensor_decomposition_constrained p i ∘ E α) ∈ 𝒦
  apply_satisfies : ∀ x ∈ 𝒦, is_nonpositive_on_special_set x
  fix : ∀ x ∈ 𝒦, stabilizer_of_coloring (fun ω α => E α ω) x
  scaled_cycle : ∀ {Δ : Type} (Z : product_finite_type → Δ) (P : σ → ℕ → Prop),
    (∀ ω ω', Z ω = Z ω' ↔ ∀ α, ∀ i < n, P α i → tensor_decomposition_constrained p i (E α ω) = tensor_decomposition_constrained p i (E α ω')) → kernel_quotient_path_construction W Z ∈ 𝒦

namespace filtration_structure_probabilistic_independence_bounds

variable {D : dense_data_structure W} {E : σ → product_finite_type → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : filtration_structure_probabilistic_independence_bounds D E 𝒦)

include h

omit [Fintype σ] in
theorem residual_map (α : σ) {i : ℕ} (hi : i ≤ n) : kernel_quotient_path_construction W (residual_map p i ∘ E α) ∈ 𝒦 := by
  refine h.scaled_cycle _ (fun β k => β = α ∧ k < i) fun ω ω' => ?_
  rw [Function.comp_apply, Function.comp_apply, zmod_truncation_iff_digitwise hi]
  exact ⟨fun hd => by rintro β k - ⟨rfl, hk⟩; exact hd k hk, fun hd k hk => hd α k (hk.trans_le hi) ⟨rfl, hk⟩⟩

omit [Fintype σ] in
theorem low {i : ℕ} (hi : i ≤ n) : kernel_quotient_path_construction W (reduce_mod_n i E) ∈ 𝒦 := by
  refine h.scaled_cycle _ (fun _ k => k < i) fun ω ω' => ?_
  simp only [reduce_mod_n, funext_iff, zmod_truncation_iff_digitwise hi]
  exact ⟨fun hd β k _ hk => hd β k hk, fun hd β k hk => hd β k (hk.trans_le hi) hk⟩

omit [Fintype σ] in
theorem high (i : ℕ) : kernel_quotient_path_construction W (truncation_mod_p_restricted i E) ∈ 𝒦 := by
  refine h.scaled_cycle _ (fun _ k => i ≤ k) fun ω ω' => ?_
  simp only [truncation_mod_p_restricted, funext_iff, Subtype.forall, Prod.forall, Fin.forall_iff]

omit [Fintype σ] in
theorem evaluated_family_in_kernel (α : σ) : weighted_sum_construction_probabilistic_independence_bounds W n (E α) ∈ 𝒦 := by
  exact h.flat.finsum_mem_cone fun i hi => h.residual_map α (Finset.mem_range.1 hi).le

theorem full_family_in_kernel : multilinear_form_from_evaluations W n E ∈ 𝒦 := by
  exact h.flat.finsum_mem_cone fun α _ => h.evaluated_family_in_kernel α

omit [Fintype σ] in
theorem digit_weighted_sum {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (α : σ) : digit_weighted_sum D n γ (E α) ∈ 𝒦 := by
  exact h.flat.finsum_mem_cone fun i hi => h.filter_set_def (hγ i) α i (Finset.mem_range.1 hi)

end filtration_structure_probabilistic_independence_bounds

variable [W.IsDense] [DecidableEq σ] {E L : σ → product_finite_type → ZMod (p ^ n)}

theorem existence_of_kernel_family (D : dense_data_structure W) (hE : uniform_random_variable fun ω α => E α ω) : ∃ 𝒦, filtration_structure_probabilistic_independence_bounds D E 𝒦 := by
  classical
  have hF := multivariate_to_univariate hE
  obtain ⟨𝒦, homogeneous_lift_valuation_coefficient_matrix_encoding, h_bdd_support, hfix, -⟩ := dense_data_structure.flat D hF
  refine ⟨𝒦, homogeneous_lift_valuation_coefficient_matrix_encoding, fun hγ α i hi => h_bdd_support _ (α, ⟨i, hi⟩) hγ, fun x hx => (hfix x hx).1,
    fun x hx => (hfix x hx).2.mono fun ω ω' hw => funext fun q => congrArg (tensor_decomposition_constrained p q.2) (congrFun hw q.1),
    fun Z P one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  rw [indep_conditional_expectation_factorization hF (Finset.univ.filter fun q : σ × Fin n => P q.1 q.2) fun ω ω' => by
    rw [one_point_weighted_sum_probabilistic_independence_bounds]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall, Fin.forall_iff, Function.comp_apply]]
  refine homogeneous_lift_valuation_coefficient_matrix_encoding.finsum_mem_cone fun q _ => ?_
  rw [← D.one (tensor_decomposition_constrained p q.2 ∘ E q.1) ((indep_pi_iff.1 hF).1 q)]
  exact h_bdd_support 1 q dense_module_embedding.one_is_unit_mod_p

omit [W.IsDense] in
theorem truncation_preserves_validity (hE : uniform_random_variable fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : uniform_random_variable (reduce_mod_n i E) := by
  let c := ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))
  have hf : Function.Surjective (AddMonoidHom.compLeft c.toAddMonoidHom σ) := fun v =>
    ⟨fun α => (ZMod.ringHom_surjective c (v α)).choose,
      funext fun α => (ZMod.ringHom_surjective c (v α)).choose_spec⟩
  convert hE.comp (surjective_add_hom_is_measurable _ hf) using 1
  funext ω α
  exact equals_cast_hom hi (E α ω)

theorem full_family_decomposition (hE : uniform_random_variable fun ω α => E α ω) : multilinear_form_from_evaluations W n E = span_of_finset_pairwise (Finset.range n) fun i => kernel_quotient_path_construction W (reduce_mod_n i E) := by
  obtain ⟨D⟩ := exp_double_exp_bound (W := W)
  obtain ⟨𝒦, h⟩ := existence_of_kernel_family D hE
  unfold multilinear_form_from_evaluations weighted_sum_construction_probabilistic_independence_bounds
  rw [h.flat.sum_commute (u := fun α i => kernel_quotient_path_construction W (residual_map p i ∘ E α)) fun α _ i hi => h.residual_map α (Finset.mem_range.1 hi).le]
  exact finset_sum_congr_modular_pair_constructions fun i hi => (indep_conditional_expectation_factorization (e := fun α => residual_map p i ∘ E α) (truncation_preserves_validity hE (Finset.mem_range.1 hi).le)
    Finset.univ fun ω ω' => by simp [funext_iff]).symm

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem equivalence_of_kernels.equivalent_truncations_equal (h : equivalence_of_kernels E L) {i : ℕ} (hi : i ≤ n) : kernel_quotient_path_construction W (reduce_mod_n i L) = kernel_quotient_path_construction W (reduce_mod_n i E) := by
  exact W_eq_of_mutual_equiv (fun ω ω' hw => funext ((h i hi ω ω').1 (congrFun hw)))
    fun ω ω' hw => funext ((h i hi ω ω').2 (congrFun hw))

theorem equivalence_of_kernels.full_family_in_kernel (h : equivalence_of_kernels E L) (hE : uniform_random_variable fun ω α => E α ω) : multilinear_form_from_evaluations W n L = multilinear_form_from_evaluations W n E := by
  rw [full_family_decomposition (h.unit_interval_measure hE), full_family_decomposition hE]
  exact finset_sum_congr_modular_pair_constructions fun i hi => h.equivalent_truncations_equal (Finset.mem_range.1 hi).le

omit [W.IsDense] in
theorem truncation_independent_of_high (hE : uniform_random_variable fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Indep (reduce_mod_n i E) (truncation_mod_p_restricted i E) := by
  exact indep_from_predicate_partition (multivariate_to_univariate hE) (fun q : σ × Fin n => (q.2 : ℕ) < i)
    (fun ω ω' hd => funext fun α => (zmod_truncation_iff_digitwise hi _ _).2 fun k hk => hd (α, ⟨k, hk.trans_le hi⟩) hk)
    fun ω ω' hd => funext fun a => hd a.1 (not_lt.2 a.2)

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem evaluation_map_identity {i : ℕ} (hi : i ≤ n) : kernel_quotient_path_construction W (shifted_pair (reduce_mod_n i E) (truncation_mod_p_restricted i E)) = kernel_quotient_path_construction W fun ω α => E α ω := by
  refine W_eq_of_mutual_equiv (fun ω ω' hw => Prod.ext (funext fun α => congrArg (residual_map p i) (congrFun hw α))
    (funext fun a => congrArg (tensor_decomposition_constrained p a.1.2) (congrFun hw a.1.1))) fun ω ω' hw => funext fun α => ?_
  have h2 := (zmod_truncation_iff_digitwise le_rfl (E α ω) (E α ω')).2 fun k hk => by
    by_cases hki : k < i
    · exact (zmod_truncation_iff_digitwise hi _ _).1 (congrFun (congrArg Prod.fst hw) α) k hki
    · exact congrFun (congrArg Prod.snd hw) ⟨(α, ⟨k, hk⟩), not_lt.1 hki⟩
  rwa [reduction_at_n_is_identity, reduction_at_n_is_identity] at h2

private theorem cone_contains_special_element (B : partition_block) {q : W.M.F} (hq : global_stabilizer q) : B.twisted_all_steps_in_complement W q :=
  renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.sqrt_2 (I := ∅) (fun g _ _ _ => by rw [hq B.g⁻¹, hq g]) (Finset.disjoint_empty_right _)

omit [W.IsDense] in
private theorem cone_closed_under_scaling {B : partition_block} {y : W.M.F} (hy : B.is_pull_family y) (c : ℝ≥0) : B.is_pull_family (c • y) := by
  show renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 B.I (B.g⁻¹ • c • y)
  rw [smul_comm]
  exact fun g I' hr hd => by rw [smul_comm, hy g I' hr hd]

omit [W.IsDense] in
private theorem pairing_sum_le_sup (y : W.M.F) {τ : Type} (s : Finset τ) (u : τ → W.M.F) :
    ∑ j ∈ s, inner_product_form y (u j) ≤ inner_product_form y (span_of_finset_pairwise s u) := by
  rw [span_of_finset_pairwise, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons]; linarith [additive_pairing y (u a) (l.map u |>.foldr (· ⊞₂ ·) 0)]

theorem decomposition_with_cone_membership {B : partition_block} {x witt_index_inr_inr_inr_inl : W.M.F} (hxc : is_nonpositive_on_special_set witt_index_inr_inr_inr_inl ∧ B.is_pull_family witt_index_inr_inr_inr_inl) (hx : B.is_pull_family x) {ϱ : ℝ≥0}
    (h : x ⊞₂ witt_index_inr_inr_inr_inl = ϱ • B.top W) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x (witt_index_inr_inr_inr_inl ⊞₂ ϱ • B.tag_negate W) ∧ is_nonpositive_on_special_set (witt_index_inr_inr_inr_inl ⊞₂ ϱ • B.tag_negate W) ∧
      B.is_pull_family (witt_index_inr_inr_inr_inl ⊞₂ ϱ • B.tag_negate W) ∧
      ∀ u, B.is_pull_family u → ϱ * inner_product_form u (B.top W) ≤ inner_product_form u x + inner_product_form u witt_index_inr_inr_inr_inl → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x (witt_index_inr_inr_inr_inl ⊞₂ ϱ • B.tag_negate W) u := by
  have h_alpha_coord_eq : is_nonpositive_on_special_set x := fun q hq => by
    have h1 := additive_pairing q x witt_index_inr_inr_inr_inl
    rw [h, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure q x, inner_symm_normed_cone_structure q witt_index_inr_inr_inr_inl, inner_orthogonal_complement_zero hxc.1 hxc.2 (cone_contains_special_element B hq), inner_symm_normed_cone_structure q] at h1
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ϱ.coe_nonneg ((partition_block.apply_satisfies B).1 q hq)]
  rcases eq_or_ne ϱ 0 with rfl | h_kernel_cond
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] at h
    rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_zero_right]
    refine ⟨h, hxc.1, hxc.2, fun u _ hu => (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.witness_equivalence_under_condition h).2 ?_⟩
    have h1 := additive_pairing u x witt_index_inr_inr_inr_inl
    rw [h, inner_zero_right_normed_cone_structure_3] at h1
    show inner_product_form u x + inner_product_form u witt_index_inr_inr_inr_inl = 0
    simp only [NNReal.coe_zero, zero_mul] at hu
    linarith
  have h_rk_apply : ∀ y : W.M.F, ϱ • ϱ⁻¹ • y = y := fun y => by rw [smul_smul, mul_inv_cancel₀ h_kernel_cond, one_smul]
  have h1 : ϱ⁻¹ • x ⊞₂ ϱ⁻¹ • witt_index_inr_inr_inr_inl = B.top W := by rw [← smul_dist_add, h, smul_smul, inv_mul_cancel₀ h_kernel_cond, one_smul]
  obtain ⟨h_le_two_s_minus_t, hN, hon, hk⟩ := swap_sum_components ⟨h_alpha_coord_eq.smul _, cone_closed_under_scaling hx _⟩ ⟨hxc.1.smul _, cone_closed_under_scaling hxc.2 _⟩ h1
  have existence_special_eigenvector : ϱ • (ϱ⁻¹ • witt_index_inr_inr_inr_inl ⊞₂ B.tag_negate W) = witt_index_inr_inr_inr_inl ⊞₂ ϱ • B.tag_negate W := by rw [smul_dist_add, h_rk_apply]
  refine ⟨by simpa only [h_rk_apply, existence_special_eigenvector] using h_le_two_s_minus_t.smul ϱ, existence_special_eigenvector ▸ hN.smul ϱ, existence_special_eigenvector ▸ cone_closed_under_scaling hon ϱ, fun u hu hle => ?_⟩
  have hk := (hk u hu).2 (by
    rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, ← mul_add]
    calc inner_product_form u (B.top W) = ((ϱ⁻¹ : ℝ≥0) : ℝ) * (ϱ * inner_product_form u (B.top W)) := by
          rw [← mul_assoc, ← NNReal.coe_mul, inv_mul_cancel₀ h_kernel_cond, NNReal.coe_one, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (ϱ⁻¹).coe_nonneg)
  simpa only [h_rk_apply, existence_special_eigenvector] using h_le_two_s_minus_t.mirror_smul_pair hk ϱ

theorem existence_of_decomposition_probabilistic_independence_bounds (hE : uniform_random_variable fun ω α => E α ω) {B : partition_block} (hB : B.Is fun ω α => E α ω) :
    ∃ h_dense_subspace, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (multilinear_form_from_evaluations W n E) h_dense_subspace ∧ (is_nonpositive_on_special_set (multilinear_form_from_evaluations W n E) ∧ B.is_pull_family (multilinear_form_from_evaluations W n E)) ∧
      (is_nonpositive_on_special_set h_dense_subspace ∧ B.is_pull_family h_dense_subspace) ∧ (∀ y, B.twisted_all_steps_in_complement W y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W n E) h_dense_subspace y) ∧
      ∀ i < n, ∀ y, stabilizer_of_coloring (fun ω α => tensor_decomposition_constrained p i (E α ω)) y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W n E) h_dense_subspace y := by
  obtain ⟨D⟩ := exp_double_exp_bound (W := W)
  obtain ⟨𝒦, h⟩ := existence_of_kernel_family D hE
  have hon : ∀ x ∈ 𝒦, is_nonpositive_on_special_set x ∧ B.is_pull_family x := fun x hx => ⟨h.apply_satisfies x hx, (h.fix x hx).on hB.ge⟩
  have hm : ∀ i ∈ Finset.range n, kernel_quotient_path_construction W (reduce_mod_n i E) ∈ 𝒦 := fun i hi => h.low (Finset.mem_range.1 hi).le
  have hm' : ∀ i ∈ Finset.range n, kernel_quotient_path_construction W (truncation_mod_p_restricted i E) ∈ 𝒦 := fun i _ => h.high i
  have hmm : ∀ i ∈ Finset.range n, kernel_quotient_path_construction W (reduce_mod_n i E) ⊞₂ kernel_quotient_path_construction W (truncation_mod_p_restricted i E) ∈ 𝒦 :=
    fun i hi => h.flat.box _ (hm i hi) _ (hm' i hi)
  have hT : ∀ i ≤ n, B.top W = kernel_quotient_path_construction W (shifted_pair (reduce_mod_n i E) (truncation_mod_p_restricted i E)) := fun i hi => by rw [hB.top, evaluation_map_identity hi]
  have hsum : multilinear_form_from_evaluations W n E ⊞₂ span_of_finset_pairwise (Finset.range n) (fun i => kernel_quotient_path_construction W (truncation_mod_p_restricted i E)) = (n : ℝ≥0) • B.top W := by
    rw [full_family_decomposition hE, show (n : ℝ≥0) = ((Finset.range n).card : ℝ≥0) by simp, ← finsum_const,
      finset_sum_congr_modular_pair_constructions fun i hi => (hT i (Finset.mem_range.1 hi).le).trans (indep_pair_map_add_and_orthogonal (truncation_independent_of_high hE (Finset.mem_range.1 hi).le)).1]
    refine h.flat.ext (h.flat.box _ (h.flat.finsum_mem_cone hm) _ (h.flat.finsum_mem_cone hm')) (h.flat.finsum_mem_cone hmm) fun z hz => ?_
    rw [h.flat.add _ (h.flat.finsum_mem_cone hm) _ (h.flat.finsum_mem_cone hm') _ hz, h.flat.pairing_finset_sum hz hm, h.flat.pairing_finset_sum hz hm',
      h.flat.pairing_finset_sum hz hmm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (h.flat.add _ (hm i hi) _ (hm' i hi) _ hz).symm
  have hx := hon _ h.full_family_in_kernel
  obtain ⟨h_le_two_s_minus_t, hN, h_main_implication_2, hk⟩ := decomposition_with_cone_membership (hon _ (h.flat.finsum_mem_cone hm')) hx.2 hsum
  refine ⟨_, h_le_two_s_minus_t, hx, ⟨hN, h_main_implication_2⟩, fun y hy => (h_le_two_s_minus_t.step_partition_characterization y).2 ?_, fun i hi y hy => ?_⟩
  · rw [inner_symm_normed_cone_structure y, inner_symm_normed_cone_structure y, inner_orthogonal_complement_zero hx.1 hx.2 hy, inner_orthogonal_complement_zero hN h_main_implication_2 hy, add_zero]
  have h_y_witness : stabilizer_of_coloring (fun ω α => E α ω) y := hy.mono fun ω ω' hw => funext fun α => congrArg (tensor_decomposition_constrained p i) (congrFun hw α)
  refine hk y (h_y_witness.on hB.ge) ?_
  have key : ∀ j ∈ Finset.range n, inner_product_form y (B.top W) = inner_product_form y (kernel_quotient_path_construction W (reduce_mod_n j E)) + inner_product_form y (kernel_quotient_path_construction W (truncation_mod_p_restricted j E)) := by
    intro j hj
    have hjn := (Finset.mem_range.1 hj).le
    rcases lt_or_ge i j with hij | hji
    · have hl : stabilizer_of_coloring (reduce_mod_n j E) y := hy.mono fun ω ω' hw => funext fun α =>
        (zmod_truncation_iff_digitwise hjn _ _).1 (congrFun hw α) i hij
      obtain ⟨e1, e2⟩ := indep_conditional_expectation_orthogonality (truncation_independent_of_high hE hjn) hl
      rw [hT j hjn, e1, e2, add_zero]
    · have hh : stabilizer_of_coloring (truncation_mod_p_restricted j E) y := hy.mono fun ω ω' hw => funext fun α => congrFun hw ⟨(α, ⟨i, hi⟩), hji⟩
      obtain ⟨e1, e2⟩ := indep_conditional_expectation_orthogonality (truncation_independent_of_high hE hjn).symm hh
      rw [hT j hjn, W_eq_of_mutual_equiv (Z' := shifted_pair (truncation_mod_p_restricted j E) (reduce_mod_n j E)) (fun ω ω' hw => Prod.ext (congrArg Prod.snd hw)
        (congrArg Prod.fst hw)) (fun ω ω' hw => Prod.ext (congrArg Prod.snd hw) (congrArg Prod.fst hw)), e1, e2, zero_add]
  have hs := Finset.sum_congr rfl key
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  rw [full_family_decomposition hE, NNReal.coe_natCast, hs]
  linarith [pairing_sum_le_sup y (Finset.range n) fun j => kernel_quotient_path_construction W (reduce_mod_n j E), pairing_sum_le_sup y (Finset.range n) fun j => kernel_quotient_path_construction W (truncation_mod_p_restricted j E)]

end entropy_decomposition_determinant.probabilistic_independence_bounds
