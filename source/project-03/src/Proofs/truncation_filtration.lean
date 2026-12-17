module

public import Proofs.automorphic_data_surjectivity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {σ : Type} [Fintype σ] {n : ℕ}

abbrev truncation_mod_p_pow_i (i : ℕ) (E : σ → product_finite_type → ZMod (p ^ n)) : product_finite_type → σ → ZMod (p ^ i) := fun ω α => lift_to_residue_field p i (E α ω)
abbrev truncation_mod_p_restricted (i : ℕ) (E : σ → product_finite_type → ZMod (p ^ n)) : product_finite_type → {a : σ × Fin n // i ≤ a.2} → ZMod p :=
  fun ω a => zmod_digit_extraction p a.1.2 (E a.1.1 ω)

structure filtration_structure_probabilistic_independence_bounds (D : dense_data_structure W) (E : σ → product_finite_type → ZMod (p ^ n)) (𝒦 : Set W.M.F) : Prop where
  flat : convex_hull_like_set 𝒦
  dyadic_shell_filter : ∀ {γ}, measurable_bdd_above_condition p γ → ∀ α, ∀ i < n, D.dyadic_shell_filter γ (zmod_digit_extraction p i ∘ E α) ∈ 𝒦
  phi_satisfies_property : ∀ x ∈ 𝒦, is_nonpositive_on_special_set x
  fix : ∀ x ∈ 𝒦, stabilizer_of_fixed_point (fun ω α => E α ω) x
  ring_component_def : ∀ {Δ : Type} (Z : product_finite_type → Δ) (P : σ → ℕ → Prop),
    (∀ ω ω', Z ω = Z ω' ↔ ∀ α, ∀ i < n, P α i → zmod_digit_extraction p i (E α ω) = zmod_digit_extraction p i (E α ω')) → kernel_quotient_path_construction W Z ∈ 𝒦

namespace filtration_structure_probabilistic_independence_bounds
variable {D : dense_data_structure W} {E : σ → product_finite_type → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : filtration_structure_probabilistic_independence_bounds D E 𝒦)
include h
omit [Fintype σ] in
theorem lift_to_residue_field (α : σ) {i : ℕ} (hi : i ≤ n) : kernel_quotient_path_construction W (lift_to_residue_field p i ∘ E α) ∈ 𝒦 :=
  h.ring_component_def _ (fun β k => β = α ∧ k < i) fun _ _ => (zmod_digit_agreement_iff_prefix hi _ _).trans
    ⟨fun e _ k _ hk => hk.1 ▸ e k hk.2, fun e k hk => e α k (hk.trans_le hi) ⟨rfl, hk⟩⟩
omit [Fintype σ] in
theorem low {i : ℕ} (hi : i ≤ n) : kernel_quotient_path_construction W (truncation_mod_p_pow_i i E) ∈ 𝒦 :=
  h.ring_component_def _ (fun _ k => k < i) fun _ _ => funext_iff.trans (forall_congr' fun _ => (zmod_digit_agreement_iff_prefix hi _ _).trans
    ⟨fun e k _ hk => e k hk, fun e k hk => e k (hk.trans_le hi) hk⟩)
omit [Fintype σ] in
theorem high (i : ℕ) : kernel_quotient_path_construction W (truncation_mod_p_restricted i E) ∈ 𝒦 :=
  h.ring_component_def _ (fun _ k => i ≤ k) fun _ _ => funext_iff.trans
    ⟨fun e α k hk hi => e ⟨(α, ⟨k, hk⟩), hi⟩, fun e a => e _ _ a.1.2.2 a.2⟩
omit [Fintype σ] in
theorem frobenius_twist_def (α : σ) : taylor_expand_map W n (E α) ∈ 𝒦 := h.flat.finsum_mem_cone fun _ hi => h.lift_to_residue_field α (Finset.mem_range.1 hi).le
theorem eval_generator : m_f_from_family W n E ∈ 𝒦 := h.flat.finsum_mem_cone fun α _ => h.frobenius_twist_def α
omit [Fintype σ] in
theorem digit_weighted_sum {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) (α : σ) : digit_weighted_sum D n γ (E α) ∈ 𝒦 :=
  h.flat.finsum_mem_cone fun i hi => h.dyadic_shell_filter (hγ i) α i (Finset.mem_range.1 hi)
end filtration_structure_probabilistic_independence_bounds

variable [W.IsDense] [DecidableEq σ] {E L : σ → product_finite_type → ZMod (p ^ n)}
theorem filtration_exists (D : dense_data_structure W) (hE : uniform_random_variable fun ω α => E α ω) : ∃ 𝒦, filtration_structure_probabilistic_independence_bounds D E 𝒦 := by
  classical
  have hd := multivariate_unit_transfer hE
  obtain ⟨𝒦, flat, dyadic_shell_filter, mem, -⟩ := D.flat (E := fun a : σ × Fin n => zmod_digit_extraction p a.2 ∘ E a.1) hd
  refine ⟨𝒦, flat, fun hγ α i hi => dyadic_shell_filter _ (α, ⟨i, hi⟩) hγ, fun x hx => (mem x hx).1,
    fun x hx => (mem x hx).2.mono fun ω ω' e => funext fun a => congrArg (zmod_digit_extraction p a.2) (congrFun e a.1), fun Z P morphism_evaluation_at_points => ?_⟩
  rw [conditional_expectation_factorization hd (Finset.univ.filter fun a => P a.1 a.2) fun ω ω' => (morphism_evaluation_at_points ω ω').trans
    ⟨fun e a ha => e _ _ a.2.2 (Finset.mem_filter.1 ha).2, fun e α i hi hP => e (α, ⟨i, hi⟩) (by simpa using hP)⟩]
  refine flat.finsum_mem_cone fun a _ => ?_
  rw [← D.one _ ((indep_pi_family_iff.1 hd).1 a)]
  exact dyadic_shell_filter _ a (measurable_bdd_above_condition.const 1)

omit [W.IsDense] in
theorem low_truncation_measurable (hE : uniform_random_variable fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : uniform_random_variable (truncation_mod_p_pow_i i E) := by
  have := hE.comp (surj_hom_preserves_independence ((ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).toAddMonoidHom.compLeft σ)
    (ZMod.castHom_surjective (pow_dvd_pow p hi)).comp_left)
  convert this using 1
  funext ω α
  exact cast_zmod_eq_cast_hom hi _

theorem joint_sigma_eq_sup_of_truncations (hE : uniform_random_variable fun ω α => E α ω) : m_f_from_family W n E = box_finset_sum (Finset.range n) fun i => kernel_quotient_path_construction W (truncation_mod_p_pow_i i E) := by
  obtain ⟨D⟩ := exp_tower_bound (W := W)
  obtain ⟨𝒦, h⟩ := filtration_exists D hE
  refine (h.flat.double_sum_commute_cone_finite_sum fun α _ i hi => h.lift_to_residue_field α (Finset.mem_range.1 hi).le).trans (finsum_congr_probabilistic_independence_bounds fun i hi => ?_)
  exact (conditional_expectation_factorization (e := fun α => lift_to_residue_field p i ∘ E α) (low_truncation_measurable hE (Finset.mem_range.1 hi).le) Finset.univ
    fun _ _ => by simp [funext_iff]).symm

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem equivalence_of_kernels.truncation_sigma_eq_under_equiv (h : equivalence_of_kernels E L) {i : ℕ} (hi : i ≤ n) : kernel_quotient_path_construction W (truncation_mod_p_pow_i i L) = kernel_quotient_path_construction W (truncation_mod_p_pow_i i E) :=
  invariant_under_mutual_refinement (fun ω ω' e => funext ((h i hi ω ω').1 (congrFun e))) fun ω ω' e => funext ((h i hi ω ω').2 (congrFun e))

theorem equivalence_of_kernels.eval_generator (h : equivalence_of_kernels E L) (hE : uniform_random_variable fun ω α => E α ω) : m_f_from_family W n L = m_f_from_family W n E := by
  rw [joint_sigma_eq_sup_of_truncations hE, joint_sigma_eq_sup_of_truncations (h.pair_AD_satisfies hE)]
  exact finsum_congr_probabilistic_independence_bounds fun i hi => h.truncation_sigma_eq_under_equiv (Finset.mem_range.1 hi).le

omit [W.IsDense] in
theorem low_high_truncation_independent (hE : uniform_random_variable fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Indep (truncation_mod_p_pow_i i E) (truncation_mod_p_restricted i E) :=
  independence_from_predicate_split (multivariate_unit_transfer hE) (fun a => a.2 < i)
    (fun _ _ e => funext fun α => (zmod_digit_agreement_iff_prefix hi _ _).2 fun k hk => e (α, ⟨k, hk.trans_le hi⟩) hk)
    fun _ _ e => funext fun a => e a.1 a.2.not_gt

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem joint_sigma_eq_conditional_sigma {i : ℕ} (hi : i ≤ n) : kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (truncation_mod_p_pow_i i E) (truncation_mod_p_restricted i E)) = kernel_quotient_path_construction W fun ω α => E α ω := by
  refine invariant_under_mutual_refinement (fun ω ω' e => Prod.ext (funext fun α => congrArg (lift_to_residue_field p i) (congrFun e α))
    (funext fun a => congrArg (zmod_digit_extraction p a.1.2) (congrFun e a.1.1))) fun ω ω' e => funext fun α => (digit_decomposition_bijective n).1 ?_
  funext k
  rcases lt_or_ge k.1 i with hk | hk
  · exact (zmod_digit_agreement_iff_prefix hi _ _).1 (congrFun (congrArg Prod.fst e) α) k hk
  · exact congrFun (congrArg Prod.snd e) ⟨(α, k), hk⟩

theorem free_complement_inequality {B : partition_block} {x witt_index_inr_inr_inr_inl : W.M.F} (hxc : is_nonpositive_on_special_set witt_index_inr_inr_inr_inl ∧ B.is_pull_family witt_index_inr_inr_inr_inl) (hx : B.is_pull_family x) {ϱ : ℝ≥0}
    (h : x ⊞₂ witt_index_inr_inr_inr_inl = ϱ • B.top W) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x (witt_index_inr_inr_inr_inl ⊞₂ ϱ • B.int_neg_primrec W) ∧ is_nonpositive_on_special_set (witt_index_inr_inr_inr_inl ⊞₂ ϱ • B.int_neg_primrec W) ∧
      B.is_pull_family (witt_index_inr_inr_inr_inl ⊞₂ ϱ • B.int_neg_primrec W) ∧
      ∀ u, B.is_pull_family u → ϱ * inner_product_form u (B.top W) ≤ inner_product_form u x + inner_product_form u witt_index_inr_inr_inr_inl → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels x (witt_index_inr_inr_inr_inl ⊞₂ ϱ • B.int_neg_primrec W) u := by
  have H_dominates_image : ϱ • B.int_neg_primrec W ⊞₂ ϱ • B.top W = 0 := dist_zero_scalar_mul ((add2_comm _ _).trans B.H_dominates_image) ϱ
  have par : ∀ u : W.M.F, B.is_pull_family u → normed_smul_metric_space.sieve_parameter_conditions (ϱ • B.int_neg_primrec W) (ϱ • B.top W) u := fun u hu =>
    (normed_smul_metric_space.sieve_parameter_conditions.symm ((B.H_dominates_image.step_decomposition_iff u).1 (partition_block.implies_top_relation hu))).subrelation_scalar_mult ϱ
  have f_h_orthogonality_nonzero_coeff : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x (witt_index_inr_inr_inr_inl ⊞₂ ϱ • B.int_neg_primrec W) := by
    rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, ← normed_smul_metric_space.sieve_parameter_conditions.shift_assoc H_dominates_image (par x hx) (par witt_index_inr_inr_inr_inl hxc.2), h, add2_comm]
    exact H_dominates_image
  refine ⟨f_h_orthogonality_nonzero_coeff, (orthogonal_complement_add_preserves_norm B.H_dominates_image ⟨B.phi_satisfies_property.1, B.top_and.1.fixes_implies_periodic⟩ ⟨B.phi_satisfies_property.2, B.top_and.2.fixes_implies_periodic⟩ hxc.1
    (partition_block.implies_top_relation hxc.2) ϱ).2, (ball_nonempty_closed B).1.box _ hxc.2 _ ((ball_nonempty_closed B).1.smul _ _ B.top_and.2), fun u hu e => ?_⟩
  have h₁ := inner_add_le_right u x witt_index_inr_inr_inr_inl
  have h₂ : inner_product_form u (ϱ • B.int_neg_primrec W) + inner_product_form u (ϱ • B.top W) = 0 := par u hu
  rw [h] at h₁
  rw [f_h_orthogonality_nonzero_coeff.step_decomposition_iff, normed_smul_metric_space.sieve_parameter_conditions.inner_add_le_right H_dominates_image (par witt_index_inr_inr_inr_inl hxc.2) (par u hu)]
  rw [bregman_smul_right _ u (B.top W)] at h₁ h₂
  linarith

theorem free_complement_decomposition (hE : uniform_random_variable fun ω α => E α ω) {B : partition_block} (hB : B.Is fun ω α => E α ω) :
    ∃ h_dense_subspace, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (m_f_from_family W n E) h_dense_subspace ∧ (is_nonpositive_on_special_set (m_f_from_family W n E) ∧ B.is_pull_family (m_f_from_family W n E)) ∧
      (is_nonpositive_on_special_set h_dense_subspace ∧ B.is_pull_family h_dense_subspace) ∧ (∀ y, B.twisted_all_steps_in_complement W y → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (m_f_from_family W n E) h_dense_subspace y) ∧
      ∀ i < n, ∀ y, stabilizer_of_fixed_point (fun ω α => zmod_digit_extraction p i (E α ω)) y → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (m_f_from_family W n E) h_dense_subspace y := by
  obtain ⟨D⟩ := exp_tower_bound (W := W)
  obtain ⟨𝒦, h⟩ := filtration_exists D hE
  have le : ∀ i ∈ Finset.range n, i ≤ n := fun i hi => (Finset.mem_range.1 hi).le
  have on : ∀ x ∈ 𝒦, is_nonpositive_on_special_set x ∧ B.is_pull_family x := fun x hx => ⟨h.phi_satisfies_property x hx, (h.fix x hx).on hB.ge⟩
  have high : (box_finset_sum (Finset.range n) fun i => kernel_quotient_path_construction W (truncation_mod_p_restricted i E)) ∈ 𝒦 := h.flat.finsum_mem_cone fun i _ => h.high i
  have sum : m_f_from_family W n E ⊞₂ (box_finset_sum (Finset.range n) fun i => kernel_quotient_path_construction W (truncation_mod_p_restricted i E)) = (n : ℝ≥0) • B.top W := by
    rw [joint_sigma_eq_sup_of_truncations hE, ← h.flat.finsum_distrib (fun i hi => h.low (le i hi)) fun i _ => h.high i,
      finsum_congr_probabilistic_independence_bounds fun i hi => (independent_gaussian_additivity (low_high_truncation_independent hE (le i hi))).1.symm.trans (joint_sigma_eq_conditional_sigma (le i hi)),
      constant_sum_scalar, Finset.card_range, hB.top]
  obtain ⟨H_dominates_image, phi_satisfies_property, h_valid_index, step_bound_transfer⟩ := free_complement_inequality (on _ high) (on _ h.eval_generator).2 sum
  refine ⟨_, H_dominates_image, on _ h.eval_generator, ⟨phi_satisfies_property, h_valid_index⟩, fun y hy => (orthogonal_complement_inner_zero H_dominates_image (on _ h.eval_generator) ⟨phi_satisfies_property, h_valid_index⟩ hy).1, fun i hi y hy => ?_⟩
  refine step_bound_transfer y ((hy.mono fun ω ω' e => funext fun α => congrArg _ (congrFun e α)).on hB.ge) ?_
  have reindex_valuation : ∀ k ∈ Finset.range n, inner_product_form y (B.top W) = inner_product_form y (kernel_quotient_path_construction W (truncation_mod_p_pow_i k E)) + inner_product_form y (kernel_quotient_path_construction W (truncation_mod_p_restricted k E)) := by
    intro k hk
    have ind := low_high_truncation_independent hE (le k hk)
    rw [hB.top, ← joint_sigma_eq_conditional_sigma (le k hk)]
    rcases lt_or_ge i k with hik | hik
    · obtain ⟨e₁, e₂⟩ := independent_orthogonal_projection ind (hy.mono fun ω ω' e => funext fun α =>
        (zmod_digit_agreement_iff_prefix (le k hk) _ _).1 (congrFun e α) i hik)
      rw [e₁, e₂, add_zero]
    · obtain ⟨e₁, e₂⟩ := independent_orthogonal_projection ind.symm (hy.mono fun ω ω' e => funext fun α => congrFun e ⟨(α, ⟨i, hi⟩), hik⟩)
      rw [e₂, zero_add, ← e₁]
      exact congrArg _ (invariant_under_mutual_refinement (fun _ _ e => congrArg Prod.swap e) fun _ _ e => congrArg Prod.swap e)
  rw [joint_sigma_eq_sup_of_truncations hE]
  refine le_trans (le_of_eq ?_) (add_le_add (pair_finsum_distrib y _ _) (pair_finsum_distrib y _ _))
  rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl reindex_valuation]
  simp

end entropy_decomposition_determinant.probabilistic_independence_bounds
