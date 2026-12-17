module
public import Proofs.binomial_cone_transform
public import Proofs.level_set_submodule
public import Proofs.equiv_group_action_support
public import Proofs.zeta_cone_embedding
public import Proofs.finitely_generated_submodule
public import Proofs.teichmuller_lift_properties

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.cone_evaluation_bounds.zeta_cone_embedding

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

theorem span_scaled_succ_eq_span (v : finsupp_zmod_p_pow p m) : span_scaled_element v (m + 1) = q0_pow_2b_minus_1 v := by
  unfold span_scaled_element
  simp

theorem zero_is_bot_finsupp_transfer_identities (v : finsupp_zmod_p_pow p m) : span_scaled_element v 0 = ⊥ := by
  unfold span_scaled_element
  have h : ((p : ZMod (p ^ (m + 1)))) ^ (m + 1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simp [h]

theorem one_le_proj_of_gen (l : ℕ) : matrix_split_data (1 : transfer_structure_congruence p m) (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then m + 1 else 0, fun i => by dsimp only; split_ifs <;> omega, Or.inl ?_⟩
  unfold pi_conjugates_u
  apply le_antisymm
  · refine le_iSup_of_le ⟨l, by omega⟩ ?_
    simp [identity_coeff_at_index, span_scaled_succ_eq_span]
  · refine iSup_le fun i => ?_
    by_cases h : (i : ℕ) = l
    · simp [h, identity_coeff_at_index, span_scaled_succ_eq_span]
    · simp [h, zero_is_bot_finsupp_transfer_identities]

theorem one_le_hyp (l : ℕ) : matrix_split_data (1 : transfer_structure_congruence p m) (hyp 1 l) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then 0 else m + 1, fun i => by dsimp only; split_ifs <;> omega,
    Or.inr ?_⟩
  unfold pi_conjugates_u tail_span hyp
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have zero_set_degree_bound_degree_bounds_and_linear_dependence : i ≠ l := hi
    rcases lt_or_gt_of_ne zero_set_degree_bound_degree_bounds_and_linear_dependence with h | h
    · refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨i, by omega⟩ ?_)
      simp [zero_set_degree_bound_degree_bounds_and_linear_dependence, identity_coeff_at_index, span_scaled_succ_eq_span, Submodule.mem_span_singleton_self]
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, Set.mem_Ici.2 h, rfl⟩)
  · refine sup_le (iSup_le fun i => ?_) (Submodule.span_mono (Set.image_mono fun i hi => ?_))
    · by_cases h : (i : ℕ) = l
      · simp [h, zero_is_bot_finsupp_transfer_identities]
      · simp only [h, if_false, identity_coeff_at_index, span_scaled_succ_eq_span]
        exact (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨i, h, identity_coeff_at_index i⟩)
    · simp only [Set.mem_Ici] at hi
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      omega

theorem eq_neg_toLp (k : ℕ →₀ ℤ) : (X.sum_inr_zero_extension k).eval_composed_with_w_nonzero = X.C.tag_of (-((X.satisfies_C_condition k).mem.toLp (entropy_decomposition_determinant.module_map_teichmuller.integral_step_def k))) := rfl

theorem single_eq_smul_zeta (l n : ℕ) :
    (X.sum_inr_zero_extension (Finsupp.single l (n : ℤ))).eval_composed_with_w_nonzero = (n : ℝ≥0) • X.ζ (hyp 1 l) := by
  have h_linear_map_2 : entropy_decomposition_determinant.module_map_teichmuller.integral_step_def (Finsupp.single l (n : ℤ)) =
      ((n : ℝ≥0) : ℝ) • entropy_decomposition_determinant.module_map_teichmuller.integral_step_def (Finsupp.single l 1) := by
    funext x
    unfold entropy_decomposition_determinant.module_map_teichmuller.integral_step_def
    simp [Finsupp.sum_single_index]
  rw [eq_neg_toLp, MemLp.toLp_congr _ ((X.satisfies_C_condition (Finsupp.single l 1)).mem.const_smul ((n : ℝ≥0) : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun h_linear_map_2 x),
    MemLp.toLp_const_smul _ (X.satisfies_C_condition (Finsupp.single l 1)).mem, ← smul_neg, X.C.embedding_preserves_scalar_mult, ← eq_neg_toLp,
    show X.sum_inr_zero_extension (Finsupp.single l 1) = X.coordinate_cell l from rfl, X.single_index_downward_eq_zeta]

theorem cone_of_zeta_image (s : Finset ℕ) (c : ℕ → ℝ≥0) (N : ℕ → cost_structure p m) (hN : ∀ l, matrix_split_data (1 : transfer_structure_congruence p m) (N l)) :
    Cone (X.ζ '' {N | matrix_split_data (1 : transfer_structure_congruence p m) N}) (span_of_finset_pairwise s fun l => c l • X.ζ (N l)) := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => exact Cone.zero
  | cons l L ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Cone.box (Cone.smul _ (Cone.gen ⟨N l, hN l, rfl⟩)) ih

theorem cone_contains_up (k : ℕ →₀ ℤ) : Cone (X.ζ '' {N | matrix_split_data (1 : transfer_structure_congruence p m) N}) (X.sum_inr_zero_extension k).up := by
  induction k using Finsupp.induction with
  | zero =>
    rw [lp_embedding_properties.up_of_nonneg X (k := 0) (fun l => le_refl _)]
    exact cone_of_zeta_image X _ _ _ fun l => one_le_proj_of_gen l
  | single_add a b f _ _ ih =>
    rw [lp_embedding_properties.up_of_additive]
    refine Cone.box ?_ ih
    rcases le_or_gt 0 b with hb | hb
    · rw [lp_embedding_properties.up_of_nonneg X (k := Finsupp.single a b) fun l => by
        by_cases h : a = l <;> simp [Finsupp.single_apply, h, hb]]
      exact cone_of_zeta_image X _ _ _ fun l => one_le_proj_of_gen l
    · have hs : Finsupp.single a b = -Finsupp.single a (((-b).toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega), Finsupp.single_neg, neg_neg]
      rw [hs, X.negation_witt_ring_over_predicate]
      show Cone _ (X.sum_inr_zero_extension (Finsupp.single a (((-b).toNat : ℕ) : ℤ))).eval_composed_with_w_nonzero
      rw [single_eq_smul_zeta]
      exact Cone.smul _ (Cone.gen ⟨hyp 1 a, one_le_hyp a, rfl⟩)

def lp_embedding (k : ℕ →₀ ℤ) : Lp ℝ 2 X.C.ν := (X.satisfies_C_condition k).mem.toLp (entropy_decomposition_determinant.module_map_teichmuller.integral_step_def k)

theorem additive_zeta_cone_embedding (k k' : ℕ →₀ ℤ) : entropy_decomposition_determinant.module_map_teichmuller.integral_step_def (k + k') = entropy_decomposition_determinant.module_map_teichmuller.integral_step_def k + entropy_decomposition_determinant.module_map_teichmuller.integral_step_def k' := by
  funext x
  unfold entropy_decomposition_determinant.module_map_teichmuller.integral_step_def
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ c₁ c₂ => by push_cast; ring)]
  rfl

theorem lp_embedding_additive (k k' : ℕ →₀ ℤ) : lp_embedding X (k + k') = lp_embedding X k + lp_embedding X k' := by
  unfold lp_embedding
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun (additive_zeta_cone_embedding k k') x)

theorem lp_embedding_single_smul (a : ℕ) (b : ℤ) : lp_embedding X (Finsupp.single a b) = (b : ℝ) • lp_embedding X (Finsupp.single a 1) := by
  have h_linear_map_2 : entropy_decomposition_determinant.module_map_teichmuller.integral_step_def (Finsupp.single a b) = (b : ℝ) • entropy_decomposition_determinant.module_map_teichmuller.integral_step_def (Finsupp.single a 1) := by
    funext x
    unfold entropy_decomposition_determinant.module_map_teichmuller.integral_step_def
    simp [Finsupp.sum_single_index]
  unfold lp_embedding
  rw [MemLp.toLp_congr _ ((X.satisfies_C_condition (Finsupp.single a 1)).mem.const_smul (b : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun h_linear_map_2 x), MemLp.toLp_const_smul]

theorem proj_distinct_indep {a l : ℕ} (implies_hecke_eigenvec_and_sl2_triple_3 : a ≠ l) : q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds a : finsupp_zmod_p_pow p m) ⊓ q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds l) = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨h1, h2⟩
  rw [Submodule.mem_bot]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h2
  have h := congrArg (fun v : finsupp_zmod_p_pow p m => v a) hd
  simp [Finsupp.single_apply, Ne.symm implies_hecke_eigenvec_and_sl2_triple_3] at h
  simp [← h]

theorem proj_nonzero (l : ℕ) : 0 < log_relative_index (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) ⊥ := by
  rw [← span_scaled_succ_eq_span, distance_of_chain_step (unit_digit_implies_property (l := l) (by simp)) le_rfl]
  positivity

theorem inner_single_formula (a l : ℕ) :
    inner ℝ (lp_embedding X (Finsupp.single a 1)) (lp_embedding X (Finsupp.single l 1)) =
      κ * log_relative_index (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds a : finsupp_zmod_p_pow p m) ⊓ q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds l)) ⊥ := by
  rw [← X.C.embedding_preserves_inner_product]
  show inner_product_form (X.coordinate_cell a).up (X.coordinate_cell l).up = _
  rw [X.coordinate_cell_up_is_zeta, X.coordinate_cell_up_is_zeta]
  exact X.f_prime_additive.inner_product_formula _ _ (Submodule.fg_span_singleton _) (Submodule.fg_span_singleton _)

theorem inner_monomial_single_basis (k : ℕ →₀ ℤ) (l : ℕ) :
    inner ℝ (lp_embedding X k) (lp_embedding X (Finsupp.single l 1)) = (k l : ℝ) * (κ * log_relative_index (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) ⊥) := by
  induction k using Finsupp.induction with
  | zero =>
    have h0 : lp_embedding X 0 = 0 := by
      have h := lp_embedding_additive X 0 0
      rw [add_zero] at h
      exact left_eq_add.1 h
    simp [h0]
  | single_add a b f _ _ ih =>
    rw [lp_embedding_additive, inner_add_left, lp_embedding_single_smul, real_inner_smul_left, inner_single_formula, ih]
    by_cases implies_hecke_eigenvec_and_sl2_triple_3 : a = l
    · subst implies_hecke_eigenvec_and_sl2_triple_3
      simp only [inf_idem, Finsupp.add_apply, Finsupp.single_eq_same]
      push_cast
      ring
    · rw [proj_distinct_indep implies_hecke_eigenvec_and_sl2_triple_3, Finsupp.add_apply, Finsupp.single_apply, if_neg implies_hecke_eigenvec_and_sl2_triple_3]
      have hr : log_relative_index (⊥ : cost_structure p m) ⊥ = 0 := by
        unfold log_relative_index
        simp
      rw [hr]
      push_cast
      ring

theorem up_vanishes_on_singleton (hκ : 0 < κ) {k : ℕ →₀ ℤ} (hk : k ≠ 0) (a : ℝ) : (X.sum_inr_zero_extension k).up.pushforward_measure {a} = 0 := by
  have hN : sub_equiv_mapped_inductive (X.sum_inr_zero_extension k).up := X.f_prime_additive.normal 1 _ (cone_contains_up X k)
  have kernel_nonzero_2 : (norm_from_origin (X.sum_inr_zero_extension k).up ^ 2).toNNReal ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ : ∃ l, k l ≠ 0 := by
      by_contra cubic_diophantine_bound_for_helper_fn
      push_neg at cubic_diophantine_bound_for_helper_fn
      exact hk (Finsupp.ext cubic_diophantine_bound_for_helper_fn)
    have h1 : norm_from_origin (X.sum_inr_zero_extension k).up ^ 2 = 0 := le_antisymm (Real.toNNReal_eq_zero.1 h0) (sq_nonneg _)
    have hF : lp_embedding X k = 0 := by
      have h2 : inner ℝ (lp_embedding X k) (lp_embedding X k) = 0 := by
        rw [← X.C.embedding_preserves_inner_product]
        show inner_product_form (X.sum_inr_zero_extension k).up (X.sum_inr_zero_extension k).up = 0
        rw [norm_sq_eq_sq_norm, h1]
      exact inner_self_eq_zero.1 h2
    have h3 := inner_monomial_single_basis X k l
    rw [hF, inner_zero_left] at h3
    have hr := proj_nonzero (p := p) (m := m) l
    have exists_compatible_beta : (k l : ℝ) ≠ 0 := by exact_mod_cast hl
    exact mul_ne_zero exists_compatible_beta (by positivity) h3.symm
  rw [show (X.sum_inr_zero_extension k).up.pushforward_measure = _ from hN]
  exact ProbabilityTheory.gaussianReal_absolutelyContinuous 0 kernel_nonzero_2 Real.volume_singleton

end spectral_character_approximation.cone_evaluation_bounds.zeta_cone_embedding
