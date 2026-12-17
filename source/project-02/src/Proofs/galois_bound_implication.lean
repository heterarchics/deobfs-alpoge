import Proofs.submodule_rank_pair_property
import Proofs.galois_automorphism_transfer

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair

open Module IntermediateField pair_linear_independent_valuation
open scoped NNReal

theorem pair_prop_4 : pair_implication_valuation_bound_condition := by
  intro hA h_intro_70 h_zero_locus_line twisted_period_equiv h_integrality_bounds
  unfold pair_valuation_bound_condition universal_predicate_over_admissible
  intro L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT
  obtain ⟨poly_subst_rename, h_obtained_14, h_homomorphism_result, h_main_result_9, h_obtain_tuple, h_last_component_36⟩ := twisted_period_equiv L Ω t hB N σ V V' r j ν ν' e hT
  have hM := hA.mean L Ω t hB
  have h_valuation_prop_3 : finite_dg_structure (galois_invariant_weight N σ) := (h_intro_70 L Ω t hB N).1 σ hT.sieve_swap_invariance
  obtain ⟨N', hNN', -, hG⟩ := hM.level N ∅
  obtain ⟨h_gamma_nilpotent, second_witness⟩ := h_last_component_36 N' hNN' hG
  have hσ : ∀ c ∈ N.1, σ c ∈ N'.1 := fun c hc => galois_extension_maps_into_larger hNN' hG σ hc
  have hloc := h_integrality_bounds L Ω t hB N σ V V' r j ν ν' e hT
  have mv_poly_with_list_vars_type := hA.degree L Ω t hB (V × V') V V
  have valuation_invariance := hA.degree L Ω t hB V V' V
  have h_degree_8 := hA.degree L Ω t hB V' V V
  have hμ : admissible_norm (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (both Ω j e) ∧
      volume_of_submodule (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (both Ω j e) =
        volume_of_submodule ν (.span Ω (Set.range e)) + volume_of_submodule ν' (.span Ω (Set.range (j ∘ e))) :=
    valuation_invariance.prod ν ν' _ _ hT.combined_axioms h_obtained_14
  have hP : admissible_norm (pair_norm_function N σ j ν ν' e) (both Ω j e) := by
    refine ⟨fun b => (hloc b).2.1, N', r + r, pair_append_embedding j e, pair_span_eq_both j e,
      span_covers_both_module hNN' hσ hT.aeval_intertwining hT.ind poly_subst_rename h_gamma_nilpotent second_witness fun b => (hloc b).1, ?_⟩
    obtain ⟨-, -, -, h₁⟩ := valuation_invariance.basis ν r e hT.combined_axioms hT.ind
    obtain ⟨-, -, -, h₂⟩ := h_degree_8.basis ν' r (j ∘ e) h_obtained_14 poly_subst_rename
    obtain ⟨c, hc, hp⟩ := hM.both _ _ (hM.both _ _ h₁ h₂) h_valuation_prop_3.2
    refine ⟨c, hc, fun b hb => ?_⟩
    obtain ⟨⟨hb₁, hb₂⟩, hd3⟩ := hp b hb
    refine (pair_valuation_sup_pair_linear_independent_valuation hb₁ hb₂).congr fun p hp => ?_
    rw [pair_span_eq_both] at hp
    obtain ⟨-, -, -, hle⟩ := hloc b
    refine le_antisymm (hle p hp).1 ?_
    have h := (hle p hp).2
    rw [hd3, neg_zero, Real.exp_zero, one_mul] at h
    exact_mod_cast h
  have h_annulus_bound : (fun b => drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (pair_norm_function N σ j ν ν' e b) (both Ω j e)) =
      fun b => (r : ℝ) * galois_invariant_weight N σ b := funext fun b => (hloc b).2.2.1
  have aeval_homogeneous_scaling_span_integrality_transcendence : step_mean (fun b => (r : ℝ) * galois_invariant_weight N σ b) = r * step_mean (galois_invariant_weight N σ) :=
    hM.integral_axioms_2.smul (r : ℝ) _ h_valuation_prop_3
  have hde := (mv_poly_with_list_vars_type.drop_eq _ _ _ hμ.1 hP).2
  rw [h_annulus_bound] at hde
  refine ⟨hP, by linarith [hμ.2], ?_⟩
  intro J left_kernel_of_one_minus_eps a ha
  have h_mv_poly_sub := mv_poly_with_list_vars_type.sub _ _ J hμ.1 left_kernel_of_one_minus_eps
  have nonneg_product_2 := mv_poly_with_list_vars_type.drop_eq _ _ J h_mv_poly_sub (mv_poly_with_list_vars_type.sub _ _ J hP left_kernel_of_one_minus_eps)
  have hfb := pair_finrank_eq_two_r hT.ind poly_subst_rename
  have existence_special_eigenvector : ∀ b, ((finrank Ω J : ℝ) - r) * galois_invariant_weight N σ b ≤
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (pair_norm_function N σ j ν ν' e b) J := by
    intro b
    obtain ⟨-, h_det_bound_2, hdb, hle⟩ := hloc b
    obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = Real.exp (-galois_invariant_weight N σ b) := ⟨⟨_, (Real.exp_pos _).le⟩, rfl⟩
    have hc0 : 0 < c := by
      rw [← NNReal.coe_pos, hc]
      exact Real.exp_pos _
    have hlg : neg_log c = galois_invariant_weight N σ b := by simp only [neg_log, hc, Real.log_exp, neg_neg]
    have hcle : ∀ p ∈ both Ω j e, c * pair_norm_function N σ j ν ν' e b p ≤ ν b p.1 ⊔ ν' b p.2 := fun p hp => by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, hc]
      exact (hle p hp).2
    have hds := (hA.norm Ω (V × V') V b.1).lattice_valuation_bound (fun p : V × V' => ν b p.1 ⊔ ν' b p.2)
      (pair_norm_function N σ j ν ν' e b) (both Ω j e) J c (hμ.1.1 b) h_det_bound_2 left_kernel_of_one_minus_eps hc0 hcle
    rw [hdb, hfb, hlg] at hds
    push_cast at hds
    have he1 : ((finrank Ω J : ℝ) - r) * galois_invariant_weight N σ b =
        r * galois_invariant_weight N σ b - ((r : ℝ) + r - finrank Ω J) * galois_invariant_weight N σ b := by ring
    rw [he1]
    exact hds
  have eval2_homogeneous_scaling_compatible_embedding_lifting : finite_dg_structure fun b => ((finrank Ω J : ℝ) - r) * galois_invariant_weight N σ b :=
    finite_dg_structure.map₂ hM.both (fun x _ => ((finrank Ω J : ℝ) - r) * x) (by simp) h_valuation_prop_3 h_valuation_prop_3
  have hmono := hM.integral_axioms_2.mono hM.both eval2_homogeneous_scaling_compatible_embedding_lifting nonneg_product_2.1 existence_special_eigenvector
  have h_t_n_sq_le_p : step_mean (fun b => ((finrank Ω J : ℝ) - r) * galois_invariant_weight N σ b) =
      ((finrank Ω J : ℝ) - r) * step_mean (galois_invariant_weight N σ) :=
    hM.integral_axioms_2.smul _ _ h_valuation_prop_3
  have h_k_g_snd := (h_zero_locus_line L Ω t hB (V × V') _ J h_mv_poly_sub).2.2.1 a fun p hp hp0 => by
    have hpb : p ∈ (Submodule.span Ω (Set.range e)).prod (Submodule.span Ω (Set.range (j ∘ e))) := left_kernel_of_one_minus_eps hp
    obtain ⟨hp1, hp2⟩ := Submodule.mem_prod.mp hpb
    have twelve_sum_le_mu := (mv_poly_with_list_vars_type.line _ _ p hμ.1 (left_kernel_of_one_minus_eps hp) hp0).1
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun h2 => hp0 (Prod.ext h1 h2)
      have hw : j.symm p.2 ∈ Submodule.span Ω (Set.range e) :=
        (h_main_result_9 _).mpr (by rwa [AddEquiv.apply_symm_apply])
      have hw0 : j.symm p.2 ≠ 0 := fun h => h2 (by simpa using congrArg j h)
      have frame_derivative_formula := h_obtain_tuple _ hw hw0
      rw [AddEquiv.apply_symm_apply] at frame_derivative_formula
      have linear_le_tower := (h_degree_8.line ν' _ p.2 h_obtained_14 hp2 h2).1
      have hm := hM.integral_axioms_2.mono hM.both twelve_sum_le_mu linear_le_tower fun b =>
        valuation_antitone_reduced_basis_valuation_2 (valuation_positive_on_nonzero_pair_linear_independent_valuation (h_obtained_14.1 b) hp2 h2) le_sup_right
      exact hm.trans (frame_derivative_formula.le.trans (ha _ hw hw0))
    · have l_ne_one := (valuation_invariance.line ν _ p.1 hT.combined_axioms hp1 h1).1
      have hm := hM.integral_axioms_2.mono hM.both twelve_sum_le_mu l_ne_one fun b =>
        valuation_antitone_reduced_basis_valuation_2 (valuation_positive_on_nonzero_pair_linear_independent_valuation (hT.combined_axioms.1 b) hp1 h1) le_sup_left
      exact hm.trans (ha _ hp1 h1)
  linarith [nonneg_product_2.2]

end bounded_height_framework.reduced_basis_valuation.Pair
