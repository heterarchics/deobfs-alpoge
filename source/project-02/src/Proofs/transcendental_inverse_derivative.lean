import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

open IntermediateField in
theorem transcendental_inverse_field_extension_valuation {k K : Type} [Field k] [Field K] [Algebra k K] {t : K}
    (h : transcendental_separable_field_extension_valuation k t) : transcendental_separable_field_extension_valuation k t⁻¹ := by
  have e : k⟮t⁻¹⟯ = k⟮t⟯ := by
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t))) ?_
    refine IntermediateField.adjoin_simple_le_iff.2 ?_
    have := IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t⁻¹)
    rwa [inv_inv] at this
  refine ⟨fun ha => h.1 (IsAlgebraic.inv_iff.1 ha), ?_⟩
  rw [e]
  exact h.2

open KaehlerDifferential in
theorem derivative_inverse_relation {k K : Type} [Field k] [Field K] [Algebra k K] {t : K} (ht : t ≠ 0)
    (s : K) : (t ^ 2 * s) • D k K t⁻¹ = -(s • D k K t) := by
  rw [Derivation.leibniz_inv, smul_smul, mul_neg, neg_smul]
  congr 2
  field_simp

open IntermediateField KaehlerDifferential Module in
theorem herbrand_rank_characterization_from_six_hypotheses : valuation_lift_trace_implies_herbrand_rank_characterization := by
  unfold valuation_lift_trace_implies_herbrand_rank_characterization herbrand_rank_characterization_field_extension_valuation_2
  intro h_last_4 intro_hyp h_ae_linear h_intro_var_21 h_prop_5 rank_bound_inequality k K _ _ _ _
  have two : purely_transcendental k K → FiniteDimensional k (intermediate_submodule_field_extension_valuation k K) ∧
      ∀ A B : Subalgebra k K, ratio_set_condition A B →
        FiniteDimensional k (H A B) ∧ finrank k (H A B) = finrank k (intermediate_submodule_field_extension_valuation k K) := by
    intro hF
    obtain ⟨-, ⟨t, ht⟩, hbij⟩ := h_last_4 k K hF.1
    have h_norm_sq_nonneg : Transcendental k t := ht.1
    have height_of_finite_family_nonneg : t ≠ 0 := fun h => h_norm_sq_nonneg (h ▸ isAlgebraic_zero)
    let f : K →ₗ[k] Ω[K⁄k] :=
      { toFun := fun s => s • D k K t
        map_add' := fun a b => add_smul a b _
        map_smul' := fun c a => by simp only [RingHom.id_apply]; exact smul_assoc c a _ }
    let e : K ≃ₗ[k] Ω[K⁄k] := LinearEquiv.ofBijective f (hbij t ht)
    let N : Submodule k K := (intermediate_submodule_field_extension_valuation k K).comap (e : K →ₗ[k] Ω[K⁄k])
    have hmem : ∀ s, s ∈ N ↔ lattice_pairing_integer_def k t s ∧ lattice_pairing_integer_def k t⁻¹ (t ^ 2 * s) := by
      intro s
      rw [rank_bound_inequality k K hF.1 t s ht, rank_bound_inequality k K hF.1 t⁻¹ _ (transcendental_inverse_field_extension_valuation ht)]
      simp only [N, e, f, Submodule.mem_comap, intermediate_submodule_field_extension_valuation, Submodule.mem_iInf,
        derivative_inverse_relation height_of_finite_family_nonneg, neg_mem_iff, LinearEquiv.coe_coe, LinearEquiv.ofBijective_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun h => ⟨fun W hW _ => h W hW, fun W hW _ => h W hW⟩,
        fun h W hW => (W.mem_or_inv_mem t).elim (h.1 W hW) (h.2 W hW)⟩
    obtain ⟨φ⟩ := h_prop_5 k K hF.1 t N ht hmem
    have hfin : FiniteDimensional k (H (convex_closure k t) (convex_closure k t⁻¹)) :=
      (h_intro_var_21 k K hF.1 hF t h_norm_sq_nonneg).1
    let Ψ : intermediate_submodule_field_extension_valuation k K ≃ₗ[k] Module.Dual k (H (convex_closure k t) (convex_closure k t⁻¹)) :=
      (e.ofSubmodules N (intermediate_submodule_field_extension_valuation k K)
        (Submodule.map_comap_eq_of_surjective e.surjective _)).symm.trans φ
    have hreg : FiniteDimensional k (intermediate_submodule_field_extension_valuation k K) := Ψ.symm.finiteDimensional
    have hrank : finrank k (intermediate_submodule_field_extension_valuation k K) = finrank k (H (convex_closure k t) (convex_closure k t⁻¹)) :=
      Ψ.finrank_eq.trans Subspace.dual_finrank_eq
    refine ⟨hreg, fun A B hAB => ?_⟩
    obtain ⟨ψ⟩ := h_ae_linear k K hF.1 A B _ _ hAB (intro_hyp k K hF.1 t h_norm_sq_nonneg).1
    exact ⟨ψ.symm.finiteDimensional, ψ.finrank_eq.trans hrank.symm⟩
  refine ⟨fun g => ⟨fun hg => ?_, fun hg => ?_⟩, two⟩
  · obtain ⟨⟨φ, hφ⟩, cubic_diophantine_bound_for_helper_fn⟩ := hg
    obtain ⟨hφt, h_phi_exists_2, homogeneous_form_eval_diophantine_approximation_main_2⟩ := cubic_diophantine_bound_for_helper_fn φ hφ
    have hF : purely_transcendental k K := by
      refine ⟨⟨φ, hφt, h_phi_exists_2⟩, fun x hx => ?_⟩
      by_contra kernel_nonzero
      push Not at kernel_nonzero
      refine (cubic_diophantine_bound_for_helper_fn x fun hx' => ?_).1 hx
      obtain ⟨c, hc⟩ := RingHom.mem_range.1 hx'
      exact kernel_nonzero c hc
    refine ⟨hF, ?_⟩
    obtain ⟨_, hH⟩ := (two hF).2 _ _ (intro_hyp k K hF.1 φ hφt).1
    obtain ⟨m, hm⟩ := ((h_intro_var_21 k K hF.1 hF φ hφt).2.and homogeneous_form_eval_diophantine_approximation_main_2).exists
    exact hH.symm.trans (Nat.add_left_cancel (hm.1.trans hm.2.symm))
  · obtain ⟨hF, hr⟩ := hg
    obtain ⟨-, hAB⟩ := two hF
    obtain ⟨t, h_norm_sq_nonneg, -⟩ := hF.1
    have galois_topology_filter : ∀ φ : K, φ ∉ (algebraMap k K).range → Transcendental k φ :=
      fun φ hφ ha => by
      obtain ⟨c, hc⟩ := hF.2 φ ha
      exact hφ (RingHom.mem_range.2 ⟨c, hc⟩)
    refine ⟨⟨t, fun ht => ?_⟩, fun φ hφ => ?_⟩
    · obtain ⟨c, hc⟩ := RingHom.mem_range.1 ht
      exact h_norm_sq_nonneg (by rw [← hc]; exact isAlgebraic_algebraMap c)
    · have hφt := galois_topology_filter φ hφ
      refine ⟨hφt, (h_last_4 k K hF.1).1 φ hφt, ?_⟩
      obtain ⟨_, hH⟩ := hAB _ _ (intro_hyp k K hF.1 φ hφt).1
      filter_upwards [(h_intro_var_21 k K hF.1 hF φ hφt).2] with m hm
      rw [← hr, ← hH]
      exact hm

end bounded_height_framework.smooth_proper_integral_curve
