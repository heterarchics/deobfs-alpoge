module
public import Proofs.specialization_transfer
public import Proofs.algebraic_independence_transfer_3
public import Proofs.valuation_extension_transfer
public import Proofs.alg_closure_valuation_ext

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding step_unconditional_bound_a gluing_data_structure_derivation_height_main

theorem holds_derivation_height_main : step_unconditional_bound_a := by
  intro G G' left_kernel_of_one_minus_eps hT all_evals_vanish S g θ hS K₀ _ _ _ _ Z orthogonal_pair_l ζ T₀ morphism_evaluation_at_points h_mem_z L _ _ _ _ δ o b T hδ
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (Set.range fun t : T => b t)) (b l) :=
    fun l => approximant_is_algebraic hδ.2.2.1 (hδ.2.2.2 l)
  obtain ⟨Ω, _, _, _, _, _, i₀, i₁, witt_index_inr_inr_inr_inl, t, hxh, hxo, h_nonvanishing_3, h_def_specialization_3, h_map, hcard, tendsto_v, hva, hyi⟩ :=
    valuation_combination_independence S Z orthogonal_pair_l ζ T₀ morphism_evaluation_at_points.1 morphism_evaluation_at_points.2.1 morphism_evaluation_at_points.2.2.1 morphism_evaluation_at_points.2.2.2 h_mem_z δ o b T hδ.1 hδ.2.1 hδ.2.2.1
  obtain ⟨C, _, _, _, _, _, _, _, κ, unit_ball_embedding, R, hκ, unit_ball_eq_one, hRb, radius_bound_2, hR, hka, h_delta_orthogonality⟩ :=
    slice_surjective_onto S hG hT all_evals_vanish hS Z orthogonal_pair_l ζ T₀ morphism_evaluation_at_points δ o b T hδ i₀ i₁ witt_index_inr_inr_inr_inl t hxh hxo h_nonvanishing_3 h_def_specialization_3 h_map tendsto_v hva hyi
  have hxi : AlgebraicIndependent S.E fun s : T₀ => witt_index_inr_inr_inr_inl s := tendsto_v.comp Sum.inl Sum.inl_injective
  have h_antidiag_card_bound : (T₀ \ t).card + T.card ≤ T₀.card := by
    rw [Finset.card_sdiff_of_subset h_map]
    have := Finset.card_le_card h_map
    omega
  have hgen : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (X : S.G.pointed_stalk_hom M), (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
        S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).structure_equivalence_under_substitution S.E X := by
    intro M _ _ _ _ X
    have h1 := (pointed_stalk_hom.base_change_iff_aeval_vanishing (E := S.E) hxh morphism_evaluation_at_points.2.1 hxo morphism_evaluation_at_points.1.2.1).2 h_def_specialization_3
    exact h1.trans (valuation_extension_universal S h_mem_z M X)
  have hle : G^[40] g ≤ G' g := (level_relation.lift (i := 0) left_kernel_of_one_minus_eps).le le_rfl (by norm_num)
  refine ⟨R, C, inferInstance, inferInstance, inferInstance, κ,
    fun l => ⟨⟨(hRb l).1.trans hle, fun k => ((hRb l).2 k).mono hle⟩, radius_bound_2 l⟩, ?_⟩
  intro M _ _ _ _ X x hX h_witness_exists
  refine ⟨fun η y hκη h_shifted_bound hη hyo l => ?_, fun hM hlead => ?_⟩
  · have homogeneous_submodule_as_span := algebraic_independence_transfer_main_algebraic_independence_transfer_and_valuation_extension S δ b T hδ.2.1 hba _ orthogonal_pair_l witt_index_inr_inr_inr_inl hxh hxo T₀ hxi κ unit_ball_embedding hκ unit_ball_eq_one t hka h_antidiag_card_bound
      h_delta_orthogonality M X x hX h_witness_exists η y hκη h_shifted_bound hη hyo
    obtain ⟨Q, hQ⟩ : ∃ Q, optionEquivLeft ℤ (Fin (S.r + 1)) Q = R l := ⟨_, AlgEquiv.apply_symm_apply _ _⟩
    let f : Option (Fin (S.r + 1)) → Fin (S.r + 1) ⊕ Fin (S.r + 1) := fun o => o.elim (Sum.inr l) Sum.inl
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ {K : Type} [CommRing K] (v w : Fin (S.r + 1) → K),
        (R l).eval₂ (aeval v).toRingHom (w l) = aeval (Sum.elim v w) (rename f Q) := by
      intro K _ v w
      have e : (fun o : Option (Fin (S.r + 1)) => o.elim (w l) v) = Sum.elim v w ∘ f := by
        funext o
        cases o <;> rfl
      rw [← hQ, eval_optionEquivLeft_aeval, aeval_rename, e]
    have h0 := homogeneous_submodule_as_span (MvPolynomial.map (algebraMap ℤ S.E) (rename f Q))
      (by rw [aeval_map_algebraMap, ← homogeneous_form_eval_diophantine_approximation_main_2]; exact hR l)
    rw [aeval_map_algebraMap, ← homogeneous_form_eval_diophantine_approximation_main_2] at h0
    exact h0
  · exact specialization_decomposition S δ _ orthogonal_pair_l witt_index_inr_inr_inr_inl hxh hxo morphism_evaluation_at_points.1.1 hgen κ unit_ball_embedding hκ unit_ball_eq_one R hR h_delta_orthogonality M X x hX h_witness_exists hlead

end valuation_height_bounds_4.derivation_height_main
