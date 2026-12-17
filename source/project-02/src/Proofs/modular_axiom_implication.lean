import Proofs.modular_form_axioms

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open CategoryTheory AlgebraicGeometry Module NumberField Height IntermediateField Filter derivation_interpolation_data

open MvPolynomial in
theorem main_result_78 : prop_implication_g_modular_axioms_implications := by
  intro g lc m_theorem Φ χ u n N f teichmuller_rep_eval
  by_contra! c
  choose E L _ _ _ _ q W p z G a α h1 h2 h3 h4 h5 using c
  obtain ⟨⟨K, _, e, he⟩, m⟩ := g.charzero_transfer (hyperfilter ℕ) E
  have := (m E K K e e (fun _ => .id _) he he).1 fun _ => inferInstance
  obtain ⟨L', _, _, q', W', p', z', G', ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2⟩ := lc Φ χ u n N _ E L K e q W p z G a he fun k => ⟨h1 k, h2 k, h3 k⟩
  let S := (Finsupp.finite_of_degree_le (σ := Fin 2) N).toFinset
  let w : S ⊕ Fin (n + 1) → ∀ k, E k := Sum.elim (fun m k => (G k).coeff m) fun j k => a k j
  obtain ⟨P, valuation_subring_matrix_transfer, lie_adjoint_and_bilinear_forms⟩ := g.option_ext_prop _ K (e ∘ w) (e α) (m_theorem Φ n K L' q' W' p' ceiling_quotient_formula teichmuller_rep_eval (.closure (Set.range (e ∘ w))) N z' G' _ degree_formula_local_embedding_approximation (fun m => by
    by_cases v : m ∈ S
    · exact Subfield.subset_closure ⟨.inl ⟨m, v⟩, (unit_shift_lemma m).symm⟩
    · exact coeff_eq_zero_of_totalDegree_lt (degree_formula_local_embedding_approximation.1.2.2.2.trans_lt (not_le.1 fun z => v ((Set.Finite.mem_toFinset _).2 z))) ▸ zero_mem _)
    (fun j => Subfield.subset_closure ⟨.inr j, rfl⟩) _ ⟨f, (pair_four_eq_neg_2.2 f α).2 (.of_forall h4)⟩)
  obtain ⟨c, hc⟩ := g.log_height_bounds_4 _ P
  have cm : ∀ {F : Type} [Field F] (s : (∀ k, E k) →+* F),
      eval₂Hom (Int.castRingHom F) (s ∘ w) = s.comp (eval₂Hom (Int.castRingHom _) w) := fun s => ringHom_ext (by simp) (by simp)
  obtain ⟨i, valuation_subring_matrix_transfer⟩ := not_forall.1 (mt Polynomial.ext valuation_subring_matrix_transfer)
  rw [cm, Polynomial.coeff_map, Polynomial.coeff_zero, RingHom.comp_apply, he.2, ← Ultrafilter.eventually_not] at valuation_subring_matrix_transfer
  rw [cm, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.hom_eval₂, he.2] at lie_adjoint_and_bilinear_forms
  obtain ⟨k, v1, v2, v3⟩ := (valuation_subring_matrix_transfer.and (lie_adjoint_and_bilinear_forms.and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop c).filter_mono
    Nat.hyperfilter_le_atTop))).exists
  refine (h5 k).not_ge ((hc (E k) (Pi.evalRingHom E k ∘ w) (Pi.evalRingHom E k α) (fun v => v1 ?_) ?_).trans (mul_le_mul v3 ?_
    (by positivity) k.cast_nonneg))
  · have := congrArg (Polynomial.coeff · i) v
    rwa [cm, Polynomial.coeff_map] at this
  · rwa [cm, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.hom_eval₂]
  · rw [Fintype.sum_sum_type]
    refine add_le_add_left (add_le_add ((S.sum_coe_sort fun m => logHeight₁ ((G k).coeff m)).trans_le ?_) le_rfl) _
    rw [← Finset.sum_filter_ne_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun m v => mem_support_iff.2 fun z => (Finset.mem_filter.1 v).2 (by simp [z]))
      fun _ _ _ => zero_le_logHeight₁ _

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
