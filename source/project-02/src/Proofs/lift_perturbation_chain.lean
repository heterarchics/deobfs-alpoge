import Proofs.algebraic_adjoin_transitivity_2

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal

theorem lift_on_of : lift_from_setup_hypotheses := by
  intro M σ _
  refine ⟨⟨FractionRing (MvPolynomial σ M), inferInstance, inferInstance,
    algebraMap (MvPolynomial σ M) _ ∘ .X, (MvPolynomial.algebraicIndependent_X σ M).map'
      (f := IsScalarTower.toAlgHom M _ _) (IsFractionRing.injective _ _), eq_top_iff.2 fun z _ => ?_⟩, ?_⟩
  · obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ M) z
    refine (mem_adjoin_range_iff _ _ _).2 ⟨a, b, ?_⟩
    simp only [MvPolynomial.aeval_algebraMap_apply, MvPolynomial.aeval_X_left_apply]
  intro E _ _ W W' h h'
  have key : ∀ W : σ → E, good_element_structure_derivation_valuation_approximation M W → ∃ e : FractionRing (MvPolynomial σ M) ≃ₐ[M] E,
      ∀ p, e (algebraMap (MvPolynomial σ M) _ (.X p)) = W p := fun W h =>
    ⟨h.free.aevalEquivField.trans ((equivOfEq h.top).trans topEquiv), fun p =>
      (h.free.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.aeval_X _ _)⟩
  obtain ⟨e, he⟩ := key W h
  obtain ⟨e', coroot_commutes_with_other_e⟩ := key W' h'
  exact ⟨e.symm.trans e', fun p => by rw [← he, ← coroot_commutes_with_other_e]; simp⟩

theorem perturbation_implies_main_result : perturbation_property_chain := by
  intro hL F M E _ _ _ _ _ _ _ ι m W a A j hW hy i hi
  classical
  let δ : Fin m × ι → M := fun p => if p = (j, i) then 1 else 0
  obtain ⟨τ, hτ⟩ := (hL M _).2 E W (fun p => W p + algebraMap M E (δ p)) hW ⟨by
    simpa using hW.free.polynomial_aeval_of_transcendental (f := fun p => .X + .C (δ p))
      fun p => Polynomial.transcendental _ (by simp) (by simp), by
    rw [eq_top_iff, ← hW.top, adjoin_le_iff]
    rintro _ ⟨p, rfl⟩
    simpa using sub_mem (subset_adjoin M (range fun p => W p + algebraMap M E (δ p)) ⟨p, rfl⟩)
      (IntermediateField.algebraMap_mem _ (δ p))⟩
  have h_tau_ne_zero : ∀ j', τ (scaled_y0 W a A (.inr j')) = scaled_y0 W a A (.inr j') + if j' = j then algebraMap M E (a i) else 0 :=
    fun j' => by
      simp only [scaled_y0, Sum.elim_inr, map_sum, map_mul, hτ, AlgEquiv.commutes, add_mul, Finset.sum_add_distrib]
      congr 1
      by_cases h : j' = j
      · simp [δ, h, apply_ite, hi]
      · simp [δ, h]
  have h1 : IsAlgebraic (adjoin F (scaled_y0 W a A '' {.inr j}ᶜ)) (τ (scaled_y0 W a A (.inr j))) := by
    refine algebraic_transitivity_valuation_implication_chain_2 (fun c => is_algebraic_intermediate_field (IntermediateField.algebraMap_mem _ c)) ?_
      (alg_hom_preserves_algebraic ((τ : E →ₐ[M] E).restrictScalars F) hy)
    rintro _ ⟨_, ⟨p | j', hp, rfl⟩, rfl⟩
    · refine is_algebraic_intermediate_field ?_
      change τ (W p) ∈ _
      rw [hτ]
      refine add_mem (subset_adjoin _ _ ⟨.inl p, hp, rfl⟩) ?_
      by_cases h : p = (j, i) <;> simp [δ, h]
    · refine is_algebraic_intermediate_field ?_
      change τ _ ∈ _
      rw [h_tau_ne_zero, if_neg (by simpa using hp), add_zero]
      exact subset_adjoin _ _ ⟨_, hp, rfl⟩
  simpa [h_tau_ne_zero] using h1.sub hy

theorem triple_implication_transcendence_to_graded : triple_implication_a := by
  intro hE hR hS F M E _ _ _ _ _ _ _ m x W A hx hW hA
  refine algebraicIndependent_of_finite_type' (RingHom.injective _) fun t _ _ j hj h => ?_
  rw [← isAlgebraic_adjoin_iff, is_algebraic_adjoin_iterated_iff_union] at h
  have h1 := hS F M E M m W id A j hW (algebraic_subset_monotone (by
    rintro _ (⟨p, rfl⟩ | ⟨j', hj', rfl⟩)
    · exact ⟨.inl p, by simp, rfl⟩
    · exact ⟨.inr j', fun e => hj (Sum.inr_injective e ▸ hj'), rfl⟩) h)
  refine absurd (hE _ E _ _ _ (fun j' : {j' // j' ≠ j} => scaled_y0 W id A (.inr j')) (hR F M E _ _ x W hx hW).free
    fun i => ?_) (not_le.2 (Fintype.card_subtype_lt (x := j) (by simp)))
  rw [is_algebraic_adjoin_iterated_iff_union]
  refine algebraic_subset_monotone (S := scaled_y0 W id A '' {.inr j}ᶜ) ?_ (algebraic_transitivity_valuation_implication_chain_2
    (fun c => is_algebraic_intermediate_field (IntermediateField.algebraMap_mem _ c)) ?_
      (alg_hom_preserves_algebraic (IsScalarTower.toAlgHom F M E) ((hA j).1 (x i))))
  · rintro _ ⟨p | j', hp, rfl⟩
    · exact .inl ⟨p, rfl⟩
    · exact .inr ⟨⟨j', by simpa using hp⟩, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact h1 c hc

theorem lift_implies_degree_invariance : lift_implies_permutation_invariant_degree := by
  intro hL F M E _ _ _ _ _ _ _ ι m W a A σ hW
  let e := σ.prodCongr (Equiv.refl ι)
  obtain ⟨τ, hτ⟩ := (hL M _).2 E W (W ∘ e) hW ⟨hW.free.comp _ e.injective, by
    rw [e.surjective.range_comp, hW.top]⟩
  have h1 : τ ∘ scaled_y0 W a (A ∘ σ) = scaled_y0 W a A ∘ e.sumCongr σ := by
    funext p
    cases p <;> simp [scaled_y0, hτ, e]
  have h2 : adjoin F (range (scaled_y0 W a A)) =
      (adjoin F (range (scaled_y0 W a (A ∘ σ)))).map (τ.restrictScalars F : E →ₐ[F] E) := by
    rw [adjoin_map, ← (e.sumCongr σ).surjective.range_comp, ← h1, range_comp]
    rfl
  rw [degree_2, degree_2, h2]
  exact Algebra.finrank_eq_of_equiv_equiv (intermediateFieldMap (τ.restrictScalars F) _).toRingEquiv
    τ.toRingEquiv rfl

theorem triple_implication_config_to_valuation : triple_implication_d := by
  intro hG hO F M E _ _ _ _ _ _ _ r x W A v hx hp frame_derivative_formula
  let g : Fin r × M → Fin (r + 1) × M ⊕ Fin (r + 1) := fun p => .inl (p.1.succ, p.2)
  let h : Fin r → Fin (r + 1) × M ⊕ Fin (r + 1) := fun j => .inr j.succ
  have hw := algIndep_outside_adjoin hp (range g ∪ range h) (fun i => .inl (0, i)) (fun i j e => by simpa using e)
    (by simp [g, h, Fin.succ_ne_zero])
  rw [image_union, ← range_comp _ h] at hw
  refine hG _ E M (algebraMap M E) _ (A 0) v hw (hO F M E r x _ _ hx
    (algIndep_outside_adjoin hp _ h (fun i j e => by simpa [h] using e) (by simp [g, h])) fun j => sum_mem fun i _ =>
      mul_mem (subset_adjoin _ _ ⟨_, ⟨(j, i), rfl⟩, rfl⟩) (IntermediateField.algebraMap_mem _ _)) (frame_derivative_formula.valuation_transfer_range_subset ?_)
  rintro _ ⟨c, rfl⟩
  refine ⟨⟨c, adjoin.mono F _ _ ?_ ((adjoin_adjoin_eq_adjoin_union _ _ _).1 c.2)⟩, rfl⟩
  rintro _ ((⟨_, ⟨p, rfl⟩, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩)
  · exact ⟨_, by simp [g], rfl⟩
  · exact ⟨_, by simp [h, Fin.succ_ne_zero], rfl⟩
  · exact ⟨.inl (0, i), by simp, rfl⟩

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
