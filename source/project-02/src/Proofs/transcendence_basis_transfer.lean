module
public import Proofs.field_extension_transfer
public import Proofs.wronskian_transcendence_independence

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.Field

open bounded_height_framework.V.derivation_logarithmic_matrix bounded_height_framework.V.derivation_logarithmic_matrix.strict_cardinality_reduction

private theorem transcendence_basis_from_generating_set_field_extension_transfer {K γ : Type} [Field K] [CharZero K]
    [Finite γ] (κ : IntermediateField ℚ K) (c : γ → K) (hκ : κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ) (τ : Fin m → κ), (∀ b, (τ b : K) = c (j b)) ∧
      IsTranscendenceBasis ℚ τ := by
  classical
  let s : Set κ := Subtype.val ⁻¹' Set.range c
  have hc : Set.range c ⊆ κ := hκ ▸ IntermediateField.subset_adjoin ℚ _
  have htop : IntermediateField.adjoin ℚ s = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    rw [Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, hc hx⟩, rfl⟩, hκ]
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ s) κ := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) s
  have hfin : t.Finite := ((Set.finite_range c).preimage Subtype.val_injective.injOn).subset height_one_spectrum_of_maximal
  let : Fintype t := hfin.fintype
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  have hj : ∀ b, ∃ g, c g = (e b : K) := fun b => height_one_spectrum_of_maximal (e b).2
  exact ⟨Fintype.card t, fun b => (hj b).choose, fun b => e b, fun b => (hj b).choose_spec.symm,
    ht.comp_equiv e⟩

theorem field_transcendence_basis_implication : field_prop_implication_to := by
  intro dual ext X γ _ c hκ K₀ _ _ hK₀ ι n shift_deriv T₀ hT
  classical
  obtain ⟨t0, height_of_finite_family_nonneg⟩ := exists_isTranscendenceBasis (⊥ : IntermediateField ℚ K₀) K₀
  obtain ⟨d, hd⟩ := dual K₀ ⊥ t0 Subtype.val height_of_finite_family_nonneg
  have h_gen_diff_nonzero : LinearIndependent K₀ d := by
    refine linearIndependent_iff'.2 fun S g hg i hi => ?_
    have h := congrArg (fun norm_quotient_bound : Derivation ℚ K₀ K₀ => norm_quotient_bound (i : K₀)) hg
    simpa [derivation_sum_linearity, hd.2, hi] using h
  have : Module.Finite K₀ (Derivation ℚ K₀ K₀) := Module.Finite.of_basis shift_deriv
  have : Finite t0 := h_gen_diff_nonzero.finite
  let : Fintype t0 := Fintype.ofFinite t0
  have hcard : Fintype.card t0 = n := by
    refine le_antisymm ?_ ?_
    · simpa [Module.finrank_eq_card_basis shift_deriv] using h_gen_diff_nonzero.fintype_card_le_finrank
    · have homogeneous_submodule_as_span : Submodule.span K₀ (Set.range d) = ⊤ := by
        refine Submodule.eq_top_iff'.2 fun norm_quotient_bound => ?_
        have hD0 : norm_quotient_bound = ∑ l : t0, norm_quotient_bound (l : K₀) • d l := Derivation.ext fun x => by
          rw [derivation_sum_linearity]
          simpa using derivation_extension_formula_wronskian_transcendence_independence ext (RingHom.id K₀) Subtype.val height_of_finite_family_nonneg d hd norm_quotient_bound x
        rw [hD0]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      have h := finrank_range_le_card (R := K₀) (b := d)
      rwa [Set.finrank, homogeneous_submodule_as_span, finrank_top, Module.finrank_eq_card_basis shift_deriv, Fintype.card_fin] at h
  obtain ⟨m, j, τ, h_scaling_factor, hτ⟩ := transcendence_basis_from_generating_set_field_extension_transfer X.κ c hκ
  have hτ' := (transcendence_basis_bot_iff _).2 hτ
  obtain ⟨h_decidable_eq_4, moller_char_formula⟩ := dual X.κ ⊥ (Fin m) τ hτ'
  let B : Fin X.s ⊕ Fin m → X.K := Sum.elim X.T (algebraMap X.κ X.K ∘ τ)
  have h_b_ne_zero : IsTranscendenceBasis ℚ B := hτ.sumElim_comp X.basis
  have hB : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) B :=
    (transcendence_basis_bot_iff _).2 h_b_ne_zero
  obtain ⟨D2, local_cont_diff_congruence_2⟩ := dual X.K ⊥ (Fin X.s ⊕ Fin m) B hB
  have hTi : ∀ i, ι (T₀ i) = X.T i := fun i => (congrFun hT i).symm
  have h_d2_inl : ∀ i, D2 (Sum.inl i) = X.D i := fun i => Derivation.ext fun x => by
    have h := derivation_extension_formula_wronskian_transcendence_independence ext (RingHom.id X.K) B hB D2 local_cont_diff_congruence_2 (X.D i) x
    rw [Fintype.sum_sum_type] at h
    simpa [B, X.dual, X.vertical] using h.symm
  have h_delta2_inr : ∀ b g, D2 (Sum.inr b) (B g) = if Sum.inr b = g then 1 else 0 :=
    fun b => local_cont_diff_congruence_2.2 (Sum.inr b)
  have hpres : ∀ b, derivation_stable_on_subfield X.κ (D2 (Sum.inr b)) := fun b x hx => by
    have h := derivation_extension_formula_wronskian_transcendence_independence ext (algebraMap X.κ X.K) τ hτ' h_decidable_eq_4 moller_char_formula (D2 (Sum.inr b)) ⟨x, hx⟩
    have hb : ∀ b', D2 (Sum.inr b) (algebraMap X.κ X.K (τ b')) = if b = b' then 1 else 0 :=
      fun b' => by simpa [B] using h_delta2_inr b (Sum.inr b')
    simp only [hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    have hx' : algebraMap X.κ X.K ⟨x, hx⟩ = x := rfl
    rw [hx'] at h
    rw [h]
    exact (h_decidable_eq_4 b ⟨x, hx⟩).2
  have hti : AlgebraicIndependent ℚ (fun l : t0 => ι l) :=
    ((transcendence_basis_bot_iff _).1 height_of_finite_family_nonneg).1.map' (f := ι.toRatAlgHom) ι.injective
  obtain ⟨B', b'_exists, hB'⟩ :=
    exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range fun l : t0 => ι l)
      hti.to_subtype_range
  obtain ⟨valuation_data_structure_valuation_geometric_conditions, disc_formula⟩ := dual X.K ⊥ B' Subtype.val ((transcendence_basis_bot_iff _).2 hB')
  let submodule_reindex_membership : t0 → Derivation ℚ X.K X.K := fun l => valuation_data_structure_valuation_geometric_conditions ⟨ι l, b'_exists ⟨l, rfl⟩⟩
  have h_applied_3 : ∀ l l' : t0, submodule_reindex_membership l (ι l') = if l = l' then 1 else 0 := fun l l' => by
    have h := disc_formula.2 ⟨ι l, b'_exists ⟨l, rfl⟩⟩ ⟨ι l', b'_exists ⟨l', rfl⟩⟩
    by_cases hlm : l = l'
    · subst hlm
      simpa using h
    · have h_alg_indep : (⟨ι l, b'_exists ⟨l, rfl⟩⟩ : B') ≠ ⟨ι l', b'_exists ⟨l', rfl⟩⟩ := fun h' =>
        hlm (Subtype.ext (ι.injective (congrArg Subtype.val h')))
      simp only [hlm, h_alg_indep, ↓reduceIte] at h ⊢
      exact h
  let V : Derivation ℚ X.K X.K → t0 → X.K := fun E l => E (ι l)
  let W : Fin X.s ⊕ Fin m → t0 → X.K := fun g => V (D2 g)
  have exp_nilpotent_intertiner : ∀ E : Derivation ℚ X.K X.K, V E = ∑ g, E (B g) • W g := fun E => funext fun l => by
    have h := derivation_extension_formula_wronskian_transcendence_independence ext (RingHom.id X.K) B hB D2 local_cont_diff_congruence_2 E (ι l)
    simpa [V, W, Finset.sum_apply] using h
  have h_deformation : Submodule.span X.K (Set.range W) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have frame_derivative_formula : v = ∑ l, v l • V (submodule_reindex_membership l) := by
      funext l
      simp [V, h_applied_3, Finset.sum_apply]
    rw [frame_derivative_formula]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [exp_nilpotent_intertiner]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have hWl : LinearIndependent X.K (W ∘ Sum.inl) := by
    refine linearIndependent_iff'.2 fun S a ha i hi => ?_
    have h1 : ∀ l : t0, ∑ i' ∈ S, a i' * X.D i' (ι l) = 0 := fun l => by
      have := congrFun ha l
      simpa [W, V, h_d2_inl, Finset.sum_apply] using this
    have h2 : ∑ i' ∈ S, a i' * X.D i' (ι (T₀ i)) = 0 := by
      have hc : ∀ i', X.D i' (ι (T₀ i)) = ∑ l : t0, X.D i' (ι l) * ι (d l (T₀ i)) := fun i' =>
        derivation_extension_formula_wronskian_transcendence_independence ext ι Subtype.val height_of_finite_family_nonneg d hd (X.D i') (T₀ i)
      simp_rw [hc, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h1]
    simpa [hTi, X.dual, hi] using h2
  obtain ⟨k, σ, homomorphism_lift_via_surjection, hli⟩ := independent_complement_reindexing W hWl h_deformation
  rw [Module.finrank_fintype_fun_eq_card, hcard] at homomorphism_lift_via_surjection
  let δ : Fin k → Derivation ℚ X.K X.K := fun a => D2 (Sum.inr (σ a))
  let e : Fin k ⊕ Fin X.s ≃ Fin n := finSumFinEquiv.trans (finCongr homomorphism_lift_via_surjection)
  let M : Fin k ⊕ Fin X.s → Fin n → X.K := fun r i =>
    ∑ l : t0, Sum.elim δ X.D r (ι l) * ι (shift_deriv.repr (d l) i)
  have hdx : ∀ l x, d l x = ∑ i, shift_deriv.repr (d l) i * shift_deriv i x := fun l x => by
    conv_lhs => rw [← shift_deriv.sum_repr (d l)]
    exact derivation_sum_linearity _ _ _ x
  have hM : ∀ r x, Sum.elim δ X.D r (ι x) = ∑ i, M r i * ι (shift_deriv i x) := fun r x => by
    rw [derivation_extension_formula_wronskian_transcendence_independence ext ι Subtype.val height_of_finite_family_nonneg d hd (Sum.elim δ X.D r) x]
    simp only [M, hdx, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hV : LinearIndependent X.K fun r (l : t0) => Sum.elim δ X.D r (ι l) := by
    convert hli using 1
    funext r
    rcases r with a | i
    · rfl
    · simp [W, V, h_d2_inl]
  have hcj : ∀ b, B (Sum.inr b) = c (j b) := h_scaling_factor
  refine ⟨k, m, e, δ, _, j, wronskian_nonsingular_iff_independent ι e shift_deriv _ M hM Subtype.val hV, ?_,
    fun a => ⟨hpres _, fun i => ?_, fun b => ?_⟩, fun u => wronskian_transformation_law ι e shift_deriv _ M hM u⟩
  · convert h_b_ne_zero.comp_equiv (Equiv.sumComm (Fin m) (Fin X.s)) using 1
    funext g
    rcases g with b | i
    · exact (hcj b).symm
    · rfl
  · simpa [B] using h_delta2_inr (σ a) (Sum.inl i)
  · rw [← hcj]
    by_cases hb : σ a = b <;> simp [δ, h_delta2_inr, hb]

end bounded_height_framework.V.algebraic_independence_bounding.Field
