module
public import Proofs.field_extension_transfer
public import Proofs.wronskian_transcendence_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open derivation_logarithmic_matrix derivation_logarithmic_matrix.wronskian_transcendence_independence

namespace field_prop_implication_to

theorem transcendence_basis_from_generating_set_transcendence_basis_existence_2 {K γ : Type} [Field K] [CharZero K] [Fintype γ]
    (κ : IntermediateField ℚ K) (c : γ → K) (hκ : κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ) (x : Fin m → κ), (∀ b, (x b : K) = c (j b)) ∧ IsTranscendenceBasis ℚ x := by
  classical
  subst hκ
  let obtain_pair_2 : γ → gen c := fun g => ⟨c g, IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩⟩
  have is_unit_preserved_under_ring_map : (IntermediateField.adjoin ℚ (Set.range obtain_pair_2)).map (gen c).val = gen c := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have htop : IntermediateField.adjoin ℚ (Set.range obtain_pair_2) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hy : (y : K) ∈ (IntermediateField.adjoin ℚ (Set.range obtain_pair_2)).map (gen c).val := by
      rw [is_unit_preserved_under_ring_map]
      exact y.2
    obtain ⟨y', hy', he⟩ := hy
    have h_eval_pair : y' = y := Subtype.ext he
    exact h_eval_pair ▸ hy'
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range obtain_pair_2)) (gen c) := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range obtain_pair_2)
  have := ((Set.finite_range obtain_pair_2).subset height_one_spectrum_of_maximal).fintype
  let e := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, fun b => (height_one_spectrum_of_maximal (e b).2).choose, fun b => (e b : gen c), fun b => ?_,
    (isTranscendenceBasis_equiv e).2 ht⟩
  exact (congrArg Subtype.val (height_one_spectrum_of_maximal (e b).2).choose_spec).symm

end field_prop_implication_to

open field_prop_implication_to in
theorem holds_field_extension_transfer : field_prop_implication_to := by
  intro dual ext X γ _ c hκ K₀ _ _ _ ι n shift_deriv T₀ hT
  classical
  obtain ⟨m, j, x, hx, hτ⟩ := transcendence_basis_from_generating_set_transcendence_basis_existence_2 X.κ c hκ
  have hτ' := (transcendence_basis_bot_iff _).2 hτ
  obtain ⟨h_decidable_eq_4, moller_char_formula⟩ := dual X.κ ⊥ (Fin m) x hτ'
  let B : Fin m ⊕ Fin X.s → X.K := Sum.elim (c ∘ j) X.T
  have hB : IsTranscendenceBasis ℚ B := by
    have hsum := hτ.sumElim_comp X.basis
    refine (isTranscendenceBasis_equiv' (Equiv.sumComm (Fin m) (Fin X.s)) ?_).2 hsum
    funext g
    rcases g with b | i
    · simp [B, hx]
    · rfl
  have hB' := (transcendence_basis_bot_iff _).2 hB
  obtain ⟨D2, local_cont_diff_congruence_2⟩ := dual X.K ⊥ (Fin m ⊕ Fin X.s) B hB'
  have h_card_bound_6 : ∀ g, c g ∈ X.κ := fun g => hκ ▸ IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩
  have h_dual_result : ∀ i g, X.D i (c g) = 0 := fun i g => X.vertical i _ (h_card_bound_6 g)
  have h_delta2_inr : ∀ i, D2 (Sum.inr i) = X.D i := fun i => Derivation.ext fun y => by
    have h := derivation_extension_formula_wronskian_transcendence_independence ext (RingHom.id X.K) B hB' D2 local_cont_diff_congruence_2 (X.D i) y
    rw [Fintype.sum_sum_type] at h
    simpa [B, h_dual_result, X.dual] using h.symm
  have hpres : ∀ b, derivation_stable_on_subfield X.κ (D2 (Sum.inl b)) := fun b y hy => by
    have h := derivation_extension_formula_wronskian_transcendence_independence ext (algebraMap X.κ X.K) x hτ' h_decidable_eq_4 moller_char_formula (D2 (Sum.inl b)) ⟨y, hy⟩
    have hb : ∀ b', D2 (Sum.inl b) (algebraMap X.κ X.K (x b')) = if b = b' then 1 else 0 := fun b' => by
      have h' := local_cont_diff_congruence_2.2 (Sum.inl b) (Sum.inl b')
      simpa [B, hx] using h'
    simp only [hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    have hy' : algebraMap X.κ X.K ⟨y, hy⟩ = y := rfl
    rw [hy'] at h
    rw [h]
    exact (h_decidable_eq_4 b ⟨y, hy⟩).2
  have h_pderiv_zero : ∀ b i, D2 (Sum.inl b) (X.T i) = 0 := fun b i => by
    simpa [B] using local_cont_diff_congruence_2.2 (Sum.inl b) (Sum.inr i)
  have forall_symmetric_matrix : ∀ b b', D2 (Sum.inl b) (c (j b')) = 0 ∨ D2 (Sum.inl b) (c (j b')) = 1 := fun b b' => by
    have h := local_cont_diff_congruence_2.2 (Sum.inl b) (Sum.inl b')
    simp only [B, Sum.elim_inl, Function.comp_apply] at h
    rw [h]
    split_ifs <;> simp
  obtain ⟨t0, height_of_finite_family_nonneg⟩ := exists_isTranscendenceBasis (⊥ : IntermediateField ℚ K₀) K₀
  obtain ⟨d, hd⟩ := dual K₀ ⊥ t0 Subtype.val height_of_finite_family_nonneg
  have h_gen_diff_nonzero : LinearIndependent K₀ d := by
    refine linearIndependent_iff'.2 fun S g hg i hi => ?_
    have h := congrArg (fun norm_quotient_bound : Derivation ℚ K₀ K₀ => norm_quotient_bound (i : K₀)) hg
    simpa [sum_derivation_apply, hd.2, hi] using h
  have : Module.Finite K₀ (Derivation ℚ K₀ K₀) := Module.Finite.of_basis shift_deriv
  have : Finite t0 := h_gen_diff_nonzero.finite
  let : Fintype t0 := Fintype.ofFinite t0
  have hcard : Fintype.card t0 = n := by
    refine le_antisymm ?_ ?_
    · simpa [Module.finrank_eq_card_basis shift_deriv] using h_gen_diff_nonzero.fintype_card_le_finrank
    · have homogeneous_submodule_as_span : Submodule.span K₀ (Set.range d) = ⊤ := by
        refine Submodule.eq_top_iff'.2 fun norm_quotient_bound => ?_
        have hD0 : norm_quotient_bound = ∑ l : t0, norm_quotient_bound (l : K₀) • d l := Derivation.ext fun y => by
          rw [sum_derivation_apply]
          simpa using derivation_extension_formula_wronskian_transcendence_independence ext (RingHom.id K₀) Subtype.val height_of_finite_family_nonneg d hd norm_quotient_bound y
        rw [hD0]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      have h := finrank_range_le_card (R := K₀) (b := d)
      rwa [Set.finrank, homogeneous_submodule_as_span, finrank_top, Module.finrank_eq_card_basis shift_deriv, Fintype.card_fin] at h
  have hti : AlgebraicIndependent ℚ (fun l : t0 => ι l) :=
    ((transcendence_basis_bot_iff _).1 height_of_finite_family_nonneg).1.map' (f := ι.toRatAlgHom) ι.injective
  obtain ⟨w_sub, hsub, hsup⟩ :=
    exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range fun l : t0 => ι l) hti.to_subtype_range
  obtain ⟨valuation_data_structure_valuation_geometric_conditions, disc_formula⟩ := dual X.K ⊥ w_sub Subtype.val ((transcendence_basis_bot_iff _).2 hsup)
  let submodule_reindex_membership : t0 → Derivation ℚ X.K X.K := fun l => valuation_data_structure_valuation_geometric_conditions ⟨ι l, hsub ⟨l, rfl⟩⟩
  have h_applied : ∀ l l' : t0, submodule_reindex_membership l (ι l') = if l = l' then 1 else 0 := fun l l' => by
    have h := disc_formula.2 ⟨ι l, hsub ⟨l, rfl⟩⟩ ⟨ι l', hsub ⟨l', rfl⟩⟩
    by_cases hll : l = l'
    · subst hll
      simpa using h
    · have kernel_nonzero_3 : (⟨ι l, hsub ⟨l, rfl⟩⟩ : w_sub) ≠ ⟨ι l', hsub ⟨l', rfl⟩⟩ :=
        fun h' => hll (Subtype.ext (ι.injective (congrArg Subtype.val h')))
      simp only [hll, kernel_nonzero_3, ↓reduceIte] at h ⊢
      exact h
  let V : Derivation ℚ X.K X.K → t0 → X.K := fun E l => E (ι l)
  let W : Fin X.s ⊕ Fin m → t0 → X.K := Sum.elim (fun i => V (X.D i)) fun b => V (D2 (Sum.inl b))
  have exp_nilpotent_intertiner : ∀ E : Derivation ℚ X.K X.K, V E = ∑ g, E (B g) • V (D2 g) := fun E => funext fun l => by
    have h := derivation_extension_formula_wronskian_transcendence_independence ext (RingHom.id X.K) B hB' D2 local_cont_diff_congruence_2 E (ι l)
    simpa [V, Finset.sum_apply] using h
  have hmem : ∀ g, V (D2 g) ∈ Submodule.span X.K (Set.range W) := fun g => by
    rcases g with b | i
    · exact Submodule.subset_span ⟨Sum.inr b, rfl⟩
    · rw [h_delta2_inr]
      exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have h_deformation : Submodule.span X.K (Set.range W) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have boolean_component_weight : v = ∑ l, v l • V (submodule_reindex_membership l) := by
      funext l'
      simp [V, h_applied, Finset.sum_apply]
    rw [boolean_component_weight]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [exp_nilpotent_intertiner]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (hmem g)
  have h_d_in_adjoin : ∀ i i', X.D i (ι (T₀ i')) = if i = i' then 1 else 0 := fun i i' => by
    simpa [hT] using X.dual i i'
  have term_nfhufd : ∀ i y, y ∈ X.κ → X.D i y = 0 := fun i y hy => X.vertical i y hy
  have hWl : LinearIndependent X.K (W ∘ Sum.inl) := by
    refine linearIndependent_iff'.2 fun S a ha i hi => ?_
    have h1 : ∀ l : t0, ∑ i' ∈ S, a i' * X.D i' (ι l) = 0 := fun l => by
      have := congrFun ha l
      simpa [W, V, Finset.sum_apply] using this
    have h2 : ∑ i' ∈ S, a i' * X.D i' (ι (T₀ i)) = 0 := by
      have hc : ∀ i', X.D i' (ι (T₀ i)) = ∑ l : t0, X.D i' (ι l) * ι (d l (T₀ i)) := fun i' =>
        derivation_extension_formula_wronskian_transcendence_independence ext ι Subtype.val height_of_finite_family_nonneg d hd (X.D i') (T₀ i)
      simp_rw [hc, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h1]
    simpa [h_d_in_adjoin, hi] using h2
  obtain ⟨k, σ, homomorphism_lift_via_surjection, hli⟩ := independent_complement_reindexing W hWl h_deformation
  rw [Module.finrank_fintype_fun_eq_card, hcard] at homomorphism_lift_via_surjection
  let δ : Fin k → Derivation ℚ X.K X.K := fun a => D2 (Sum.inl (σ a))
  let e : Fin k ⊕ Fin X.s ≃ Fin n := finSumFinEquiv.trans (finCongr homomorphism_lift_via_surjection)
  let M : Fin k ⊕ Fin X.s → Fin n → X.K := fun r i => ∑ l : t0, Sum.elim δ X.D r (ι l) * ι (shift_deriv.repr (d l) i)
  have hdx : ∀ l y, d l y = ∑ i, shift_deriv.repr (d l) i * shift_deriv i y := fun l y => by
    conv_lhs => rw [← shift_deriv.sum_repr (d l)]
    exact sum_derivation_apply _ _ _ y
  have hM : ∀ r y, Sum.elim δ X.D r (ι y) = ∑ i, M r i * ι (shift_deriv i y) := fun r y => by
    rw [derivation_extension_formula_wronskian_transcendence_independence ext ι Subtype.val height_of_finite_family_nonneg d hd (Sum.elim δ X.D r) y]
    simp only [M, hdx, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hV : LinearIndependent X.K fun r (l : t0) => Sum.elim δ X.D r (ι l) := by
    convert hli using 1
    funext r
    rcases r with a | i <;> rfl
  exact ⟨k, m, e, δ, _, j, wronskian_nonsingular_iff_independent ι e shift_deriv _ M hM Subtype.val hV, hB,
    fun a => ⟨hpres _, h_pderiv_zero _, forall_symmetric_matrix _⟩, fun u => wronskian_transformation_law ι e shift_deriv _ M hM u⟩

end bounded_height_framework.V.algebraic_independence_bounding.Field
