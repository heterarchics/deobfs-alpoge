module
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.tensor_product_transcendence_degree
open MvPolynomial

theorem transcendence_degree_polynomial_vanishing_transfer {E L L' n : Type} [Field E] [Field L] [Field L'] [Algebra E L] [Algebra E L']
    [Finite n] (δ : n → L) (x : n → L') (h : ∀ q : MvPolynomial n E, aeval δ q = 0 → aeval x q = 0)
    (ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)))
    (q : MvPolynomial n E) (hq : aeval x q = 0) : aeval δ q = 0 := by
  classical
  set discrete_parameter_type := IntermediateField.adjoin E (Set.range x)
  let x' : n → discrete_parameter_type := fun i => ⟨x i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  have hadj : ∀ a : discrete_parameter_type, a ∈ IntermediateField.adjoin E (Set.range x') := by
    intro a
    have is_unit_preserved_under_ring_map : (IntermediateField.adjoin E (Set.range x')).map (IntermediateField.val discrete_parameter_type) = discrete_parameter_type := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have ha : (a : L') ∈ (IntermediateField.adjoin E (Set.range x')).map (IntermediateField.val discrete_parameter_type) := by
      rw [is_unit_preserved_under_ring_map]; exact a.2
    obtain ⟨b, hb, hba⟩ := ha
    rwa [show b = a from Subtype.ext hba] at hb
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range x')) discrete_parameter_type := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun a => ?_⟩
    exact isAlgebraic_algebraMap (⟨a, hadj a⟩ : IntermediateField.adjoin E (Set.range x'))
  obtain ⟨t, height_one_spectrum_of_maximal, hB⟩ := exists_isTranscendenceBasis_subset (R := E) (Set.range x')
  haveI : Finite t := ((Set.finite_range x').subset height_one_spectrum_of_maximal).to_subtype
  choose g hg using fun a : t => height_one_spectrum_of_maximal a.2
  have hxg : AlgebraicIndependent E (x ∘ g) := by
    have := hB.1.map' (f := IntermediateField.val discrete_parameter_type) Subtype.val_injective
    convert this using 1
    funext a
    simp only [Function.comp_apply, IntermediateField.coe_val]
    rw [← hg a]
  set A := Algebra.adjoin E (Set.range δ)
  let δ' : n → A := fun i => ⟨δ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hcoe : ∀ p : MvPolynomial n E, (aeval δ' p : L) = aeval δ p := fun p => by
    show A.val (aeval δ' p) = _
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  have hsurj : Function.Surjective (aeval δ' : MvPolynomial n E →ₐ[E] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin E (Set.range δ) := ha
    rw [Algebra.adjoin_range_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (hcoe p)⟩
  have h_delta_g_le : AlgebraicIndependent E (δ' ∘ g) := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply hxg.eq_zero_of_aeval_eq_zero
    have h1 : aeval δ (rename g p) = 0 := by
      rw [← hcoe, aeval_rename, hp, ZeroMemClass.coe_zero]
    have := h _ h1
    rwa [aeval_rename] at this
  have hle : Algebra.trdeg E A ≤ Cardinal.mk t :=
    calc Algebra.trdeg E A ≤ Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) :=
          trdeg_le_of_injective
            (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin E (Set.range δ)))
            (Subalgebra.inclusion_injective _)
      _ ≤ _ := ht
      _ = _ := hB.cardinalMk_eq_trdeg.symm
  have hT : IsTranscendenceBasis E (δ' ∘ g) := h_delta_g_le.isTranscendenceBasis_of_trdeg_le_of_finite hle
  haveI := hT.isAlgebraic
  by_contra kernel_nonzero
  let I : Ideal A := Ideal.map (aeval δ') (RingHom.ker (aeval x : MvPolynomial n E →ₐ[E] L'))
  have hy : aeval δ' q ≠ 0 := fun h0 => kernel_nonzero (by rw [← hcoe, h0]; rfl)
  have hyI : aeval δ' q ∈ I := Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hq)
  have hbot := Ideal.under_ne_bot_of_algebraic_mem (R := Algebra.adjoin E (Set.range (δ' ∘ g))) hy hyI
    (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨b, h_b_in_ideal, corollary_Q⟩ := (Submodule.ne_bot_iff _).mp hbot
  obtain ⟨r, hr⟩ : ∃ r : MvPolynomial t E, aeval (δ' ∘ g) r = (b : A) := by
    have hmem : ∀ c : A, c ∈ Algebra.adjoin E (Set.range (δ' ∘ g)) →
        ∃ r : MvPolynomial t E, aeval (δ' ∘ g) r = c := by
      intro c hc
      rw [Algebra.adjoin_range_eq_range_aeval (R := E) (f := δ' ∘ g)] at hc
      exact hc
    exact hmem b b.2
  obtain ⟨q', hq', h_bounded_height_iter⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp h_b_in_ideal
  have h2 : aeval δ (q' - rename g r) = 0 := by
    rw [← hcoe, map_sub, h_bounded_height_iter, aeval_rename, hr]
    exact congrArg Subtype.val (sub_self (b : A))
  have h3 := h _ h2
  rw [map_sub, RingHom.mem_ker.mp hq', zero_sub, neg_eq_zero, aeval_rename] at h3
  have hr0 := hxg.eq_zero_of_aeval_eq_zero r h3
  apply corollary_Q
  apply Subtype.ext
  rw [← hr, hr0, map_zero]
  rfl

end valuation_height_bounds_4.derivation_height_main.tensor_product_transcendence_degree
