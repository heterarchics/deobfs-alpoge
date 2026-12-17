import Mathlib
import Proofs.galois_subgroup_conditions

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open NumberField Module Cardinal
open E (vector_field_and_frame_conditions)

theorem alg_closed_field_extension {R K L : Type} [Field R] [Countable R] [Field K] [Field L] [Algebra R K]
    [IsAlgClosed K] [IsAlgClosed L] (hK : ℵ₀ < #K) (hKL : #K = #L) (f : R →+* L) :
    ∃ σ : K ≃+* L, ∀ x, σ (algebraMap R K x) = f x := by
  let _ : Algebra R L := f.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 (algebraMap R K).injective
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 (algebraMap R L).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have h1 : #K = #s := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    Cardinal.mk_le_aleph0 hK
  have h2 : #L = #t := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    Cardinal.mk_le_aleph0 (hKL ▸ hK)
  obtain ⟨e⟩ := Cardinal.eq.1 (h1.symm.trans (hKL.trans h2))
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let g : Algebra.adjoin R (Set.range ((↑) : s → K)) ≃ₐ[R] Algebra.adjoin R (Set.range ((↑) : t → L)) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K L g.toRingEquiv, fun x => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap K L g.toRingEquiv (algebraMap R _ x)
  rw [← IsScalarTower.algebraMap_apply] at h
  rw [h]
  show algebraMap _ L (g (algebraMap R _ x)) = f x
  rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  rfl

theorem number_field_is_countable_valuation_integrality_spectral_3 (k : vector_field_and_frame_conditions) [NumberField k] : Countable k :=
  (Module.finBasis ℚ k).equivFun.injective.countable

theorem integral_closure_index_eq_finite_rank (k : vector_field_and_frame_conditions) [NumberField k] : (bounded_chart_structure k).index = finrank ℚ k := by
  have := number_field_is_countable_valuation_integrality_spectral_3 k
  let F : fixed_weight_structure → (k →ₐ[ℚ] ℂ) := fun σ => ((σ : ℂ →+* ℂ).toRatAlgHom).comp (IsScalarTower.toAlgHom ℚ k ℂ)
  have hF : ∀ a b : fixed_weight_structure, F a = F b ↔ a⁻¹ * b ∈ bounded_chart_structure k := by
    intro a b
    show F a = F b ↔ a⁻¹ * b ∈ fixingSubgroup fixed_weight_structure (k : Set ℂ)
    rw [mem_fixingSubgroup_iff]
    constructor
    · intro h y hy
      have h' : a y = b y := AlgHom.congr_fun h ⟨y, hy⟩
      show a.symm (b y) = y
      rw [← h', a.symm_apply_apply]
    · intro h
      ext y
      have h' : a.symm (b y) = y := h y y.2
      show a y = b y
      exact (congrArg a h').symm.trans (a.apply_symm_apply _)
  have hsurj : Function.Surjective F := by
    intro φ
    obtain ⟨σ, hσ⟩ := alg_closed_field_extension (R := k) (K := ℂ) (L := ℂ)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) rfl φ.toRingHom
    exact ⟨σ, AlgHom.ext fun y => hσ y⟩
  let e : fixed_weight_structure ⧸ bounded_chart_structure k ≃ (k →ₐ[ℚ] ℂ) :=
    Equiv.ofBijective (Quotient.lift F fun a b h => (hF a b).2 (QuotientGroup.leftRel_apply.1 h))
      ⟨fun x y => Quotient.inductionOn₂ x y fun a b h => QuotientGroup.eq.2 ((hF a b).1 h),
       fun φ => let ⟨σ, h⟩ := hsurj φ; ⟨QuotientGroup.mk σ, h⟩⟩
  rw [Subgroup.index, Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

theorem integral_element_in_valuation_subring_valuation_integrality_spectral (O : ValuationSubring ℂ) {x : ℂ} (h : IsIntegral ℤ x) : x ∈ O :=
  (O.valuation_le_one_iff x).1 ((Valuation.integer.integers O.valuation).isIntegral_iff_v_le_one.1 h.tower_top)

theorem discriminant_valuation_bound_valuation_integrality_spectral {K : Type} [Field K] [NumberField K] (O : ValuationSubring ℂ) {ι ι' : K →+* ℂ} (n : ι ≠ ι')
    (h : ∀ x : 𝓞 K, O.valuation (ι x - ι' x) < 1) : O.valuation (discr K : ℂ) < 1 := by
  obtain ⟨e⟩ : Nonempty (Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →ₐ[ℚ] ℂ)) := by
    refine Fintype.card_eq.1 ?_
    rw [AlgHom.card, Module.finrank_eq_card_basis (integralBasis K)]
  let A : Matrix (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) O :=
    Matrix.of fun i j => ⟨e j (RingOfIntegers.basis K i),
      integral_element_in_valuation_subring_valuation_integrality_spectral O (map_isIntegral_int (e j) (RingOfIntegers.isIntegral_coe _))⟩
  have kernel_nonzero : e.symm ι.toRatAlgHom ≠ e.symm ι'.toRatAlgHom := fun w =>
    n (RingHom.ext (AlgHom.congr_fun (e.symm.injective w)))
  have h1 : A.det ∈ IsLocalRing.maximalIdeal O := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det]
    refine Matrix.det_zero_of_column_eq kernel_nonzero fun i => Ideal.Quotient.eq.2 ((O.valuation_lt_one_iff _).2 ?_)
    change O.valuation (e (e.symm ι.toRatAlgHom) _ - e (e.symm ι'.toRatAlgHom) _) < 1
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact h _
  have h2 : (discr K : ℂ) = O.subtype A.det ^ 2 := by
    rw [← map_intCast (algebraMap ℚ ℂ), coe_discr, Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two _ _ _ e,
      RingHom.map_det]
    exact congrArg (fun B => Matrix.det B ^ 2) (Matrix.ext fun i j => congrArg (e j) (integralBasis_apply K i))
  rw [h2, _root_.map_pow]
  exact pow_lt_one₀ zero_le ((O.valuation_lt_one_iff _).1 h1) two_ne_zero

theorem discriminant_nat_abs_satisfies_predicate (k : vector_field_and_frame_conditions) [NumberField k] : ramification_controlled_set (discr k).natAbs (bounded_chart_structure k) := by
  intro q O σ hq hd h0 hs
  refine (mem_fixingSubgroup_iff fixed_weight_structure).2 ?_
  by_contra hc
  obtain ⟨y, hy, kernel_nonzero⟩ := not_forall₂.1 hc
  have hne' : σ y ≠ y := kernel_nonzero
  have d := discriminant_valuation_bound_valuation_integrality_spectral O (ι := σ.toRingHom.comp (algebraMap k ℂ)) (ι' := algebraMap k ℂ)
    (fun w => hne' (DFunLike.congr_fun w ⟨y, hy⟩)) fun z => by
      have hz : IsIntegral ℤ (algebraMap k ℂ z) := map_isIntegral_int (algebraMap k ℂ) z.isIntegral_coe
      exact hs _ hz.tower_top.isAlgebraic (integral_element_in_valuation_subring_valuation_integrality_spectral O hz)
  have n : ¬ (q : ℤ) ∣ discr k := fun w => hd (Int.natCast_dvd.1 w)
  obtain ⟨u, v, w⟩ := (Nat.prime_iff_prime_int.1 hq).coprime_iff_not_dvd.2 n
  have l : ∀ (u : ℤ) (z : ℂ), O.valuation z < 1 → O.valuation (u * z) < 1 := fun u z c =>
    (map_mul _ _ _).trans_lt (mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).2 (intCast_mem O u)) c)
  have t : O.valuation ((u : ℂ) * q + v * (discr k : ℂ)) < 1 := O.valuation.map_add_lt (l u _ h0) (l v _ d)
  rw [show ((u : ℂ) * q + v * (discr k : ℂ)) = 1 by exact_mod_cast w, map_one] at t
  exact lt_irrefl _ t

theorem galois_discriminant_main_result : galois_discriminant_condition := fun k _ => ⟨integral_closure_index_eq_finite_rank k, discriminant_nat_abs_satisfies_predicate k⟩

end almost_complex_lattice_automorphic.valuation_integrality_spectral
