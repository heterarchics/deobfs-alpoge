module
public import Proofs.eval_ring_hom_kernel

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation.algebraic_independence_and_ring_homomorphisms
open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.V.algebraic_independence_bounding Filter

theorem eventually_property_holds_for_polynomials {σ : Type} (H : MvPolynomial σ ℤ) : ∀ᶠ g in atTop, bounded_height_number_field_structure g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

theorem finite_set_of_polynomials_with_property (σ : Type) [Finite σ] (e : ℕ) : {H : MvPolynomial σ ℤ | bounded_height_number_field_structure e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have h_nat_degree_bound : ∀ H : MvPolynomial σ ℤ, bounded_height_number_field_structure e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
      Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, bounded_height_number_field_structure e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e := fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' h_apply_4 h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := h_nat_degree_bound H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := h_nat_degree_bound H' h_apply_4 a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

theorem element_is_ratio_of_polynomials {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (y : K) :
    ∃ a b : MvPolynomial ι ℤ, aeval x b ≠ 0 ∧ aeval x b * y = aeval x a := by
  have hle : IntermediateField.adjoin ℚ (Set.range x) ≤
      (Subfield.closure (Set.range x)).toIntermediateField
        fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q :=
    IntermediateField.adjoin_le_iff.2 Subfield.subset_closure
  obtain ⟨r, hr, s, hs, rfl⟩ :=
    Subfield.mem_closure_iff.1 (hle (hx ▸ IntermediateField.mem_top (x := y)))
  have coefficients_realizable_as_mvpolynomials : ∀ w ∈ Subring.closure (Set.range x), ∃ a : MvPolynomial ι ℤ, aeval x a = w := fun w hw => by
    have : w ∈ Algebra.adjoin ℤ (Set.range x) := by rw [Algebra.adjoin_int]; exact hw
    rwa [Algebra.adjoin_range_eq_range_aeval] at this
  obtain ⟨a, rfl⟩ := coefficients_realizable_as_mvpolynomials r hr
  obtain ⟨b, rfl⟩ := coefficients_realizable_as_mvpolynomials s hs
  by_cases hb : aeval x b = 0
  · exact ⟨0, 1, by simp, by simp [hb]⟩
  · exact ⟨a, b, hb, mul_div_cancel₀ _ hb⟩

theorem algebraic_element_satisfies_polynomial {K ι : Type} [Field K] [CharZero K] {z : ι → K} {y : K}
    (hy : IsAlgebraic (Algebra.adjoin ℚ (Set.range z)) y) :
    ∃ H : MvPolynomial (Option ι) ℤ, H ≠ 0 ∧ aeval (fun o : Option ι => o.elim y z) H = 0 := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  by_contra kernel_nonzero
  have morphism_evaluation_at_points : AlgebraicIndependent ℤ fun o : Option ι => o.elim y z :=
    algebraicIndependent_iff.2 fun H hH => by_contra fun h0 => kernel_nonzero ⟨H, h0, hH⟩
  exact (AlgebraicIndependent.option_iff.1 (morphism_evaluation_at_points.extendScalars ℚ)).2 hy

theorem ring_hom_commutes_with_aeval_derivation_aeval_identities {A B ι : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (u : ι → A)
    (H : MvPolynomial ι ℤ) : ψ (aeval u H) = aeval (fun i => ψ (u i)) H :=
  comp_aeval_apply (f := u) ψ.toIntAlgHom H

section Equiv
variable {L K : Type} [Field L] [Field K] [Algebra ℚ L] [Algebra ℚ K]


theorem transcendence_basis_preserved_under_ring_equiv {ι : Type} (e : L ≃+* K) {u : ι → L}
    (h : IsTranscendenceBasis ℚ u) : IsTranscendenceBasis ℚ (e ∘ u) :=
  (AlgEquiv.ofRingEquiv (f := e) fun q => RingHom.map_rat_algebraMap (e : L →+* K) q).isTranscendenceBasis h

theorem ring_hom_commutes_with_univariate_aeval (ψ : L →+* K) (z : L) (p : Polynomial ℚ) :
    ψ (Polynomial.aeval z p) = Polynomial.aeval (ψ z) p :=
  (Polynomial.aeval_algHom_apply ψ.toRatAlgHom z p).symm

def twist_derivation (e : L ≃+* K) (D : Derivation ℚ K K) : Derivation ℚ L L where
  toFun z := e.symm (D (e z))
  map_add' x y := by simp only [map_add]
  map_smul' q z := by
    have h₁ : e (q • z) = q • e z := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      congr 1
      exact RingHom.map_rat_algebraMap (e : L →+* K) q
    have h₂ : ∀ v : K, e.symm (q • v) = q • e.symm v := fun v => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      congr 1
      exact RingHom.map_rat_algebraMap (e.symm : K →+* L) q
    simp only [RingHom.id_apply]
    rw [h₁, D.map_smul, h₂]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
      RingEquiv.symm_apply_apply]

theorem twist_derivation_apply (e : L ≃+* K) (D : Derivation ℚ K K) (z : L) : twist_derivation e D z = e.symm (D (e z)) := rfl

end Equiv

theorem algebraic_independence_preserved_under_ring_equiv_algebraic_independence_and_ring_homomorphisms {L K ι : Type} [Field L] {_ : Algebra ℚ L} [Field K] [Algebra ℚ K]
    (e : L ≃+* K) {u : ι → L} (h : AlgebraicIndependent ℚ (e ∘ u)) : AlgebraicIndependent ℚ u :=
  AlgebraicIndependent.of_comp
    (AlgEquiv.ofRingEquiv (f := e) fun q => RingHom.map_rat_algebraMap (e : L →+* K) q).toAlgHom h

theorem eventually_approximation_via_adjoin_top {L K ι : Type} [Field L] [Field K] [CharZero K] (e : L ≃+* K) (w : ι → L)
    (htop : IntermediateField.adjoin ℚ (Set.range fun o => e (w o)) = ⊤) (z : L) :
    ∀ᶠ g in atTop, bounded_rational_expression g w z := by
  obtain ⟨A, B, hB, hAB⟩ := element_is_ratio_of_polynomials htop (e z)
  have is_unit_preserved_under_ring_map : ∀ C : MvPolynomial ι ℤ, e (aeval w C) = aeval (fun o => e (w o)) C :=
    fun C => ring_hom_commutes_with_aeval_derivation_aeval_identities (e : L →+* K) w C
  have hB' : aeval w B ≠ 0 := fun h => hB (by rw [← is_unit_preserved_under_ring_map, h, map_zero])
  have hAB' : aeval w B * z = aeval w A := e.injective (by rw [map_mul, is_unit_preserved_under_ring_map, is_unit_preserved_under_ring_map]; exact hAB)
  exact ((eventually_property_holds_for_polynomials A).and (eventually_property_holds_for_polynomials B)).mono fun g h => ⟨A, B, h.1, h.2, hB', hAB'⟩

theorem eventually_approximation_algebraic_element {L K ι : Type} [Field L] [Field K] [CharZero K] (e : L ≃+* K) (t : ι → L) (c : L)
    (hc : IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i => e (t i))) (e c)) : ∀ᶠ g in atTop, bounded_dependence_with_constant g t c := by
  obtain ⟨H, h_alg_indep_apply, hH⟩ := algebraic_element_satisfies_polynomial hc
  have h_apply_4 : aeval (fun o : Option ι => o.elim c t) H = 0 := e.injective (by
    rw [show e (aeval (fun o : Option ι => o.elim c t) H) = aeval (fun o : Option ι => e (o.elim c t)) H from
      ring_hom_commutes_with_aeval_derivation_aeval_identities (e : L →+* K) _ H, map_zero]
    convert hH using 3
    funext o
    cases o <;> rfl)
  exact (eventually_property_holds_for_polynomials H).mono fun g h => ⟨H, h_alg_indep_apply, h, h_apply_4⟩

theorem valuation_eq_one_iff_unit_in_subring {L : Type} [Field L] (O : ValuationSubring L) (z : L) :
    O.valuation z = 1 ↔ z ≠ 0 ∧ z ∈ O ∧ z⁻¹ ∈ O := by
  constructor
  · intro h
    have hz : z ≠ 0 := fun hz => by rw [hz, map_zero] at h; exact zero_ne_one h
    refine ⟨hz, (O.valuation_le_one_iff z).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨hz, h₁, h₂⟩
    exact (O.valuation_eq_one_iff ⟨z, h₁⟩).1
      (Units.mkOfMulEqOne (⟨z, h₁⟩ : O) ⟨z⁻¹, h₂⟩ (Subtype.ext (mul_inv_cancel₀ hz))).isUnit

theorem valuation_comap_eq_one_iff {L K : Type} [Field L] [Field K] (O : ValuationSubring L) (f : K →+* L) (z : K) :
    (O.comap f).valuation z = 1 ↔ O.valuation (f z) = 1 := by
  rw [valuation_eq_one_iff_unit_in_subring, valuation_eq_one_iff_unit_in_subring, ValuationSubring.mem_comap, ValuationSubring.mem_comap,
    map_inv₀, map_ne_zero f]

open IntermediateField.algebraAdjoinAdjoin in
theorem pair_is_transcendence_basis {K : Type} [Field K] [CharZero K] (P : integral_data K) :
    IsTranscendenceBasis ℚ ![P.x, P.y] := by
  have hr : Set.range ![P.x, P.y] = {P.x, P.y} := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> rintro (rfl | rfl) <;> simp
  have : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range ![P.x, P.y])) K :=
    ⟨fun z => hr ▸ P.instance_construction_discriminant_height_main z⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range ![P.x, P.y])) K :=
    Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin ℚ (Set.range ![P.x, P.y])) K
  exact isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨P.independent, this⟩

section Cone
variable {K : Type} [Field K] [CharZero K]

theorem variable_not_in_ideal_algebraic_independence_and_ring_homomorphisms (a : Fin 4 → K) (h0 : a 0 = 1) :
    (X 0 : MvPolynomial (Fin ((span_set a h0).M + 1)) ℚ) ∉ (span_set a h0).ideal := fun h => by
  change eval_to_univariate_ring_hom a (X 0) = 0 at h
  rw [eval_ring_hom_eq_aeval, aeval_X, h0, C_1, one_mul] at h
  exact X_ne_zero 0 h

theorem eval_zero_implies_aeval_zero_algebraic_independence_and_ring_homomorphisms (a : Fin 4 → K) (R : MvPolynomial (Fin 4) ℚ) (h : eval_to_univariate_ring_hom a R = 0) : aeval a R = 0 := by
  have := congrArg ((aeval fun _ => (1 : K) : MvPolynomial (Fin 1) K →ₐ[K] K).restrictScalars ℚ) h
  rw [map_zero, eval_ring_hom_eq_aeval, comp_aeval_apply] at this
  simpa using this

theorem aeval_cons_composition {A : Type} [CommRing A] [Algebra ℚ A] (u : Fin 3 → A) (R : MvPolynomial (Fin 4) ℚ) :
    aeval u (aeval (Fin.cons 1 X : Fin 4 → MvPolynomial (Fin 3) ℚ) R) = aeval (Fin.cons 1 u : Fin 4 → A) R := by
  rw [comp_aeval_apply]
  congr 2
  funext i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp

theorem evaluation_of_constructed_element_algebraic_independence_and_ring_homomorphisms (a : Fin 4 → K) (h0 : a 0 = 1) (hb : (X 0 : MvPolynomial (Fin ((span_set a h0).M + 1)) ℚ) ∉
    (span_set a h0).ideal) (o : Option (Fin 4)) : subring_to_K_ring_hom a h0 (ratio_map (span_set a h0) (1 : ℚ) hb o) = o.elim 1 a := by
  cases o with
  | none => exact (congrArg (subring_to_K_ring_hom a h0) (map_one _)).trans (map_one _)
  | some i => exact (hom_sends_quotients_to_ratios a h0 i 0 _).trans (by rw [h0, div_one]; rfl)

theorem bijective_adjoin_fin4 (a : Fin 4 → K) (h0 : a 0 = 1) (hK : IntermediateField.adjoin ℚ {a 1, a 2, a 3} = ⊤) :
    Function.Bijective (subring_to_K_ring_hom a h0) := by
  refine ⟨(subring_to_K_ring_hom a h0).injective, fun k => ?_⟩
  have hb := variable_not_in_ideal_algebraic_independence_and_ring_homomorphisms a h0
  have hle : IntermediateField.adjoin ℚ {a 1, a 2, a 3} ≤ (subring_to_K_ring_hom a h0).toRatAlgHom.fieldRange := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (rfl | rfl | rfl)
    exacts [AlgHom.mem_fieldRange.2 ⟨_, evaluation_of_constructed_element_algebraic_independence_and_ring_homomorphisms a h0 hb (some 1)⟩,
      AlgHom.mem_fieldRange.2 ⟨_, evaluation_of_constructed_element_algebraic_independence_and_ring_homomorphisms a h0 hb (some 2)⟩,
      AlgHom.mem_fieldRange.2 ⟨_, evaluation_of_constructed_element_algebraic_independence_and_ring_homomorphisms a h0 hb (some 3)⟩]
  have hk : k ∈ IntermediateField.adjoin ℚ {a 1, a 2, a 3} := hK ▸ IntermediateField.mem_top
  obtain ⟨z, hz⟩ := AlgHom.mem_fieldRange.1 (hle hk)
  exact ⟨z, hz⟩

end Cone

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation.algebraic_independence_and_ring_homomorphisms
