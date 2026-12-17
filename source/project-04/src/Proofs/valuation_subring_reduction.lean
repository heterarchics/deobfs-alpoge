import Mathlib
import Proofs.prime_not_divides_prod

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial E291425
noncomputable section

def ideal_span_over_valuation_subring (V : ValuationSubring dual_algebraic_closure_Q) {σ : Type} (I : Ideal (MvPolynomial σ dual_algebraic_closure_Q)) : Ideal (MvPolynomial σ (residue_field_of_valuation_subring_reduction_valuation_roth V)) :=
  Ideal.span (reduce_polynomial V '' {P | P ∈ I ∧ ∀ m, P.coeff m ∈ V})

structure noetherian_condition_structure {k : Type} [Field k] (n M d : ℕ) (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) k))
    (F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) k) : Prop where
  map_field_element : ∀ i, (F (Sum.inl i)).IsHomogeneous d
  algebraic_over_adjoin_valuation : ∀ j : Fin M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin n) k), (∀ l, (a l).IsHomogeneous l) ∧
    (X (Sum.inr j : Fin n ⊕ Fin M) : MvPolynomial (Fin n ⊕ Fin M) k) ^ e +
      ∑ l ∈ Finset.range e, rename (Sum.inl : Fin n → Fin n ⊕ Fin M) (a (e - l)) * X (Sum.inr j : Fin n ⊕ Fin M) ^ l ∈ I
  null : ∃ N : ℕ, d ≤ N ∧ ∀ i : Fin n, ∃ c : Fin n → MvPolynomial (Fin n ⊕ Fin M) k,
    (∀ j, (c j).IsHomogeneous (N - d)) ∧
    (X (Sum.inl i : Fin n ⊕ Fin M) : MvPolynomial (Fin n ⊕ Fin M) k) ^ N - ∑ j, c j * F (Sum.inl j) ∈ I

theorem integral_element_in_every_valuation_subring_reduction_valuation_roth (V : ValuationSubring dual_algebraic_closure_Q) {x : dual_algebraic_closure_Q} (hx : IsIntegral ℤ x) :
    x ∈ V := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := V))
  rw [← hy]
  exact y.2

theorem unit_in_valuation_subring_coprime_to_p {p : ℕ} (hp : p.Prime) (V : ValuationSubring dual_algebraic_closure_Q)
    (hV : V.valuation (p : dual_algebraic_closure_Q) < 1) {n : ℕ} (hn : ¬ p ∣ n) : IsUnit (n : V) := by
  have hcop : IsCoprime (p : V) (n : V) := by
    have h := (Nat.isCoprime_iff_coprime.mpr
      ((Nat.coprime_or_dvd_of_prime hp n).resolve_right hn)).map (Int.castRingHom V)
    simpa using h
  by_contra hu
  obtain ⟨a, b, hab⟩ := hcop
  have pm_intertwining_2 : (p : V) ∈ IsLocalRing.maximalIdeal V :=
    (V.valuation_lt_one_iff _).mpr (by simpa using hV)
  have hnm : (n : V) ∈ IsLocalRing.maximalIdeal V := (IsLocalRing.mem_maximalIdeal _).mpr hu
  have h1 : (1 : V) ∈ IsLocalRing.maximalIdeal V := by
    rw [← hab]
    exact add_mem (Ideal.mul_mem_left _ _ pm_intertwining_2) (Ideal.mul_mem_left _ _ hnm)
  exact (IsLocalRing.mem_maximalIdeal _).mp h1 isUnit_one

theorem integral_smul_membership {p m : ℕ} (hp : p.Prime) (V : ValuationSubring dual_algebraic_closure_Q)
    (hV : V.valuation (p : dual_algebraic_closure_Q) < 1) (hm : ¬ p ∣ m) {x : dual_algebraic_closure_Q} (hx : IsIntegral ℤ ((m : ℤ) • x)) :
    x ∈ V := by
  obtain ⟨u, hu⟩ := unit_in_valuation_subring_coprime_to_p hp V hV hm
  have hinv : ((↑u⁻¹ : V) : dual_algebraic_closure_Q) * (m : dual_algebraic_closure_Q) = 1 := by
    have h := congrArg (fun z : V => (z : dual_algebraic_closure_Q)) u.inv_mul
    rw [hu] at h
    simpa using h
  have hx' : x = ((↑u⁻¹ : V) : dual_algebraic_closure_Q) * ((m : ℤ) • x) := by
    rw [zsmul_eq_mul, Int.cast_natCast, ← mul_assoc, hinv, one_mul]
  rw [hx']
  exact V.mul_mem _ _ (↑u⁻¹ : V).2 (integral_element_in_every_valuation_subring_reduction_valuation_roth V hx)

theorem uniform_denominator_existence_reduction_valuation_roth {σ ι : Type} [Finite ι] (F : ι → MvPolynomial σ dual_algebraic_closure_Q) : ∃ m : ℕ, 0 < m ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ m →
    ∀ V : ValuationSubring dual_algebraic_closure_Q, V.valuation (p : dual_algebraic_closure_Q) < 1 → ∀ i m', (F i).coeff m' ∈ V := by
  classical
  have := Fintype.ofFinite ι
  have : Algebra.IsAlgebraic ℤ dual_algebraic_closure_Q :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ)).mpr inferInstance
  obtain ⟨y, hy0, hy⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ
    (Finset.univ.biUnion fun i => (F i).support.image (F i).coeff)
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy0, fun p hp pm_intertwining_2 V hV i m' => ?_⟩
  by_cases hm : m' ∈ (F i).support
  · apply integral_smul_membership hp V hV pm_intertwining_2
    have hint := hy _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩)
    rcases Int.natAbs_eq y with h | h
    · rw [← h]
      exact hint
    · have h' : (y.natAbs : ℤ) = -y := by omega
      rw [h', neg_smul]
      exact hint.neg
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    exact V.zero_mem

theorem reduce_coeff_eq_val_reduce_coeff {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial σ dual_algebraic_closure_Q) (e : σ →₀ ℕ) :
    (reduce_polynomial V P).coeff e = reduce_coeff V (P.coeff e) := by
  classical
  rw [reduce_polynomial, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h]
    simp only [reduce_coeff, V.zero_mem, ↓reduceDIte]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem reduce_map_subtype_eq_map_residue_reduction_valuation_roth_3 {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (Q : MvPolynomial σ V) :
    reduce_polynomial V (map V.subtype Q) = map (IsLocalRing.residue V) Q := by
  ext e
  rw [reduce_coeff_eq_val_reduce_coeff, coeff_map, coeff_map]
  have h : V.subtype (Q.coeff e) ∈ V := (Q.coeff e).2
  simp only [reduce_coeff, h, ↓reduceDIte]
  rfl

theorem coeff_in_V_implies_lift {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (P : MvPolynomial σ dual_algebraic_closure_Q)
    (hP : ∀ e, P.coeff e ∈ V) : ∃ Q : MvPolynomial σ V, map V.subtype Q = P := by
  classical
  refine ⟨∑ e ∈ P.support, monomial e ⟨P.coeff e, hP e⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact (support_sum_monomial_coeff P)

theorem reduce_ideal_le_comap_map {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q) (I : Ideal (MvPolynomial σ dual_algebraic_closure_Q)) :
    ideal_span_over_valuation_subring V I ≤ (I.comap (map V.subtype)).map (map (IsLocalRing.residue V)) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨P, ⟨local_hyp_2, hPc⟩, rfl⟩
  obtain ⟨Q, rfl⟩ := coeff_in_V_implies_lift V P hPc
  rw [reduce_map_subtype_eq_map_residue_reduction_valuation_roth_3]
  exact Ideal.mem_map_of_mem _ local_hyp_2

theorem integral_extension_triviality (V : ValuationSubring dual_algebraic_closure_Q) {n M : ℕ} (J : Ideal (MvPolynomial (Fin n ⊕ Fin M) V))
    (hind : ∀ a : MvPolynomial (Fin n) V, rename Sum.inl a ∈ J → a = 0)
    (hint : ((Ideal.Quotient.mk J).comp
      (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom).IsIntegral)
    (P : MvPolynomial (Fin n) (residue_field_of_valuation_subring_reduction_valuation_roth V))
    (hP : rename Sum.inl P ∈ J.map (map (IsLocalRing.residue V))) : P = 0 := by
  set f := (Ideal.Quotient.mk J).comp
    (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom with hf
  let _ : Algebra (MvPolynomial (Fin n) V) (MvPolynomial (Fin n ⊕ Fin M) V ⧸ J) := f.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin n) V) (MvPolynomial (Fin n ⊕ Fin M) V ⧸ J) := ⟨hint⟩
  obtain ⟨valuation_ring_structure, rfl⟩ := MvPolynomial.map_surjective _ IsLocalRing.residue_surjective P
  set 𝔭 := RingHom.ker (map (IsLocalRing.residue V) : MvPolynomial (Fin n) V →+* MvPolynomial (Fin n) (residue_field_of_valuation_subring_reduction_valuation_roth V))
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  have hbot : (⊥ : Ideal (MvPolynomial (Fin n ⊕ Fin M) V ⧸ J)).under (MvPolynomial (Fin n) V) ≤ 𝔭 := by
    intro a ha
    have h0 : f a = 0 := ha
    have : a = 0 := hind a (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    simp [this]
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔭 ⊥ hbot
  have hQ' : ∀ a, a ∈ 𝔭 ↔ f a ∈ Q := fun a => by
    rw [← hQP]
    rfl
  rw [← map_rename, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _
    (MvPolynomial.map_surjective _ IsLocalRing.residue_surjective), ← RingHom.ker_eq_comap_bot,
    Submodule.mem_sup] at hP
  obtain ⟨a, ha, b, hb, hab⟩ := hP
  rw [ker_map] at hb
  have h_b_ne_zero_2 : Ideal.Quotient.mk J b ∈ Q := by
    have hle : Ideal.map (C : V →+* MvPolynomial (Fin n ⊕ Fin M) V) (RingHom.ker (IsLocalRing.residue V)) ≤
        Q.comap (Ideal.Quotient.mk J) := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      have hC : f (C r) ∈ Q := (hQ' (C r)).1 (by simpa [𝔭, RingHom.mem_ker] using hr)
      simpa [hf] using hC
    exact hle hb
  have h_bound_42 : f valuation_ring_structure ∈ Q := by
    have : f valuation_ring_structure = Ideal.Quotient.mk J b := by
      rw [hf, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← hab, map_add,
        Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
    rw [this]
    exact h_b_ne_zero_2
  exact (hQ' valuation_ring_structure).2 h_bound_42

theorem monic_weierstrass_triviality (V : ValuationSubring dual_algebraic_closure_Q) {n M : ℕ} (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) dual_algebraic_closure_Q))
    (hind : ∀ P : MvPolynomial (Fin n) dual_algebraic_closure_Q, rename Sum.inl P ∈ I → P = 0)
    (χ : Fin M → Polynomial (MvPolynomial (Fin n) dual_algebraic_closure_Q)) (h_nat_degree_bound_2 : ∀ j, (χ j).Monic)
    (hχ : ∀ j, (χ j).eval₂ (rename Sum.inl : _ →ₐ[dual_algebraic_closure_Q] MvPolynomial (Fin n ⊕ Fin M) dual_algebraic_closure_Q).toRingHom
      (X (Sum.inr j)) ∈ I)
    (hc : ∀ j i e, ((χ j).coeff i).coeff e ∈ V)
    (P : MvPolynomial (Fin n) (residue_field_of_valuation_subring_reduction_valuation_roth V)) (hP : rename Sum.inl P ∈ ideal_span_over_valuation_subring V I) : P = 0 := by
  set J : Ideal (MvPolynomial (Fin n ⊕ Fin M) V) := I.comap (map V.subtype)
  have hcomm : (map V.subtype : MvPolynomial (Fin n ⊕ Fin M) V →+* _).comp
      (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom =
      (rename Sum.inl : MvPolynomial (Fin n) dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] MvPolynomial (Fin n ⊕ Fin M) dual_algebraic_closure_Q).toRingHom.comp
        (map V.subtype) := by
    apply MvPolynomial.ringHom_ext <;> intros <;> simp
  have hlift : ∀ j, ∃ ψ : Polynomial (MvPolynomial (Fin n) V), ψ.Monic ∧
      ψ.eval₂ (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom
        (X (Sum.inr j)) ∈ J := by
    intro j
    have hl : χ j ∈ Polynomial.lifts (map V.subtype : MvPolynomial (Fin n) V →+* _) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i
      obtain ⟨Q, hQ⟩ := coeff_in_V_implies_lift V ((χ j).coeff i) (hc j i)
      exact ⟨Q, hQ⟩
    obtain ⟨ψ, hψ, -, h_property_5⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (h_nat_degree_bound_2 j)
    refine ⟨ψ, h_property_5, ?_⟩
    change _ ∈ I
    rw [Polynomial.hom_eval₂, hcomm, ← Polynomial.eval₂_map, hψ, map_X]
    exact hχ j
  choose ψ h_property_5 hψ using hlift
  refine integral_extension_triviality V J ?_ ?_ P (reduce_ideal_le_comap_map V I hP)
  · intro a ha
    have h1 : rename Sum.inl (map V.subtype a) ∈ I := by
      have : map V.subtype (rename Sum.inl a) ∈ I := ha
      rwa [map_rename] at this
    have h2 := hind _ h1
    exact map_injective _ (Subtype.val_injective) (by simpa using h2)
  · intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction z using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk J (C a) = ((Ideal.Quotient.mk J).comp
          (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom) (C a) := by
        simp
      rw [this]
      exact RingHom.isIntegralElem_map _
    | add p q hp hq =>
      rw [map_add]
      exact RingHom.IsIntegralElem.add _ hp hq
    | mul_X p v hp =>
      rw [map_mul]
      refine RingHom.IsIntegralElem.mul _ hp ?_
      rcases v with i | j
      · have : Ideal.Quotient.mk J (X (Sum.inl i)) = ((Ideal.Quotient.mk J).comp
            (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom) (X i) := by
          simp
        rw [this]
        exact RingHom.isIntegralElem_map _
      · refine ⟨ψ j, h_property_5 j, ?_⟩
        rw [← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
        exact hψ j

theorem exists_good_prime_for_triviality (n M : ℕ) (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) dual_algebraic_closure_Q))
    (hind : ∀ P : MvPolynomial (Fin n) dual_algebraic_closure_Q, rename Sum.inl P ∈ I → P = 0)
    (hint : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin n) dual_algebraic_closure_Q), χ.Monic ∧
      χ.eval₂ (rename Sum.inl : _ →ₐ[dual_algebraic_closure_Q] MvPolynomial (Fin n ⊕ Fin M) dual_algebraic_closure_Q).toRingHom (X (Sum.inr j)) ∈ I) :
    ∃ m : ℕ, 0 < m ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ m → ∀ V : ValuationSubring dual_algebraic_closure_Q, V.valuation (p : dual_algebraic_closure_Q) < 1 →
      ∀ P : MvPolynomial (Fin n) (residue_field_of_valuation_subring_reduction_valuation_roth V), rename Sum.inl P ∈ ideal_span_over_valuation_subring V I → P = 0 := by
  choose χ h_nat_degree_bound_2 hχ using hint
  obtain ⟨m, hm, h_deg⟩ := uniform_denominator_existence_reduction_valuation_roth (ι := Σ j : Fin M, Fin ((χ j).natDegree + 1)) (σ := Fin n)
    (fun k => (χ k.1).coeff k.2)
  refine ⟨m, hm, fun p hp pm_intertwining_2 V hV P hP => monic_weierstrass_triviality V I hind χ h_nat_degree_bound_2 hχ ?_ P hP⟩
  intro j i e
  by_cases hi : i ≤ (χ j).natDegree
  · exact h_deg p hp pm_intertwining_2 V hV ⟨j, ⟨i, Nat.lt_succ_of_le hi⟩⟩ e
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
    simp

theorem reduce_map_subtype_eq_map_residue_general {ι : Type} (V : ValuationSubring dual_algebraic_closure_Q) (Q : MvPolynomial ι V) :
    reduce_polynomial V (map V.subtype Q) = map (IsLocalRing.residue V) Q := by
  classical
  ext m
  have hR : ∀ a : V, reduce_coeff V (V.subtype a) = IsLocalRing.residue V a := fun a => by
    unfold reduce_coeff
    split_ifs with h
    · rfl
    · exact absurd a.2 h
  rw [coeff_map, reduce_polynomial, coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial, coeff_map, hR]
    simp
  · intro b _ hb
    rw [coeff_monomial]
    simp [hb]
  · intro hm
    rw [mem_support_iff, not_not, coeff_map] at hm
    have h0 : Q.coeff m = 0 := V.subtype_injective (by rw [hm, map_zero])
    rw [coeff_monomial, coeff_map, hR, h0, map_zero]
    simp

theorem monic_poly_lift_over_V {σ : Type} (V : ValuationSubring dual_algebraic_closure_Q)
    (χ : Polynomial (MvPolynomial σ dual_algebraic_closure_Q)) (hχ : χ.Monic) (hc : ∀ k m, (χ.coeff k).coeff m ∈ V) :
    ∃ χ' : Polynomial (MvPolynomial σ V), χ'.map (map V.subtype) = χ ∧ χ'.Monic := by
  have hl : χ ∈ Polynomial.lifts (map V.subtype : MvPolynomial σ V →+* MvPolynomial σ dual_algebraic_closure_Q) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp ha
    exact ⟨⟨_, hc k m⟩, rfl⟩
  obtain ⟨q, hq, -, h_nat_degree_bound_2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hχ
  exact ⟨q, hq, h_nat_degree_bound_2⟩

theorem map_eval2_commute {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {σ τ : Type}
    (e : σ → τ) (χ : Polynomial (MvPolynomial σ R)) (x : MvPolynomial τ R) :
    map f (χ.eval₂ (rename e : MvPolynomial σ R →ₐ[R] MvPolynomial τ R).toRingHom x) =
      (χ.map (map f)).eval₂ (rename e : MvPolynomial σ S →ₐ[S] MvPolynomial τ S).toRingHom (map f x) := by
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  apply ringHom_ext
  · intro r
    simp
  · intro i
    simp

theorem exists_good_prime_for_monic_lift (n M : ℕ) (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) dual_algebraic_closure_Q))
    (hint : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin n) dual_algebraic_closure_Q), χ.Monic ∧
      χ.eval₂ (rename Sum.inl : _ →ₐ[dual_algebraic_closure_Q] MvPolynomial (Fin n ⊕ Fin M) dual_algebraic_closure_Q).toRingHom (X (Sum.inr j)) ∈ I) :
    ∃ m : ℕ, 0 < m ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ m → ∀ V : ValuationSubring dual_algebraic_closure_Q, V.valuation (p : dual_algebraic_closure_Q) < 1 →
      ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin n) (residue_field_of_valuation_subring_reduction_valuation_roth V)), χ.Monic ∧
        χ.eval₂ (rename Sum.inl : _ →ₐ[residue_field_of_valuation_subring_reduction_valuation_roth V] MvPolynomial (Fin n ⊕ Fin M) (residue_field_of_valuation_subring_reduction_valuation_roth V)).toRingHom (X (Sum.inr j)) ∈ ideal_span_over_valuation_subring V I := by
  choose χ h_nat_degree_bound_2 hmem using hint
  obtain ⟨m, hm, cone_satisfaction⟩ := uniform_denominator_existence_reduction_valuation_roth (σ := Fin n) (ι := Σ j : Fin M, Fin ((χ j).natDegree + 1))
    (fun q => (χ q.1).coeff q.2)
  refine ⟨m, hm, fun p hp pm_intertwining_2 V hV j => ?_⟩
  have hc : ∀ k m', ((χ j).coeff k).coeff m' ∈ V := by
    intro k m'
    by_cases hk : k ≤ (χ j).natDegree
    · exact cone_satisfaction p hp pm_intertwining_2 V hV ⟨j, ⟨k, Nat.lt_succ_of_le hk⟩⟩ m'
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
      simp
  obtain ⟨χ', hχ', monic_preserved⟩ := monic_poly_lift_over_V V (χ j) (h_nat_degree_bound_2 j) hc
  refine ⟨χ'.map (map (IsLocalRing.residue V)), monic_preserved.map _, ?_⟩
  set Q := χ'.eval₂ (rename Sum.inl : MvPolynomial (Fin n) V →ₐ[V] MvPolynomial (Fin n ⊕ Fin M) V).toRingHom
    (X (Sum.inr j)) with hQ
  have bound_monotone_exponent : map V.subtype Q =
      (χ j).eval₂ (rename Sum.inl : _ →ₐ[dual_algebraic_closure_Q] MvPolynomial (Fin n ⊕ Fin M) dual_algebraic_closure_Q).toRingHom (X (Sum.inr j)) := by
    rw [hQ, map_eval2_commute, hχ', map_X]
  have h_equiv : map (IsLocalRing.residue V) Q =
      (χ'.map (map (IsLocalRing.residue V))).eval₂
        (rename Sum.inl : _ →ₐ[residue_field_of_valuation_subring_reduction_valuation_roth V] MvPolynomial (Fin n ⊕ Fin M) (residue_field_of_valuation_subring_reduction_valuation_roth V)).toRingHom (X (Sum.inr j)) := by
    rw [hQ, map_eval2_commute, map_X]
  rw [← h_equiv, ← reduce_map_subtype_eq_map_residue_general]
  refine Ideal.subset_span ⟨map V.subtype Q, ⟨bound_monotone_exponent ▸ hmem j, fun m' => ?_⟩, rfl⟩
  rw [coeff_map]
  exact (Q.coeff m').2

theorem reduce_coeff_eq_val_reduce_coeff_v2 (V : ValuationSubring dual_algebraic_closure_Q) {σ : Type} (P : MvPolynomial σ dual_algebraic_closure_Q) (m : σ →₀ ℕ) :
    (reduce_polynomial V P).coeff m = reduce_coeff V (P.coeff m) := by
  classical
  unfold reduce_polynomial
  rw [coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h]
    simp only [reduce_coeff, V.zero_mem, dite_true]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem reduce_map_subtype_eq_map_residue_v2 (V : ValuationSubring dual_algebraic_closure_Q) {σ : Type} (P : MvPolynomial σ V) :
    reduce_polynomial V (map V.subtype P) = map (IsLocalRing.residue V) P := by
  ext m
  rw [reduce_coeff_eq_val_reduce_coeff_v2, coeff_map, coeff_map, ValuationSubring.subtype_apply]
  simp [reduce_coeff]

theorem coeff_in_V_implies_lift_v2 (V : ValuationSubring dual_algebraic_closure_Q) {σ : Type} (P : MvPolynomial σ dual_algebraic_closure_Q)
    (hP : ∀ m, P.coeff m ∈ V) : ∃ P' : MvPolynomial σ V, map V.subtype P' = P := by
  have h : P ∈ Set.range (map V.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp ha
    exact ⟨⟨_, hP m⟩, rfl⟩
  exact h

theorem bind1_preserves_reduced_ideal (V : ValuationSubring dual_algebraic_closure_Q) {σ : Type} (I : Ideal (MvPolynomial σ dual_algebraic_closure_Q)) (F : σ → MvPolynomial σ dual_algebraic_closure_Q)
    (hc : ∀ i m, (F i).coeff m ∈ V) (hF : ∀ P ∈ I, bind₁ F P ∈ I) :
    ∀ P ∈ ideal_span_over_valuation_subring V I, bind₁ (fun i => reduce_polynomial V (F i)) P ∈ ideal_span_over_valuation_subring V I := by
  choose F' hF' using fun i => coeff_in_V_implies_lift_v2 V (F i) (hc i)
  have key : ideal_span_over_valuation_subring V I ≤ Ideal.comap (bind₁ fun i => reduce_polynomial V (F i)) (ideal_span_over_valuation_subring V I) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨Q, ⟨weighted_sum_def, one_minus_eps_commutes_with_ad⟩, rfl⟩
    obtain ⟨Q', rfl⟩ := coeff_in_V_implies_lift_v2 V Q one_minus_eps_commutes_with_ad
    have h_le_hi : F = fun i => map V.subtype (F' i) := funext fun i => (hF' i).symm
    have hmem := hF _ weighted_sum_def
    rw [h_le_hi, ← map_bind₁] at hmem
    have h1 : bind₁ (fun i => reduce_polynomial V (F i)) (reduce_polynomial V (map V.subtype Q')) =
        reduce_polynomial V (map V.subtype (bind₁ F' Q')) := by
      have hR : (fun i => reduce_polynomial V (F i)) = fun i => map (IsLocalRing.residue V) (F' i) :=
        funext fun i => by rw [← hF' i, reduce_map_subtype_eq_map_residue_v2]
      rw [reduce_map_subtype_eq_map_residue_v2, reduce_map_subtype_eq_map_residue_v2, map_bind₁, hR]
    rw [SetLike.mem_coe, Ideal.mem_comap, h1]
    refine Ideal.subset_span ⟨_, ⟨hmem, fun m => ?_⟩, rfl⟩
    rw [coeff_map, ValuationSubring.subtype_apply]
    exact ((bind₁ F' Q').coeff m).2
  intro P hP
  exact key hP

theorem valuation_bound_aeval_homogeneous {k σ Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (O : ValuationSubring Ω) (hO : Over k O) {m : ℕ} {P : MvPolynomial σ k} (hP : P.IsHomogeneous m)
    (z : σ → Ω) (B : O.ValueGroup) (hz : ∀ s, O.valuation (z s) ≤ B) :
    O.valuation (aeval z P) ≤ B ^ m := by
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Valuation.map_sum_le _ fun u hu => ?_
  have hc : O.valuation (algebraMap k Ω (P.coeff u)) ≤ 1 := (O.valuation_le_one_iff _).2 (hO _)
  have total_coeff_degree : ∑ s ∈ u.support, u s = m := by
    rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
    exact hP (mem_support_iff.1 hu)
  rw [map_mul, map_prod, ← total_coeff_degree, ← Finset.prod_pow_eq_pow_sum, ← one_mul (∏ s ∈ u.support, B ^ u s)]
  refine mul_le_mul' hc (Finset.prod_le_prod fun s _ => ?_)
  rw [map_pow]
  exact pow_le_pow_left' (hz s) _

theorem valuation_bound_from_polynomial_root_reduction_valuation_roth {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {x : Ω}
    {e : ℕ} (b : ℕ → Ω) (T : O.ValueGroup) (hb : ∀ l < e, O.valuation (b (e - l)) ≤ T ^ (e - l))
    (hx : x ^ e + ∑ l ∈ Finset.range e, b (e - l) * x ^ l = 0) : O.valuation x ≤ T := by
  by_contra h'
  have h := not_le.1 h'
  have hx0 : O.valuation x ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  have hsum : O.valuation (∑ l ∈ Finset.range e, b (e - l) * x ^ l) < O.valuation x ^ e := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hx0) fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    rw [map_mul, map_pow]
    calc O.valuation (b (e - l)) * O.valuation x ^ l ≤ T ^ (e - l) * O.valuation x ^ l :=
          by gcongr; exact hb l hl'
      _ < O.valuation x ^ (e - l) * O.valuation x ^ l :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h zero_le (Nat.sub_ne_zero_of_lt hl'))
            (pow_pos (zero_lt_iff.2 hx0) _)
      _ = O.valuation x ^ e := by rw [← pow_add, Nat.sub_add_cancel hl'.le]
  have hxe : x ^ e = -∑ l ∈ Finset.range e, b (e - l) * x ^ l := eq_neg_of_add_eq_zero_left hx
  rw [← Valuation.map_neg, ← hxe, map_pow] at hsum
  exact lt_irrefl _ hsum

theorem valuation_max_equality_under_conditions {k : Type} [Field k] (n M d : ℕ) (hd : 1 ≤ d) (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) k))
    (F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) k) (hC : noetherian_condition_structure n M d I F) :
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : Fin n ⊕ Fin M → Ω) (O : ValuationSubring Ω), Over k O →
      I ≤ witt_ideal k y → max 1 (value_group_of_family O fun i => aeval y (F (.inl i))) = max 1 (value_group_of_family O fun i => y (.inl i)) ^ d := by
  intro Ω _ _ y O hO hI
  set T := value_group_of_family O fun i => y (.inl i) with ht_def
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ P ∈ I, aeval y P = 0 := fun P hP => RingHom.mem_ker.1 (hI hP)
  have hleft : ∀ i, O.valuation (y (.inl i)) ≤ T := fun i =>
    Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ i)
  have cubic_diophantine_bound_for_helper_fn : ∀ s, O.valuation (y s) ≤ T := by
    rintro (i | j)
    · exact hleft i
    · obtain ⟨e, a, ha, hmem⟩ := hC.algebraic_over_adjoin_valuation j
      have h0 := house_zero_eq_zero_house_function_and_theta_polynomials _ hmem
      simp only [map_add, map_pow, map_sum, map_mul, aeval_X, aeval_rename] at h0
      exact valuation_bound_from_polynomial_root_reduction_valuation_roth O (fun l => aeval (y ∘ Sum.inl) (a l)) T
        (fun l _ => valuation_bound_aeval_homogeneous O hO (ha _) _ T hleft) h0
  have hF : ∀ i, O.valuation (aeval y (F (.inl i))) ≤ value_group_of_family O fun i => aeval y (F (.inl i)) := fun i =>
    Finset.le_sup (f := fun i => O.valuation (aeval y (F (.inl i)))) (Finset.mem_univ i)
  apply le_antisymm
  · refine max_le (one_le_pow_of_one_le' (le_max_left _ _) d) ?_
    refine le_trans (Finset.sup_le fun i _ => ?_) (pow_le_pow_left' (le_max_right 1 T) d)
    exact valuation_bound_aeval_homogeneous O hO (hC.map_field_element _) y T cubic_diophantine_bound_for_helper_fn
  · rcases le_or_gt T 1 with hT | hT
    · rw [max_eq_left hT, one_pow]
      exact le_max_left _ _
    rw [max_eq_right hT.le]
    refine le_trans ?_ (le_max_right _ _)
    obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), T = O.valuation (y (.inl i)) := by
      rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with he | kernel_nonzero
      · rw [ht_def, value_group_of_family, he, Finset.sup_empty] at hT
        exact absurd hT not_lt_bot
      · exact Finset.exists_mem_eq_sup _ kernel_nonzero _
    obtain ⟨N, term_rhlwzk, hN⟩ := hC.null
    obtain ⟨c, hc, hmem⟩ := hN i
    have h0 := house_zero_eq_zero_house_function_and_theta_polynomials _ hmem
    simp only [map_sub, map_pow, map_sum, map_mul, aeval_X] at h0
    have hle : T ^ (N - d) * T ^ d ≤ T ^ (N - d) * value_group_of_family O fun i => aeval y (F (.inl i)) := by
      rw [← pow_add, Nat.sub_add_cancel term_rhlwzk, hi, ← map_pow, sub_eq_zero.1 h0, ← hi]
      refine Valuation.map_sum_le _ fun j _ => ?_
      rw [map_mul]
      exact mul_le_mul' (valuation_bound_aeval_homogeneous O hO (hc j) y T cubic_diophantine_bound_for_helper_fn) (hF j)
    exact le_of_mul_le_mul_left hle (pow_pos (zero_lt_one.trans hT) _)

theorem homogeneous_component_product_reduction_valuation_roth {σ R : Type} [CommSemiring R] {P Q : MvPolynomial σ R}
    {d N : ℕ} (hQ : Q.IsHomogeneous d) (term_rhlwzk : d ≤ N) :
    homogeneousComponent N (P * Q) = homogeneousComponent (N - d) P * Q := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent P, Finset.sum_mul, map_sum]
  have key : ∀ m ∈ Finset.range (P.totalDegree + 1),
      homogeneousComponent N (homogeneousComponent m P * Q) =
        if m = N - d then homogeneousComponent m P * Q else 0 := by
    intro m _
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous m P).mul hQ)]
    split_ifs with h1 h2 h2 <;> first | rfl | omega
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    have h0 : homogeneousComponent (N - d) P = 0 := homogeneousComponent_eq_zero _ _ (by omega)
    rw [h0, zero_mul]

theorem aeval_homogeneous_scaling_reduction_valuation_roth_3 {σ R A : Type} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {P : MvPolynomial σ R} {m : ℕ} (hP : P.IsHomogeneous m) (c : A) (g : σ → A) :
    aeval (fun i => c * g i) P = c ^ m * aeval g P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : ∑ i ∈ u.support, u i = m := by
    have := hP (mem_support_iff.mp hu)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hu']
  ring

theorem integral_dependence_polynomial_existence (S : graded_system dual_algebraic_closure_Q) (j : Fin S.M) :
    ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) dual_algebraic_closure_Q), (∀ l, (a l).IsHomogeneous l) ∧
      (X (Sum.inr j : Fin S.n ⊕ Fin S.M) : MvPolynomial (Fin S.n ⊕ Fin S.M) dual_algebraic_closure_Q) ^ e +
        ∑ l ∈ Finset.range e, rename (Sum.inl : Fin S.n → Fin S.n ⊕ Fin S.M) (a (e - l)) *
          X (Sum.inr j : Fin S.n ⊕ Fin S.M) ^ l ∈ S.I := by
  obtain ⟨χ, hχ, hI⟩ := S.integral j
  refine ⟨χ.natDegree, fun m => homogeneousComponent m (χ.coeff (χ.natDegree - m)),
    fun l => homogeneousComponent_isHomogeneous _ _, ?_⟩
  have h := S.hom _ hI χ.natDegree
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hχ.coeff_natDegree, map_one, one_mul,
    map_add, map_sum, homogeneousComponent_eq_self (isHomogeneous_X_pow _ _), add_comm] at h
  convert h using 2
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [homogeneous_component_product_reduction_valuation_roth (isHomogeneous_X_pow _ _) hl.le]
  dsimp only
  rw [Nat.sub_sub_self hl.le]
  simp [rename_homogeneousComponent]

theorem first_block_vanishes (S : graded_system dual_algebraic_closure_Q) (y : Fin S.n ⊕ Fin S.M → dual_algebraic_closure_Q)
    (hy : ∀ P ∈ S.I, aeval y P = 0) (hF : ∀ j, aeval y (S.F (Sum.inl j)) = 0) (i : Fin S.n) :
    y (Sum.inl i) = 0 := by
  classical
  by_contra ht
  let O : ValuationSubring (RatFunc dual_algebraic_closure_Q) := (RatFunc.inftyValuation dual_algebraic_closure_Q).valuationSubring
  have hC : Over dual_algebraic_closure_Q O := by
    intro c
    rw [Valuation.mem_valuationSubring_iff, RatFunc.algebraMap_eq_C]
    by_cases hc : c = 0
    · simp [hc]
    · rw [RatFunc.inftyValuation.C _ hc]
  have hX : (RatFunc.X : RatFunc dual_algebraic_closure_Q) ∉ O := by
    rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation.X, not_le]
    simp
  let z : Fin S.n ⊕ Fin S.M → RatFunc dual_algebraic_closure_Q :=
    fun a => RatFunc.X * algebraMap dual_algebraic_closure_Q (RatFunc dual_algebraic_closure_Q) (y a)
  have hz : ∀ (P : MvPolynomial (Fin S.n ⊕ Fin S.M) dual_algebraic_closure_Q) (m : ℕ), P.IsHomogeneous m →
      aeval y P = 0 → aeval z P = 0 := by
    intro P m hP h0
    rw [aeval_homogeneous_scaling_reduction_valuation_roth_3 hP]
    have h1 : aeval (fun a => algebraMap dual_algebraic_closure_Q (RatFunc dual_algebraic_closure_Q) (y a)) P =
        algebraMap dual_algebraic_closure_Q (RatFunc dual_algebraic_closure_Q) (aeval y P) := aeval_algebraMap_apply (RatFunc dual_algebraic_closure_Q) y P
    rw [h1, h0, map_zero, mul_zero]
  have h_ideal_leq : S.I ≤ witt_ideal dual_algebraic_closure_Q z := by
    intro P hP
    show aeval z P = 0
    rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun m _ =>
      hz _ m (homogeneousComponent_isHomogeneous m P) (hy _ (S.hom P hP m))
  have h_normalized_ratio : ∀ j, aeval z (S.F (Sum.inl j)) = 0 := fun j => hz _ _ (S.map_field_element _) (hF j)
  have degree_bound_eq_3 := S.pole (RatFunc dual_algebraic_closure_Q) z O hC h_ideal_leq
  have hleft : max 1 (value_group_of_family O fun j => aeval z (S.F (Sum.inl j))) = 1 := by
    refine max_eq_left (Finset.sup_le fun j _ => ?_)
    dsimp only
    rw [h_normalized_ratio j, map_zero]
    exact zero_le
  have hlt : 1 < O.valuation (z (Sum.inl i)) := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]
    intro hmem
    apply hX
    have hinv : algebraMap dual_algebraic_closure_Q (RatFunc dual_algebraic_closure_Q) (y (Sum.inl i))⁻¹ ∈ O := hC _
    convert O.mul_mem _ _ hmem hinv using 1
    simp only [z, mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, mul_one]
  have hgt : 1 < max 1 (value_group_of_family O fun j => z (Sum.inl j)) :=
    lt_max_of_lt_right (lt_of_lt_of_le hlt
      (Finset.le_sup (f := fun j => O.valuation (z (Sum.inl j))) (Finset.mem_univ i)))
  rw [hleft] at degree_bound_eq_3
  exact (one_lt_pow₀ hgt (by have := S.two_le; omega)).ne degree_bound_eq_3

theorem first_block_variable_power_in_ideal_plus_span (S : graded_system dual_algebraic_closure_Q) (i : Fin S.n) : ∃ N : ℕ,
    (X (Sum.inl i) : MvPolynomial (Fin S.n ⊕ Fin S.M) dual_algebraic_closure_Q) ^ N ∈
      S.I ⊔ Ideal.span (Set.range fun j => S.F (Sum.inl j)) := by
  have h : (X (Sum.inl i) : MvPolynomial (Fin S.n ⊕ Fin S.M) dual_algebraic_closure_Q) ∈
      (S.I ⊔ Ideal.span (Set.range fun j => S.F (Sum.inl j))).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := dual_algebraic_closure_Q), mem_vanishingIdeal_iff]
    intro y hy
    rw [mem_zeroLocus_iff] at hy
    rw [aeval_X]
    refine first_block_vanishes S y (fun P hP => ?_) (fun j => ?_) i
    · exact hy P (Ideal.mem_sup_left hP)
    · exact hy _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
  exact h

theorem structure_instance_hC (S : graded_system dual_algebraic_closure_Q) : noetherian_condition_structure S.n S.M S.d S.I S.F where
  map_field_element _ := S.map_field_element _
  algebraic_over_adjoin_valuation j := integral_dependence_polynomial_existence S j
  null := by
    choose N hN using first_block_variable_power_in_ideal_plus_span S
    refine ⟨S.d + ∑ i, N i, Nat.le_add_right _ _, fun i => ?_⟩
    have hle : N i ≤ S.d + ∑ i, N i :=
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        (Nat.le_add_left _ _)
    have hmem : (X (Sum.inl i) : MvPolynomial (Fin S.n ⊕ Fin S.M) dual_algebraic_closure_Q) ^ (S.d + ∑ i, N i) ∈
        S.I ⊔ Ideal.span (Set.range fun j => S.F (Sum.inl j)) := by
      rw [← Nat.sub_add_cancel hle, pow_add]
      exact Ideal.mul_mem_left _ _ (hN i)
    obtain ⟨h, hh, g, hg, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨b, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hg
    refine ⟨fun j => homogeneousComponent (S.d + ∑ i, N i - S.d) (b j),
      fun j => homogeneousComponent_isHomogeneous _ _, ?_⟩
    have hcomp := congrArg (homogeneousComponent (S.d + ∑ i, N i)) hsum
    rw [map_add, map_sum, homogeneousComponent_eq_self (isHomogeneous_X_pow _ _)] at hcomp
    simp only [homogeneous_component_product_reduction_valuation_roth (S.map_field_element _) (Nat.le_add_right _ _)] at hcomp
    rw [← hcomp, add_sub_cancel_right]
    exact S.hom h hh _

theorem algebra_map_eq_residue (V : ValuationSubring dual_algebraic_closure_Q) (x : V) :
    reduce_coeff V (algebraMap V dual_algebraic_closure_Q x) = IsLocalRing.residue V x := by
  simp [reduce_coeff]

theorem reduce_coeff_eq_residue_coeff (V : ValuationSubring dual_algebraic_closure_Q) {ι : Type} (P : MvPolynomial ι dual_algebraic_closure_Q)
    (m : ι →₀ ℕ) : (reduce_polynomial V P).coeff m = reduce_coeff V (P.coeff m) := by
  classical
  by_cases h : m ∈ P.support
  · simp [reduce_polynomial, coeff_monomial, h]
  · have h0 : P.coeff m = 0 := notMem_support_iff.mp h
    have hz : reduce_coeff V 0 = 0 := by
      simpa using algebra_map_eq_residue V 0
    simp [reduce_polynomial, coeff_monomial, h, h0, hz]

theorem reduce_preserves_homogeneity (V : ValuationSubring dual_algebraic_closure_Q) {ι : Type} {P : MvPolynomial ι dual_algebraic_closure_Q}
    {k : ℕ} (h : P.IsHomogeneous k) : (reduce_polynomial V P).IsHomogeneous k := by
  intro m hm
  apply h
  intro h0
  apply hm
  rw [reduce_coeff_eq_residue_coeff, h0]
  simpa using algebra_map_eq_residue V 0

theorem reduce_map_algebra_map_eq_map_residue (V : ValuationSubring dual_algebraic_closure_Q) {ι : Type} (Q : MvPolynomial ι V) :
    reduce_polynomial V (map (algebraMap V dual_algebraic_closure_Q) Q) = map (IsLocalRing.residue V) Q := by
  ext m
  rw [reduce_coeff_eq_residue_coeff, coeff_map, coeff_map, algebra_map_eq_residue]

theorem lift_coefficients_to_subring (V : ValuationSubring dual_algebraic_closure_Q) {ι : Type} (P : MvPolynomial ι dual_algebraic_closure_Q)
    (h : ∀ m, P.coeff m ∈ V) : ∃ Q : MvPolynomial ι V, map (algebraMap V dual_algebraic_closure_Q) Q = P := by
  have hP : P ∈ Set.range (map (algebraMap V dual_algebraic_closure_Q)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hx
    exact ⟨⟨_, h m⟩, rfl⟩
  exact hP

theorem residue_map_ideal_membership (V : ValuationSubring dual_algebraic_closure_Q) {σ : Type} (I : Ideal (MvPolynomial σ dual_algebraic_closure_Q))
    (Q : MvPolynomial σ V) (h : map (algebraMap V dual_algebraic_closure_Q) Q ∈ I) : map (IsLocalRing.residue V) Q ∈ ideal_span_over_valuation_subring V I := by
  rw [← reduce_map_algebra_map_eq_map_residue]
  refine Ideal.subset_span ⟨_, ⟨h, fun m => ?_⟩, rfl⟩
  rw [coeff_map]
  exact (Q.coeff m).2

theorem hC_preserved_mod_p {n M d : ℕ} (I : Ideal (MvPolynomial (Fin n ⊕ Fin M) dual_algebraic_closure_Q))
    (F : Fin n ⊕ Fin M → MvPolynomial (Fin n ⊕ Fin M) dual_algebraic_closure_Q) (hC : noetherian_condition_structure n M d I F) : ∃ m : ℕ, 0 < m ∧
    ∀ p : ℕ, p.Prime → ¬ p ∣ m → ∀ V : ValuationSubring dual_algebraic_closure_Q, V.valuation (p : dual_algebraic_closure_Q) < 1 →
      noetherian_condition_structure n M d (ideal_span_over_valuation_subring V I) (fun i => reduce_polynomial V (F i)) := by
  classical
  obtain ⟨hF, hI, N, term_rhlwzk, hN⟩ := hC
  choose e a ha hae using hI
  choose c hc hce using hN
  obtain ⟨m₁, hm₁, h₁⟩ := uniform_denominator_existence_reduction_valuation_roth (Sum.elim F (fun x : Fin n × Fin n => c x.1 x.2))
  obtain ⟨m₂, hm₂, h₂⟩ := uniform_denominator_existence_reduction_valuation_roth (fun x : Σ j : Fin M, Fin (e j + 1) => a x.1 x.2)
  refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, fun p hp pm_intertwining_2 V hV => ?_⟩
  obtain ⟨hp₁, hp₂⟩ := prime_not_divides_product pm_intertwining_2
  have h_height_bound_19 : ∀ i m, (F i).coeff m ∈ V := fun i => h₁ p hp hp₁ V hV (Sum.inl i)
  have c_in_span : ∀ i k m, (c i k).coeff m ∈ V := fun i k => h₁ p hp hp₁ V hV (Sum.inr (i, k))
  have vars_subset_v : ∀ j l, l ≤ e j → ∀ m, (a j l).coeff m ∈ V := fun j l hl =>
    h₂ p hp hp₂ V hV ⟨j, ⟨l, Nat.lt_succ_of_le hl⟩⟩
  refine ⟨fun i => reduce_preserves_homogeneity V (hF i), fun j => ?_, ⟨N, term_rhlwzk, fun i => ?_⟩⟩
  · have hlift : ∀ l, ∃ Q : MvPolynomial (Fin n) V, l ≤ e j → map (algebraMap V dual_algebraic_closure_Q) Q = a j l := by
      intro l
      by_cases hl : l ≤ e j
      · obtain ⟨Q, hQ⟩ := lift_coefficients_to_subring V _ (vars_subset_v j l hl)
        exact ⟨Q, fun _ => hQ⟩
      · exact ⟨0, fun h => absurd h hl⟩
    choose A hA using hlift
    refine ⟨e j, fun l => reduce_polynomial V (a j l), fun l => reduce_preserves_homogeneity V (ha j l), ?_⟩
    have hmem := residue_map_ideal_membership V I
      (X (Sum.inr j) ^ e j + ∑ l ∈ Finset.range (e j), rename Sum.inl (A (e j - l)) * X (Sum.inr j) ^ l)
      (by
        simp only [map_add, map_sum, map_mul, map_pow, map_X, map_rename]
        convert hae j using 2
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hA _ (Nat.sub_le _ _)])
    simp only [map_add, map_sum, map_mul, map_pow, map_X, map_rename] at hmem
    rw [Finset.sum_congr rfl fun l _ => by rw [← reduce_map_algebra_map_eq_map_residue, hA (e j - l) (Nat.sub_le _ _)]]
      at hmem
    exact hmem
  · choose C hC' using fun k => lift_coefficients_to_subring V _ (c_in_span i k)
    choose G hG using fun k => lift_coefficients_to_subring V _ (h_height_bound_19 (Sum.inl k))
    refine ⟨fun k => reduce_polynomial V (c i k), fun k => reduce_preserves_homogeneity V (hc i k), ?_⟩
    have hmem := residue_map_ideal_membership V I (X (Sum.inl i) ^ N - ∑ k, C k * G k)
      (by
        simp only [map_sub, map_sum, map_mul, map_pow, map_X, hC', hG]
        exact hce i)
    simp only [map_sub, map_sum, map_mul, map_pow, map_X] at hmem
    rw [Finset.sum_congr rfl fun k _ => by rw [← reduce_map_algebra_map_eq_map_residue, ← reduce_map_algebra_map_eq_map_residue, hC', hG]]
      at hmem
    exact hmem
