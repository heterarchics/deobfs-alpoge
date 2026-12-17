module
public import Proofs.prime_height_bound_curve

@[expose] public section

namespace valuation_height_bounds_4.bivariate_poly_resultant

open PowerSeries

variable {K : Type} [Field K]

theorem pderiv_degreeOf_leq_degreeOf (i j : Fin 2) (P : MvPolynomial (Fin 2) K) :
    (MvPolynomial.pderiv j P).degreeOf i ≤ P.degreeOf i := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have h2 : m + Finsupp.single j 1 ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h
    exact hm (by rw [h, zero_mul])
  exact le_trans (by simp) (MvPolynomial.monomial_le_degreeOf i h2)

theorem irreducible_not_divides_pderiv [CharZero K] {A : MvPolynomial (Fin 2) K} (hA : Irreducible A)
    (h : 0 < A.degreeOf 1) : ¬ A ∣ MvPolynomial.pderiv 1 A := by
  have h_poly_coeff_nonneg : A ≠ 0 := hA.ne_zero
  obtain ⟨m, hm, hmn⟩ : ∃ m ∈ A.support, m 1 = A.degreeOf 1 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup A.support
      (MvPolynomial.support_nonempty.mpr h_poly_coeff_nonneg) (fun m => m 1)
    exact ⟨m, hm, he.symm⟩
  have hle : Finsupp.single (1 : Fin 2) 1 ≤ m := by
    rw [Finsupp.single_le_iff]; omega
  have hD0 : MvPolynomial.pderiv 1 A ≠ 0 := by
    intro h0
    have hc := MvPolynomial.coeff_pderiv (i := (1 : Fin 2)) A (m - Finsupp.single 1 1)
    rw [h0, tsub_add_cancel_of_le hle] at hc
    simp only [MvPolynomial.mem_support_iff] at hm
    have h1 : (((m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 : ℕ) + 1 : K) ≠ 0 := by
      exact Nat.cast_add_one_ne_zero _
    exact (mul_ne_zero hm h1) (hc.symm.trans (by simp))
  have hlt : (MvPolynomial.pderiv 1 A).degreeOf 1 < A.degreeOf 1 := by
    rw [MvPolynomial.degreeOf_lt_iff h]
    intro m' hm'
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm'
    have h2 : m' + Finsupp.single 1 1 ∈ A.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h3
      exact hm' (by rw [h3, zero_mul])
    have := MvPolynomial.monomial_le_degreeOf 1 h2
    simp at this
    omega
  rintro ⟨C, hC⟩
  have valuation_compat_3 : C ≠ 0 := by rintro rfl; exact hD0 (by rw [hC, mul_zero])
  have := MvPolynomial.degreeOf_mul_eq (n := 1) h_poly_coeff_nonneg valuation_compat_3
  rw [← hC] at this
  omega

private noncomputable def mv_to_nested_poly_alg_hom : MvPolynomial (Fin 2) K →ₐ[K] Polynomial (Polynomial K) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private noncomputable def nested_to_mv_poly_ring_hom : Polynomial (Polynomial K) →+* MvPolynomial (Fin 2) K :=
  Polynomial.eval₂RingHom (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)).toRingHom
    (MvPolynomial.X 1)

private theorem nested_to_mv_roundtrip (P : MvPolynomial (Fin 2) K) :
    nested_to_mv_poly_ring_hom (mv_to_nested_poly_alg_hom P) = P := by
  have h : nested_to_mv_poly_ring_hom.comp (mv_to_nested_poly_alg_hom (K := K)).toRingHom = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [mv_to_nested_poly_alg_hom, nested_to_mv_poly_ring_hom]
    · fin_cases i <;> simp [mv_to_nested_poly_alg_hom, nested_to_mv_poly_ring_hom]
  exact RingHom.congr_fun h P

private theorem aeval_univariate_maps_to_C (q : Polynomial K) :
    mv_to_nested_poly_alg_hom (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) q) =
      Polynomial.C q := by
  induction q using Polynomial.induction_on with
  | C c => simp [mv_to_nested_poly_alg_hom]
  | add p q hp hq => simp [hp, hq]
  | monomial n c _ => simp [mv_to_nested_poly_alg_hom]

private theorem mv_to_nested_roundtrip (f : Polynomial (Polynomial K)) :
    mv_to_nested_poly_alg_hom (nested_to_mv_poly_ring_hom f) = f := by
  have h : (mv_to_nested_poly_alg_hom (K := K)).toRingHom.comp nested_to_mv_poly_ring_hom = RingHom.id _ := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simpa [nested_to_mv_poly_ring_hom] using aeval_univariate_maps_to_C a
    · simp [mv_to_nested_poly_alg_hom, nested_to_mv_poly_ring_hom]
  exact RingHom.congr_fun h f

private noncomputable def mv_poly_ring_equiv_nested : MvPolynomial (Fin 2) K ≃+* Polynomial (Polynomial K) :=
  RingEquiv.ofRingHom (mv_to_nested_poly_alg_hom (K := K)).toRingHom nested_to_mv_poly_ring_hom
    (RingHom.ext mv_to_nested_roundtrip) (RingHom.ext nested_to_mv_roundtrip)

private theorem aeval_univariate_degreeOf_one_zero (q : Polynomial K) :
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) q).degreeOf 1 = 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le _ _ _).trans
    (Finset.sup_le fun k _ => ?_))
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
  rw [MvPolynomial.degreeOf_X_pow_of_ne _ (show (1 : Fin 2) ≠ 0 by decide)]

private theorem nested_degree_bounds (P : MvPolynomial (Fin 2) K) :
    (mv_to_nested_poly_alg_hom P).natDegree ≤ P.degreeOf 1 ∧
      ∀ k, ((mv_to_nested_poly_alg_hom P).coeff k).natDegree ≤ P.degreeOf 0 := by
  have h_nat_degree_bound : ∀ s : Fin 2 →₀ ℕ, mv_to_nested_poly_alg_hom (MvPolynomial.monomial s (P.coeff s)) =
      Polynomial.C (Polynomial.C (P.coeff s) * Polynomial.X ^ s 0) * Polynomial.X ^ s 1 := by
    intro s
    simp [mv_to_nested_poly_alg_hom, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
      Polynomial.C_mul, mul_assoc]
  have e : mv_to_nested_poly_alg_hom P = ∑ v ∈ P.support, mv_to_nested_poly_alg_hom (MvPolynomial.monomial v (P.coeff v)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [e]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_, fun k => ?_⟩
  · rw [h_nat_degree_bound]
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (MvPolynomial.monomial_le_degreeOf 1 hs)
  · rw [Polynomial.finsetSum_coeff]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    rw [h_nat_degree_bound, Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (MvPolynomial.monomial_le_degreeOf 0 hs)
    · simp

private theorem resultant_degree_bound_bivariate_poly_resultant {f g : Polynomial (Polynomial K)} {a b : ℕ}
    (hf : ∀ i, (f.coeff i).natDegree ≤ a) (hg : ∀ i, (g.coeff i).natDegree ≤ b) (m n : ℕ) :
    (f.resultant g m n).natDegree ≤ m * b + n * a := by
  unfold Polynomial.resultant
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le (s := Finset.univ)
    (f := fun i => Polynomial.sylvester f g m n (σ i) i)).trans ?_
  calc ∑ i, (Polynomial.sylvester f g m n (σ i) i).natDegree
      ≤ ∑ i : Fin (m + n), Fin.addCases (fun _ => b) (fun _ => a) i :=
        Finset.sum_le_sum fun i _ => by
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
            split_ifs
            · exact hg _
            · simp
          · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
            split_ifs
            · exact hf _
            · simp
    _ = m * b + n * a := by simp [Fin.sum_univ_add]

private theorem irreducible_poly_coprime_in_fraction_ring {f g : Polynomial (Polynomial K)} (hf : Irreducible f)
    (rational_in_zmultiples_implies_zero : f.natDegree ≠ 0) (hg : g ≠ 0) (hfg : ¬ f ∣ g) :
    IsCoprime (f.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))))
      (g.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))) := by
  classical
  have hp := hf.isPrimitive rational_in_zmultiples_implies_zero
  have hirr := (hp.irreducible_iff_irreducible_map_fraction_map
    (K := FractionRing (Polynomial K))).mp hf
  refine (hirr.coprime_iff_not_dvd).mpr fun h => hfg ?_
  have hc : g.content ≠ 0 := by rwa [Ne, Polynomial.content_eq_zero_iff]
  have hunit : IsUnit (Polynomial.C (algebraMap (Polynomial K) (FractionRing (Polynomial K))
      g.content)) :=
    Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (by
      simpa using (IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))).ne hc))
  have h' : f.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))) ∣
      g.primPart.map (algebraMap (Polynomial K) (FractionRing (Polynomial K))) := by
    rw [g.eq_C_content_mul_primPart, Polynomial.map_mul, Polynomial.map_C] at h
    exact (hunit.dvd_mul_left).mp h
  rw [g.eq_C_content_mul_primPart]
  exact Dvd.dvd.mul_left (hp.dvd_of_fraction_map_dvd_fraction_map h') _

theorem bivariate_resultant_bound {A B : MvPolynomial (Fin 2) K} {a b : ℕ}
    (hA : Irreducible A) (hA1 : 0 < A.degreeOf 1) (hAB : ¬ A ∣ B) (ha : ∀ i, A.degreeOf i ≤ a)
    (hb : ∀ i, B.degreeOf i ≤ b) :
    ∃ R : Polynomial K, R ≠ 0 ∧ R.natDegree ≤ 2 * a * b ∧ ∃ U V : MvPolynomial (Fin 2) K,
      Polynomial.aeval (MvPolynomial.X 0) R = U * A + V * B := by
  set f := mv_to_nested_poly_alg_hom A with hf_def
  set g := mv_to_nested_poly_alg_hom B with g_def
  have h_good_sequence : nested_to_mv_poly_ring_hom f = A := nested_to_mv_roundtrip A
  have hBg : nested_to_mv_poly_ring_hom g = B := nested_to_mv_roundtrip B
  have hf : Irreducible f := by
    change Irreducible ((mv_poly_ring_equiv_nested (K := K)).toMulEquiv A)
    exact (MulEquiv.irreducible_iff _).mpr hA
  have rational_in_zmultiples_implies_zero : f.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at h_good_sequence
    rw [← h_good_sequence, nested_to_mv_poly_ring_hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] at hA1
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hA1
    rw [aeval_univariate_degreeOf_one_zero] at hA1
    exact lt_irrefl 0 hA1
  have hg0 : g ≠ 0 := by
    rintro h0
    exact hAB (by rw [← hBg, h0, map_zero]; exact dvd_zero A)
  have hfg : ¬ f ∣ g := fun h => hAB (by rw [← h_good_sequence, ← hBg]; exact map_dvd nested_to_mv_poly_ring_hom h)
  have hcop := irreducible_poly_coprime_in_fraction_ring hf rational_in_zmultiples_implies_zero hg0 hfg
  have hinj : Function.Injective (algebraMap (Polynomial K) (FractionRing (Polynomial K))) :=
    IsFractionRing.injective _ _
  have hR : f.resultant g ≠ 0 := by
    intro h0
    have h1 : (f.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))).resultant
        (g.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))) = 0 := by
      rw [← Polynomial.natDegree_map_eq_of_injective hinj f,
        ← Polynomial.natDegree_map_eq_of_injective hinj g] at h0
      rw [Polynomial.resultant_map_map, h0, map_zero]
    exact (Polynomial.resultant_eq_zero_iff.mp h1).2 hcop
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl
    (Or.inl rational_in_zmultiples_implies_zero)
  refine ⟨f.resultant g, hR, ?_, nested_to_mv_poly_ring_hom p, nested_to_mv_poly_ring_hom q, ?_⟩
  · have hfd := nested_degree_bounds A
    have hgd := nested_degree_bounds B
    refine (resultant_degree_bound_bivariate_poly_resultant (fun i => (hfd.2 i).trans (ha 0))
      (fun i => (hgd.2 i).trans (hb 0)) _ _).trans ?_
    have h1 : f.natDegree ≤ a := hfd.1.trans (ha 1)
    have h2 : g.natDegree ≤ b := hgd.1.trans (hb 1)
    calc f.natDegree * b + g.natDegree * a ≤ a * b + b * a := by gcongr
      _ = 2 * a * b := by ring
  · have := congrArg nested_to_mv_poly_ring_hom hpq
    rw [map_add, map_mul, map_mul, h_good_sequence, hBg, nested_to_mv_poly_ring_hom, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C] at this
    simpa [nested_to_mv_poly_ring_hom, mul_comm] using this.symm

private theorem aeval_comp_formal_series (j₀ : K) (R : Polynomial K) :
    Polynomial.aeval (C j₀ + X : K⟦X⟧) R =
      ((R.comp (Polynomial.C j₀ + Polynomial.X) : Polynomial K) : K⟦X⟧) := by
  rw [Polynomial.comp, ← Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.hom_eval₂]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_add, Polynomial.coe_C,
    Polynomial.coe_X, Polynomial.aeval_def]
  congr 1
  ext a
  simp

theorem power_series_X_divisibility_degree_bound (j₀ : K) {R : Polynomial K} (hR : R ≠ 0) {N : ℕ}
    (h : (X : K⟦X⟧) ^ N ∣ Polynomial.aeval (C j₀ + X) R) : N ≤ R.natDegree := by
  by_contra hN
  push Not at hN
  rw [aeval_comp_formal_series, PowerSeries.X_pow_dvd_iff] at h
  have total_coeff_degree : (R.comp (Polynomial.C j₀ + Polynomial.X)).natDegree = R.natDegree := by
    rw [Polynomial.natDegree_comp, add_comm, Polynomial.natDegree_X_add_C, mul_one]
  have hS : R.comp (Polynomial.C j₀ + Polynomial.X) = 0 := by
    ext n
    rcases lt_or_ge n N with hn | hn
    · simpa [Polynomial.coeff_coe] using h n hn
    · rw [Polynomial.coeff_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have h0 : (R.comp (Polynomial.C j₀ + Polynomial.X)).natDegree = 0 := by rw [hS]; simp
  rw [Polynomial.comp_eq_zero_iff] at hS
  rcases hS with hS | ⟨-, hS⟩
  · exact hR hS
  · have := congrArg Polynomial.natDegree hS
    rw [add_comm, Polynomial.natDegree_X_add_C, Polynomial.natDegree_C] at this
    exact one_ne_zero this

theorem power_series_X_factorization {f : K⟦X⟧} {n : ℕ} (h : ¬ (X : K⟦X⟧) ^ (n + 1) ∣ f) :
    ∃ k ≤ n, ∃ w : K⟦X⟧, IsUnit w ∧ f = X ^ k * w := by
  rw [PowerSeries.X_pow_dvd_iff] at h
  push Not at h
  classical
  have hex : ∃ m, coeff m f ≠ 0 := let ⟨m, _, hm⟩ := h; ⟨m, hm⟩
  have exists_orthogonal_nilpotent_element : ∀ m < Nat.find hex, coeff m f = 0 := fun m hm => by
    simpa using Nat.find_min hex hm
  obtain ⟨m, hmn, hm⟩ := h
  have hk : Nat.find hex ≤ n := (Nat.find_min' hex hm).trans (by omega)
  have hspec : coeff (Nat.find hex) f ≠ 0 := Nat.find_spec hex
  obtain ⟨w, hw⟩ := PowerSeries.X_pow_dvd_iff.mpr exists_orthogonal_nilpotent_element
  generalize Nat.find hex = k at hk hspec hw
  refine ⟨k, hk, w, ?_, hw⟩
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [hw, PowerSeries.coeff_X_pow_mul'] at hspec
  simp only [le_refl, ↓reduceIte, Nat.sub_self] at hspec
  exact isUnit_iff_ne_zero.mpr hspec

theorem mv_poly_degree_zero_in_var1_is_univariate {A : MvPolynomial (Fin 2) K} (h : A.degreeOf 1 = 0) :
    ∃ R : Polynomial K, R.natDegree ≤ A.degreeOf 0 ∧ A = Polynomial.aeval (MvPolynomial.X 0) R := by
  classical
  refine ⟨∑ m ∈ A.support, Polynomial.C (A.coeff m) * Polynomial.X ^ (m 0), ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    exact MvPolynomial.monomial_le_degreeOf 0 hm
  · conv_lhs => rw [MvPolynomial.as_sum A]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have h1 : m 1 = 0 := by
      have := MvPolynomial.monomial_le_degreeOf 1 hm
      omega
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, h1]
    simp [MvPolynomial.algebraMap_eq]

end valuation_height_bounds_4.bivariate_poly_resultant
