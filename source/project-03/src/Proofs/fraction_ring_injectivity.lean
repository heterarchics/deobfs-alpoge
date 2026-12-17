import Proofs.galois_valuation_ramification

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open Function

theorem injectivity_from_fraction_ring_neron_group_law_main_theorems_2 : injectivity_from_fraction_ring_neron_group_law_main_theorems_3 := by
  intro k R K _ _ _ _ _ _ _ _ g hfin halg
  have hRK : Injective (algebraMap R K) := IsFractionRing.injective R K
  have : NoZeroDivisors R := hRK.noZeroDivisors _ (map_zero _) (map_mul _)
  have h_degree_formula : Algebra.trdeg k K < Cardinal.aleph0 := trdeg_lt_aleph0 k K
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range g)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp halg
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range g)
  choose x hx using fun b : t => Set.mem_range.mp (height_one_spectrum_of_maximal b.2)
  have hgx : g ∘ x = Subtype.val := funext hx
  have hind : AlgebraicIndependent k (g ∘ x) := hgx ▸ ht.1
  have h_alg_indep_6 : AlgebraicIndependent k x := hind.of_comp g
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra rational_in_zmultiples_implies_zero
  have pred_trace : Transcendental (Algebra.adjoin k (Set.range x)) f := by
    rintro ⟨p, hp, hpf⟩
    obtain ⟨q, hpq, hq⟩ :=
      Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
    rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hq
    have hqf : Polynomial.aeval f q = 0 := by
      rw [hpq, map_zero, sub_zero, map_mul, map_pow, Polynomial.aeval_X] at hpf
      exact (mul_eq_zero.mp hpf).resolve_left (pow_ne_zero _ rational_in_zmultiples_implies_zero)
    obtain ⟨r, hr⟩ := Polynomial.X_dvd_sub_C (p := q)
    have hq' : q = Polynomial.X * r + Polynomial.C (q.coeff 0) := by rw [← hr]; ring
    rw [hq', map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hqf
    have h0 : g (algebraMap (Algebra.adjoin k (Set.range x)) R (q.coeff 0)) = 0 := by
      calc g (algebraMap (Algebra.adjoin k (Set.range x)) R (q.coeff 0))
          = g (f * Polynomial.aeval f r
              + algebraMap (Algebra.adjoin k (Set.range x)) R (q.coeff 0)) := by
            rw [map_add g, map_mul g, hf, zero_mul, zero_add]
        _ = 0 := by rw [hqf, map_zero]
    obtain ⟨P, hP⟩ : ((q.coeff 0 : Algebra.adjoin k (Set.range x)) : R) ∈
        (MvPolynomial.aeval (R := k) x).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (q.coeff 0).2
    replace hP : MvPolynomial.aeval x P = ((q.coeff 0 : Algebra.adjoin k (Set.range x)) : R) :=
      hP
    have hP0 : MvPolynomial.aeval (g ∘ x) P = 0 := by
      calc MvPolynomial.aeval (g ∘ x) P = g (MvPolynomial.aeval x P) :=
            (MvPolynomial.comp_aeval_apply x g P).symm
        _ = 0 := by rw [hP]; exact h0
    have hPz : P = 0 := hind (by rw [hP0, map_zero])
    apply hq
    apply Subtype.ext
    rw [← hP, hPz, map_zero]; rfl
  have h_alg_independent_4 : AlgebraicIndependent k (fun o : Option t => o.elim f x) :=
    AlgebraicIndependent.option_iff.mpr ⟨h_alg_indep_6, pred_trace⟩
  have hK := h_alg_independent_4.map' (f := IsScalarTower.toAlgHom k R K) hRK
  have hle := hK.cardinalMk_le_trdeg
  rw [← ht.cardinalMk_eq_trdeg, Cardinal.mk_option] at hle
  rw [← ht.cardinalMk_eq_trdeg] at h_degree_formula
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp h_degree_formula
  rw [hn] at hle
  exact absurd hle (by norm_cast; omega)

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
