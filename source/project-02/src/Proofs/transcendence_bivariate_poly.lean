import Mathlib
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.bounded_poly_construction
open MvPolynomial

theorem algebraic_over_complex_is_in_image {K : Type} [Field K] [Algebra ℂ K] {x : K} (hx : IsAlgebraic ℂ x) :
    ∃ c : ℂ, x = algebraMap ℂ K c := by
  have hi : IsIntegral ℂ x := hx.isIntegral
  have h : (minpoly ℂ x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi)
  have hm : (minpoly ℂ x).leadingCoeff = 1 := (minpoly.monic hi).leadingCoeff
  have : Polynomial.aeval x (minpoly ℂ x) = 0 := minpoly.aeval ℂ x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hm, Polynomial.C_1, one_mul, map_add,
    Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at this
  exact ⟨-(minpoly ℂ x).coeff 0, by rw [map_neg]; exact this⟩

theorem not_in_image_implies_transcendental_valuation_ring_transcendence {K : Type} [Field K] [Algebra ℂ K] {x : K}
    (h : ∀ c : ℂ, x ≠ algebraMap ℂ K c) : Transcendental ℂ x := fun ha =>
  let ⟨c, hc⟩ := algebraic_over_complex_is_in_image ha; h c hc

theorem aeval_two_var_decomposition_valuation_ring_transcendence {K : Type} [CommRing K] [Algebra ℂ K] (a b : K) (f : MvPolynomial (Fin 2) ℂ) :
    aeval ![a, b] f = ((finSuccEquiv ℂ 1) f).eval₂ (aeval fun _ : Fin 1 => b).toRingHom a := by
  have : (aeval ![a, b] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] K).toRingHom =
      (Polynomial.eval₂RingHom (aeval fun _ : Fin 1 => b).toRingHom a).comp
        (finSuccEquiv ℂ 1).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h1 := RingHom.congr_fun (finSuccEquiv_comp_C_eq_C (R := ℂ) 1) r
      have h2 : (finSuccEquiv ℂ 1) (C r) = Polynomial.C (C r) := by
        rw [← h1]; simp
      simp [h2]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSuccEquiv_X_zero]
      · obtain rfl := Subsingleton.elim j 0
        have hX : (finSuccEquiv ℂ 1) (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
        simp [hX]
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →+* K => φ f) this

theorem monic_minpoly_divides {K : Type} [Field K] [Algebra ℂ K] (a b : K) (hb : Transcendental ℂ b)
    {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G) (h0 : aeval ![a, b] G = 0)
    {H : MvPolynomial (Fin 2) ℂ} (hH : aeval ![a, b] H = 0) : G ∣ H := by
  let R := MvPolynomial (Fin 1) ℂ
  let e := finSuccEquiv ℂ 1
  let ψ : R →+* K := (aeval fun _ : Fin 1 => b).toRingHom
  have hψ : Function.Injective ψ := by
    have h := (algebraicIndependent_unique_type_iff (ι := Fin 1) (x := fun _ : Fin 1 => b)).2 hb
    exact algebraicIndependent_iff_injective_aeval.1 h
  have hg : Irreducible (e G) := (MulEquiv.irreducible_iff e.toMulEquiv).2 hG
  have total_coeff_degree : (e G).natDegree ≠ 0 := by
    intro hd
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at hg
    have h1 : ψ ((e G).coeff 0) = 0 := by
      rw [aeval_two_var_decomposition_valuation_ring_transcendence, Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval₂_C] at h0
      exact h0
    have h2 : (e G).coeff 0 = 0 := hψ (by rw [h1, map_zero])
    rw [h2, map_zero] at hg
    exact not_irreducible_zero hg
  have hprim : (e G).IsPrimitive := hg.isPrimitive total_coeff_degree
  let dual_pair_separation := FractionRing R
  have hirr : Irreducible ((e G).map (algebraMap R dual_pair_separation)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := dual_pair_separation)).1 hg
  by_contra hn
  have hn' : ¬(e G).map (algebraMap R dual_pair_separation) ∣ (e H).map (algebraMap R dual_pair_separation) := by
    intro hd
    have h3 : e G ∣ e H := hprim.dvd_of_fraction_map_dvd_fraction_map hd
    apply hn
    have h4 := map_dvd e.symm h3
    simpa using h4
  obtain ⟨s, t, hst⟩ := (hirr.coprime_iff_not_dvd).2 hn'
  obtain ⟨bs, hbs, hs⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) s
  obtain ⟨monomial_eval_polynomial_representation_degree, hbt, ht⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) t
  set s' := IsLocalization.integerNormalization (nonZeroDivisors R) s
  set t' := IsLocalization.integerNormalization (nonZeroDivisors R) t
  have key : Polynomial.C monomial_eval_polynomial_representation_degree * s' * e G + Polynomial.C bs * t' * e H = Polynomial.C (bs * monomial_eval_polynomial_representation_degree) := by
    apply Polynomial.map_injective (algebraMap R dual_pair_separation) (IsFractionRing.injective R dual_pair_separation)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hs, ht,
      Algebra.smul_def, Polynomial.algebraMap_apply, map_mul]
    linear_combination (Polynomial.C (algebraMap R dual_pair_separation bs) * Polynomial.C (algebraMap R dual_pair_separation monomial_eval_polynomial_representation_degree)) * hst
  have ev := congrArg (Polynomial.eval₂ ψ a) key
  have h_min_spec : (e G).eval₂ ψ a = 0 := by rw [← aeval_two_var_decomposition_valuation_ring_transcendence]; exact h0
  have h_alg_indep_apply : (e H).eval₂ ψ a = 0 := by rw [← aeval_two_var_decomposition_valuation_ring_transcendence]; exact hH
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, h_min_spec, h_alg_indep_apply, mul_zero,
    add_zero] at ev
  have kernel_nonzero : bs * monomial_eval_polynomial_representation_degree ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hbs) (nonZeroDivisors.ne_zero hbt)
  exact kernel_nonzero (hψ (by rw [← ev, map_zero]))

end bounded_height_framework.algebraic_independence_bounding.bounded_poly_construction
