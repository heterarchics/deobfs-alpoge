import Proofs.normalized_height_bound

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main.Field

open Classical MvPolynomial bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main IntermediateField NumberField Height Module
open IsDedekindDomain valuation_derivation_core

namespace matrix_split_main_theorem

theorem monomial_eq_product_powers {k : Type} [Field k] (m : Fin 2 →₀ ℕ) (a : k) :
    monomial m a = C a * X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]

theorem finsupp_degree_eq_sum_bivariate_polynomial_substitution (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

def top_degree_univariate_eval {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) : Polynomial k :=
  aeval ![1, Polynomial.X] (homogeneousComponent Q.totalDegree Q)

def sign_of_bool {k : Type} [Field k] : MvPolynomial (Fin 2) k →ₐ[k] Polynomial (Polynomial k) :=
  aeval ![Polynomial.X, Polynomial.X * Polynomial.C Polynomial.X]

theorem aeval_monomial_simplifies {k : Type} [Field k] (m : Fin 2 →₀ ℕ) (a : k) :
    aeval ![1, Polynomial.X] (monomial m a) = Polynomial.C a * Polynomial.X ^ m 1 := by
  rw [monomial_eq_product_powers]
  simp [Polynomial.algebraMap_eq]

theorem coeff_equals_homogeneous_eval {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) (d : ℕ) :
    (sign_of_bool Q).coeff d = aeval ![1, Polynomial.X] (homogeneousComponent d Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial a (finsupp_degree_eq_sum_bivariate_polynomial_substitution m))]
    have e : sign_of_bool (monomial m a) =
        Polynomial.C (Polynomial.C a * Polynomial.X ^ m 1) * Polynomial.X ^ (m 0 + m 1) := by
      rw [monomial_eq_product_powers]
      simp [sign_of_bool, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq, Polynomial.C_mul,
        Polynomial.C_pow]
      ring
    rw [e, Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · rw [aeval_monomial_simplifies]
    · simp
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add, map_add]

theorem top_degree_coeff_identity {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    top_degree_univariate_eval Q = (sign_of_bool Q).coeff Q.totalDegree := (coeff_equals_homogeneous_eval Q _).symm

theorem natDegree_le_totalDegree_bivariate_polynomial_substitution {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (sign_of_bool Q).natDegree ≤ Q.totalDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [coeff_equals_homogeneous_eval, homogeneousComponent_eq_zero _ _ hN, map_zero]

theorem natDegree_bounded_by_second_var_degree {k : Type} [Field k] (R : MvPolynomial (Fin 2) k) (N : ℕ)
    (h : ∀ m ∈ R.support, m 1 ≤ N) :
    (aeval ![(1 : Polynomial k), Polynomial.X] R).natDegree ≤ N := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial_simplifies]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (h m hm)

theorem top_degree_eval_natDegree_bound {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (top_degree_univariate_eval Q).natDegree ≤ Q.totalDegree := by
  refine natDegree_bounded_by_second_var_degree _ _ fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with h
  · rw [finsupp_degree_eq_sum_bivariate_polynomial_substitution] at h
    omega
  · exact absurd rfl hm

theorem top_degree_eval_le_degree_of_one {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (top_degree_univariate_eval Q).natDegree ≤ degreeOf 1 Q := by
  refine natDegree_bounded_by_second_var_degree _ _ fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with h
  · exact monomial_le_degreeOf 1 (mem_support_iff.2 hm)
  · exact absurd rfl hm

theorem product_top_degree_factorization {k : Type} [Field k] (Φ G : MvPolynomial (Fin 2) k) (hΦ : Φ ≠ 0) (hG : G ≠ 0)
    (hn : (top_degree_univariate_eval (Φ * G)).natDegree = (Φ * G).totalDegree) :
    (top_degree_univariate_eval Φ).natDegree = Φ.totalDegree ∧ top_degree_univariate_eval Φ ∣ top_degree_univariate_eval (Φ * G) := by
  have hd := totalDegree_mul_of_isDomain hΦ hG
  have h1 := top_degree_eval_natDegree_bound Φ
  have h2 := top_degree_eval_natDegree_bound G
  by_cases h0 : top_degree_univariate_eval (Φ * G) = 0
  · rw [h0, Polynomial.natDegree_zero] at hn
    exact ⟨by omega, h0 ▸ dvd_zero _⟩
  have hsP : (sign_of_bool (Φ * G)).natDegree = (Φ * G).totalDegree :=
    le_antisymm (natDegree_le_totalDegree_bivariate_polynomial_substitution _) (Polynomial.le_natDegree_of_ne_zero (by rw [← top_degree_coeff_identity]; exact h0))
  have h_log_height_bound_6 : sign_of_bool Φ ≠ 0 := fun h => h0 (by rw [top_degree_coeff_identity, map_mul, h, zero_mul, Polynomial.coeff_zero])
  have hsG : sign_of_bool G ≠ 0 := fun h => h0 (by rw [top_degree_coeff_identity, map_mul, h, mul_zero, Polynomial.coeff_zero])
  have hm := Polynomial.natDegree_mul h_log_height_bound_6 hsG
  rw [← map_mul, hsP, hd] at hm
  have h3 := natDegree_le_totalDegree_bivariate_polynomial_substitution Φ
  have h4 := natDegree_le_totalDegree_bivariate_polynomial_substitution G
  have h_isometric_emb : (sign_of_bool Φ).natDegree = Φ.totalDegree := by omega
  have h_deriv_eq : (sign_of_bool G).natDegree = G.totalDegree := by omega
  have phi_equiv_frame : top_degree_univariate_eval Φ = (sign_of_bool Φ).leadingCoeff := by rw [top_degree_coeff_identity, Polynomial.leadingCoeff, h_isometric_emb]
  have gb_result : top_degree_univariate_eval G = (sign_of_bool G).leadingCoeff := by rw [top_degree_coeff_identity, Polynomial.leadingCoeff, h_deriv_eq]
  have delta_two_bound_valuation_quadratic_form_bounds_2 : top_degree_univariate_eval (Φ * G) = (sign_of_bool (Φ * G)).leadingCoeff := by
    rw [top_degree_coeff_identity, Polynomial.leadingCoeff, hsP]
  rw [map_mul, Polynomial.leadingCoeff_mul, ← phi_equiv_frame, ← gb_result] at delta_two_bound_valuation_quadratic_form_bounds_2
  have phi_zero : top_degree_univariate_eval Φ ≠ 0 := fun h => h0 (by rw [delta_two_bound_valuation_quadratic_form_bounds_2, h, zero_mul])
  have h_min_spec : top_degree_univariate_eval G ≠ 0 := fun h => h0 (by rw [delta_two_bound_valuation_quadratic_form_bounds_2, h, mul_zero])
  have hn' := Polynomial.natDegree_mul phi_zero h_min_spec
  rw [← delta_two_bound_valuation_quadratic_form_bounds_2, hn, hd] at hn'
  exact ⟨by omega, ⟨top_degree_univariate_eval G, delta_two_bound_valuation_quadratic_form_bounds_2⟩⟩

theorem totalDegree_of_product {k : Type} [Field k] {r : ℕ} (Φ : Fin r → MvPolynomial (Fin 2) k)
    (h : ∀ j, Φ j ≠ 0) : (∏ j, Φ j).totalDegree = ∑ j, (Φ j).totalDegree := by
  have key : ∀ s : Finset (Fin r), (∏ j ∈ s, Φ j).totalDegree = ∑ j ∈ s, (Φ j).totalDegree := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro j s hj ih
      rw [Finset.prod_insert hj, Finset.sum_insert hj,
        totalDegree_mul_of_isDomain (h j) (Finset.prod_ne_zero_iff.2 fun i _ => h i), ih]
  exact key _

theorem irreducible_totalDegree_ge_one {k : Type} [Field k] (Φ : MvPolynomial (Fin 2) k) (hΦ : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  push Not at h
  have e := totalDegree_eq_zero_iff_eq_C.1 (by omega : Φ.totalDegree = 0)
  apply hΦ.not_isUnit
  rw [e]
  refine (isUnit_iff_ne_zero.2 fun h0 => hΦ.ne_zero ?_).map C
  rw [e, h0, map_zero]

section
variable (P : MvPolynomial (Fin 2) ℂ) [hP : Fact (Irreducible P)]

theorem ideal_span_P_is_prime : (Ideal.span {P}).IsPrime :=
  (Ideal.span_singleton_prime hP.out.ne_zero).2
    (UniqueFactorizationMonoid.irreducible_iff_prime.1 hP.out)

attribute [local instance] ideal_span_P_is_prime

abbrev e_base_sequence := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {P}
abbrev fraction_ring_def := FractionRing (e_base_sequence P)
abbrev ι : MvPolynomial (Fin 2) ℂ →+* fraction_ring_def P :=
  (algebraMap (e_base_sequence P) (fraction_ring_def P)).comp (Ideal.Quotient.mk _)

theorem fraction_ring_element_is_fraction (g : fraction_ring_def P) : ∃ p q, ι P q ≠ 0 ∧ g = ι P p / ι P q := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := e_base_sequence P) g
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨p, q, ?_, rfl⟩
  show algebraMap (e_base_sequence P) (fraction_ring_def P) (Ideal.Quotient.mk _ q) ≠ 0
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb

omit hP in
theorem iota_eq_zero_iff_dvd (p : MvPolynomial (Fin 2) ℂ) : ι P p = 0 ↔ P ∣ p := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  simp only [ι, RingHom.coe_comp, Function.comp_apply]
  exact (IsFractionRing.injective (e_base_sequence P) (fraction_ring_def P)).eq_iff' (map_zero _)

omit hP in
theorem iota_of_constant (c : ℂ) : ι P (C c) = algebraMap ℂ (fraction_ring_def P) c := by
  rw [IsScalarTower.algebraMap_apply ℂ (e_base_sequence P) (fraction_ring_def P)]
  rfl

theorem adjoin_x0_x1_is_top : ℂ⟮ι P (X 0), ι P (X 1)⟯ = ⊤ := by
  have h : ∀ p, ι P p ∈ ℂ⟮ι P (X 0), ι P (X 1)⟯ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [iota_of_constant]; exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp (IntermediateField.subset_adjoin ℂ _ ?_)
      fin_cases i <;> simp
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨p, q, -, rfl⟩ := fraction_ring_element_is_fraction P g
  exact div_mem (h p) (h q)

theorem transcendental_implies_finite_dim (ht : Transcendental ℂ (ι P (X 0))) : FiniteDimensional ℂ⟮ι P (X 0)⟯ (fraction_ring_def P) := by
  set x := ι P (X 0) with hx
  set y := ι P (X 1) with hy
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let φ : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] ℂ⟮x⟯ := aeval fun _ => AdjoinSimple.gen ℂ x
  have divisibility_property_for_object : Transcendental ℂ (AdjoinSimple.gen ℂ x) := by
    rw [← transcendental_algebraMap_iff (algebraMap ℂ⟮x⟯ (fraction_ring_def P)).injective,
      AdjoinSimple.algebraMap_gen]
    exact ht
  have hφ : Function.Injective φ :=
    (algebraicIndependent_unique_type_iff (x := fun _ : Fin 1 => AdjoinSimple.gen ℂ x)).2 divisibility_property_for_object
  let weighted_summable_submodule : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] fraction_ring_def P :=
    ((Polynomial.aeval y).restrictScalars ℂ).comp ((Polynomial.mapAlgHom φ).comp
      ((finSuccEquiv ℂ 1).toAlgHom.comp (rename σ)))
  have spectrum_map_composition_2 : (weighted_summable_submodule : MvPolynomial (Fin 2) ℂ →+* fraction_ring_def P) = ι P := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [show (C a : MvPolynomial (Fin 2) ℂ) = algebraMap ℂ _ a from rfl]
      simp only [RingHom.coe_coe, AlgHom.commutes]
      exact (iota_of_constant P a).symm
    · intro i
      fin_cases i
      · simp only [weighted_summable_submodule, σ, RingHom.coe_coe, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          rename_X]
        have e : (Equiv.swap (0 : Fin 2) 1) 0 = Fin.succ (0 : Fin 1) := by decide
        erw [e, finSuccEquiv_X_succ]
        simp [φ]
        rfl
      · simp only [weighted_summable_submodule, σ, RingHom.coe_coe, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          rename_X]
        have e : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := by decide
        erw [e, finSuccEquiv_X_zero]
        simp
        rfl
  let Q : Polynomial ℂ⟮x⟯ := Polynomial.map φ.toRingHom (finSuccEquiv ℂ 1 (rename σ P))
  have hQ : Q ≠ 0 := by
    intro h0
    have hP0 : finSuccEquiv ℂ 1 (rename σ P) = 0 :=
      Polynomial.map_injective _ hφ (by rw [Polynomial.map_zero]; exact h0)
    have : P = 0 := rename_injective σ σ.injective
      ((finSuccEquiv ℂ 1).injective (by rw [hP0, map_zero, map_zero]))
    exact hP.out.ne_zero this
  have halg : IsAlgebraic ℂ⟮x⟯ y := by
    refine ⟨Q, hQ, ?_⟩
    have h1 : weighted_summable_submodule P = ι P P := by rw [← spectrum_map_composition_2]; rfl
    have h2 : ι P P = 0 := (iota_eq_zero_iff_dvd P P).2 dvd_rfl
    rw [← h2, ← h1]
    rfl
  have htop : ℂ⟮x⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective ℂ
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact adjoin_x0_x1_is_top P
  have hfin : FiniteDimensional ℂ⟮x⟯ ℂ⟮x⟯⟮y⟯ := adjoin.finiteDimensional halg.isIntegral
  rw [htop] at hfin
  exact (topEquiv (F := ℂ⟮x⟯) (E := fraction_ring_def P)).toLinearEquiv.finiteDimensional

omit hP in
theorem aeval_equals_iota (p : MvPolynomial (Fin 2) ℂ) : aeval ![ι P (X 0), ι P (X 1)] p = ι P p := by
  have : (aeval ![ι P (X 0), ι P (X 1)] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] fraction_ring_def P).toRingHom = ι P := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [iota_of_constant]
    · intro i
      fin_cases i <;> simp
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →+* fraction_ring_def P => φ p) this

theorem shift_flow_instance (z : fraction_ring_def P) (hz : IsAlgebraic ℂ z) : ∃ c : ℂ, algebraMap ℂ (fraction_ring_def P) c = z := by
  have hi : IsIntegral ℂ z := hz.isIntegral
  have h1 : (minpoly ℂ z).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi))
  exact minpoly.natDegree_eq_one_iff.1 h1

theorem degreeOf_one_aeval_X0 (p : Polynomial ℂ) :
    degreeOf 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_le_iff]
  intro m hm
  rw [Polynomial.aeval_eq_sum_range] at hm
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_sum hm)
  have hsub : (p.coeff i • (X 0 : MvPolynomial (Fin 2) ℂ) ^ i).support ⊆
      {Finsupp.single 0 i} := by
    rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial]
    exact support_monomial_subset
  rw [Finset.mem_singleton.1 (hsub hi), Finsupp.single_apply]
  simp

theorem transcendental_X0_under_degree_condition (hn : (top_degree_univariate_eval P).natDegree = P.totalDegree) (hpos : 1 ≤ P.totalDegree) :
    Transcendental ℂ (ι P (X 0)) := by
  rw [transcendental_iff]
  intro p hp
  by_contra hp0
  have e0 := Polynomial.aeval_algHom_apply (aeval ![ι P (X 0), ι P (X 1)])
    (X 0 : MvPolynomial (Fin 2) ℂ) p
  simp only [aeval_X, Matrix.cons_val_zero] at e0
  rw [e0, aeval_equals_iota, iota_eq_zero_iff_dvd] at hp
  obtain ⟨G, hG⟩ := hp
  have hQ : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p ≠ 0 :=
    fun h => hp0 ((transcendental_iff.1 (transcendental_X ℂ (0 : Fin 2))) p h)
  have h_min_spec : G ≠ 0 := by rintro rfl; rw [mul_zero] at hG; exact hQ hG
  have hd := degreeOf_mul_eq (n := (1 : Fin 2)) hP.out.ne_zero h_min_spec
  rw [← hG, degreeOf_one_aeval_X0] at hd
  have := top_degree_eval_le_degree_of_one P
  omega

end

theorem totalDegree_preserved_under_injective_map {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S} (Q : MvPolynomial (Fin 2) R)
    (hφ : Function.Injective φ) : (map φ Q).totalDegree = Q.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ hφ]

theorem homogeneousComponent_commutes_with_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Q : MvPolynomial (Fin 2) R)
    (d : ℕ) : homogeneousComponent d (map φ Q) = map φ (homogeneousComponent d Q) := by
  ext m
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp

theorem top_map_int_to_complex_eq_map_rat_to_complex (Ψ : MvPolynomial (Fin 2) ℤ) :
    top_degree_univariate_eval (map (Int.castRingHom ℂ) Ψ) = (top Ψ).map (algebraMap ℚ ℂ) := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [top_degree_univariate_eval, totalDegree_preserved_under_injective_map _ hinj, homogeneousComponent_commutes_with_map, top]
  set weighted_summable_submodule : MvPolynomial (Fin 2) ℤ →+* Polynomial ℂ := (Polynomial.mapRingHom (algebraMap ℚ ℂ)).comp
    (aeval ![(1 : Polynomial ℚ), Polynomial.X]).toRingHom with spectrum_map_composition_2
  set zmod_two : MvPolynomial (Fin 2) ℤ →+* Polynomial ℂ :=
    (aeval ![(1 : Polynomial ℂ), Polynomial.X]).toRingHom.comp (map (Int.castRingHom ℂ)) with zmod_two_2
  have h : weighted_summable_submodule = zmod_two := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact RingHom.congr_fun (RingHom.ext_int (weighted_summable_submodule.comp C) (zmod_two.comp C)) a
    · intro i
      fin_cases i <;> simp [weighted_summable_submodule, zmod_two]
  exact (congrArg (fun g => g (homogeneousComponent Ψ.totalDegree Ψ)) h).symm

def linear_form_bivariate_polynomial_substitution (K : Type) [Field K] (a b c : ℤ) : MvPolynomial (Fin 2) K :=
  C (a : K) + C (b : K) * X 0 + C (c : K) * X 1

theorem linear_form_total_degree_le_one_bivariate_polynomial_substitution {K : Type} [Field K] (a b c : ℤ) : (linear_form_bivariate_polynomial_substitution K a b c).totalDegree ≤ 1 := by
  unfold linear_form_bivariate_polynomial_substitution
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_C _).le.trans zero_le_one
  · exact (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))
  · exact (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))

theorem linear_form_const_implies_coefficients_zero {K : Type} [Field K] [CharZero K] (a b c : ℤ) (r : K) (h : linear_form_bivariate_polynomial_substitution K a b c = C r) :
    b = 0 ∧ c = 0 := by
  have e1 := congrArg (eval ![(0 : K), 0]) h
  have e2 := congrArg (eval ![(1 : K), 0]) h
  have ratio_bilinear_derivation_difference := congrArg (eval ![(0 : K), 1]) h
  simp only [linear_form_bivariate_polynomial_substitution, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, mul_one, add_zero] at e1 e2 ratio_bilinear_derivation_difference
  constructor
  · exact_mod_cast (show (b : K) = 0 by linear_combination e2 - e1)
  · exact_mod_cast (show (c : K) = 0 by linear_combination ratio_bilinear_derivation_difference - e1)

theorem aeval_linear_form_bivariate_polynomial_substitution {F : Type} [Field F] [CharZero F] (x y : F) (a b c : ℤ) :
    aeval ![x, y] (linear_form_bivariate_polynomial_substitution ℚ a b c) = (a : F) + b * x + c * y := by
  simp [linear_form_bivariate_polynomial_substitution]

theorem linear_form_map_rat_to_complex (a b c : ℤ) : map (algebraMap ℚ ℂ) (linear_form_bivariate_polynomial_substitution ℚ a b c) = linear_form_bivariate_polynomial_substitution ℂ a b c := by
  simp [linear_form_bivariate_polynomial_substitution]

theorem map_int_to_rat_then_to_complex (Ψ : MvPolynomial (Fin 2) ℤ) :
    map (algebraMap ℚ ℂ) (map (Int.castRingHom ℚ) Ψ) = map (Int.castRingHom ℂ) Ψ := by
  rw [MvPolynomial.map_map]
  congr 1

theorem aeval_map_commutes_algebraMap (R : MvPolynomial (Fin 2) ℚ) (u v : Polynomial ℚ) :
    aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)] (map (algebraMap ℚ ℂ) R) =
      (aeval ![u, v] R).map (algebraMap ℚ ℂ) := by
  set weighted_summable_submodule : MvPolynomial (Fin 2) ℚ →+* Polynomial ℂ :=
    (aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)]).toRingHom.comp
      (map (algebraMap ℚ ℂ)) with spectrum_map_composition_2
  set zmod_two : MvPolynomial (Fin 2) ℚ →+* Polynomial ℂ :=
    (Polynomial.mapRingHom (algebraMap ℚ ℂ)).comp (aeval ![u, v]).toRingHom with zmod_two_2
  have h : weighted_summable_submodule = zmod_two := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_rat (weighted_summable_submodule.comp C) (zmod_two.comp C)) r
    · intro i
      fin_cases i <;> simp [weighted_summable_submodule, zmod_two]
  exact congrArg (fun g => g R) h

theorem divisibility_via_substitution {K : Type} [Field K] (ℓ P : MvPolynomial (Fin 2) K) (u v : Polynomial K)
    (j : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K) (h0 : ℓ ∣ X 0 - j u) (h1 : ℓ ∣ X 1 - j v)
    (hP : aeval ![u, v] P = 0) : ℓ ∣ P := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  have key : (Ideal.Quotient.mkₐ K (Ideal.span {ℓ})) =
      ((Ideal.Quotient.mkₐ K (Ideal.span {ℓ})).comp j).comp (aeval ![u, v]) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact h0
    · simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact h1
  have := congrArg (fun φ => φ P) key
  simp only [AlgHom.comp_apply, hP, map_zero, Ideal.Quotient.mkₐ_eq_mk] at this
  exact this

theorem uniformizer_x (a b c : ℤ) (hbc : ¬ (b = 0 ∧ c = 0)) :
    ∃ (u v : Polynomial ℚ) (j : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ),
      linear_form_bivariate_polynomial_substitution ℚ a b c ∣ X 0 - j u ∧ linear_form_bivariate_polynomial_substitution ℚ a b c ∣ X 1 - j v ∧ aeval ![u, v] (linear_form_bivariate_polynomial_substitution ℚ a b c) = 0 := by
  by_cases hc : c = 0
  · subst hc
    have hb : b ≠ 0 := fun h => hbc ⟨h, rfl⟩
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have e1 : C (b : ℚ) * C (b : ℚ)⁻¹ = (1 : MvPolynomial (Fin 2) ℚ) := by
      rw [← map_mul, mul_inv_cancel₀ hb', map_one]
    have e2 : Polynomial.C (b : ℚ) * Polynomial.C (b : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hb', map_one]
    refine ⟨Polynomial.C (-(a : ℚ) / b), Polynomial.X, Polynomial.aeval (X 1), ⟨C (b : ℚ)⁻¹, ?_⟩,
      ⟨0, by simp⟩, ?_⟩
    · simp only [linear_form_bivariate_polynomial_substitution, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, div_eq_mul_inv, map_mul,
        map_neg, Int.cast_zero, map_zero, zero_mul, add_zero]
      linear_combination (-(X 0 : MvPolynomial (Fin 2) ℚ)) * e1
    · simp only [linear_form_bivariate_polynomial_substitution, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
        Polynomial.algebraMap_eq, div_eq_mul_inv, Int.cast_zero, map_zero, zero_mul, add_zero,
        map_neg]
      linear_combination (-(Polynomial.C (a : ℚ))) * e2
  · have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    have e1 : C (c : ℚ) * C (c : ℚ)⁻¹ = (1 : MvPolynomial (Fin 2) ℚ) := by
      rw [← map_mul, mul_inv_cancel₀ hc', map_one]
    have e2 : Polynomial.C (c : ℚ) * Polynomial.C (c : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc', map_one]
    refine ⟨Polynomial.X, Polynomial.C (-(a : ℚ) / c) + Polynomial.C (-(b : ℚ) / c) * Polynomial.X,
      Polynomial.aeval (X 0), ⟨0, by simp⟩, ⟨C (c : ℚ)⁻¹, ?_⟩, ?_⟩
    · simp only [linear_form_bivariate_polynomial_substitution, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq, div_eq_mul_inv, map_neg]
      linear_combination (-(X 1 : MvPolynomial (Fin 2) ℚ)) * e1
    · simp only [linear_form_bivariate_polynomial_substitution, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Polynomial.algebraMap_eq, div_eq_mul_inv, map_neg]
      linear_combination (-(Polynomial.C (a : ℚ) + Polynomial.C (b : ℚ) * Polynomial.X)) * e2

theorem irreducible_not_divides_linear_form {F : Type} [Field F] [CharZero F] (Ψ : MvPolynomial (Fin 2) ℤ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) Ψ)) (x y : F) (existence_special_eigenvector : aeval ![x, y] Ψ = 0)
    (Φ : MvPolynomial (Fin 2) ℂ) (hΦ : ¬ IsUnit Φ) (hdvd : Φ ∣ map (Int.castRingHom ℂ) Ψ)
    (a b c : ℤ) (boolean_component_weight : (a : F) + b * x + c * y ≠ 0) : ¬ Φ ∣ linear_form_bivariate_polynomial_substitution ℂ a b c := by
  intro hl
  by_cases hbc : b = 0 ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := hbc
    have ha : (a : ℂ) ≠ 0 := by
      intro h
      apply boolean_component_weight
      have : a = 0 := by exact_mod_cast h
      simp [this]
    apply hΦ
    refine isUnit_of_dvd_unit hl ?_
    have e : linear_form_bivariate_polynomial_substitution ℂ a 0 0 = C (a : ℂ) := by simp [linear_form_bivariate_polynomial_substitution]
    rw [e]
    exact (isUnit_iff_ne_zero.2 ha).map C
  have h_last_bound : linear_form_bivariate_polynomial_substitution ℂ a b c ≠ 0 := fun h0 => hbc (linear_form_const_implies_coefficients_zero (K := ℂ) a b c 0 (by rw [h0, map_zero]))
  obtain ⟨G', hG'⟩ := hl
  have phi_zero : Φ ≠ 0 := by rintro rfl; rw [zero_mul] at hG'; exact h_last_bound hG'
  have h_pow_nonneg : G' ≠ 0 := by rintro rfl; rw [mul_zero] at hG'; exact h_last_bound hG'
  have hd := totalDegree_mul_of_isDomain phi_zero h_pow_nonneg
  rw [← hG'] at hd
  have moller_column_decomposition := linear_form_total_degree_le_one_bivariate_polynomial_substitution (K := ℂ) a b c
  have hpos : 1 ≤ Φ.totalDegree := by
    by_contra h
    push Not at h
    have e := totalDegree_eq_zero_iff_eq_C.1 (by omega : Φ.totalDegree = 0)
    apply hΦ
    rw [e]
    refine (isUnit_iff_ne_zero.2 fun h0 => phi_zero ?_).map C
    rw [e, h0, map_zero]
  obtain ⟨g, h_log_height_bound_9⟩ : ∃ g, G' = C g := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by omega)⟩
  have hg : g ≠ 0 := by rintro rfl; apply h_pow_nonneg; rw [h_log_height_bound_9, map_zero]
  have h_root_subfield : linear_form_bivariate_polynomial_substitution ℂ a b c ∣ map (Int.castRingHom ℂ) Ψ := by
    refine dvd_trans ⟨C g⁻¹, ?_⟩ hdvd
    rw [hG', h_log_height_bound_9, mul_assoc, ← map_mul, mul_inv_cancel₀ hg, map_one, mul_one]
  obtain ⟨u, v, j, h0, h1, hℓ⟩ := uniformizer_x a b c hbc
  have hρ : aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)]
      (map (Int.castRingHom ℂ) Ψ) = 0 := by
    obtain ⟨H, hH⟩ := h_root_subfield
    rw [hH, map_mul, ← linear_form_map_rat_to_complex, aeval_map_commutes_algebraMap, hℓ, Polynomial.map_zero, zero_mul]
  rw [← map_int_to_rat_then_to_complex, aeval_map_commutes_algebraMap] at hρ
  have h_one_le_rho : aeval ![u, v] (map (Int.castRingHom ℚ) Ψ) = 0 :=
    Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      (by rw [hρ, Polynomial.map_zero])
  obtain ⟨H, hH⟩ := divisibility_via_substitution _ _ u v j h0 h1 h_one_le_rho
  rcases hirr.isUnit_or_isUnit hH with hu | hu
  · obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    exact hbc (linear_form_const_implies_coefficients_zero a b c r hr)
  · obtain ⟨r, hr0, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    apply boolean_component_weight
    have e := congrArg (aeval ![x, y]) hH
    rw [← algebraMap_int_eq, aeval_map_algebraMap, existence_special_eigenvector, map_mul, hr, aeval_C, aeval_linear_form_bivariate_polynomial_substitution] at e
    have hr' : algebraMap ℚ F r ≠ 0 := (map_ne_zero _).2 hr0.ne_zero
    exact (mul_eq_zero.1 e.symm).resolve_right hr'

theorem factor_preservation {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ G P : MvPolynomial (Fin 2) ℂ}
    (h : singular_point_implication c f P) (hP : Φ * G = P) : singular_point_implication c f Φ := by
  intro x y h0 h1
  subst hP
  apply h x y (by rw [map_mul, h0, zero_mul])
  rcases h1 with h1 | h1
  · left
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h0, h1]
    ring
  · exact Or.inr h1

theorem exists_irreducible_factorization {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (P : R)
    (h0 : P ≠ 0) (h1 : ¬ IsUnit P) : ∃ l : List R, l.prod = P ∧ ∀ q ∈ l, Irreducible q := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod h0
  have kernel_nonzero_3 : UniqueFactorizationMonoid.factors P ≠ 0 := by
    intro h
    apply h1
    rw [h, Multiset.prod_zero, one_mul] at hu
    rw [← hu]
    exact u.isUnit
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero kernel_nonzero_3
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
  have hirr : ∀ q ∈ UniqueFactorizationMonoid.factors P, Irreducible q :=
    fun q hq => UniqueFactorizationMonoid.irreducible_of_factor q hq
  refine ⟨(a * u) :: t.toList, ?_, ?_⟩
  · rw [List.prod_cons, Multiset.prod_toList, ← hu, ht, Multiset.prod_cons]
    ring
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Associated.irreducible ⟨u, rfl⟩ (hirr a ha)
    · exact hirr q (by rw [ht]; exact Multiset.mem_cons_of_mem (Multiset.mem_toList.1 hq))

attribute [local instance] ideal_span_P_is_prime

theorem frame_implies_extension_exists {F : Type} [Field F] [NumberField F] {n : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    {c : Fin 4 → Fin 3 → ℤ} {s : Fin 4 → F} {b x y : F} (hF : Frame n Ψ c s b x y)
    {f : Polynomial ℤ} (hf : choice_admissibility n f) (hcov : singular_point_implication c f (map (Int.castRingHom ℂ) Ψ))
    (hP0 : map (Int.castRingHom ℂ) Ψ ≠ 0) {Φ G : MvPolynomial (Fin 2) ℂ} (hΦ : Irreducible Φ)
    (hG : Φ * G = map (Int.castRingHom ℂ) Ψ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x y : L), CoveringStructure n c f Φ L x y := by
  have : Fact (Irreducible Φ) := ⟨hΦ⟩
  have phi_zero := hΦ.ne_zero
  have h_min_spec : G ≠ 0 := by rintro rfl; rw [mul_zero] at hG; exact hP0 hG.symm
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have h_remaining_assumption : (top_degree_univariate_eval (Φ * G)).natDegree = (Φ * G).totalDegree := by
    rw [hG, top_map_int_to_complex_eq_map_rat_to_complex, Polynomial.natDegree_map, totalDegree_preserved_under_injective_map _ hinj]
    exact hF.inf.1
  obtain ⟨h_top_factor, hdvd⟩ := product_top_degree_factorization Φ G phi_zero h_min_spec h_remaining_assumption
  rw [hG, top_map_int_to_complex_eq_map_rat_to_complex] at hdvd
  have hpos := irreducible_totalDegree_ge_one Φ hΦ
  have h_total_degree_le : Φ.totalDegree ≤ n := by
    have h1 := totalDegree_mul_of_isDomain phi_zero h_min_spec
    rw [hG, totalDegree_preserved_under_injective_map _ hinj] at h1
    have h2 := hF.size.1.1
    omega
  have pred_trace := transcendental_X0_under_degree_condition Φ h_top_factor hpos
  refine ⟨fraction_ring_def Φ, inferInstance, inferInstance, ι Φ (X 0), ι Φ (X 1),
    ⟨⟨hΦ, h_total_degree_le⟩, ?_, hF.surjective_cover, ⟨hf, factor_preservation hcov hG⟩, ?_⟩⟩
  · intro t ht
    rw [ht]
    refine ⟨h_top_factor, (hF.inf.2.1.map (f := algebraMap ℚ ℂ)).of_dvd hdvd, fun i => ?_⟩
    have h3 := (hF.inf.2.2 i).map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    rw [Polynomial.coe_mapRingHom] at h3
    have h4 := h3.of_isCoprime_of_dvd_left hdvd
    convert h4 using 2 <;> simp [linear_2, top_degree_univariate_eval]
  · have hι : ∀ a b' c' : ℤ, ι Φ (linear_form_bivariate_polynomial_substitution ℂ a b' c') =
        (a : fraction_ring_def Φ) * 1 + b' * ι Φ (X 0) + c' * ι Φ (X 1) := by
      intro a b' c'
      simp [linear_form_bivariate_polynomial_substitution]
    have boolean_component_weight : ∀ a b' c' : ℤ, (a : F) + b' * x + c' * y ≠ 0 →
        (a : fraction_ring_def Φ) * 1 + b' * ι Φ (X 0) + c' * ι Φ (X 1) ≠ 0 := by
      intro a b' c' h h0
      rw [← hι, iota_eq_zero_iff_dvd] at h0
      exact irreducible_not_divides_linear_form Ψ hF.irreducible_of_monic_mod_maximal x y hF.point.2.2 Φ hΦ.not_isUnit ⟨G, hG.symm⟩ a b' c' h h0
    refine ⟨⟨⟨_, pred_trace, transcendental_implies_finite_dim Φ pred_trace⟩, shift_flow_instance Φ⟩, pred_trace, adjoin_x0_x1_is_top Φ,
      by rw [aeval_equals_iota, (iota_eq_zero_iff_dvd Φ Φ).2 dvd_rfl], ?_, fun i => ?_, fun i j hij => ?_⟩
    · have e : ∀ j, (∑ i, (c i j : fraction_ring_def Φ)) = 0 := fun j => by
        rw [← Int.cast_sum, hF.sum j, Int.cast_zero]
      simp only [linear_2, Finset.sum_add_distrib, ← Finset.sum_mul, e, zero_mul, add_zero]
    · refine boolean_component_weight _ _ _ fun h => hF.point.1.2.1 i ?_
      rw [hF.point.2.1 i]
      simp only [linear_2, mul_one]
      rw [h, mul_zero]
    · have h4 := boolean_component_weight (c i 0 + c j 0) (c i 1 + c j 1) (c i 2 + c j 2) (fun h => by
        apply hF.point.1.2.2 i j hij
        rw [hF.point.2.1 i, hF.point.2.1 j]
        simp only [linear_2]
        push_cast at h
        linear_combination b * h)
      intro h5
      apply h4
      simp only [linear_2] at h5
      push_cast
      linear_combination h5

end matrix_split_main_theorem

theorem matrix_split_main_theorem : matrix_split_data := by
  intro F _ _ n Ψ c s b x y hF f hf hcov
  have algebra_map_injective_2 : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have has_fderiv_at : Ψ ≠ 0 := by
    rintro rfl
    exact hF.irreducible_of_monic_mod_maximal.ne_zero (map_zero _)
  have hP0 : map (Int.castRingHom ℂ) Ψ ≠ 0 := by
    intro h
    exact has_fderiv_at (map_injective _ algebra_map_injective_2 (by rw [h, map_zero]))
  have total_coeff_degree_inst : (map (Int.castRingHom ℂ) Ψ).totalDegree = Ψ.totalDegree :=
    matrix_split_main_theorem.totalDegree_preserved_under_injective_map _ algebra_map_injective_2
  have hpos : 1 ≤ Ψ.totalDegree := by
    have := matrix_split_main_theorem.irreducible_totalDegree_ge_one _ hF.irreducible_of_monic_mod_maximal
    rwa [matrix_split_main_theorem.totalDegree_preserved_under_injective_map _ Int.cast_injective] at this
  have h_not_unit : ¬ IsUnit (map (Int.castRingHom ℂ) Ψ) := by
    intro hu
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have : (map (Int.castRingHom ℂ) Ψ).totalDegree = 0 := by rw [hr, totalDegree_C]
    omega
  obtain ⟨l, h_irreducible_factor, irred_factorization⟩ := matrix_split_main_theorem.exists_irreducible_factorization _ hP0 h_not_unit
  have H_product_rule : ∏ j : Fin l.length, l.get j = map (Int.castRingHom ℂ) Ψ := by
    rw [← Fin.prod_ofFn, List.ofFn_get, h_irreducible_factor]
  have hmem : ∀ j : Fin l.length, Irreducible (l.get j) := fun j => irred_factorization _ (List.get_mem l j)
  refine ⟨l.length, ?_, fun j => l.get j, H_product_rule, fun j => ?_⟩
  · have hsum := matrix_split_main_theorem.totalDegree_of_product (fun j => l.get j) fun j => (hmem j).ne_zero
    rw [H_product_rule, total_coeff_degree_inst] at hsum
    calc l.length = ∑ _j : Fin l.length, 1 := by simp
      _ ≤ ∑ j : Fin l.length, (l.get j).totalDegree :=
        Finset.sum_le_sum fun j _ => matrix_split_main_theorem.irreducible_totalDegree_ge_one _ (hmem j)
      _ = Ψ.totalDegree := hsum.symm
      _ ≤ n := hF.size.1.1
  · obtain ⟨G, hG⟩ := Finset.dvd_prod_of_mem (fun j => l.get j) (Finset.mem_univ j)
    rw [H_product_rule] at hG
    exact matrix_split_main_theorem.frame_implies_extension_exists hF hf hcov hP0 (hmem j) hG.symm

end bounded_height_framework.valuation_dichotomy_main.Field
