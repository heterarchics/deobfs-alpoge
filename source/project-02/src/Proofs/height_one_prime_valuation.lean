module

public import Proofs.valuation_subring_cover

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open MvPolynomial

private theorem nonunit_mv_poly_has_nonzero_degree {k : Type} [Field k] {d : ℕ}
    {h : MvPolynomial (Fin d) k} (h0 : h ≠ 0) (hu : ¬ IsUnit h) : ∃ i, degreeOf i h ≠ 0 := by
  by_contra! H
  have ht : h.totalDegree = 0 := by
    rw [totalDegree_eq_zero_iff]
    intro m hm i
    have := monomial_le_degreeOf i hm
    rw [H i] at this
    omega
  rw [totalDegree_eq_zero_iff_eq_C] at ht
  apply hu
  rw [ht]
  refine (isUnit_iff_ne_zero.mpr fun hc => h0 ?_).map C
  rw [ht, hc, map_zero]

private theorem height_one_prime_avoids_polynomial_image (k A : Type) [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (n : ℕ)
    (hn : Algebra.trdeg k A = n) (p : Ideal A) [p.IsPrime] (hp : p.height = 1) :
    ∃ z : Fin (n - 1) → A,
      ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → aeval z P ∉ p := by
  obtain ⟨d, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin d) k
  algebraize [g.toRingHom]
  have : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : Module.Finite P A := hfin
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hinj
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hd : n = d := by
    have h1 : Algebra.trdeg k P = d := by simp [P, MvPolynomial.trdeg_of_isDomain]
    have h2 : Algebra.trdeg P A = 0 := trdeg_eq_zero
    have := trdeg_add_eq k P (A := A)
    rw [h1, h2, add_zero, hn] at this
    exact_mod_cast this.symm
  subst hd
  set q := p.under P
  have q_ne_bot_2 : q ≠ ⊥ := Ideal.under_ne_bot P (p.ne_bot_of_height_eq_one hp)
  have hq : q.height = 1 := by
    refine le_antisymm ?_ ?_
    · rw [← hp, Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q p]
      exact le_self_add
    · rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
      exact q_ne_bot_2
  obtain ⟨h, h_choose_bound, eval_nonzero_3⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot inferInstance q_ne_bot_2
  have hqs := q.eq_span_singleton_of_height_eq_one hq h_choose_bound eval_nonzero_3
  obtain ⟨i, hi⟩ := nonunit_mv_poly_has_nonzero_degree eval_nonzero_3.ne_zero eval_nonzero_3.not_isUnit
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  rw [Nat.add_sub_cancel]
  refine ⟨fun j => g (X (i.succAbove j)), fun F hF hmem => ?_⟩
  have complex_sign_to_zmod2 : aeval (fun j => g (X (i.succAbove j))) F = g (rename i.succAbove F) := by
    have he : (aeval fun j => g (X (i.succAbove j)) : MvPolynomial (Fin m) k →ₐ[k] A) =
        g.comp (rename i.succAbove) := by
      ext j
      simp
    exact DFunLike.congr_fun he F
  have h_eval_in_ideal_2 : rename i.succAbove F ∈ q := by
    rw [Ideal.mem_comap]
    rw [complex_sign_to_zmod2] at hmem
    exact hmem
  rw [hqs, Ideal.mem_span_singleton] at h_eval_in_ideal_2
  obtain ⟨c, hc⟩ := h_eval_in_ideal_2
  have hF0 : rename i.succAbove F ≠ 0 := fun h0 =>
    hF (rename_injective _ Fin.succAbove_right_injective (h0.trans (map_zero _).symm))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact hF0 hc
  have total_coeff_degree := degreeOf_mul_eq (n := i) eval_nonzero_3.ne_zero hc0
  rw [← hc] at total_coeff_degree
  have house_zero_eq_zero_house_function_and_theta_polynomials : degreeOf i (rename i.succAbove F) = 0 := by
    rw [degreeOf_eq_sup]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun e he => ?_)
    rw [support_rename_of_injective Fin.succAbove_right_injective, Finset.mem_image] at he
    obtain ⟨e', -, rfl⟩ := he
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    exact Fin.succAbove_ne i j hj
  omega

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem subalgebra_is_fraction_ring_kahler_differential_scheme_theory {n : ℕ} {A : Subalgebra k K}
    (hA : smooth_affine_conditions_n n A) : IsFractionRing A K := by
  have : FaithfulSMul A K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨a, s, ha, hs, -, rfl⟩ := hA.2.1 z
  exact ⟨⟨a, ha⟩, ⟨s, hs⟩, rfl⟩

private theorem subalgebra_transdeg_eq_n {n : ℕ} {A : Subalgebra k K} (hA : smooth_affine_conditions_n n A)
    (h : has_transcendence_basis k K n) : Algebra.trdeg k A = n := by
  have := subalgebra_is_fraction_ring_kahler_differential_scheme_theory hA
  have : FaithfulSMul A K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  have : FaithfulSMul k A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k _).injective
  have : Algebra.IsAlgebraic A K :=
    IsLocalization.isAlgebraic K (nonZeroDivisors A)
  obtain ⟨s, hs⟩ := h
  have h1 := hs.cardinalMk_eq_trdeg
  have h2 := trdeg_add_eq k A (A := K)
  have h3 : Algebra.trdeg A K = 0 := trdeg_eq_zero
  rw [h3, add_zero, ← h1] at h2
  simpa using h2

theorem height_one_prime_is_valuation_subring_theorem : height_one_prime_is_valuation_subring := by
  intro k K _ _ _ _ n A hY pred_trace p hp
  have hfr : IsFractionRing A K := subalgebra_is_fraction_ring_kahler_differential_scheme_theory hY
  have hft : Algebra.FiniteType k A := ⟨(Subalgebra.fg_top A).mpr hY.1⟩
  have hle : p.asIdeal.primeCompl ≤ nonZeroDivisors A :=
    p.asIdeal.primeCompl_le_nonZeroDivisors
  set L := Localization.subalgebra.ofField K p.asIdeal.primeCompl hle
  have kernel_nonzero : ∀ s : A, s ∉ p.asIdeal → (s : K) ≠ 0 := fun s hs h0 =>
    hs (by rw [show s = 0 from Subtype.ext h0]; exact p.asIdeal.zero_mem)
  have h_residual_in_adjoin : ∀ x : K, x ∈ L ↔ x ∈ subalgebra_localization_denominators A p := by
    intro x
    change (∃ (a s : A) (_ : s ∈ p.asIdeal.primeCompl),
      x = algebraMap A K a * (algebraMap A K s)⁻¹) ↔ _
    constructor
    · rintro ⟨a, s, hs, rfl⟩
      refine ⟨s, hs, ?_⟩
      change (s : K) * ((a : K) * (s : K)⁻¹) ∈ A
      rw [mul_left_comm, mul_inv_cancel₀ (kernel_nonzero s hs), mul_one]
      exact a.2
    · rintro ⟨s, hs, hsx⟩
      refine ⟨⟨_, hsx⟩, s, hs, ?_⟩
      change x = (s : K) * x * (s : K)⁻¹
      rw [mul_comm (s : K) x, mul_assoc, mul_inv_cancel₀ (kernel_nonzero s hs), mul_one]
  have := hY.2.2.1 p
  have hreg : IsRegularLocalRing L :=
    IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal) L).toRingEquiv
  have hdim : ringKrullDim L = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal L, hp]
    rfl
  have bounded_integer_matrix_span : ¬ IsField L := fun h => by
    let := h.toField
    rw [ringKrullDim_eq_zero_of_field L] at hdim
    exact zero_ne_one hdim
  have cotangent_dim_one : Module.finrank (IsLocalRing.ResidueField L) (IsLocalRing.CotangentSpace L) = 1 := by
    have := (IsRegularLocalRing.iff_finrank_cotangentSpace L).mp hreg
    rw [hdim] at this
    exact_mod_cast this
  have complex_sign_to_zmod2 : ValuationRing L := ((IsDiscreteValuationRing.TFAE L bounded_integer_matrix_span).out 2 6).mpr cotangent_dim_one
  have neg_low_s : ∀ x : K, x ∈ L.toSubring ∨ x⁻¹ ∈ L.toSubring := fun x => by
    rcases ValuationRing.isInteger_or_isInteger L x with ⟨y, hy⟩ | ⟨y, hy⟩
    · left
      rw [← hy]
      exact y.2
    · right
      rw [← hy]
      exact y.2
  set O := ValuationSubring.ofSubring L.toSubring neg_low_s
  have val_le_one_imp_mem : ∀ x : K, x ∈ O ↔ x ∈ subalgebra_localization_denominators A p := h_residual_in_adjoin
  have hA : ∀ a : A, (a : K) ∈ O := fun a =>
    (val_le_one_imp_mem _).mpr ⟨1, p.asIdeal.primeCompl.one_mem, by simp⟩
  obtain ⟨z, hz⟩ :=
    height_one_prime_avoids_polynomial_image k A n (subalgebra_transdeg_eq_n hY pred_trace) p.asIdeal hp
  refine ⟨O, ⟨fun a => hA (algebraMap k A a), fun htop => ?_, fun j => (z j : K),
    fun j => hA (z j), fun P hP => ?_⟩, Set.ext val_le_one_imp_mem⟩
  · obtain ⟨t, htp, height_of_finite_family_nonneg⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (p.asIdeal.ne_bot_of_height_eq_one hp)
    have t_ne_zero_3 : (t : K) ≠ 0 := fun h => height_of_finite_family_nonneg (Subtype.ext h)
    have hmem : (t : K)⁻¹ ∈ O := by
      rw [htop]
      exact ValuationSubring.mem_top _
    obtain ⟨s, hs, hst⟩ := (val_le_one_imp_mem _).mp hmem
    apply hs
    have hs' : s = ⟨_, hst⟩ * t := Subtype.ext (by
      change (s : K) = (s : K) * (t : K)⁻¹ * t
      rw [mul_assoc, inv_mul_cancel₀ t_ne_zero_3, mul_one])
    rw [hs']
    exact p.asIdeal.mul_mem_left _ htp
  · set w := aeval z P
    have hw := hz P hP
    have homogeneous_form_eval_diophantine_approximation_main_2 : aeval (fun j => (z j : K)) P = (w : K) :=
      (DFunLike.congr_fun (MvPolynomial.comp_aeval (R := k) z A.val) P).symm
    rw [homogeneous_form_eval_diophantine_approximation_main_2]
    have hw0 := kernel_nonzero w hw
    have hinv : (w : K)⁻¹ ∈ O :=
      (val_le_one_imp_mem _).mpr ⟨w, hw, by rw [mul_inv_cancel₀ hw0]; exact one_mem _⟩
    exact (O.valuation_eq_one_iff ⟨_, hA w⟩).mp
      (isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hw0)⟩)

end bounded_height_framework.V.extended_scheme_height_properties
