module
public import Proofs.dual_derivations_transcendence_2

@[expose] public section

namespace bounded_height_framework_2.V.derivation_logarithmic_matrix

open MvPolynomial

theorem prime_has_nonzero_partial_derivative_derivation_logarithmic_matrix {σ k : Type} [Field k] [CharZero k] {q : MvPolynomial σ k} (hq : Prime q) :
    ∃ i, ¬ q ∣ pderiv i q := by
  classical
  have zero_character_bounded_denominator : q ≠ 0 := hq.ne_zero
  obtain ⟨i, hi⟩ : ∃ i, 0 < degreeOf i q := by
    by_contra h
    push Not at h
    have hc : q = C (q.coeff 0) := by
      ext m
      rw [coeff_C]
      split_ifs with hm
      · subst hm; rfl
      · by_contra hc
        apply hm
        ext j
        have h1 := monomial_le_degreeOf j (mem_support_iff.mpr hc)
        have h2 := h j
        show (0 : ℕ) = m j
        omega
    have h0 : q.coeff 0 ≠ 0 := fun h0 => zero_character_bounded_denominator (by rw [hc, h0, map_zero])
    apply hq.not_isUnit
    rw [hc]
    exact (Ne.isUnit h0).map C
  obtain ⟨m, hm, hmi⟩ : ∃ m ∈ q.support, degreeOf i q ≤ m i := by
    by_contra h
    push Not at h
    exact lt_irrefl _ ((degreeOf_lt_iff hi).mpr h)
  have integrality_iff_real_cast : q.coeff m ≠ 0 := mem_support_iff.mp hm
  have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  have moller_character_formula : pderiv i q ≠ 0 := by
    intro h
    have h1 : (pderiv i q).coeff (m - Finsupp.single i 1) = 0 := by rw [h]; simp
    rw [coeff_pderiv, hm'] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact integrality_iff_real_cast h2
    · exact Nat.cast_add_one_ne_zero _ h2
  have hlt : degreeOf i (pderiv i q) < degreeOf i q := by
    rw [degreeOf_lt_iff hi]
    intro m' h_m_lt_z
    have h1 : (pderiv i q).coeff m' ≠ 0 := mem_support_iff.mp h_m_lt_z
    rw [coeff_pderiv] at h1
    have h3 := monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul h1))
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h3
    omega
  refine ⟨i, fun ⟨r, hr⟩ => ?_⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact moller_character_formula hr
  have h1 := degreeOf_mul_eq (n := i) zero_character_bounded_denominator hr0
  rw [← hr] at h1
  omega

theorem integral_over_smaller_subalgebra {K κ : Type} [Field K] [CharZero K] [Field κ] [Algebra κ K] {S₁ : Subalgebra κ K}
    {S₂ : Subalgebra ℚ K} (h : ∀ x ∈ S₁, x ∈ S₂) {y : K} (hy : IsIntegral S₁ y) : IsIntegral S₂ y := by
  obtain ⟨p, hp, hpy⟩ := hy
  let f : S₁ →+* S₂ :=
    { toFun := fun x => ⟨x, h x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨p.map f, hp.map f, ?_⟩
  have hf : (algebraMap S₂ K).comp f = algebraMap S₁ K := RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map, hf]
  exact hpy

theorem sum_of_derivations_eval {K ι : Type} [Field K] [CharZero K] (S : Finset ι) (c : ι → K)
    (D : ι → Derivation ℚ K K) (x : K) : (∑ j ∈ S, c j • D j) x = ∑ j ∈ S, c j * D j x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

theorem place_condition_main : place_condition_proposition := by
  intro dual loc norm pole K _ _ κ hfg A hA ρ hρ
  obtain ⟨s, T, hT, h_transpose_eq, h_nonneg_product_10⟩ := norm K κ hfg A hA ρ hρ
  obtain ⟨q, v, R, B, e, hq, h_weight_cond_2, h_val_pos, hR, hB, hBe, h_mu_prop_3, hunit⟩ := pole K κ hfg s T hT ρ h_nonneg_product_10
  obtain ⟨D, mul_ineq, h_d_in_adjoin⟩ := dual K κ (Fin s) T hT
  have hinj : ∀ p : MvPolynomial (Fin s) κ, aeval T p = 0 → p = 0 := fun p h =>
    hT.1 (h.trans (map_zero _).symm)
  have kernel_nonzero : ∀ b : MvPolynomial (Fin s) κ, ¬ q ∣ b → aeval T b ≠ 0 := fun b hb h =>
    hb (by rw [hinj b h]; exact dvd_zero q)
  have aeval_mem : ∀ p : MvPolynomial (Fin s) κ, aeval T p ∈ R := fun p =>
    (hR _).mpr ⟨p, 1, fun h => hq.not_isUnit (isUnit_of_dvd_one h), by rw [map_one, mul_one]⟩
  have inv_pos_r : ∀ b : MvPolynomial (Fin s) κ, ¬ q ∣ b → (aeval T b)⁻¹ ∈ R := fun b hb =>
    (hR _).mpr ⟨1, b, hb, by rw [map_one, inv_mul_cancel₀ (kernel_nonzero b hb)]⟩
  have h_subalgebra_le : R ≤ B := fun r hr => (hB r).mpr (isIntegral_algebraMap (R := R) (A := K) (x := ⟨r, hr⟩))
  have eval_eq_value : ∀ r ∈ R, v r ≤ 1 := fun r hr => h_mu_prop_3 r (h_subalgebra_le hr)
  have h_d : ∀ i (p : MvPolynomial (Fin s) κ), D i (aeval T p) = aeval T (pderiv i p) := by
    intro i p
    induction p using MvPolynomial.induction_on
    next a =>
      rw [aeval_C, pderiv_C, map_zero]
      exact mul_ineq i _ a.2
    next p p' hp hp' =>
      rw [map_add, map_add, map_add, map_add, hp, hp']
    next p j hp =>
      simp only [map_mul, map_add, aeval_X, Derivation.leibniz, smul_eq_mul, hp, h_d_in_adjoin, pderiv_X]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
  refine ⟨v.valuationSubring, fun a ha => (v.mem_valuationSubring_iff a).mpr ?_, ?_, ?_⟩
  · have hsub : ∀ x ∈ Algebra.adjoin κ (Set.range T), x ∈ R := by
      intro x hx
      rw [Algebra.adjoin_range_eq_range_aeval] at hx
      obtain ⟨p, rfl⟩ := hx
      exact aeval_mem p
    exact h_mu_prop_3 a ((hB a).mpr (integral_over_smaller_subalgebra hsub (h_transpose_eq a ha)))
  · rw [v.mem_valuationSubring_iff]
    exact not_le.mpr h_weight_cond_2
  intro δ hδ
  obtain ⟨E₀, h_disjoint_surj_2⟩ : ∃ E₀ : Derivation ℚ K K, E₀ = ∑ j, δ (T j) • D j := ⟨_, rfl⟩
  have h_e0_eq_sum : ∀ x, E₀ x = ∑ j, δ (T j) * D j x := fun x => by
    rw [h_disjoint_surj_2, sum_of_derivations_eval]
  have h_vanishes : ∀ x ∈ κ, E₀ x = 0 := fun x hx => by
    have hz : ∀ j, D j x = 0 := fun j => mul_ineq j x hx
    simp [h_e0_eq_sum, hz]
  have h_delta_zero : ∀ k, (δ - E₀) (T k) = 0 := fun k => by
    rw [Derivation.sub_apply, h_e0_eq_sum]
    simp [h_d_in_adjoin]
  have delta_minus_e0_surj : ∀ p : MvPolynomial (Fin s) κ, ∃ p' : MvPolynomial (Fin s) κ, (δ - E₀) (aeval T p) = aeval T p' := by
    intro p
    induction p using MvPolynomial.induction_on
    next a =>
      refine ⟨C ⟨δ a, hδ _ a.2⟩, ?_⟩
      rw [aeval_C, aeval_C, Derivation.sub_apply, h_vanishes (algebraMap κ K a) a.2, sub_zero]
      rfl
    next p p' hp hp' =>
      obtain ⟨r, hr⟩ := hp
      obtain ⟨r', hr'⟩ := hp'
      exact ⟨r + r', by rw [map_add, map_add, map_add, hr, hr']⟩
    next p j hp =>
      obtain ⟨r, hr⟩ := hp
      refine ⟨X j * r, ?_⟩
      rw [map_mul, aeval_X, Derivation.leibniz, h_delta_zero j, hr, smul_zero, zero_add, smul_eq_mul, map_mul, aeval_X]
  obtain ⟨i, hi⟩ := prime_has_nonzero_partial_derivative_derivation_logarithmic_matrix hq
  obtain ⟨val_in_ring_of_int, haq⟩ := delta_minus_e0_surj q
  have hu : aeval T (pderiv i q) ≠ 0 := kernel_nonzero _ hi
  obtain ⟨E, hE⟩ : ∃ E : Derivation ℚ K K, E = E₀ + (aeval T val_in_ring_of_int / aeval T (pderiv i q)) • D i := ⟨_, rfl⟩
  have hd : ∀ x, (δ - E) x = (δ - E₀) x - aeval T val_in_ring_of_int / aeval T (pderiv i q) * D i x := fun x => by
    rw [hE, Derivation.sub_apply, Derivation.sub_apply, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
    ring
  have vanishes_on_subfield : derivation_vanishes_on_subfield_derivation_logarithmic_matrix κ E := fun x hx => by
    rw [hE, Derivation.add_apply, Derivation.smul_apply, h_vanishes x hx, mul_ineq i x hx, smul_zero, add_zero]
  have h_mapped_poly_degree : ∀ p : MvPolynomial (Fin s) κ, (δ - E) (aeval T p) ∈ R := fun p => by
    obtain ⟨r, hr⟩ := delta_minus_e0_surj p
    rw [hd, hr, h_d, div_eq_mul_inv]
    exact R.sub_mem (aeval_mem r) (R.mul_mem (R.mul_mem (aeval_mem val_in_ring_of_int) (inv_pos_r _ hi)) (aeval_mem _))
  have hdR : ∀ r ∈ R, (δ - E) r ∈ R := fun r hr => by
    obtain ⟨a, b, hb, hab⟩ := (hR r).mp hr
    have h1 := congrArg (fun x => (δ - E) x) hab
    simp only [Derivation.leibniz, smul_eq_mul] at h1
    have h2 : (δ - E) r = ((δ - E) (aeval T a) - r * (δ - E) (aeval T b)) * (aeval T b)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (kernel_nonzero b hb)]
      linear_combination h1
    rw [h2]
    exact R.mul_mem (R.sub_mem (h_mapped_poly_degree a) (R.mul_mem hr (h_mapped_poly_degree b))) (inv_pos_r b hb)
  have d_le_b : ∃ N, ∀ b ∈ B, v ((δ - E) b) ≤ N := by
    refine ⟨max 1 (e.sup fun x => v ((δ - E) x)), fun b hb => ?_⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ((hBe b).mp hb)
    · intro x hx
      exact le_max_of_le_right (Finset.le_sup (f := fun x => v ((δ - E) x)) (Finset.mem_coe.mp hx))
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact v.map_add_le hx hy
    · intro r x hx ih
      rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine v.map_add_le ?_ ?_
      · rw [map_mul]
        calc v (algebraMap R K r) * v ((δ - E) x) ≤ 1 * max 1 (e.sup fun x => v ((δ - E) x)) :=
              mul_le_mul' (eval_eq_value _ r.2) ih
          _ = _ := one_mul _
      · rw [map_mul]
        calc v x * v ((δ - E) (algebraMap R K r)) ≤ 1 * 1 :=
              mul_le_mul' (h_mu_prop_3 x ((hBe x).mpr hx)) (eval_eq_value _ (hdR _ r.2))
          _ = 1 := one_mul _
          _ ≤ _ := le_max_left _ _
  have h_q_in_omega_set : (δ - E) (aeval T q) = 0 := by
    rw [hd, haq, h_d, div_mul_cancel₀ _ hu, sub_self]
  have hfin := loc K v R B h_subalgebra_le h_mu_prop_3 (fun b hb => (hB b).mp hb) hunit (δ - E) (fun r hr => eval_eq_value _ (hdR r hr)) d_le_b
    (aeval T q) (fun h => hq.ne_zero (hinj q h)) h_val_pos h_q_in_omega_set
  exact ⟨E, vanishes_on_subfield, fun x => (v.mem_valuationSubring_iff _).mpr (hfin x)⟩

end bounded_height_framework_2.V.derivation_logarithmic_matrix
