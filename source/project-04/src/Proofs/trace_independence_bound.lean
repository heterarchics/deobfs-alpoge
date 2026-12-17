import Proofs.integrality_degree_bound
import Proofs.taylor_coefficient_degree

open bounded_height_framework.main_multivariable_approximation bounded_height_framework.V.extended_scheme_height_properties MvPolynomial

namespace bounded_height_framework.main_multivariable_approximation.valuation_bound_integrality

variable {k K F : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {m : ℕ} {ξ : Fin (m + 1) → K}
  [Algebra (MvPolynomial (Fin (m + 1)) k) K] [Field F] [Algebra (MvPolynomial (Fin (m + 1)) k) F]
  [IsFractionRing (MvPolynomial (Fin (m + 1)) k) F] [Algebra F K]
  [IsScalarTower (MvPolynomial (Fin (m + 1)) k) F K] [FiniteDimensional F K]

omit [CharZero k] [Algebra k K] [IsFractionRing (MvPolynomial (Fin (m + 1)) k) F]
  [FiniteDimensional F K] in
theorem trace_mul_algebraMap (q : MvPolynomial (Fin (m + 1)) k) (w : K) :
    Algebra.trace F K (algebraMap (MvPolynomial (Fin (m + 1)) k) K q * w) =
      algebraMap (MvPolynomial (Fin (m + 1)) k) F q * Algebra.trace F K w := by
  rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin (m + 1)) k) F K, ← Algebra.smul_def,
    LinearMap.map_smul, smul_eq_mul]

theorem linear_independence_bound_valuation_bound_integrality (h_irred_poly : irreducible_polynomial_characterization) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin (m + 1)) k) K p = aeval ξ p)
    {ι : Type} [Fintype ι] (bv : ι → K) (Δ : MvPolynomial (Fin (m + 1)) k) (hΔ : Δ ≠ 0)
    (h_matrix_identity_2 : ∀ z : K, (∀ a, Algebra.trace F K (z * bv a) ∈
      (algebraMap (MvPolynomial (Fin (m + 1)) k) F).range) →
        IsIntegral (MvPolynomial (Fin (m + 1)) k)
          (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * z))
    {C0 : ℕ} (valuation_compat_4 : ∀ a, valuation_bound_def k ξ C0 (bv a)) (Y : presentation_data_descent_data_frobenius_lifting k K) (h : MvPolynomial (Fin (m + 1)) k)
    (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) (hhx : ∀ b, IsIntegral (MvPolynomial (Fin (m + 1)) k)
      (algebraMap (MvPolynomial (Fin (m + 1)) k) K h * Y.x b))
    {E j i r : ℕ} (s : Fin r → K) (h0 : ∀ t, bounded_degree_polynomial_family k Y.x ξ E j t → t = 0)
    (h_linear_map_3 : LinearIndependent k s) (hs : ∀ a, bounded_degree_polynomial_family k Y.x ξ E (j + i) (s a)) :
    r ≤ Fintype.card ι * (i * (j + i + C0 + 1) ^ m) := by
  classical
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  have hinj := alg_map_injective_valuation_bound_integrality hξ hφ
  have alg_map_injective := IsFractionRing.injective (MvPolynomial (Fin (m + 1)) k) F
  obtain ⟨a, ha⟩ := exists_linear_factor_not_dividing (mul_ne_zero hΔ height_bound_with_discriminant_height_and_lattice_definitions)
  have ring_equiv_mul_div_identity : Prime (X 0 - C a : MvPolynomial (Fin (m + 1)) k) := X0_minus_Ca_is_prime a
  have hlg : ¬ (X 0 - C a) ∣ Δ * h ^ E := by
    intro hd
    rcases ring_equiv_mul_div_identity.dvd_or_dvd hd with h1 | h1
    · exact ha (dvd_mul_of_dvd_left h1 _)
    · exact ha (dvd_mul_of_dvd_right (ring_equiv_mul_div_identity.dvd_of_dvd_pow h1) _)
  have pred_trace : ∀ w, valuation_bound_def k ξ (j + i) w → ∀ e, ∃ p : MvPolynomial (Fin (m + 1)) k,
      p.totalDegree ≤ j + i + C0 ∧ Algebra.trace F K (w * bv e) =
        algebraMap (MvPolynomial (Fin (m + 1)) k) F p :=
    fun w hw e => trace_as_polynomial_image h_irred_poly hξ hφ (hw.mul (valuation_compat_4 e))
  choose p hpdeg hp using fun α => pred_trace (s α) (bounded_degree_polynomial_family.base_preimage Y (hs α))
  let v : Fin r → (ι × (Fin i × (Fin m → Fin (j + i + C0 + 1))) → k) :=
    fun α cylinder_indicator => taylor_coefficient_linear_map_valuation_bound_integrality a i (j + i + C0) (p α cylinder_indicator.1) cylinder_indicator.2
  by_contra hr
  rw [not_le] at hr
  have hnot : ¬ LinearIndependent k v := by
    intro fatou_component
    have := fatou_component.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fun] at this
    omega
  obtain ⟨c, hc, α0, hα0⟩ := Fintype.not_linearIndependent_iff.1 hnot
  have hzs : bounded_degree_polynomial_family k Y.x ξ E (j + i) (∑ α, algebraMap k K (c α) * s α) :=
    bounded_degree_polynomial_family.linear_combination_preserves_property_valuation_bound_integrality c s hs
  have norm_nonneg_z : ∑ α, algebraMap k K (c α) * s α ≠ 0 := by
    intro hz
    have := Fintype.linearIndependent_iff.1 h_linear_map_3 c (by simpa [Algebra.smul_def] using hz)
    exact hα0 (this α0)
  choose smul_zero_is_zero h_smul_zero hpz using pred_trace _ (bounded_degree_polynomial_family.base_preimage Y hzs)
  have boolean_weight : ∀ c : k, algebraMap k K c = algebraMap (MvPolynomial (Fin (m + 1)) k) K (C c) :=
    fun c => by rw [hφ, aeval_C]
  have smul_zero_expansion : ∀ e, smul_zero_is_zero e = ∑ α, C (c α) * p α e := by
    intro e
    apply alg_map_injective
    rw [← hpz e, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [RingHom.map_mul (algebraMap _ F), ← hp α e, boolean_weight, mul_assoc, trace_mul_algebraMap]
  have ideal_restriction_norm_bound : ∀ e, taylor_coefficient_linear_map_valuation_bound_integrality a i (j + i + C0) (smul_zero_is_zero e) = 0 := by
    intro e
    funext t
    have := congrFun hc (e, t)
    rw [smul_zero_expansion e, map_sum]
    simpa [v, C_mul', map_smul] using this
  have hdvd : ∀ e, (X 0 - C a) ^ i ∣ smul_zero_is_zero e := fun e => taylor_coefficients_vanish_implies_divisibility (h_smul_zero e) (ideal_restriction_norm_bound e)
  choose q hq using hdvd
  have h_last_bound_2 : algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 ring_equiv_mul_div_identity.ne_zero
  set z := ∑ α, algebraMap k K (c α) * s α with z_def_2
  set u := (algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ^ i)⁻¹ * z with h_u_exists_2
  have hzu : z = algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ^ i * u := by
    rw [h_u_exists_2, mul_inv_cancel_left₀ (pow_ne_zero _ h_last_bound_2)]
  have h_is_integral_16 : IsIntegral (MvPolynomial (Fin (m + 1)) k)
      (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * u) := by
    apply h_matrix_identity_2
    intro e
    refine ⟨q e, ?_⟩
    have h1 := hpz e
    rw [hq e, RingHom.map_mul (algebraMap _ F), hzu, mul_assoc, ← map_pow (algebraMap _ K),
      trace_mul_algebraMap] at h1
    exact (mul_left_cancel₀ ((map_ne_zero_iff _ alg_map_injective).2 (pow_ne_zero _ ring_equiv_mul_div_identity.ne_zero)) h1).symm
  have hus : bounded_degree_polynomial_family k Y.x ξ E j u := by
    intro b
    change valuation_bound_def k ξ j _
    refine linear_prime_cancellation (F := F) h_irred_poly hξ hφ ring_equiv_mul_div_identity (X0_minus_Ca_total_degree a) hlg (i := i) ?_ ?_
    · have := hzs b
      rw [hzu, mul_assoc] at this
      exact this
    · have : algebraMap (MvPolynomial (Fin (m + 1)) k) K (Δ * h ^ E) * (u * Y.x b ^ E) =
          (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * u) *
            (algebraMap (MvPolynomial (Fin (m + 1)) k) K h * Y.x b) ^ E := by
        rw [map_mul, map_pow]
        ring
      rw [this]
      exact h_is_integral_16.mul ((hhx b).pow E)
  apply norm_nonneg_z
  rw [hzu, h0 u hus, mul_zero]

end bounded_height_framework.main_multivariable_approximation.valuation_bound_integrality
