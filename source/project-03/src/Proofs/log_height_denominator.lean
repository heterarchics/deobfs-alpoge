module
public import Proofs.gaussian_theta_degree_bound
public import Proofs.number_field_height_extension

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial NumberField Height Module height_bound_roth_theorem IsDedekindDomain

private lemma log_denominator_bounded_by_log_height (r : ℚ) : Real.log r.den ≤ logHeight ![(1 : ℚ), r] := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]
  apply Real.log_le_log (by exact_mod_cast r.den_pos)
  exact_mod_cast le_max_right _ _

private lemma log_abs_value_bounded_by_log_height (r : ℚ) :
    Real.log (max 1 |(r : ℝ)|) ≤ logHeight ![(1 : ℚ), r] := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]
  apply Real.log_le_log (by positivity)
  have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have habs : |(r : ℝ)| ≤ |(r.num : ℝ)| := by
    rw [Rat.cast_def, abs_div, abs_of_pos (by positivity : (0 : ℝ) < r.den)]
    exact div_le_self (abs_nonneg _) hd
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact max_le (le_max_of_le_right hd) (le_max_of_le_left habs)

private lemma common_denominator_existence_gaussian_theta_transformations {ι : Type} [Fintype ι] (r : ι → ℚ) (S : Finset ℕ) (c₀ : ℕ)
    (hS : ∀ q ∈ S, q.Prime)
    (boolean_component_weight : ∀ q ∈ S, ∀ i, padicValNat q (r i).den ≤ padicValNat q c₀) (B : ℝ)
    (hB : ∀ i, logHeight ![(1 : ℚ), r i] ≤ B) :
    ∃ n : ℕ, 0 < n ∧ (∀ q ∈ S, padicValNat q n ≤ padicValNat q c₀) ∧
      Real.log n ≤ Fintype.card ι * B ∧
      ∀ i, ∃ N : ℤ, (N : ℚ) / n = r i ∧ bounded_height_framework.negation_vector N ≤ (Fintype.card ι + 1) * B := by
  classical
  set n := Finset.univ.lcm (fun i => (r i).den) with hn
  have h_lcm_ne_zero : ∀ s : Finset ι, s.lcm (fun i => (r i).den) ≠ 0 := fun s => by
    rw [Ne, Finset.lcm_eq_zero_iff]; simp [Rat.den_ne_zero]
  have quadratic_form_real_part_nonnegativity : 0 < n := Nat.pos_of_ne_zero (h_lcm_ne_zero _)
  have hdvd : ∀ i, (r i).den ∣ n := fun i => Finset.dvd_lcm (Finset.mem_univ i)
  have nonvanishing_log_representation : Real.log n ≤ Fintype.card ι * B := by
    have hle : n ≤ ∏ i, (r i).den :=
      Nat.le_of_dvd (Finset.prod_pos fun i _ => (r i).den_pos) (Finset.lcm_dvd_prod _ _)
    calc Real.log n ≤ Real.log ((∏ i, (r i).den : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast quadratic_form_real_part_nonnegativity) (by exact_mod_cast hle)
      _ = ∑ i, Real.log (r i).den := by
          push_cast; rw [Real.log_prod]; intro i _; have := (r i).den_pos; positivity
      _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => (log_denominator_bounded_by_log_height _).trans (hB i)
      _ = _ := by simp
  refine ⟨n, quadratic_form_real_part_nonnegativity, ?_, nonvanishing_log_representation, ?_⟩
  · intro q hq
    have hp := hS q hq
    have key : ∀ s : Finset ι,
        (s.lcm fun i => (r i).den).factorization q ≤ padicValNat q c₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.lcm_insert]
        change (Nat.lcm (r a).den (s.lcm fun i => (r i).den)).factorization q ≤ _
        rw [Nat.factorization_lcm (r a).den_ne_zero (h_lcm_ne_zero s), Finsupp.sup_apply]
        exact max_le (by rw [Nat.factorization_def _ hp]; exact boolean_component_weight q hq a) ih
    rw [← Nat.factorization_def _ hp]; exact key _
  · intro i
    obtain ⟨k, hk⟩ := hdvd i
    have hden : ((r i).den : ℝ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
    have term_effcmk : (((k : ℤ) * (r i).num : ℤ) : ℝ) = n * (r i : ℝ) := by
      rw [hk, Rat.cast_def]; push_cast; field_simp
    refine ⟨k * (r i).num, ?_, ?_⟩
    · have : ((((k : ℤ) * (r i).num : ℤ) : ℚ) / n : ℚ) = r i := by
        have den_le_n : ((r i).den : ℚ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
        have transition_matrix_existence : (k : ℚ) ≠ 0 := by
          rintro h; simp only [Nat.cast_eq_zero] at h; subst h; simp at hk; omega
        rw [hk]; push_cast
        rw [mul_comm ((r i).den : ℚ), mul_div_mul_left _ _ transition_matrix_existence, Rat.num_div_den]
      exact this
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast quadratic_form_real_part_nonnegativity
      have hmax : max 1 |(((k : ℤ) * (r i).num : ℤ) : ℝ)| ≤ n * max 1 |(r i : ℝ)| := by
        rw [term_effcmk, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < n)]
        exact max_le (by nlinarith [le_max_left (1 : ℝ) |(r i : ℝ)|])
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
      unfold bounded_height_framework.negation_vector
      calc Real.log (max 1 |(((k : ℤ) * (r i).num : ℤ) : ℝ)|)
          ≤ Real.log (n * max 1 |(r i : ℝ)|) := Real.log_le_log (by positivity) hmax
        _ = Real.log n + Real.log (max 1 |(r i : ℝ)|) := by
            rw [Real.log_mul (by positivity) (by positivity)]
        _ ≤ Fintype.card ι * B + B := add_le_add nonvanishing_log_representation ((log_abs_value_bounded_by_log_height _).trans (hB i))
        _ = _ := by ring

private lemma padic_val_lower_bound_denominator {q : ℕ} [hq : Fact q.Prime] {r : ℚ} {m : ℕ}
    (h : r ≠ 0 → -(m : ℤ) ≤ padicValRat q r) : padicValNat q r.den ≤ m := by
  by_cases hd : q ∣ r.den
  · have hr : r ≠ 0 := by
      rintro rfl; simp only [Rat.den_zero, Nat.dvd_one] at hd; exact hq.out.ne_one hd
    have hnum : ¬ q ∣ r.num.natAbs := fun hn =>
      hq.out.ne_one ((Nat.Coprime.coprime_dvd_left hn r.reduced).eq_one_of_dvd hd)
    have h1 := h hr
    have h0 : padicValInt q r.num = 0 :=
      padicValInt.eq_zero_of_not_dvd (by rwa [Int.natCast_dvd])
    simp only [padicValRat, h0] at h1
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hd]; exact Nat.zero_le _

section section_ctx_6

variable {K : Type} [Field K] [NumberField K]

private lemma integral_element_valuation_bounded_gaussian_theta_transformations {x : K} (hx : IsIntegral ℤ x)
    (w : HeightOneSpectrum (𝓞 K)) : w.valuation K x ≤ 1 := by
  have : x = algebraMap (𝓞 K) K (⟨x, hx⟩ : 𝓞 K) := rfl
  rw [this]; exact w.valuation_le_one _

private lemma valuation_of_coprime_integer_gaussian_theta_transformations {q m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m)
    (w : HeightOneSpectrum (𝓞 K)) (hw : (q : 𝓞 K) ∈ w.asIdeal) : w.valuation K m = 1 := by
  have hcop : IsCoprime (q : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hq).mpr hm)
  obtain ⟨a, b, hab⟩ := hcop.map (Int.castRingHom (𝓞 K))
  simp only [eq_intCast, Int.cast_natCast] at hab
  rw [show (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) by simp, w.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  intro hmw
  have : (1 : 𝓞 K) ∈ w.asIdeal :=
    hab ▸ add_mem (w.asIdeal.mul_mem_left _ hw) (w.asIdeal.mul_mem_left _ hmw)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)

private lemma valuation_of_power_outside_ideal {q : ℕ} (k : ℕ) (w : HeightOneSpectrum (𝓞 K))
    (hw : (q : 𝓞 K) ∉ w.asIdeal) : w.valuation K ((q : K) ^ k) = 1 := by
  rw [map_pow, show (q : K) = algebraMap (𝓞 K) K (q : 𝓞 K) by simp, w.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.mpr hw, one_pow]

private lemma clearing_denominators_at_prime {q : ℕ} (hq : q.Prime) {x : K}
    (hx : ∀ w : HeightOneSpectrum (𝓞 K), (q : 𝓞 K) ∈ w.asIdeal → w.valuation K x ≤ 1) :
    ∃ m : ℕ, ¬ q ∣ m ∧ IsIntegral ℤ ((m : K) * x) := by
  have halg : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨y, hy0, hy⟩ := halg.exists_integral_multiple
  obtain ⟨k, m, hm, integrality_result⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hy0) q
    hq.ne_one
  refine ⟨m, hm, ?_⟩
  have hyv : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K ((y.natAbs : K) * x) ≤ 1 := by
    intro w
    have h := integral_element_valuation_bounded_gaussian_theta_transformations hy w
    rw [zsmul_eq_mul] at h
    rcases Int.natAbs_eq y with hy' | hy'
    · rw [hy'] at h; simpa using h
    · rw [hy'] at h; simpa using h
  have hint : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K ((m : K) * x) ≤ 1 := by
    intro w
    by_cases hw : (q : 𝓞 K) ∈ w.asIdeal
    · rw [map_mul, valuation_of_coprime_integer_gaussian_theta_transformations hq hm w hw, one_mul]; exact hx w hw
    · have h2 := hyv w
      rw [integrality_result] at h2; push_cast at h2
      rwa [mul_assoc, map_mul, valuation_of_power_outside_ideal k w hw, one_mul] at h2
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K _ hint
  rw [← hz]; exact z.isIntegral_coe

private lemma valuation_bounded_by_integrality {q m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m) {x : K}
    (hx : IsIntegral ℤ ((m : K) * x)) (w : HeightOneSpectrum (𝓞 K))
    (hw : (q : 𝓞 K) ∈ w.asIdeal) : w.valuation K x ≤ 1 := by
  have h := integral_element_valuation_bounded_gaussian_theta_transformations hx w
  rwa [map_mul, valuation_of_coprime_integer_gaussian_theta_transformations hq hm w hw, one_mul] at h

end section_ctx_6

private lemma valuation_bound_transfer_algebra {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {q : ℕ} (hq : q.Prime) {x : L}
    (hx : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' (algebraMap L L' x) ≤ 1)
    (v : HeightOneSpectrum (𝓞 L)) (boolean_component_weight : (q : 𝓞 L) ∈ v.asIdeal) : v.valuation L x ≤ 1 := by
  obtain ⟨m, hm, hint⟩ := clearing_denominators_at_prime hq hx
  have : IsIntegral ℤ ((m : L) * x) := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ L L') (algebraMap L L').injective]
    simpa using hint
  exact valuation_bounded_by_integrality hq hm this v boolean_component_weight

private lemma minpoly_degree_equals_finite_rank_gaussian_theta_transformations {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : (minpoly ℚ θ).natDegree = finrank ℚ K := by
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral θ), hθ,
    IntermediateField.finrank_top']

private lemma power_basis_coefficient_uniqueness {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {c c' : Fin (finrank ℚ K) → ℚ}
    (h : ∑ k, (c k : K) * θ ^ (k : ℕ) = ∑ k, (c' k : K) * θ ^ (k : ℕ)) : c = c' := by
  have hli := (linearIndependent_pow (K := ℚ) θ).comp (Fin.cast (minpoly_degree_equals_finite_rank_gaussian_theta_transformations hθ).symm)
    (Fin.cast_injective _)
  have := Fintype.linearIndependent_iff.mp hli (fun k => c k - c' k) (by
    simp only [Function.comp_apply, Fin.val_cast, sub_smul, Finset.sum_sub_distrib, Rat.smul_def]
    exact sub_eq_zero.mpr h)
  funext k; exact sub_eq_zero.mp (this k)

private lemma minpoly_coeff_is_integer {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) (k : ℕ) :
    ((minpoly ℚ (θ : K)).coeff k).den = 1 := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe, Polynomial.coeff_map]
  simp

private lemma minpoly_from_integer_data {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {n : ℤ} {N : Fin (finrank ℚ K) → ℤ}
    (hN : ∀ k, (N k : ℚ) / n = (minpoly ℚ θ).coeff k) :
    minpoly ℚ θ = monic_poly_with_rational_coeffs (finrank ℚ K) n N := by
  conv_lhs => rw [(minpoly.monic (Algebra.IsIntegral.isIntegral θ)).as_sum]
  rw [minpoly_degree_equals_finite_rank_gaussian_theta_transformations hθ, monic_poly_with_rational_coeffs, ← Fin.sum_univ_eq_sum_range
    (fun k => Polynomial.C ((minpoly ℚ θ).coeff k) * Polynomial.X ^ k)]
  simp only [hN]

private lemma poly_expr_from_rational_coeffs {K : Type} [Field K] [CharZero K] {m : ℕ} {θ : K} {n : ℤ}
    {N : Fin m → ℤ} {c : Fin m → ℚ} {α : K} (hα : α = ∑ k, (c k : K) * θ ^ (k : ℕ))
    (hN : ∀ k, (N k : ℚ) / n = c k) : is_rational_linear_combination θ n N α := by
  rw [is_rational_linear_combination, hα]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hN k]; push_cast; rfl

private lemma valuation_bounded_on_mvpoly_eval {K : Type} [Field K] [NumberField K] {σ : Type}
    (w : HeightOneSpectrum (𝓞 K)) (P : MvPolynomial σ ℤ) (x : σ → K)
    (hx : ∀ i, w.valuation K (x i) ≤ 1) : w.valuation K (aeval x P) ≤ 1 := by
  have : aeval x P ∈ (w.valuation K).integer := by
    rw [aeval_def]
    exact eval₂_mem (fun i _ => by rw [eq_intCast]; exact intCast_mem _ _)
      (fun i => (Valuation.mem_integer_iff _ _).mpr (hx i))
  exact this

private lemma bounded_denominator_power_basis_expansion {K : Type} [Field K] [NumberField K] {S : Finset ℕ} {c₀ : ℕ}
    (hS : ∀ q ∈ S, q.Prime) {θ : 𝓞 K} (hθ : IntermediateField.adjoin ℚ {(θ : K)} = ⊤)
    (hidx : ∀ q ∈ S, padicValNat q (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤
      padicValNat q c₀)
    (hbc : ∀ (q : Nat.Primes) (α : K), (∀ w : HeightOneSpectrum (𝓞 K),
      ((q : ℕ) : 𝓞 K) ∈ w.asIdeal → w.valuation K α ≤ 1) →
      ∃ c : Fin (finrank ℚ K) → ℚ, α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧
        ∀ k, c k ≠ 0 → -(padicValNat (q : ℕ)
          (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) ≤ padicValRat (q : ℕ) (c k))
    {C₁ : ℝ} (hch : ∀ α : K, ∃ c : Fin (finrank ℚ K) → ℚ,
      α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧ ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₁ * (logHeight ![(1 : K), (θ : K)] + logHeight ![(1 : K), α] + 1))
    (α : K) (hα : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 K), (q : 𝓞 K) ∈ w.asIdeal →
      w.valuation K α ≤ 1) :
    ∃ c : Fin (finrank ℚ K) → ℚ, α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧
      (∀ k, ∀ q ∈ S, padicValNat q (c k).den ≤ padicValNat q c₀) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₁ * (logHeight ![(1 : K), (θ : K)] + logHeight ![(1 : K), α] + 1) := by
  obtain ⟨c, hc, h_card_mul_le⟩ := hch α
  refine ⟨c, hc, fun k q hq => ?_, h_card_mul_le⟩
  obtain ⟨c', hc', h_s_c_ne_zero⟩ := hbc ⟨q, hS q hq⟩ α (hα q hq)
  have hcc : c = c' := power_basis_coefficient_uniqueness hθ (hc.symm.trans hc')
  have : Fact q.Prime := ⟨hS q hq⟩
  exact (padic_val_lower_bound_denominator (by rw [hcc]; exact h_s_c_ne_zero k)).trans (hidx q hq)

private lemma real_inequality_max_bound_gaussian_theta_transformations_3 {h C X : ℝ} {f d : ℕ} (hf : 0 < f) (hfd : f ≤ d)
    (hX : 0 ≤ X) (H : h / f ≤ C * X) : h ≤ d * (max C 0 * X) := by
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have h1 : h ≤ (max C 0 * X) * f := by
    rw [div_le_iff₀ hf'] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hX) hf'.le)
  have h2 : (max C 0 * X) * f ≤ (max C 0 * X) * d :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hfd) (mul_nonneg (le_max_right _ _) hX)
  linarith

private lemma real_mul_le_max_mul {C Y Y' : ℝ} (hY : 0 ≤ Y) (h_le_y_prime : Y ≤ Y') :
    C * Y ≤ max C 0 * Y' :=
  (mul_le_mul_of_nonneg_right (le_max_left _ _) hY).trans
    (mul_le_mul_of_nonneg_left h_le_y_prime (le_max_right _ _))

private lemma logHeight_monotone_under_field_extension {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : L) :
    logHeight ![(1 : L), x] ≤ logHeight ![(1 : L'), algebraMap L L' x] := by
  have total_coeff_degree : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have finrank_pos_4 : 0 < finrank ℚ L' := Module.finrank_pos
  have hrel : 1 ≤ finrank L L' :=
    Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at total_coeff_degree; omega
  have boolean_component_weight : ![(1 : L'), algebraMap L L' x] = algebraMap L L' ∘ ![(1 : L), x] := by
    funext i; fin_cases i <;> simp
  rw [boolean_component_weight, bounded_height_framework.ring_localization_derivation.logHeight_extension_linear]
  exact le_mul_of_one_le_left (logHeight_nonneg _) (by exact_mod_cast hrel)

private lemma computable_polynomial_composition_gaussian_theta_transformations_3 {F : ℕ → ℕ} (hF : Computable F) :
    Computable fun N : ℕ => ((4 + 3 * N) * (N + 1) + 1) * (F N * (2 * N * N + 1)) := by
  have hM : Primrec fun N : ℕ => (4 + 3 * N) * (N + 1) + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id))
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) (Primrec.const 1)
  have hB : Primrec fun N : ℕ => 2 * N * N + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      Primrec.id) (Primrec.const 1)
  exact Primrec.nat_mul.to_comp.comp hM.to_comp (Primrec.nat_mul.to_comp.comp hF hB.to_comp)

theorem conjecture_a_instance : conjecture_a_gaussian_theta_transformations := by
  rintro ⟨frobenius_lift_theta_axioms_bundle, -, hBC⟩ ⟨FC, h_total_deg_zero, h_charpoly_eval⟩
  refine ⟨fun N _ => ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1)),
    (computable_polynomial_composition_gaussian_theta_transformations_3 h_total_deg_zero).comp Computable.fst, ?_⟩
  intro 𝒞 N g d K h_param_9 c₀ a₀ α hsize _ term_vaptzo _ h_cover L L' _ _ _ _ _ t y nonvanishing_product_condition_index_type S hS cone_satisfaction_2 hvalid hprim
    log_height_from_proj h_log_height_bound_4 existence_special_eigenvector hG hA
  obtain ⟨-, -, -, -, -, -, theta_s_le_theta, h_size_component, h_size_comp, -⟩ := hsize
  have hC₁ := h_charpoly_eval N d term_vaptzo
  have hC₂ := hBC N d 0 term_vaptzo (Nat.zero_le _)
  generalize fc_n_val : ((FC N : ℕ) : ℝ) = C₁ at hC₁
  generalize h_generalize_c0 : ((h_param_9 : ℕ) : ℝ) = C₀ at log_height_from_proj h_log_height_bound_4 existence_special_eigenvector hG hA
  set M : ℕ := (4 + Fintype.card 𝒞.θ + Fintype.card 𝒞.η + Fintype.card 𝒞.Φ) * (d + 1) with hM
  beta_reduce
  set commutation_relation_with_lifting : ℕ := ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1)) with h_le_hi
  have total_coeff_degree : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have finrank_pos_4 : 0 < finrank ℚ L' := Module.finrank_pos
  have h_pow_pos_5 : 0 < finrank ℚ L := Module.finrank_pos
  have hrel : 0 < finrank L L' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at total_coeff_degree; omega
  have finrank_le_d_3 : finrank ℚ L' ≤ d := cone_satisfaction_2.1
  have h_theta_5 : finrank ℚ L ≤ d := (total_coeff_degree ▸ Nat.le_mul_of_pos_right _ hrel).trans finrank_le_d_3
  set X := normalized_log_height_gaussian_theta_transformations_2 t + 1 with h_ratio_quantity_eq
  have hX1 : 1 ≤ X := by
    have : 0 ≤ normalized_log_height_gaussian_theta_transformations_2 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    linarith
  have h_log_height_nonneg_4 : 0 ≤ X := by linarith
  set C₀' := max C₀ 0 with h_def_c0
  set C₁' := max C₁ 0 with h_c1_def
  have h_nonneg_4 : 0 ≤ C₀' := le_max_right _ _
  have h_c1_nonneg_2 : 0 ≤ C₁' := le_max_right _ _
  have hconst : ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1)) ≤ commutation_relation_with_lifting := by
    have hMN : M ≤ (4 + 3 * N) * (N + 1) := by
      rw [hM]; exact Nat.mul_le_mul (by omega) (by omega)
    have h_eq_fc_n : C₁' = FC N := by rw [h_c1_def, ← fc_n_val]; exact max_eq_left (Nat.cast_nonneg _)
    have h_prime_bound_2 : C₀' ≤ N := by
      rw [h_def_c0, ← h_generalize_c0]; exact max_le (by exact_mod_cast h_cover) (Nat.cast_nonneg _)
    have h_d_le_n_2 : (d : ℝ) ≤ N := by exact_mod_cast term_vaptzo
    have m_bound : (M : ℝ) ≤ (4 + 3 * N) * (N + 1) := by exact_mod_cast hMN
    rw [h_eq_fc_n, h_le_hi]; push_cast
    gcongr
  set T : ℝ := d * (C₀' * X) with hT
  have valuation_subring_integral_2 : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h_nonneg_4 h_log_height_nonneg_4)
  obtain ⟨term_gekugh, h_valid_witness, -, h_min_spec, -⟩ := hvalid
  obtain ⟨⟨θ, h_theta_mem, h_prime_bound_3⟩, ⟨θ', h_prim_component, h_theta_prime⟩, h_bilinear_bound_2⟩ := hprim
  rw [h_prim_component] at term_gekugh log_height_from_proj
  rw [h_theta_mem] at h_valid_witness h_log_height_bound_4
  have h_log_height_bound_18 : logHeight ![(1 : L'), (θ' : L')] ≤ T := real_inequality_max_bound_gaussian_theta_transformations_3 finrank_pos_4 finrank_le_d_3 h_log_height_nonneg_4 log_height_from_proj
  have h_log_height_bound_12 : logHeight ![(1 : L), (θ : L)] ≤ T := real_inequality_max_bound_gaussian_theta_transformations_3 h_pow_pos_5 h_theta_5 h_log_height_nonneg_4 h_log_height_bound_4
  have h_norm_bound_20 : ∀ v, logHeight ![(1 : L'), nonvanishing_product_condition_index_type.lift_to_away_den t y v] ≤ T :=
    fun v => real_inequality_max_bound_gaussian_theta_transformations_3 finrank_pos_4 finrank_le_d_3 h_log_height_nonneg_4 (existence_special_eigenvector v)
  have hHG : logHeight ![(1 : L'), nonvanishing_product_condition_index_type.G] ≤ T := real_inequality_max_bound_gaussian_theta_transformations_3 finrank_pos_4 finrank_le_d_3 h_log_height_nonneg_4 hG
  have h_log_height_bound_6 : ∀ f, logHeight ![(1 : L'), nonvanishing_product_condition_index_type.A f] ≤ T :=
    fun f => real_inequality_max_bound_gaussian_theta_transformations_3 finrank_pos_4 finrank_le_d_3 h_log_height_nonneg_4 (hA f)
  have h_integral_bound_2 : ∀ a, logHeight ![(1 : L), nonvanishing_product_condition_index_type.s * t a] ≤ T :=
    fun a => (logHeight_monotone_under_field_extension (L' := L') _).trans (h_norm_bound_20 (Sum.inl a))
  have h_log_height_le_t : logHeight ![(1 : L'), algebraMap L L' (θ : L)] ≤ T := by
    have boolean_component_weight : ![(1 : L'), algebraMap L L' (θ : L)] = algebraMap L L' ∘ ![(1 : L), (θ : L)] := by
      funext i; fin_cases i <;> simp
    rw [boolean_component_weight, bounded_height_framework.ring_localization_derivation.logHeight_extension_linear]
    calc (finrank L L' : ℝ) * logHeight ![(1 : L), (θ : L)]
        = logHeight ![(1 : L), (θ : L)] * finrank ℚ L * finrank L L' / finrank ℚ L := by
          field_simp
      _ = logHeight ![(1 : L), (θ : L)] / finrank ℚ L * finrank ℚ L' := by
          rw [← total_coeff_degree]; push_cast; ring
      _ ≤ T := by
          have h1 := h_log_height_bound_4
          have h2 : logHeight ![(1 : L), (θ : L)] / finrank ℚ L * finrank ℚ L' ≤
              C₀ * X * finrank ℚ L' :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          have h3 : C₀ * X * finrank ℚ L' ≤ C₀' * X * d :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) h_log_height_nonneg_4)
              (by exact_mod_cast finrank_le_d_3) (Nat.cast_nonneg _) (mul_nonneg h_nonneg_4 h_log_height_nonneg_4)
          rw [hT]; linarith
  have ideal_membership : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' nonvanishing_product_condition_index_type.G ≤ 1 := by
    intro q hq w hw
    obtain ⟨ideal_restriction_norm_bound, h_pow_bound_7, -, h_norm_bound_3⟩ := h_bilinear_bound_2 q hq
    obtain ⟨f₀, hf₀⟩ := (h_norm_bound_3 w hw).2
    have hW : w.valuation L' (aeval (nonvanishing_product_condition_index_type.lift_to_away_den t y) (𝒞.W f₀)) ≤ 1 :=
      valuation_bounded_on_mvpoly_eval w _ _ fun v => by
        rcases v with a | j
        · exact (ideal_restriction_norm_bound w hw).1 a
        · exact h_pow_bound_7 j w hw
    have hmul : nonvanishing_product_condition_index_type.G * nonvanishing_product_condition_index_type.omega t y f₀ = aeval (nonvanishing_product_condition_index_type.lift_to_away_den t y) (𝒞.W f₀) := by
      rw [table_data.omega]; field_simp
    rw [← hmul, map_mul, hf₀, mul_one] at hW
    exact hW
  have h_spectrum_bound : ∀ a, ∀ q ∈ S, ∀ v : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ v.asIdeal →
      v.valuation L (nonvanishing_product_condition_index_type.s * t a) ≤ 1 :=
    fun a q hq => valuation_bound_transfer_algebra (hS q hq) fun w hw => ((h_bilinear_bound_2 q hq).1 w hw).1 a
  have hbc := (hC₂ L h_theta_5).2 θ h_valid_witness
  have hbc' := (hC₂ L' finrank_le_d_3).2 θ' term_gekugh
  have hch := (hC₁ L h_theta_5 (θ : L) h_valid_witness).2
  have h_second_component_5 := (hC₁ L' finrank_le_d_3 (θ' : L') term_gekugh).2
  obtain ⟨countable_polynomial, next_witness, coeff_denom_height, h_denominator_bound_2⟩ := bounded_denominator_power_basis_expansion hS term_gekugh h_theta_prime hbc' h_second_component_5
    (algebraMap L L' (θ : L)) fun q hq w hw =>
      integral_element_valuation_bounded_gaussian_theta_transformations (θ.isIntegral_coe.algebraMap) w
  choose supported_by_K_only supported_by_k h_supported_3 supported_by_k_prop using fun a =>
    bounded_denominator_power_basis_expansion hS h_valid_witness h_prime_bound_3 hbc hch (nonvanishing_product_condition_index_type.s * t a) (h_spectrum_bound a)
  choose cH h_card_mul_le h_ch_2 h_choose_4 using fun j =>
    bounded_denominator_power_basis_expansion hS term_gekugh h_theta_prime hbc' h_second_component_5 (nonvanishing_product_condition_index_type.lift_to_away_den t y (Sum.inr j))
      fun q hq => (h_bilinear_bound_2 q hq).2.1 j
  obtain ⟨cG, power_series_homogenized_eval, h_coeff_bound_14, h_coeff_height_bound_2⟩ := bounded_denominator_power_basis_expansion hS term_gekugh h_theta_prime hbc' h_second_component_5 nonvanishing_product_condition_index_type.G ideal_membership
  choose combined_param hermitian_matrix_eq h_combined_param h_combined_param_2 using fun f =>
    bounded_denominator_power_basis_expansion hS term_gekugh h_theta_prime hbc' h_second_component_5 (nonvanishing_product_condition_index_type.A f) fun q hq => (h_bilinear_bound_2 q hq).2.2.1 f
  let r : index_type_full_gaussian_theta_transformations 𝒞 (finrank ℚ L) (finrank ℚ L') → ℚ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun k => (minpoly ℚ (θ : L)).coeff k)
      (Sum.elim (fun k => (minpoly ℚ (θ' : L')).coeff k) (Sum.elim countable_polynomial
        (Sum.elim (fun p => supported_by_K_only p.1 p.2) (Sum.elim (fun p => cH p.1 p.2)
          (Sum.elim cG (fun p => combined_param p.1 p.2)))))))
  set B : ℝ := C₁' * (2 * T + 1) with hB
  have hB0 : 0 ≤ B := mul_nonneg h_c1_nonneg_2 (by linarith)
  have hY : ∀ {h₁ h₂ : ℝ}, 0 ≤ h₁ → 0 ≤ h₂ → h₁ ≤ T → h₂ ≤ T → C₁ * (h₁ + h₂ + 1) ≤ B :=
    fun h_mul_le_max_2 h_mul_le_max_4 h_mul_le_max h_mul_le_max_3 => real_mul_le_max_mul (by linarith) (by linarith)
  have boolean_component_weight : ∀ q ∈ S, ∀ i, padicValNat q (r i).den ≤ padicValNat q c₀ := by
    intro q hq i
    rcases i with _ | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩
    · simp [r]
    · simp [r, minpoly_coeff_is_integer]
    · simp [r, minpoly_coeff_is_integer]
    · exact coeff_denom_height k q hq
    · exact h_supported_3 a k q hq
    · exact h_ch_2 j k q hq
    · exact h_coeff_bound_14 k q hq
    · exact h_combined_param f k q hq
  have log_height_bound_6 : ∀ i, logHeight ![(1 : ℚ), r i] ≤ B := by
    intro i
    rcases i with _ | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩
    · simp only [r, Sum.elim_inl]
      rw [← logHeight₁_eq_logHeight, logHeight₁_one]; exact hB0
    · exact ((hC₁ L h_theta_5 (θ : L) h_valid_witness).1 k).trans (by
        have := hY (logHeight_nonneg _) (le_refl 0) h_log_height_bound_12 valuation_subring_integral_2
        simpa using this)
    · exact ((hC₁ L' finrank_le_d_3 (θ' : L') term_gekugh).1 k).trans (by
        have := hY (logHeight_nonneg _) (le_refl 0) h_log_height_bound_18 valuation_subring_integral_2
        simpa using this)
    · exact (h_denominator_bound_2 k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) h_log_height_bound_18 h_log_height_le_t)
    · exact (supported_by_k_prop a k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) h_log_height_bound_12 (h_integral_bound_2 a))
    · exact (h_choose_4 j k).trans
        (hY (logHeight_nonneg _) (logHeight_nonneg _) h_log_height_bound_18 (h_norm_bound_20 (Sum.inr j)))
    · exact (h_coeff_height_bound_2 k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) h_log_height_bound_18 hHG)
    · exact (h_combined_param_2 f k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) h_log_height_bound_18 (h_log_height_bound_6 f))
  obtain ⟨n, quadratic_form_real_part_nonnegativity, norm_sq_le_bound, log_height_bound_10, hN⟩ := common_denominator_existence_gaussian_theta_transformations r S c₀ hS boolean_component_weight B log_height_bound_6
  choose N term_effcmk choose_witness using hN
  have h_n_inl : N (Sum.inl ()) = n := by
    have h := term_effcmk (Sum.inl ())
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast quadratic_form_real_part_nonnegativity.ne'
    simp only [r, Sum.elim_inl, div_eq_one_iff_eq hn'] at h
    exact_mod_cast h
  let ζ : height_bound_roth_theorem 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ :=
    Sum.elim (fun p => bif p.1 then 0 else N p.2) 0
  have hden : ζ (den false) = n := h_n_inl
  have hypothesis_name : ∀ i, (ζ (Sum.inl (false, i)) : ℚ) / (ζ (den false) : ℚ) = r i := fun i => by
    rw [hden]; exact_mod_cast term_effcmk i
  have hcard : (Fintype.card (index_type_full_gaussian_theta_transformations 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) ≤ M := by
    have : Fintype.card (index_type_full_gaussian_theta_transformations 𝒞 (finrank ℚ L) (finrank ℚ L')) ≤ M := by
      simp only [index_type_full_gaussian_theta_transformations, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_unit, hM]
      have h1 := Nat.mul_le_mul_left (Fintype.card 𝒞.θ) h_theta_5
      have h2 := Nat.mul_le_mul_left (Fintype.card 𝒞.η) finrank_le_d_3
      have h3 := Nat.mul_le_mul_left (Fintype.card 𝒞.Φ) finrank_le_d_3
      nlinarith
    exact_mod_cast this
  have h_aux_6 : ((Fintype.card (index_type_full_gaussian_theta_transformations 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) + 1) * B ≤
      commutation_relation_with_lifting * X := by
    have h_ramsey_bound : 2 * T + 1 ≤ (2 * d * C₀' + 1) * X := by
      rw [hT]; nlinarith
    have hBX : B ≤ C₁' * (2 * d * C₀' + 1) * X := by
      rw [hB, mul_assoc]; exact mul_le_mul_of_nonneg_left h_ramsey_bound h_c1_nonneg_2
    calc _ ≤ ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1) * X) :=
          mul_le_mul (by linarith) hBX hB0 (by positivity)
      _ = ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1)) * X := by ring
      _ ≤ commutation_relation_with_lifting * X := mul_le_mul_of_nonneg_right hconst h_log_height_nonneg_4
  refine ⟨ζ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hden]; exact_mod_cast quadratic_form_real_part_nonnegativity
  · rw [h_prim_component]; exact minpoly_from_integer_data term_gekugh fun k => hypothesis_name _
  · rw [h_theta_mem]; exact minpoly_from_integer_data h_valid_witness fun k => hypothesis_name _
  · rw [h_prim_component, h_theta_mem]; exact poly_expr_from_rational_coeffs next_witness fun k => hypothesis_name _
  · intro a; rw [h_theta_mem]; exact poly_expr_from_rational_coeffs (supported_by_k a) fun k => hypothesis_name _
  · intro j; rw [h_prim_component]; exact poly_expr_from_rational_coeffs (h_card_mul_le j) fun k => hypothesis_name _
  · rw [h_prim_component]; exact poly_expr_from_rational_coeffs power_series_homogenized_eval fun k => hypothesis_name _
  · intro f; rw [h_prim_component]; exact poly_expr_from_rational_coeffs (hermitian_matrix_eq f) fun k => hypothesis_name _
  · intro q hq
    rw [hden]
    simpa [padicValInt] using norm_sq_le_bound q hq
  · rw [hden]; push_cast
    calc Real.log n ≤ _ * B := log_height_bound_10
      _ ≤ (Fintype.card (index_type_full_gaussian_theta_transformations 𝒞 (finrank ℚ L) (finrank ℚ L')) + 1) * B :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB0
      _ ≤ _ := h_aux_6
  · intro l hl
    rcases l with ⟨c', i⟩ | l
    · simp only [matches_bool_top] at hl
      subst hl
      exact (choose_witness i).trans h_aux_6
    · exact hl.elim

end bounded_height_framework.gaussian_theta_transformations
