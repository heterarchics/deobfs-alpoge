module
public import Proofs.subvariety_intersection
public import Proofs.multivariate_valuation_coefficients
public import Proofs.discriminant_prime_divisibility
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_subring_main_results
open NumberField IsDedekindDomain Module Polynomial
open scoped Nat


theorem valuation_subring_image_with_hypotheses (hI : bilinear_form_bound_with_group_action) (g_not_in_ideal : multivariate_valuation_coefficient_condition) (hU : derivative_minpoly_valuation) :
    valuation_subring_image_property := by
  intro L K L' K' _ _ _ _ _ _ _ _ _ _ g δ l w w' u π t O hl h_log_height_9 delta_eq_one hfin total_coeff_degree hcomp h_covering_5 pi_ne_zero_2 h_level_bound_2 h_extra_29
    ht hgen h_intro_32 hres hrank
  classical
  have hsq : ∀ c : L, algebraMap K K' (algebraMap L K c) = algebraMap L' K' (algebraMap L L' c) :=
    fun c => by simpa using RingHom.congr_fun hcomp.1 c
  have hpos : ∀ x : K', x ≠ 0 → 0 < O.valuation x := fun x hx => (Valuation.pos_iff _).2 hx
  have hunit : ∀ c : L', w'.valuation L' c = 1 → O.valuation (algebraMap L' K' c) = 1 := by
    intro c hc
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have h1 : algebraMap L' K' c ∈ O := (hres c).2 hc.le
    have h2 : (algebraMap L' K' c)⁻¹ ∈ O := by
      rw [← map_inv₀]
      exact (hres _).2 (by rw [map_inv₀, hc, inv_one])
    have h3 := (O.valuation_le_one_iff _).2 h2
    rw [map_inv₀] at h3
    exact le_antisymm ((O.valuation_le_one_iff _).2 h1)
      ((inv_le_one₀ (hpos _ ((_root_.map_ne_zero _).2 hc0))).1 h3)
  have hw1 : ∀ z : L, w.valuation L z = 1 → w'.valuation L' (algebraMap L L' z) = 1 := by
    intro z hz
    have hlt : ¬ w'.valuation L' (algebraMap L L' z) < 1 := fun h => by
      have := (h_covering_5 z).1 h
      rw [hz] at this
      exact lt_irrefl _ this
    have hlt' : ¬ w'.valuation L' (algebraMap L L' z⁻¹) < 1 := fun h => by
      have := (h_covering_5 z⁻¹).1 h
      rw [map_inv₀, hz, inv_one] at this
      exact lt_irrefl _ this
    rw [map_inv₀, map_inv₀] at hlt'
    push_neg at hlt hlt'
    have hp : 0 < w'.valuation L' (algebraMap L L' z) := lt_of_lt_of_le zero_lt_one hlt
    exact le_antisymm ((one_le_inv₀ hp).1 hlt') hlt
  set P := algebraMap K K' (algebraMap L K π) with hP
  have hL : ∀ c : L, c ≠ 0 → ∃ m : ℤ, O.valuation (algebraMap K K' (algebraMap L K c)) = O.valuation P ^ m := by
    intro c hc
    obtain ⟨approximation_bound_2, h_varpi_ne_zero⟩ := w.valuation_exists_uniformizer L
    have height_zero_one_bound : WithZero.exp (-1 : ℤ) < 1 := by
      rw [← WithZero.exp_zero]
      exact WithZero.exp_lt_exp.2 (by norm_num)
    have h_valuation_eq_2 : w.valuation L π = WithZero.exp (-1 : ℤ) := by
      have hle : WithZero.exp (-1 : ℤ) ≤ w.valuation L π := h_varpi_ne_zero ▸ h_extra_29 approximation_bound_2 (h_varpi_ne_zero ▸ height_zero_one_bound)
      have kernel_nonzero : w.valuation L π ≠ 0 := (Valuation.ne_zero_iff _).2 pi_ne_zero_2
      have hlt := h_level_bound_2
      rw [← WithZero.exp_log kernel_nonzero] at hle hlt ⊢
      rw [← WithZero.exp_zero] at hlt
      have h1 := WithZero.exp_le_exp.1 hle
      have h2 := WithZero.exp_lt_exp.1 hlt
      congr 1
      omega
    have hc0 : w.valuation L c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
    set m := WithZero.log (w.valuation L c) with hm
    have hz : w.valuation L (c * π ^ m) = 1 := by
      rw [map_mul, map_zpow₀, h_valuation_eq_2, ← WithZero.exp_log hc0, ← WithZero.exp_zsmul, ← WithZero.exp_add, ← hm]
      simp
    have h1 := hunit _ (hw1 _ hz)
    rw [← hsq, map_mul, map_zpow₀, map_mul, map_zpow₀, map_mul, map_zpow₀] at h1
    exact ⟨-m, by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h1⟩
  set T := algebraMap L' K' t with hT
  set τ := O.valuation T with hτ
  have h_degree_le_n : T ^ δ ! = P := by rw [hT, ← map_pow, ht, hP, hsq]
  have tau_n_le_inv_j : τ ^ δ ! = O.valuation P := by rw [hτ, ← map_pow, h_degree_le_n]
  have hP0 : P ≠ 0 := by simpa [hP] using pi_ne_zero_2
  have h_valuation_bound_13 : ∀ c : L', w'.valuation L' c < 1 → O.valuation (algebraMap L' K' c) < 1 := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hres c).2 hc.le)) fun h1 => ?_
    have h2 : algebraMap L' K' c⁻¹ ∈ O := by
      rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀, h1, inv_one]
    have h3 := (hres _).1 h2
    rw [map_inv₀] at h3
    exact absurd h3 (not_le.2 (one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hc0, hc⟩))
  have hP1 : O.valuation P < 1 := by
    rw [hP, hsq]
    exact h_valuation_bound_13 _ ((h_covering_5 π).2 h_level_bound_2)
  have hN : 0 < δ ! := Nat.factorial_pos δ
  have g_nonzero_tau : 0 < τ := by
    refine hpos _ fun h => hP0 ?_
    rw [← h_degree_le_n, h, zero_pow hN.ne']
  have hτ1 : τ < 1 := by
    by_contra h
    push_neg at h
    exact absurd (tau_n_le_inv_j ▸ one_le_pow₀ h) (not_le.2 hP1)
  have hinj : Function.Injective (τ ^ · : ℤ → O.ValueGroup) := (zpow_right_strictAnti₀ g_nonzero_tau hτ1).injective
  have hK : ∀ y : K, y ≠ 0 → ∃ k : ℕ, 0 < k ∧ k ≤ δ ∧ ∃ m : ℤ,
      O.valuation (algebraMap K K' y) ^ k = τ ^ ((δ ! : ℤ) * m) := by
    intro y hy
    obtain ⟨k, transition_matrix_existence, h_k_delta_bound, c, hc0, h_pair_elim⟩ := hI _ K K' (algebraMap K K') O δ hfin total_coeff_degree y hy
    have complex_sign_to_zmod2 : ∀ r ∈ Algebra.adjoin L (Set.range u), r ≠ 0 →
        ∃ m : ℤ, O.valuation (algebraMap K K' r) = O.valuation P ^ m := by
      intro r hr hr0
      rw [Algebra.adjoin_range_eq_range_aeval] at hr
      obtain ⟨Q, rfl⟩ := hr
      have h_log_height_nonneg_2 : Q ≠ 0 := by
        rintro rfl
        simp at hr0
      have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : algebraMap K K' (MvPolynomial.aeval u Q) =
          MvPolynomial.aeval (algebraMap K K' ∘ u) (MvPolynomial.map (algebraMap L L') Q) := by
        rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂]
        exact congrArg (fun f => MvPolynomial.eval₂ f (algebraMap K K' ∘ u) Q) hcomp.1
      have h_degree_bound_8 : MvPolynomial.map (algebraMap L L') Q ≠ 0 := by
        simpa using (MvPolynomial.map_injective _ (algebraMap L L').injective).ne h_log_height_nonneg_2
      obtain ⟨d, moller_character_formula, h_forall_k_j⟩ := g_not_in_ideal L' K' g (algebraMap K K' ∘ u) w' O h_intro_32
        (fun q zero_character_bounded_denominator hq => (hrank q zero_character_bounded_denominator hq).2) _ h_degree_bound_8
      rw [MvPolynomial.coeff_map] at moller_character_formula h_forall_k_j
      rw [← hsq] at h_forall_k_j
      have h_one_le_d0 : Q.coeff d ≠ 0 := fun h => moller_character_formula (by rw [h, map_zero])
      obtain ⟨m, hm⟩ := hL _ h_one_le_d0
      refine ⟨m, ?_⟩
      change O.valuation (algebraMap K K' (MvPolynomial.aeval u Q)) = _
      rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, h_forall_k_j, hm]
    have h_not_mem_2 := c.2
    rw [IntermediateField.mem_adjoin_iff_div] at h_not_mem_2
    obtain ⟨r, hr, s, hs, hrs⟩ := h_not_mem_2
    have h_c0_ne_zero : (c : K) ≠ 0 := fun h => hc0 (Subtype.ext h)
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_div] at hrs
      exact h_c0_ne_zero hrs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [div_zero] at hrs
      exact h_c0_ne_zero hrs
    obtain ⟨m₁, hm₁⟩ := complex_sign_to_zmod2 r hr hr0
    obtain ⟨m₂, hm₂⟩ := complex_sign_to_zmod2 s hs hs0
    refine ⟨k, transition_matrix_existence, h_k_delta_bound, m₁ - m₂, ?_⟩
    rw [h_pair_elim, IntermediateField.algebraMap_apply, hrs, map_div₀, map_div₀, hm₁, hm₂, ← zpow_sub₀
      (ne_of_gt (hpos _ hP0)), ← tau_n_le_inv_j, ← zpow_natCast, ← zpow_mul]
  have hK' : ∀ y : K, y ≠ 0 → ∃ n : ℤ, O.valuation (algebraMap K K' y) = τ ^ n := by
    intro y hy
    obtain ⟨k, transition_matrix_existence, h_k_delta_bound, m, hm⟩ := hK y hy
    obtain ⟨j, hj⟩ := Nat.dvd_factorial transition_matrix_existence h_k_delta_bound
    refine ⟨j * m, (pow_left_inj₀ zero_le' zero_le' transition_matrix_existence.ne').1 ?_⟩
    rw [hm, ← zpow_natCast, ← zpow_mul, hj]
    congr 1
    push_cast
    ring
  have h_zpow_anti_iff : ∀ a b : ℤ, τ ^ a ≤ τ ^ b ↔ b ≤ a := fun a b => (zpow_right_strictAnti₀ g_nonzero_tau hτ1).le_iff_ge
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ y : K, y ≠ 0 ∧ O.valuation (algebraMap K K' y) = τ ^ (d : ℤ) :=
    ⟨δ !, hN, algebraMap L K π, (_root_.map_ne_zero _).2 pi_ne_zero_2, by rw [zpow_natCast, tau_n_le_inv_j]⟩
  set d := Nat.find hex with hd
  obtain ⟨moller_character_formula, ϖ, h_varpi_ne_zero, hϖ⟩ := Nat.find_spec hex
  have log_height_division_bound : ∀ y : K, y ≠ 0 → ∃ m : ℤ, O.valuation (algebraMap K K' y) = τ ^ ((d : ℤ) * m) := by
    intro y hy
    obtain ⟨n, hn⟩ := hK' y hy
    have h_one_le_d0 : (d : ℤ) ≠ 0 := by exact_mod_cast moller_character_formula.ne'
    have hr : 0 ≤ n % d := Int.emod_nonneg _ h_one_le_d0
    have hr' : n % d < d := Int.emod_lt_of_pos _ (by exact_mod_cast moller_character_formula)
    have hnd : (d : ℤ) * (n / d) + n % d = n := by
      exact Int.mul_ediv_add_emod n d
    by_cases h0 : n % d = 0
    · refine ⟨n / d, ?_⟩
      rw [hn]
      congr 1
      linarith
    · exfalso
      have hz : O.valuation (algebraMap K K' (y / ϖ ^ (n / d))) = τ ^ (((n % d).toNat : ℕ) : ℤ) := by
        rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, hn, hϖ, ← zpow_mul, ← zpow_sub₀ g_nonzero_tau.ne',
          Int.toNat_of_nonneg hr]
        congr 1
        linarith
      exact Nat.find_min hex (show (n % d).toNat < d by omega)
        ⟨by omega, _, div_ne_zero hy (zpow_ne_zero _ h_varpi_ne_zero), hz⟩
  obtain ⟨e, hde⟩ : d ∣ δ ! := by
    obtain ⟨m, hm⟩ := log_height_division_bound _ ((_root_.map_ne_zero (algebraMap L K)).2 pi_ne_zero_2)
    rw [← tau_n_le_inv_j, ← zpow_natCast] at hm
    have h1 := hinj hm
    have hm0 : 0 < m := by
      by_contra hle
      push_neg at hle
      have : (d : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      have : (0 : ℤ) < δ ! := by exact_mod_cast hN
      omega
    exact ⟨m.toNat, by zify; rw [Int.toNat_of_nonneg hm0.le]; exact h1⟩
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, mul_zero] at hde; exact absurd hde hN.ne'
    · exact h
  have e_le_delta : e ≤ δ := by
    obtain ⟨k, transition_matrix_existence, h_k_delta_bound, m, hm⟩ := hK ϖ h_varpi_ne_zero
    rw [hϖ, ← zpow_natCast, ← zpow_mul] at hm
    have h1 := hinj hm
    rw [hde] at h1
    push_cast at h1
    have h2 : (k : ℤ) = e * m := by
      have h_one_le_d0 : (d : ℤ) ≠ 0 := by exact_mod_cast moller_character_formula.ne'
      apply mul_left_cancel₀ h_one_le_d0
      linarith
    have hm0 : 0 < m := by
      by_contra hle
      push_neg at hle
      have : (e : ℤ) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      omega
    have h3 : e ∣ k := ⟨m.toNat, by zify; rw [Int.toNat_of_nonneg hm0.le]; exact h2⟩
    exact (Nat.le_of_dvd transition_matrix_existence h3).trans h_k_delta_bound
  have h_varpi_ne_zero_2 : algebraMap K K' ϖ ≠ 0 := (_root_.map_ne_zero _).2 h_varpi_ne_zero
  set s := T ^ d / algebraMap K K' ϖ with hs
  have theorem_aux : algebraMap K K' ϖ * s = T ^ d := by
    rw [hs]
    field_simp
  set ε := algebraMap L K π / ϖ ^ e with hε
  have orthogonal_bracket_yields_scalar : s ^ e = algebraMap K K' ε := by
    rw [hs, div_pow, ← pow_mul, ← hde, h_degree_le_n, hε, map_div₀, map_pow]
  have epsilon_minus_one_mem : O.valuation (algebraMap K K' ε) = 1 := by
    rw [hε, map_div₀, map_pow, map_div₀, map_pow, hϖ, zpow_natCast, ← pow_mul, ← hde, tau_n_le_inv_j]
    exact div_self (ne_of_gt (hpos _ hP0))
  have valuation_lt_one_5 : (l : 𝓞 L') ∈ w'.asIdeal := by
    have h1 : w.valuation L (l : L) < 1 := by
      simpa using (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 h_log_height_9
    have h2 : w'.valuation L' (l : L') < 1 := by simpa using (h_covering_5 (l : L)).2 h1
    simpa using (w'.valuation_lt_one_iff_mem (K := L') (l : 𝓞 L')).1 (by simpa using h2)
  have he1 : O.valuation (e : K') = 1 := by
    have hnot : (e : 𝓞 L') ∉ w'.asIdeal := by
      intro hmem
      have hcop : IsCoprime (e : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 (Nat.coprime_comm.1
        ((Nat.Prime.coprime_iff_not_dvd hl).2 fun h => absurd (Nat.le_of_dvd he0 h) (by omega)))
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : ((a : 𝓞 L') * e + b * l) ∈ w'.asIdeal :=
        w'.asIdeal.add_mem (w'.asIdeal.mul_mem_left _ hmem) (w'.asIdeal.mul_mem_left _ valuation_lt_one_5)
      have h2 : ((a : 𝓞 L') * e + b * l) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 L') hab
      rw [h2] at h1
      exact w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    have hw : w'.valuation L' (e : L') = 1 := by
      refine le_antisymm (by simpa using w'.valuation_le_one (K := L') (e : 𝓞 L')) ?_
      by_contra hlt
      push_neg at hlt
      exact hnot ((w'.valuation_lt_one_iff_mem (K := L') _).1 (by simpa using hlt))
    simpa using hunit _ hw
  have deficiency_eq_one : O.valuation (algebraMap K K' ϖ) < 1 := by
    rw [hϖ, zpow_natCast]
    exact pow_lt_one₀ zero_le' hτ1 moller_character_formula.ne'
  have valuation_lt_one : ∀ c : K, O.valuation (algebraMap K K' c) < 1 →
      O.valuation (algebraMap K K' c) ≤ O.valuation (algebraMap K K' ϖ) := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    obtain ⟨m, hm⟩ := log_height_division_bound c hc0
    rw [hm, hϖ, h_zpow_anti_iff]
    rw [hm, ← zpow_zero τ, ← not_le, h_zpow_anti_iff, not_le] at hc
    have moller_column_decomposition : (0 : ℤ) < d := by exact_mod_cast moller_character_formula
    have hm1 : 1 ≤ m := by
      have := pos_of_mul_pos_right hc moller_column_decomposition.le
      omega
    nlinarith
  have gauss_theta_result : ∀ y : K', y ≠ 0 → ∃ n : ℕ, O.valuation (algebraMap K K' ϖ) ^ n < O.valuation y := by
    intro y hy
    have zero_character_bounded_denominator : algebraMap L L' π ≠ 0 := (_root_.map_ne_zero _).2 pi_ne_zero_2
    obtain ⟨k, hk⟩ := (hrank _ zero_character_bounded_denominator ((h_covering_5 π).2 h_level_bound_2)).1 y⁻¹
    have h1 := (O.valuation_le_one_iff _).2 hk
    rw [map_mul, map_inv₀, map_pow, ← hsq, mul_inv_le_iff₀ (hpos _ hy), one_mul, map_pow] at h1
    have h2 : O.valuation (algebraMap K K' ϖ) ^ e = O.valuation P := by
      rw [hϖ, zpow_natCast, ← pow_mul, ← hde, tau_n_le_inv_j]
    refine ⟨e * k + 1, ?_⟩
    rw [pow_succ, pow_mul, h2]
    exact lt_of_lt_of_le (mul_lt_of_lt_one_right (pow_pos (hpos _ hP0) _) deficiency_eq_one) h1
  have hUs := hU K K' O s ε ϖ e orthogonal_bracket_yields_scalar epsilon_minus_one_mem he1 deficiency_eq_one valuation_lt_one gauss_theta_result
  have hxQ : ∀ x : K', ∃ Q : K[X], aeval T Q = x := by
    intro x
    have hint : IsIntegral K T := ⟨X ^ (δ !) - C (algebraMap L K π), monic_X_pow_sub_C _ hN.ne', by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, h_degree_le_n]
      exact sub_self _⟩
    have hx : x ∈ IntermediateField.adjoin K {T} := hgen ▸ IntermediateField.mem_top
    have hx' : x ∈ (IntermediateField.adjoin K {T}).toSubalgebra := hx
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx'
    obtain ⟨Q, hQ⟩ := hx'
    exact ⟨Q, hQ⟩
  let H : K[X] → ℕ → K[X] := fun Q r =>
    ∑ j ∈ Q.support with j % d = r, C (Q.coeff j * ϖ ^ (j / d)) * X ^ (j / d)
  have h_frobenius_defect_eq : ∀ Q : K[X], aeval T Q = ∑ r ∈ Finset.range d, T ^ r * aeval s (H Q r) := by
    intro Q
    have log_height_bound_2 : ∀ j, algebraMap K K' (Q.coeff j) * T ^ j =
        T ^ (j % d) * (algebraMap K K' (Q.coeff j * ϖ ^ (j / d)) * s ^ (j / d)) := by
      intro j
      have hj : T ^ j = T ^ (j % d) * (T ^ d) ^ (j / d) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      rw [hj, ← theorem_aux, map_mul, map_pow, mul_pow]
      ring
    calc aeval T Q = ∑ j ∈ Q.support, algebraMap K K' (Q.coeff j) * T ^ j := by
          rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
      _ = ∑ r ∈ Finset.range d, ∑ j ∈ Q.support with j % d = r, algebraMap K K' (Q.coeff j) * T ^ j :=
          (Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_range.2 (Nat.mod_lt j moller_character_formula)) _).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [H, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [log_height_bound_2 j, (Finset.mem_filter.1 hj).2]
          simp only [map_mul, aeval_C, map_pow, aeval_X]
  intro x
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, by simp⟩
  obtain ⟨Q, rfl⟩ := hxQ x
  rw [h_frobenius_defect_eq Q] at hx0 ⊢
  have hz : ∀ r, T ^ r * aeval s (H Q r) ≠ 0 →
      ∃ m : ℤ, O.valuation (T ^ r * aeval s (H Q r)) = τ ^ ((r : ℤ) + d * m) := by
    intro r hr
    have hr' : aeval s (H Q r) ≠ 0 := fun h => hr (by rw [h, mul_zero])
    obtain ⟨c, hc⟩ := hUs _ hr'
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, Valuation.zero_iff] at hc
      exact hr' hc
    obtain ⟨m, hm⟩ := log_height_division_bound c hc0
    exact ⟨m, by rw [map_mul, map_pow, hc, hm, ← zpow_natCast, ← zpow_add₀ g_nonzero_tau.ne']⟩
  obtain ⟨poly_f, hr0, hmax⟩ := Finset.exists_max_image (Finset.range d)
    (fun r => O.valuation (T ^ r * aeval s (H Q r))) ⟨0, Finset.mem_range.2 moller_character_formula⟩
  have norm_nonneg_z : T ^ poly_f * aeval s (H Q poly_f) ≠ 0 := by
    intro h
    apply hx0
    refine Finset.sum_eq_zero fun r hr => ?_
    have := hmax r hr
    rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact this
  obtain ⟨m0, hm0⟩ := hz poly_f norm_nonneg_z
  refine ⟨t ^ ((poly_f : ℤ) + d * m0), ?_⟩
  rw [Valuation.map_sum_eq_of_lt _ hr0, hm0, map_zpow₀, map_zpow₀]
  intro r hr
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hr
  rcases eq_or_ne (T ^ r * aeval s (H Q r)) 0 with h | h
  · rw [h, map_zero]
    exact hpos _ norm_nonneg_z
  refine lt_of_le_of_ne (hmax r hr.1) fun heq => hr.2 ?_
  obtain ⟨m, hm⟩ := hz r h
  rw [hm, hm0] at heq
  have h1 := congrArg (· % (d : ℤ)) (hinj heq)
  simp only [Int.add_mul_emod_self_left] at h1
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.1 hr.1),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.1 hr0)] at h1
  exact_mod_cast h1

public theorem valuation_subring_image_public : valuation_subring_image_property :=
  valuation_subring_image_with_hypotheses two_t_t2_pow_t multivariate_valuation_coefficient_main_result discr_prime_divides_degree_or_base_valuation_subring_main_results

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.valuation_subring_main_results
