module
public import Proofs.theta_function_analyticity

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ} {L F : Type} [Field L] [Field F] [Algebra L F] {i : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F}

private def aeval_to_complex (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) (z : Fin g → ℂ) : ℂ :=
  MvPolynomial.eval₂ i (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P

private theorem eval_matches_general_evaluation (P : MvPolynomial (derivation_rank_kernel_structure g M) L)
    (z : Fin g → ℂ) :
    twisted_polynomial_eval i τ (Equiv.refl _) (fun _ => 1) P z = aeval_to_complex i τ P z := by
  simp [twisted_polynomial_eval, aeval_to_complex]

private theorem ideal_elements_vanish {P : MvPolynomial (derivation_rank_kernel_structure g M) L}
    (hP : P ∈ extended_vanishing_ideal L i τ M) (z : Fin g → ℂ) : aeval_to_complex i τ P z = 0 := by
  have key : ∀ Q : MvPolynomial (derivation_rank_kernel_structure g M) L,
      (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) Q) z = aeval_to_complex i τ Q z := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [aeval_to_complex]
    | add p q hp hq => simp_all [aeval_to_complex]
    | mul_X p c hp => simp_all [aeval_to_complex]
  rw [extended_vanishing_ideal, RingHom.mem_ker] at hP
  rw [← key, hP]
  rfl

private theorem nonzero_ideal_element_ae_nonzero (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly) (hτ : symmetric_positive_definite_complex_matrix τ)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) {Q : MvPolynomial (derivation_rank_kernel_structure g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, aeval_to_complex i τ Q z ≠ 0 := by
  have hQ' : Q ∉ extended_vanishing_ideal L i τ M := by
    rw [← hρ, RingHom.mem_ker]
    exact hQ
  exact h_aeval_nonzero g M τ hτ L i Q hQ'

private theorem quotient_evaluation_respects_division (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly) (hτ : symmetric_positive_definite_complex_matrix τ)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) {P Q : MvPolynomial (derivation_rank_kernel_structure g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P / ρ Q) z =
      aeval_to_complex i τ P z / aeval_to_complex i τ Q z := by
  have hex : ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ P / ρ Q = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, rfl⟩
  have h_ih_result_6 : ∀ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P / ρ Q) z =
      aeval_to_complex i τ hex.choose.1 z / aeval_to_complex i τ hex.choose.2 z := by
    intro z
    rw [twisted_rational_eval]
    split_ifs
    rw [eval_matches_general_evaluation, eval_matches_general_evaluation]
  obtain ⟨hQ', hx⟩ := hex.choose_spec
  have hrel : hex.choose.1 * Q - P * hex.choose.2 ∈ extended_vanishing_ideal L i τ M := by
    rw [← hρ, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    rw [div_eq_div_iff hQ hQ'] at hx
    exact hx.symm
  filter_upwards [nonzero_ideal_element_ae_nonzero h_aeval_nonzero hτ hρ hQ,
    nonzero_ideal_element_ae_nonzero h_aeval_nonzero hτ hρ hQ'] with z hz hz'
  have h0 := ideal_elements_vanish hrel z
  rw [h_ih_result_6, div_eq_div_iff hz' hz]
  simp only [aeval_to_complex, eval₂_sub, eval₂_mul] at h0 ⊢
  linear_combination h0

private theorem field_elements_are_quotients (hM : 0 < M) {x : F} (hx : x ∈ intermediate_field_from_ratio hM ρ) :
    ∃ P Q : MvPolynomial (derivation_rank_kernel_structure g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨X c, _, h0, rfl⟩
  | algebraMap a => exact ⟨C a, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨R, S, hS, rfl⟩ := hy
    refine ⟨P * S + R * Q, Q * S, by simp [hQ, hS], ?_⟩
    rw [div_add_div _ _ hQ hS]
    simp only [map_add, map_mul]
    ring
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨R, S, hS, rfl⟩ := hy
    exact ⟨P * R, Q * S, by simp [hQ, hS], by rw [div_mul_div_comm]; simp⟩

private theorem evaluation_preserves_multiplication_ae (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly) (hτ : symmetric_positive_definite_complex_matrix τ)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) {x y : F}
    (hx : ∃ P Q : MvPolynomial (derivation_rank_kernel_structure g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (hy : ∃ P Q : MvPolynomial (derivation_rank_kernel_structure g M) L, ρ Q ≠ 0 ∧ y = ρ P / ρ Q) :
    ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (x * y) z =
      twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ x z *
        twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ y z := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨R, S, hS, rfl⟩ := hy
  have h_q_lt_two_pow : ρ (Q * S) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hS
  have e : ρ P / ρ Q * (ρ R / ρ S) = ρ (P * R) / ρ (Q * S) := by
    rw [map_mul, map_mul, div_mul_div_comm]
  filter_upwards [quotient_evaluation_respects_division (P := P) h_aeval_nonzero hτ hρ hQ, quotient_evaluation_respects_division (P := R) h_aeval_nonzero hτ hρ hS,
    quotient_evaluation_respects_division (P := P * R) h_aeval_nonzero hτ hρ h_q_lt_two_pow] with z h1 h2 h3
  rw [e, h1, h2, h3]
  simp only [aeval_to_complex, eval₂_mul]
  rw [div_mul_div_comm]

private theorem evaluation_preserves_addition_ae (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly) (hτ : symmetric_positive_definite_complex_matrix τ)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) {x y : F}
    (hx : ∃ P Q : MvPolynomial (derivation_rank_kernel_structure g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (hy : ∃ P Q : MvPolynomial (derivation_rank_kernel_structure g M) L, ρ Q ≠ 0 ∧ y = ρ P / ρ Q) :
    ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (x + y) z =
      twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ x z +
        twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ y z := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨R, S, hS, rfl⟩ := hy
  have h_q_lt_two_pow : ρ (Q * S) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hS
  have e : ρ P / ρ Q + ρ R / ρ S = ρ (P * S + R * Q) / ρ (Q * S) := by
    rw [div_add_div _ _ hQ hS]; simp only [map_add, map_mul]; ring
  filter_upwards [quotient_evaluation_respects_division (P := P) h_aeval_nonzero hτ hρ hQ, quotient_evaluation_respects_division (P := R) h_aeval_nonzero hτ hρ hS,
    quotient_evaluation_respects_division (P := P * S + R * Q) h_aeval_nonzero hτ hρ h_q_lt_two_pow, nonzero_ideal_element_ae_nonzero h_aeval_nonzero hτ hρ hQ,
    nonzero_ideal_element_ae_nonzero h_aeval_nonzero hτ hρ hS] with z h1 h2 h3 hq hs
  rw [e, h1, h2, h3, div_add_div _ _ hq hs]
  simp only [aeval_to_complex, eval₂_mul, eval₂_add]
  ring

private theorem almost_everywhere_eval_eq_embedding (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly) (hτ : symmetric_positive_definite_complex_matrix τ)
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) (a : L) :
    ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (algebraMap L F a) z = i a := by
  have h : algebraMap L F a = ρ (C a) / ρ 1 := by simp
  filter_upwards [quotient_evaluation_respects_division (P := C a) (Q := 1) h_aeval_nonzero hτ hρ (by simp)] with z hz
  rw [h, hz]
  simp [aeval_to_complex]

private theorem multivariate_polynomial_analytic_on_univ (hAn : extended_ideal_properties) (hτ : symmetric_positive_definite_complex_matrix τ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    AnalyticOnNhd ℂ (aeval_to_complex i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : aeval_to_complex i τ (C a : MvPolynomial (derivation_rank_kernel_structure g M) L) = fun _ => i a := by
      funext z; simp [aeval_to_complex]
    rw [e]; exact analyticOnNhd_const
  | add p q hp hq =>
    have e : aeval_to_complex i τ (p + q) = fun z => aeval_to_complex i τ p z +
        aeval_to_complex i τ q z := by
      funext z; simp [aeval_to_complex]
    rw [e]; exact hp.add hq
  | mul_X p c hp =>
    have e : aeval_to_complex i τ (p * X c) = fun z => aeval_to_complex i τ p z *
        theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := by
      funext z; simp [aeval_to_complex]
    rw [e]; exact hp.mul (hAn g M τ hτ c)

private theorem witt_vector_unit_coeff_zero_cancellation {f h : (Fin g → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hh : AnalyticOnNhd ℂ h Set.univ)
    (hfh : ∀ z, f z * h z = 0) (z₀ : Fin g → ℂ) (hz₀ : f z₀ ≠ 0) : ∀ z, h z = 0 := by
  have aeval_homogeneous_scaling_independence_valuation : h =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [(hf z₀ (Set.mem_univ _)).continuousAt.eventually_ne hz₀] with z hz
    exact (mul_eq_zero.1 (hfh z)).resolve_left hz
  intro z
  exact hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z₀)
    aeval_homogeneous_scaling_independence_valuation (Set.mem_univ z)

private theorem analytic_finite_product_vanishes {ι : Type} (S : Finset ι)
    (u : ι → (Fin g → ℂ) → ℂ) (hu : ∀ r, AnalyticOnNhd ℂ (u r) Set.univ)
    (h : ∀ z, ∏ r ∈ S, u r z = 0) : ∃ r ∈ S, ∀ z, u r z = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd (h 0) (by simp)
  | @insert a s ha ih =>
    by_cases h0 : ∀ z, u a z = 0
    · exact ⟨a, Finset.mem_insert_self a s, h0⟩
    push Not at h0
    obtain ⟨z₀, hz₀⟩ := h0
    have H_product_rule : AnalyticOnNhd ℂ (fun z => ∏ r ∈ s, u r z) Set.univ := by
      have := Finset.analyticOnNhd_prod (𝕜 := ℂ) s (fun r _ => hu r)
      convert this using 1
      funext z
      simp [Finset.prod_apply]
    obtain ⟨r, hr, hr0⟩ := ih (witt_vector_unit_coeff_zero_cancellation (hu a) H_product_rule
      (fun z => by rw [← Finset.prod_insert (f := fun r => u r z) ha]; exact h z) z₀ hz₀)
    exact ⟨r, Finset.mem_insert_of_mem hr, hr0⟩

private theorem algebraic_element_period_map_ae_constant (hAn : extended_ideal_properties) (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly)
    (hτ : symmetric_positive_definite_complex_matrix τ) (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) {x : F}
    (hx : ∃ P Q : MvPolynomial (derivation_rank_kernel_structure g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (halg : IsAlgebraic L x) :
    ∃ r : ℂ, ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ x z = r := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨p, hp0, hpx⟩ := halg
  set d := p.natDegree
  set R : MvPolynomial (derivation_rank_kernel_structure g M) L :=
    ∑ n ∈ Finset.range (d + 1), C (p.coeff n) * P ^ n * Q ^ (d - n) with hR
  have rho_r_eq_zero : ρ R = 0 := by
    have key : ρ R = ρ Q ^ d * Polynomial.aeval (ρ P / ρ Q) p := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, hR, map_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.algHom_C, Algebra.smul_def, div_pow,
        ← pow_mul_pow_sub (ρ Q) hn']
      field_simp
    rw [key, hpx, mul_zero]
  have hmem : R ∈ extended_vanishing_ideal L i τ M := by
    rw [← hρ, RingHom.mem_ker]
    exact rho_r_eq_zero
  have cubic_diophantine_bound_for_helper_fn : ∀ z, ∑ n ∈ Finset.range (d + 1), i (p.coeff n) * aeval_to_complex i τ P z ^ n *
      aeval_to_complex i τ Q z ^ (d - n) = 0 := by
    intro z
    have h0 := ideal_elements_vanish hmem z
    simpa [hR, aeval_to_complex, MvPolynomial.eval₂_sum] using h0
  have hp' : p.map i ≠ 0 := Polynomial.map_ne_zero hp0
  have bounded_integral_power_and_root : ∀ z, aeval_to_complex i τ Q z ≠ 0 →
      (p.map i).eval (aeval_to_complex i τ P z / aeval_to_complex i τ Q z) = 0 := by
    intro z hz
    rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective i.injective]
    have e : ∑ n ∈ Finset.range (d + 1), (p.map i).coeff n *
        (aeval_to_complex i τ P z / aeval_to_complex i τ Q z) ^ n =
        (aeval_to_complex i τ Q z ^ d)⁻¹ * ∑ n ∈ Finset.range (d + 1), i (p.coeff n) *
          aeval_to_complex i τ P z ^ n * aeval_to_complex i τ Q z ^ (d - n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      rw [Polynomial.coeff_map, div_pow, ← pow_mul_pow_sub (aeval_to_complex i τ Q z) hn']
      field_simp
    rw [e, cubic_diophantine_bound_for_helper_fn z, mul_zero]
  have hPa := multivariate_polynomial_analytic_on_univ (i := i) hAn hτ P
  have hQa := multivariate_polynomial_analytic_on_univ (i := i) hAn hτ Q
  have hPc : Continuous (aeval_to_complex i τ P) := continuousOn_univ.1 hPa.continuousOn
  have one_minus_eps_commutes_with_ad : Continuous (aeval_to_complex i τ Q) := continuousOn_univ.1 hQa.continuousOn
  set S := (p.map i).roots.toFinset
  have hG : ∀ z, ∏ r ∈ S, (aeval_to_complex i τ P z - r * aeval_to_complex i τ Q z) = 0 := by
    have hcont : Continuous fun z =>
        ∏ r ∈ S, (aeval_to_complex i τ P z - r * aeval_to_complex i τ Q z) :=
      continuous_finsetProd _ fun r _ => hPc.sub (continuous_const.mul one_minus_eps_commutes_with_ad)
    have hae : (fun z => ∏ r ∈ S, (aeval_to_complex i τ P z - r * aeval_to_complex i τ Q z))
        =ᵐ[volume] fun _ => 0 := by
      filter_upwards [nonzero_ideal_element_ae_nonzero h_aeval_nonzero hτ hρ hQ] with z hz
      apply Finset.prod_eq_zero (i := aeval_to_complex i τ P z / aeval_to_complex i τ Q z)
      · rw [Multiset.mem_toFinset, Polynomial.mem_roots hp']
        exact bounded_integral_power_and_root z hz
      · rw [div_mul_cancel₀ _ hz, sub_self]
    intro z
    exact congrFun ((Continuous.ae_eq_iff_eq (μ := volume) hcont continuous_const).1 hae) z
  obtain ⟨r, -, hr⟩ := analytic_finite_product_vanishes S
    (fun r z => aeval_to_complex i τ P z - r * aeval_to_complex i τ Q z)
    (fun r => hPa.sub (analyticOnNhd_const.mul hQa)) hG
  refine ⟨r, ?_⟩
  filter_upwards [quotient_evaluation_respects_division (P := P) h_aeval_nonzero hτ hρ hQ,
    nonzero_ideal_element_ae_nonzero h_aeval_nonzero hτ hρ hQ] with z h1 hz
  rw [h1, div_eq_iff hz]
  linear_combination hr z

private theorem algebraic_closure_ring_hom_to_complex (hAn : extended_ideal_properties) (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly)
    (hτ : symmetric_positive_definite_complex_matrix τ) (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) (hM : 0 < M) :
    ∃ ψ : algebraicClosure L (intermediate_field_from_ratio hM ρ) →+* ℂ,
      (∀ x : algebraicClosure L (intermediate_field_from_ratio hM ρ), ∀ᵐ z,
        twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ
          (((x : intermediate_field_from_ratio hM ρ)) : F) z = ψ x) ∧
      ∀ a : L, ψ (algebraMap L _ a) = i a := by
  have hrep : ∀ x : intermediate_field_from_ratio hM ρ, ∃ P Q : MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ Q ≠ 0 ∧ (x : F) = ρ P / ρ Q := fun x => field_elements_are_quotients hM x.2
  have hconst : ∀ x : algebraicClosure L (intermediate_field_from_ratio hM ρ), ∃ r : ℂ, ∀ᵐ z,
      twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ (((x : intermediate_field_from_ratio hM ρ)) : F) z =
        r := by
    intro x
    have h1 : IsAlgebraic L (x : intermediate_field_from_ratio hM ρ) := mem_algebraicClosure_iff.1 x.2
    have h2 : IsAlgebraic L ((x : intermediate_field_from_ratio hM ρ) : F) :=
      IntermediateField.isAlgebraic_iff.1 h1
    exact algebraic_element_period_map_ae_constant hAn h_aeval_nonzero hτ hρ (hrep x) h2
  choose h_const_choice h_const using hconst
  have kernel_nonzero : (ae (volume : Measure (Fin g → ℂ))).NeBot :=
    ae_neBot.2 (NeZero.ne _)
  have eqc : ∀ r s : ℂ, (∀ᵐ _z : Fin g → ℂ, r = s) → r = s := fun r s h => h.exists.choose_spec
  refine ⟨{ toFun := h_const_choice, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    h_const, ?_⟩
  · apply eqc
    filter_upwards [h_const 1, almost_everywhere_eval_eq_embedding h_aeval_nonzero hτ hρ (1 : L)] with z h1 h2
    rw [← h1, show (((1 : algebraicClosure L (intermediate_field_from_ratio hM ρ)) :
      intermediate_field_from_ratio hM ρ) : F) = algebraMap L F 1 by simp, h2, map_one]
  · intro x y
    show h_const_choice (x * y) = h_const_choice x * h_const_choice y
    apply eqc
    filter_upwards [h_const (x * y), h_const x, h_const y, evaluation_preserves_multiplication_ae h_aeval_nonzero hτ hρ (hrep x) (hrep y)]
      with z h1 h2 h3 h4
    rw [← h1, ← h2, ← h3, ← h4]
    rfl
  · show h_const_choice 0 = 0
    apply eqc
    filter_upwards [h_const 0, almost_everywhere_eval_eq_embedding h_aeval_nonzero hτ hρ (0 : L)] with z h1 h2
    rw [← h1, show (((0 : algebraicClosure L (intermediate_field_from_ratio hM ρ)) :
      intermediate_field_from_ratio hM ρ) : F) = algebraMap L F 0 by simp, h2, map_zero]
  · intro x y
    show h_const_choice (x + y) = h_const_choice x + h_const_choice y
    apply eqc
    filter_upwards [h_const (x + y), h_const x, h_const y, evaluation_preserves_addition_ae h_aeval_nonzero hτ hρ (hrep x) (hrep y)]
      with z h1 h2 h3 h4
    rw [← h1, ← h2, ← h3, ← h4]
    rfl
  · intro a
    show h_const_choice (algebraMap L _ a) = i a
    apply eqc
    filter_upwards [h_const (algebraMap L _ a), almost_everywhere_eval_eq_embedding h_aeval_nonzero hτ hρ a] with z h1 h2
    rw [← h1, ← h2]
    rfl

private theorem maximal_ideal_lift_to_complex {C A : Type} [Field C] [CommRing A] [Algebra C A]
    [Algebra.FiniteType C A] (m : Ideal A) [m.IsMaximal] (ψ : C →+* ℂ) :
    ∃ φ : A →+* ℂ, (∀ x, φ (algebraMap C A x) = ψ x) ∧ ∀ k ∈ m, φ k = 0 := by
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType C (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ C m)
      (Ideal.Quotient.mkₐ_surjective C m)
  have : Module.Finite C (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing _ _
  let _ : Algebra C ℂ := ψ.toAlgebra
  let lift : (A ⧸ m) →ₐ[C] ℂ := IsAlgClosed.lift
  refine ⟨lift.toRingHom.comp (Ideal.Quotient.mk m), fun x => ?_, fun k hk => ?_⟩
  · show lift (Ideal.Quotient.mk m (algebraMap C A x)) = ψ x
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact lift.commutes x
  · show lift (Ideal.Quotient.mk m k) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hk, map_zero]

private theorem adjoin_maximal_ideal_complex_lift (hAn : extended_ideal_properties) (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly)
    (hτ : symmetric_positive_definite_complex_matrix τ) (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) (hM : 0 < M) (b : derivation_rank_kernel_structure g M)
    (m : Ideal (section_map_from_spec_open hM ρ b)) [m.IsMaximal] :
    ∃ φ : section_map_from_spec_open hM ρ b →+* ℂ, (∀ a : L, φ (algebraMap L (section_map_from_spec_open hM ρ b) a) = i a) ∧
      (∀ k : section_map_from_spec_open hM ρ b, IsAlgebraic L (k : intermediate_field_from_ratio hM ρ) →
        ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ
          (((k : intermediate_field_from_ratio hM ρ)) : F) z = φ k) ∧
      ∀ k ∈ m, φ k = 0 := by
  classical
  obtain ⟨ψ, hψ, h_row_update_smooth⟩ := algebraic_closure_ring_hom_to_complex hAn h_aeval_nonzero hτ hρ hM
  have hCA : ∀ x : algebraicClosure L (intermediate_field_from_ratio hM ρ),
      (x : intermediate_field_from_ratio hM ρ) ∈ section_map_from_spec_open hM ρ b := fun x =>
    Algebra.subset_adjoin (Set.mem_union_left _ (mem_algebraicClosure_iff.1 x.2))
  let ι : algebraicClosure L (intermediate_field_from_ratio hM ρ) →+* section_map_from_spec_open hM ρ b :=
    { toFun := fun x => ⟨x, hCA x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra (algebraicClosure L (intermediate_field_from_ratio hM ρ)) (section_map_from_spec_open hM ρ b) :=
    ι.toAlgebra
  have : Algebra.FiniteType (algebraicClosure L (intermediate_field_from_ratio hM ρ))
      (section_map_from_spec_open hM ρ b) := by
    refine ⟨⟨Finset.univ.image fun c =>
      (⟨_, Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ : section_map_from_spec_open hM ρ b), ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨c, rfl⟩
      · change algebraMap (algebraicClosure L (intermediate_field_from_ratio hM ρ)) _
          ⟨x, mem_algebraicClosure_iff.2 hx⟩ ∈ _
        exact Subalgebra.algebraMap_mem _ _
      · exact Algebra.subset_adjoin
          (Finset.mem_coe.2 (Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩))
    | algebraMap a =>
      change algebraMap (algebraicClosure L (intermediate_field_from_ratio hM ρ)) _
        ⟨_, mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap a)⟩ ∈ _
      exact Subalgebra.algebraMap_mem _ _
    | add x y hx hy ihx ihy =>
      change (⟨x, hx⟩ + ⟨y, hy⟩ : section_map_from_spec_open hM ρ b) ∈ _
      exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      change (⟨x, hx⟩ * ⟨y, hy⟩ : section_map_from_spec_open hM ρ b) ∈ _
      exact mul_mem ihx ihy
  obtain ⟨φ, h_phi_inv, h_max_ideal_prop⟩ := maximal_ideal_lift_to_complex m ψ
  refine ⟨φ, fun a => (h_phi_inv _).trans (h_row_update_smooth a), fun k hk => ?_, h_max_ideal_prop⟩
  filter_upwards [hψ ⟨(k : intermediate_field_from_ratio hM ρ), mem_algebraicClosure_iff.2 hk⟩] with z hz
  rw [hz]
  exact (h_phi_inv _).symm

private theorem period_map_continuous_extension (hAn : extended_ideal_properties) (h_aeval_nonzero : aeval_nonzero_ae_for_nonideal_poly)
    (hτ : symmetric_positive_definite_complex_matrix τ) (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) (hM : 0 < M) {b : derivation_rank_kernel_structure g M}
    (φ : section_map_from_spec_open hM ρ b →+* ℂ)
    (h_algebraic_cond : ∀ k : section_map_from_spec_open hM ρ b, IsAlgebraic L (k : intermediate_field_from_ratio hM ρ) →
      ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : intermediate_field_from_ratio hM ρ)) : F) z = φ k)
    {z₀ : Fin g → ℂ} (hz₀ : theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ b ≠ 0)
    (h_phi_prop_4 : ∀ c, φ ⟨normalized_evaluation hM ρ c / normalized_evaluation hM ρ b,
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
        theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c / theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ b)
    (k : section_map_from_spec_open hM ρ b) :
    ∃ G : (Fin g → ℂ) → ℂ, ContinuousOn G {z | theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0} ∧ G z₀ = φ k ∧
      ∀ᵐ z, twisted_rational_eval i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : intermediate_field_from_ratio hM ρ)) : F) z = G z := by
  have hrep : ∀ x : intermediate_field_from_ratio hM ρ, ∃ P Q : MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ Q ≠ 0 ∧ (x : F) = ρ P / ρ Q := fun x => field_elements_are_quotients hM x.2
  have hθ : ∀ c, Continuous fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c := fun c =>
    continuousOn_univ.1 (hAn g M τ hτ c).continuousOn
  have hb : normalized_evaluation hM ρ b ≠ 0 := by
    intro h0
    have e : (⟨normalized_evaluation hM ρ b / normalized_evaluation hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, rfl⟩)⟩ : section_map_from_spec_open hM ρ b) = 0 :=
      Subtype.ext (by simp [h0])
    have := h_phi_prop_4 b
    rw [e, map_zero, div_self hz₀] at this
    exact zero_ne_one this
  have hbF : ρ (X b) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ≠ 0 := by
    intro h0
    apply hb
    exact Subtype.ext h0
  obtain ⟨h_witness_94, h_log_height_nonneg_4⟩ := div_ne_zero_iff.1 hbF
  obtain ⟨x, hx⟩ := k
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, rfl⟩
    · exact ⟨fun _ => φ ⟨x, Algebra.subset_adjoin (Set.mem_union_left _ hx)⟩,
        continuousOn_const, rfl, h_algebraic_cond ⟨x, Algebra.subset_adjoin (Set.mem_union_left _ hx)⟩ hx⟩
    · refine ⟨fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b,
        (hθ c).continuousOn.div (hθ b).continuousOn fun z hz => hz, (h_phi_prop_4 c).symm, ?_⟩
      have e : (((normalized_evaluation hM ρ c / normalized_evaluation hM ρ b : intermediate_field_from_ratio hM ρ)) :
          F) = ρ (X c) / ρ (X b) := by
        rw [IntermediateField.coe_div]
        exact div_div_div_cancel_right₀ h_log_height_nonneg_4 _ _
      filter_upwards [quotient_evaluation_respects_division (P := X c) h_aeval_nonzero hτ hρ h_witness_94] with z hz
      rw [e, hz]
      simp [aeval_to_complex]
  | algebraMap a =>
    exact ⟨fun _ => φ ⟨_, Subalgebra.algebraMap_mem _ a⟩, continuousOn_const, rfl,
      h_algebraic_cond _ (isAlgebraic_algebraMap a)⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨G₁, hc₁, hz₁, ha₁⟩ := ihx
    obtain ⟨G₂, hc₂, hz₂, ha₂⟩ := ihy
    refine ⟨fun z => G₁ z + G₂ z, hc₁.add hc₂, ?_, ?_⟩
    · show G₁ z₀ + G₂ z₀ = φ (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [map_add, hz₁, hz₂]
    · filter_upwards [ha₁, ha₂, evaluation_preserves_addition_ae h_aeval_nonzero hτ hρ (hrep x) (hrep y)]
        with z h₁ h₂ h₃
      rw [← h₁, ← h₂, ← h₃]
      rfl
  | mul x y hx hy ihx ihy =>
    obtain ⟨G₁, hc₁, hz₁, ha₁⟩ := ihx
    obtain ⟨G₂, hc₂, hz₂, ha₂⟩ := ihy
    refine ⟨fun z => G₁ z * G₂ z, hc₁.mul hc₂, ?_, ?_⟩
    · show G₁ z₀ * G₂ z₀ = φ (⟨x, hx⟩ * ⟨y, hy⟩)
      rw [map_mul, hz₁, hz₂]
    · filter_upwards [ha₁, ha₂, evaluation_preserves_multiplication_ae h_aeval_nonzero hτ hρ (hrep x) (hrep y)]
        with z h₁ h₂ h₃
      rw [← h₁, ← h₂, ← h₃]
      rfl

private theorem jacobian_determinant_continuous (hAn : extended_ideal_properties) (hτ : symmetric_positive_definite_complex_matrix τ)
    (b : derivation_rank_kernel_structure g M) (I : Fin g → derivation_rank_kernel_structure g M) :
    ContinuousOn (fun z => (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b) z
        (Pi.single k 1)).det) {z | theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0} := by
  have h_ratio_in_oval : ∀ j, AnalyticOnNhd ℂ
      (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b)
      {z | theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0} := fun j =>
    ((hAn g M τ hτ (I j)).mono (Set.subset_univ _)).div
      ((hAn g M τ hτ b).mono (Set.subset_univ _)) fun z hz => hz
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.matrix_det (continuous_matrix fun j k => ?_)
  exact continuousOn_iff_continuous_domRestrict.1
    (((h_ratio_in_oval j).fderiv.continuousOn).clm_apply continuousOn_const)

theorem main_result_gaussian_theta_transformations_14 : chain_to_gaussian_theta_transformations_3 := by
  intro hAn h_aeval_nonzero theta_deriv_indep h_intro_34 h_extra_57 g
  obtain ⟨M₁, hM₁, m1_bound⟩ := theta_deriv_indep g
  obtain ⟨M₂, hM₂, h_m_exists⟩ := h_intro_34 g
  obtain ⟨M₃, h_m3_exists, h_witness_43⟩ := h_extra_57 g
  refine ⟨M₁ * M₂ * M₃, by positivity, ?_⟩
  intro M hM log_height_division_bound τ hτ L _ _ i y hy F _ _ ρ hρ m hm b
  have d₁ : M₁ ∣ M := (dvd_mul_of_dvd_left (dvd_mul_right M₁ M₂) M₃).trans log_height_division_bound
  have d₂ : M₂ ∣ M := (dvd_mul_of_dvd_left (dvd_mul_left M₂ M₁) M₃).trans log_height_division_bound
  have d₃ : M₃ ∣ M := (dvd_mul_left M₃ _).trans log_height_division_bound
  obtain ⟨c, hc0, h_det_product_inverse⟩ := h_witness_43 M hM d₃ τ hτ L i y hy F ρ hρ m hm
  choose congruence_vanishing_with_moment_data comap_eq_p j_eq_formula h_witness_76 using h_det_product_inverse b
  let upper_to_real_block : (Fin g → derivation_rank_kernel_structure g M) → section_map_from_spec_open hM ρ b := fun I => ⟨congruence_vanishing_with_moment_data I, comap_eq_p I⟩
  have hunit : Ideal.span (Set.range upper_to_real_block) = ⊤ := by
    by_contra kernel_nonzero
    obtain ⟨m', hm', hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
    obtain ⟨φ, h_phi_eq_i, h_algebraic_cond, h_max_ideal_prop⟩ := adjoin_maximal_ideal_complex_lift hAn h_aeval_nonzero hτ hρ hM b m'
    obtain ⟨z₀, hz₀, h_phi_prop_4⟩ := h_m_exists M hM d₂ τ hτ L i y hy F ρ hρ b φ h_phi_eq_i h_algebraic_cond
    obtain ⟨I, det_bound_divisibility⟩ := m1_bound M hM d₁ τ hτ b z₀ hz₀
    obtain ⟨G, h_continuous_on_5, h_last_component_7, h_group_property⟩ :=
      period_map_continuous_extension hAn h_aeval_nonzero hτ hρ hM φ h_algebraic_cond hz₀ h_phi_prop_4 (upper_to_real_block I)
    have hU : IsOpen {z | theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0} :=
      isOpen_ne_fun (continuousOn_univ.1 (hAn g M τ hτ b).continuousOn) continuous_const
    have hae : (fun z => c * G z) =ᵐ[volume.restrict {z | theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0}]
        fun z => (Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I j) / theta_series_with_shift_gaussian_theta_transformations_3 M τ z b) z
            (Pi.single k 1)).det := by
      refine ae_restrict_of_ae ?_
      filter_upwards [h_group_property, h_witness_76 I] with z h₁ h₂
      rw [← h₁]
      exact h₂
    have power_series_homogenized_eval : ContinuousOn (fun z => c * G z) {z | theta_series_with_shift_gaussian_theta_transformations_3 M τ z b ≠ 0} :=
      continuousOn_const.mul h_continuous_on_5
    have heq : c * G z₀ = _ := Measure.eqOn_open_of_ae_eq hae hU power_series_homogenized_eval
      (jacobian_determinant_continuous hAn hτ b I) hz₀
    have house_zero_eq_zero_house_function_and_theta_polynomials : φ (upper_to_real_block I) = 0 := h_max_ideal_prop _ (hle (Ideal.subset_span ⟨I, rfl⟩))
    rw [h_last_component_7, house_zero_eq_zero_house_function_and_theta_polynomials, mul_zero] at heq
    exact det_bound_divisibility heq.symm
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at hunit
  obtain ⟨a, ha⟩ := hunit
  let e := Fintype.equivFin (Fin g → derivation_rank_kernel_structure g M)
  refine ⟨Fintype.card (Fin g → derivation_rank_kernel_structure g M), fun k => (a (e.symm k) : _),
    fun k => congruence_vanishing_with_moment_data (e.symm k), fun k => e.symm k, fun k => ⟨(a (e.symm k)).2, comap_eq_p _, j_eq_formula _⟩, ?_⟩
  have h1 := congrArg (fun x : section_map_from_spec_open hM ρ b => (x : intermediate_field_from_ratio hM ρ)) ha
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, OneMemClass.coe_one] at h1
  rw [← h1]
  exact Equiv.sum_comp e.symm (fun I => (a I : intermediate_field_from_ratio hM ρ) * congruence_vanishing_with_moment_data I)

end bounded_height_framework_2.gaussian_theta_transformations
