module
public import Proofs.formal_group_weierstrass

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds PowerSeries WeierstrassCurve

private lemma formal_group_map_ring_hom {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {W : WeierstrassCurve A} {P : A⟦X⟧ × A⟦X⟧} (hP : formal_group_curve_eq W P) :
    formal_group_curve_eq (W.map f) (P.1.map f, P.2.map f) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h1,
      map_zero]
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h2,
      map_zero]
  · have h := congrArg (PowerSeries.map f) h3
    simp only [map_add, map_mul, map_pow, PowerSeries.map_C] at h
    simpa using h

private lemma existence_formal_group_lift (hU : formal_group_existence_uniqueness) (hT : coefficient_agreement_iff)
    (W : WeierstrassCurve ℤ) {t : ℤ⟦X⟧} (ht : constantCoeff t = 0) :
    ∃ P ψ, P.1 = t ∧ formal_group_exponential_over_Q W P ψ := by
  obtain ⟨w, hw, -⟩ := hU ℤ W t ht
  obtain ⟨ψ, hψ, -⟩ := (hT ℚ (W.map (Int.castRingHom ℚ))).1 _ (formal_group_map_ring_hom _ hw)
  exact ⟨(t, w), ψ, rfl, hw, hψ⟩

private lemma coeff_agreement_formal_group (hT : coefficient_agreement_iff) {W : WeierstrassCurve ℤ}
    {P Q : ℤ⟦X⟧ × ℤ⟦X⟧} {φ ψ : ℚ⟦X⟧} (hP : formal_group_exponential_over_Q W P φ) (hQ : formal_group_exponential_over_Q W Q ψ)
    {n : ℕ} (h : ∀ j < n, coeff j P.1 = coeff j Q.1) :
    (∀ j < n, coeff j φ = coeff j ψ) ∧
      ((coeff n P.1 - coeff n Q.1 : ℤ) : ℚ) = coeff n φ - coeff n ψ := by
  have h' : ∀ j < n, coeff j (P.1.map (Int.castRingHom ℚ)) =
      coeff j (Q.1.map (Int.castRingHom ℚ)) := by
    intro j hj
    rw [coeff_map, coeff_map, h j hj]
  obtain ⟨h1, h2⟩ := (hT ℚ (W.map (Int.castRingHom ℚ))).2 _ _ φ ψ
    (formal_group_map_ring_hom _ hP.1) (formal_group_map_ring_hom _ hQ.1) hP.2 hQ.2 n
  refine ⟨h1.1 h', ?_⟩
  rw [← h2 h', coeff_map, coeff_map]
  push_cast
  rfl

private noncomputable def coeff_correction_term (W : WeierstrassCurve ℤ) (χ : ℚ⟦X⟧) (p n : ℕ) : ℚ :=
  (p * coeff n χ - (if p ∣ n then hasse_count W p * coeff (n / p) χ else 0) +
    (if p ^ 2 ∣ n then bad_reduction_indicator W p * coeff (n / p ^ 2) χ else 0)) / p

private lemma coeff_difference_is_integer {W : WeierstrassCurve ℤ} {φ ψ : ℚ⟦X⟧} (hφ : p_integrality_condition W φ)
    (hψ : p_integrality_condition W ψ) (phi_bound : constantCoeff φ = 0) (psi_zero_eq : constantCoeff ψ = 0) {n : ℕ}
    (h : ∀ j < n, coeff j φ = coeff j ψ) : ∃ c : ℤ, coeff n φ - coeff n ψ = c := by
  have h_j_bound_2 : ∀ k : ℕ, 1 < k → coeff (n / k) φ = coeff (n / k) ψ := by
    intro k hk
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.zero_div, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        phi_bound, psi_zero_eq]
    · exact h _ (Nat.div_lt_self hn hk)
  have hden : ∀ p : ℕ, p.Prime → ¬ p ∣ (coeff n φ - coeff n ψ).den := by
    intro p hp hpd
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have e : coeff_correction_term W φ p n - coeff_correction_term W ψ p n = coeff n φ - coeff n ψ := by
      unfold coeff_correction_term
      rw [h_j_bound_2 p hp.one_lt, h_j_bound_2 (p ^ 2) (Nat.one_lt_pow two_ne_zero hp.one_lt)]
      field_simp
      ring
    have hdvd := Rat.sub_den_dvd (coeff_correction_term W φ p n) (coeff_correction_term W ψ p n)
    rw [e] at hdvd
    rcases (Nat.Prime.dvd_mul hp).1 (hpd.trans hdvd) with h1 | h1
    · exact hφ p n hp h1
    · exact hψ p n hp h1
  have moller_column_decomposition : (coeff n φ - coeff n ψ).den = 1 := by
    by_contra kernel_nonzero
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd kernel_nonzero
    exact hden p hp hpd
  exact ⟨_, (Rat.coe_int_num_of_den_eq_one moller_column_decomposition).symm⟩

private def partial_lift_condition (W : WeierstrassCurve ℤ) (φ : ℚ⟦X⟧) (n : ℕ) (t : ℤ⟦X⟧) : Prop :=
  constantCoeff t = 0 ∧ ∃ P ψ, P.1 = t ∧ formal_group_exponential_over_Q W P ψ ∧ ∀ j < n, coeff j ψ = coeff j φ

private lemma exists_good_step (hU : formal_group_existence_uniqueness) (hT : coefficient_agreement_iff)
    (hL : exponential_implies_integrality_valuation_height_bounds_5_3) {W : WeierstrassCurve ℤ} {φ : ℚ⟦X⟧} (phi_bound : constantCoeff φ = 0)
    (hφ : p_integrality_condition W φ) {n : ℕ} {t : ℤ⟦X⟧} (ht : partial_lift_condition W φ n t) :
    ∃ t', partial_lift_condition W φ (n + 1) t' ∧ ∀ j < n, coeff j t' = coeff j t := by
  obtain ⟨height_of_finite_family_nonneg, P, ψ, rfl, hP, h_log_height_bound_6⟩ := ht
  obtain ⟨c, hc⟩ :=
    coeff_difference_is_integer hφ (hL W P ψ hP) phi_bound hP.2.1 (fun j hj => (h_log_height_bound_6 j hj).symm)
  have hcoeff : ∀ j, coeff j (P.1 + C c * X ^ n) = coeff j P.1 + if j = n then c else 0 := by
    intro j
    rw [map_add, coeff_C_mul_X_pow]
  have h_t_prime_ne_zero : constantCoeff (P.1 + C c * X ^ n) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hcoeff, coeff_zero_eq_constantCoeff_apply, height_of_finite_family_nonneg]
    split_ifs with h0
    · subst h0
      have hc0 : (c : ℚ) = 0 := by
        rw [← hc, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, phi_bound,
          hP.2.1, sub_zero]
      rw [zero_add]
      exact_mod_cast hc0
    · rfl
  obtain ⟨Q, χ, h_q_plus_one_bound, hQ⟩ := existence_formal_group_lift hU hT W h_t_prime_ne_zero
  have ideal_restriction_norm_bound : ∀ j < n, coeff j Q.1 = coeff j P.1 := by
    intro j hj
    rw [h_q_plus_one_bound, hcoeff, ite_eq_right hj.ne, add_zero]
  obtain ⟨h1, h2⟩ := coeff_agreement_formal_group hT hQ hP ideal_restriction_norm_bound
  refine ⟨_, ⟨h_t_prime_ne_zero, Q, χ, h_q_plus_one_bound, hQ, ?_⟩, fun j hj => by rw [hcoeff, ite_eq_right hj.ne, add_zero]⟩
  intro j hj
  rcases Nat.lt_add_one_iff_lt_or_eq.1 hj with hj | rfl
  · rw [h1 j hj, h_log_height_bound_6 j hj]
  · rw [h_q_plus_one_bound, hcoeff, ite_eq_left rfl] at h2
    push_cast at h2
    linarith

private lemma single_element_approximation (hU : formal_group_existence_uniqueness) (hT : coefficient_agreement_iff)
    (hL : exponential_implies_integrality_valuation_height_bounds_5_3) {W : WeierstrassCurve ℤ} {φ : ℚ⟦X⟧} (phi_bound : constantCoeff φ = 0)
    (hφ : p_integrality_condition W φ) : ∃ s : ℕ → ℤ⟦X⟧, (∀ n, partial_lift_condition W φ n (s n)) ∧
      ∀ n, ∀ j < n, coeff j (s (n + 1)) = coeff j (s n) := by
  have base : partial_lift_condition W φ 0 0 := by
    obtain ⟨P, ψ, hP1, hP⟩ := existence_formal_group_lift hU hT W (t := 0) (map_zero _)
    exact ⟨map_zero _, P, ψ, hP1, hP, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  choose! g hg hg' using fun n (t : ℤ⟦X⟧) (ht : partial_lift_condition W φ n t) =>
    exists_good_step hU hT hL phi_bound hφ ht
  have hs : ∀ n, partial_lift_condition W φ n (Nat.rec (motive := fun _ => ℤ⟦X⟧) 0 g n) := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih => exact hg n _ ih
  exact ⟨fun n => Nat.rec (motive := fun _ => ℤ⟦X⟧) 0 g n, hs, fun n => hg' n _ (hs n)⟩

public theorem main_result_formal_group_existence : existence_implication_chain := by
  intro hU hT hL W φ phi_bound hφ
  obtain ⟨s, hs, hss⟩ := single_element_approximation hU hT hL phi_bound hφ
  have hstab : ∀ j m, j < m → coeff j (s m) = coeff j (s (j + 1)) := by
    intro j m hm
    induction m with
    | zero => exact absurd hm (Nat.not_lt_zero j)
    | succ m ih =>
      rcases Nat.lt_add_one_iff_lt_or_eq.1 hm with h | h
      · rw [hss m j h, ih h]
      · rw [h]
  have valuation_subring_integral_2 : constantCoeff (PowerSeries.mk fun j => coeff j (s (j + 1))) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_zero_eq_constantCoeff_apply]
    exact (hs 1).1
  obtain ⟨P, ψ, hP1, hP⟩ := existence_formal_group_lift hU hT W valuation_subring_integral_2
  have hψ : ψ = φ := by
    ext n
    obtain ⟨-, Q, χ, h_q_plus_one_bound, hQ, h_log_height_bound_6⟩ := hs (n + 1)
    have ideal_restriction_norm_bound : ∀ j < n + 1, coeff j P.1 = coeff j Q.1 := by
      intro j hj
      rw [hP1, h_q_plus_one_bound, coeff_mk, hstab j (n + 1) hj]
    rw [(coeff_agreement_formal_group hT hP hQ ideal_restriction_norm_bound).1 n (Nat.lt_add_one n), h_log_height_bound_6 n (Nat.lt_add_one n)]
  exact ⟨P, hψ ▸ hP⟩

end valuation_height_bounds_4
