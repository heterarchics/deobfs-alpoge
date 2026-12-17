module
public import Proofs.elliptic_curve_height

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private theorem height_zero_eq_zero_valuation_height_bounds_5 {A B : ℤ} : extract_denominator_from_elliptic_curve_point (0 : elliptic_curve_points_type A B) = 0 := rfl

private theorem prime_dvd_scaled_height (h_intro_param_3 : denominator_divisibility_closure_valuation_height_bounds_5_2) {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0)
    {P : elliptic_curve_points_type A B} {p r : ℕ} (hp : p.Prime) (hr : p ∣ extract_denominator_from_elliptic_curve_point (r • P)) (j : ℕ) :
    p ∣ extract_denominator_from_elliptic_curve_point ((j * r) • P) := by
  induction j with
  | zero => simp [height_zero_eq_zero_valuation_height_bounds_5]
  | succ j ih =>
    rw [Nat.succ_mul, add_smul]
    exact (h_intro_param_3 A B hD p hp _ _ ih hr).2

private theorem prime_dvd_diff_height (h_intro_param_3 : denominator_divisibility_closure_valuation_height_bounds_5_2) {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0)
    {P : elliptic_curve_points_type A B} {p a b : ℕ} (hp : p.Prime) (hab : b ≤ a) (ha : p ∣ extract_denominator_from_elliptic_curve_point (a • P))
    (hb : p ∣ extract_denominator_from_elliptic_curve_point (b • P)) : p ∣ extract_denominator_from_elliptic_curve_point ((a - b) • P) := by
  have hneg := (h_intro_param_3 A B hD p hp _ _ hb hb).1
  have h := (h_intro_param_3 A B hD p hp _ _ ha hneg).2
  have he : a • P + -(b • P) = (a - b) • P := by
    conv_lhs => rw [← Nat.sub_add_cancel hab, add_smul]
    exact add_neg_cancel_right _ _
  rwa [he] at h

private theorem minimal_scale_divisibility (h_intro_param_3 : denominator_divisibility_closure_valuation_height_bounds_5_2) {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0)
    {P : elliptic_curve_points_type A B} {p r : ℕ} (hp : p.Prime) (hr0 : 0 < r) (hr : p ∣ extract_denominator_from_elliptic_curve_point (r • P))
    (exists_orthogonal_nilpotent_element : ∀ k, 0 < k → k < r → ¬ p ∣ extract_denominator_from_elliptic_curve_point (k • P)) :
    ∀ k, 0 < k → p ∣ extract_denominator_from_elliptic_curve_point (k • P) → r ∣ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hpk
    rcases lt_trichotomy k r with hlt | heq | hgt
    · exact absurd hpk (exists_orthogonal_nilpotent_element k hk hlt)
    · exact heq ▸ dvd_refl r
    · have hsub := prime_dvd_diff_height h_intro_param_3 hD hp hgt.le hpk hr
      have hr' := ih (k - r) (by omega) (by omega) hsub
      have := Nat.dvd_add hr' (dvd_refl r)
      rwa [Nat.sub_add_cancel hgt.le] at this

private theorem prime_square_divides_height (h_bilinear_bound_2 : denominator_is_perfect_square) {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (Q : elliptic_curve_points_type A B) (hpQ : p ∣ extract_denominator_from_elliptic_curve_point Q) : p ^ 2 ∣ extract_denominator_from_elliptic_curve_point Q := by
  cases Q with
  | zero => exact dvd_zero _
  | some x y h =>
    have heq : y ^ 2 = x ^ 3 + A * x + B := by
      have h1 := h.1
      rw [WeierstrassCurve.Affine.equation_iff] at h1
      simpa [weierstrass_curve_from_int] using h1
    obtain ⟨b, hb, -⟩ := h_bilinear_bound_2 A B x y heq
    change p ∣ x.den at hpQ
    change p ^ 2 ∣ x.den
    rw [hb] at hpQ ⊢
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpQ) 2

private theorem product_prime_squares_divides (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (X : ℕ)
    (h : ∀ p ∈ s, p ^ 2 ∣ X) : ∏ p ∈ s, p ^ 2 ∣ X := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have homogeneous_submodule_as_span : ∀ p ∈ s, p.Prime := fun p hp' => hs p (Finset.mem_insert_of_mem hp')
    have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ s, p ^ 2) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow 2 2 ?_
      rw [Nat.coprime_primes (hs a (Finset.mem_insert_self a s)) (homogeneous_submodule_as_span q hq)]
      rintro rfl
      exact ha hq
    exact hcop.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s))
      (ih homogeneous_submodule_as_span fun p hp' => h p (Finset.mem_insert_of_mem hp'))

public theorem divisibility_properties_conjunction_valuation_height_bounds_5_3 : divisibility_properties_conjunction_valuation_height_bounds_5_2 := by
  intro h_intro_param_3 h_bilinear_bound_2 A B hD P _ n hn germ_weighted_count
  have H_product_rule : radical_diophantine_approximation_height_bounds (extract_denominator_from_elliptic_curve_point (n • P)) ^ 2 =
      ∏ p ∈ (extract_denominator_from_elliptic_curve_point (n • P)).primeFactors, p ^ 2 := by
    unfold radical_diophantine_approximation_height_bounds
    exact (Finset.prod_pow _ _ _).symm
  rw [H_product_rule]
  refine product_prime_squares_divides _ (fun p hp => (Nat.mem_primeFactors.mp hp).1) _ ?_
  intro p hp
  obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
  have hex : ∃ m, 0 < m ∧ p ∣ extract_denominator_from_elliptic_curve_point (m • P) := by
    obtain ⟨m, hm0, -, hm⟩ := germ_weighted_count p hpp hpn
    exact ⟨m, hm0, hm⟩
  classical
  let r := Nat.find hex
  have hr : 0 < r ∧ p ∣ extract_denominator_from_elliptic_curve_point (r • P) := Nat.find_spec hex
  have exists_orthogonal_nilpotent_element : ∀ k, 0 < k → k < r → ¬ p ∣ extract_denominator_from_elliptic_curve_point (k • P) :=
    fun k hk h_ker_finrank_eq hpk => Nat.find_min hex h_ker_finrank_eq ⟨hk, hpk⟩
  have log_height_division_bound := minimal_scale_divisibility h_intro_param_3 hD hpp hr.1 hr.2 exists_orthogonal_nilpotent_element
  have hrn : r ∣ n := log_height_division_bound n (by omega) hpn
  have h_lt_floor : r < n := by
    obtain ⟨m, hm0, hmn, hm⟩ := germ_weighted_count p hpp hpn
    exact lt_of_le_of_lt (Nat.le_of_dvd hm0 (log_height_division_bound m hm0 hm)) hmn
  obtain ⟨t, ht⟩ := hrn
  have height_of_pair_u_one : 2 ≤ t := by
    rcases Nat.lt_or_ge t 2 with h | h
    · interval_cases t <;> simp_all
    · exact h
  set l := t.minFac with hl
  have ring_equiv_mul_div_identity : l.Prime := Nat.minFac_prime (by omega)
  have hlt : l ∣ t := Nat.minFac_dvd t
  have hln : l ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨ring_equiv_mul_div_identity, ht ▸ dvd_mul_of_dvd_right hlt r, by omega⟩
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hln)
  apply prime_square_divides_height h_bilinear_bound_2 hpp
  obtain ⟨u, hu⟩ := hlt
  have hnl : n / l = u * r := by
    rw [ht, hu, mul_comm l u, ← mul_assoc, Nat.mul_div_cancel _ ring_equiv_mul_div_identity.pos, mul_comm]
  rw [hnl]
  exact prime_dvd_scaled_height h_intro_param_3 hD hpp hr.2 u

end valuation_height_bounds_4
