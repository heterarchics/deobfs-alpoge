module

public import Proofs.weierstrass_addition_formula_2

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

private lemma period_pair_lattice_divisibility (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) (m n : ℤ) :
    ((m : ℂ) * L.ω₁ + n * L.ω₂) / p ∈ L.lattice ↔ (p : ℤ) ∣ m ∧ (p : ℤ) ∣ n := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  constructor
  · intro h
    obtain ⟨k, l, e⟩ := PeriodPair.mem_lattice.mp h
    rw [eq_div_iff hp'] at e
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp L.indep ((p : ℝ) * k - m) ((p : ℝ) * l - n)
      (by simp only [Complex.real_smul]; push_cast; linear_combination e)
    exact ⟨⟨k, by exact_mod_cast (sub_eq_zero.mp h₁).symm⟩,
      ⟨l, by exact_mod_cast (sub_eq_zero.mp h₂).symm⟩⟩
  · rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
    exact PeriodPair.mem_lattice.mpr ⟨k, l, by push_cast; field_simp⟩

private noncomputable def period_pair_scaled_point (L : PeriodPair) (p : ℕ) (x : ℤ × ℤ) : ℂ :=
  ((x.1 : ℂ) * L.ω₁ + x.2 * L.ω₂) / p

private def residue_pairs_finite_set (p : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico 0 (p : ℤ) ×ˢ Finset.Ico 0 (p : ℤ)).erase (0, 0)

private lemma icO_mod_p_unique {p : ℕ} {a b : ℤ} (ha : a ∈ Finset.Ico 0 (p : ℤ))
    (hb : b ∈ Finset.Ico 0 (p : ℤ)) (h : (p : ℤ) ∣ a - b) : a = b := by
  simp only [Finset.mem_Ico] at ha hb
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
  omega

private lemma scaled_points_distinct_mod_lattice {L : PeriodPair} {p : ℕ} (hp : p ≠ 0)
    {x y : ℤ × ℤ} (hx : x ∈ residue_pairs_finite_set p) (hy : y ∈ residue_pairs_finite_set p)
    (h : period_pair_scaled_point L p x - period_pair_scaled_point L p y ∈ L.lattice) : x = y := by
  simp only [residue_pairs_finite_set, Finset.mem_erase, Finset.mem_product] at hx hy
  have e : period_pair_scaled_point L p x - period_pair_scaled_point L p y =
      (((x.1 - y.1 : ℤ) : ℂ) * L.ω₁ + ((x.2 - y.2 : ℤ) : ℂ) * L.ω₂) / p := by
    simp only [period_pair_scaled_point]; push_cast; ring
  rw [e, period_pair_lattice_divisibility L hp] at h
  exact Prod.ext (icO_mod_p_unique hx.2.1 hy.2.1 h.1) (icO_mod_p_unique hx.2.2 hy.2.2 h.2)

private lemma p_multiple_decomposition (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) {z : ℂ}
    (hz : (p : ℂ) * z ∈ L.lattice) : z ∈ L.lattice ∨
      ∃ t ∈ (residue_pairs_finite_set p).image (period_pair_scaled_point L p), z - t ∈ L.lattice := by
  obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.mp hz
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hpz : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  set x : ℤ × ℤ := (m % p, n % p) with hx
  have hmem : z - period_pair_scaled_point L p x ∈ L.lattice := by
    have int_mv_polynomial_eval : z - period_pair_scaled_point L p x =
        (((m - m % p : ℤ) : ℂ) * L.ω₁ + ((n - n % p : ℤ) : ℂ) * L.ω₂) / p := by
      rw [eq_div_iff hp', sub_mul, mul_comm z, ← e]
      simp only [period_pair_scaled_point, hx]; push_cast; field_simp; ring
    rw [int_mv_polynomial_eval, period_pair_lattice_divisibility L hp]
    exact ⟨⟨m / p, by rw [Int.emod_def]; ring⟩, ⟨n / p, by rw [Int.emod_def]; ring⟩⟩
  by_cases h0 : x = (0, 0)
  · left
    simpa [h0, period_pair_scaled_point] using hmem
  · refine Or.inr ⟨_, Finset.mem_image_of_mem _ ?_, hmem⟩
    simp only [residue_pairs_finite_set, Finset.mem_erase, Finset.mem_product, Finset.mem_Ico, hx]
    exact ⟨h0, ⟨Int.emod_nonneg _ hpz.ne', Int.emod_lt_of_pos _ hpz⟩,
      Int.emod_nonneg _ hpz.ne', Int.emod_lt_of_pos _ hpz⟩

theorem trivial_main_theorem_implication : weierstrass_main_implication_e := by
  classical
  intro hU hG hN hS W p hΔ hp hp3
  have := Fact.mk hp
  obtain ⟨L, hL⟩ := hU W hΔ
  obtain ⟨φ, phi_comp_i_eq_s, phi_bound, h_phi_eval_eq⟩ := hG W L hL
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨L', hL', hdisc⟩ := hS L p hp0
  have h_fderiv : weierstrass_discriminant_valuation_height_bounds_5 L = W.Δ := by
    rw [weierstrass_discriminant_valuation_height_bounds_5, hL.1, hL.2]
    linear_combination (-1 / 1728 : ℂ) * W.c_relation
  set s₀ := (residue_pairs_finite_set p).image (period_pair_scaled_point L p)
  have house_zero_eq_zero_house_function_and_theta_polynomials : (0 : ℤ) ∈ Finset.Ico 0 (p : ℤ) := by simp [hp.pos]
  have h_complex_sign : (residue_pairs_finite_set p).card = p ^ 2 - 1 := by
    rw [residue_pairs_finite_set, Finset.card_erase_of_mem (Finset.mem_product.mpr ⟨house_zero_eq_zero_house_function_and_theta_polynomials, house_zero_eq_zero_house_function_and_theta_polynomials⟩),
      Finset.card_product, Int.card_Ico, sq]
    simp
  have hcard : s₀.card = p ^ 2 - 1 := by
    rw [Finset.card_image_of_injOn fun x hx y hy h ↦
      scaled_points_distinct_mod_lattice (L := L) hp.ne_zero hx hy (by simp [h]), h_complex_sign]
  have hsub : L.lattice ≤ L'.lattice := fun z hz ↦
    (hL' z).mpr (by simpa using L.lattice.smul_mem (p : ℤ) hz)
  have hmem : ∀ t ∈ s₀, t ∈ L'.lattice ∧ t ∉ L.lattice := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨(hL' _).mpr (PeriodPair.mem_lattice.mpr ⟨x.1, x.2, ?_⟩), fun h ↦ ?_⟩
    · simp only [period_pair_scaled_point]; field_simp
    · simp only [residue_pairs_finite_set, Finset.mem_erase, Finset.mem_product] at hx
      rw [period_pair_scaled_point, period_pair_lattice_divisibility L hp.ne_zero] at h
      exact hx.1 (Prod.ext (icO_mod_p_unique hx.2.1 house_zero_eq_zero_house_function_and_theta_polynomials (by simpa using h.1))
        (icO_mod_p_unique hx.2.2 house_zero_eq_zero_house_function_and_theta_polynomials (by simpa using h.2)))
  have hinj : ∀ t ∈ s₀, ∀ t' ∈ s₀, t - t' ∈ L.lattice → t = t' := by
    intro t ht t' ht' h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht'
    rw [scaled_points_distinct_mod_lattice hp.ne_zero hx hy h]
  have hcover : ∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ t ∈ s₀, z - t ∈ L.lattice :=
    fun z hz ↦ p_multiple_decomposition L hp.ne_zero ((hL' z).mp hz)
  have heven : Even s₀.card :=
    hcard ▸ Nat.Odd.sub_odd ((hp.odd_of_ne_two (by omega)).pow) odd_one
  have hnorm := hN L L' s₀ hsub heven hmem hinj hcover
  change weierstrass_discriminant_valuation_height_bounds_5 L' * _ = weierstrass_discriminant_valuation_height_bounds_5 L ^ _ at hnorm
  rw [hdisc, h_fderiv, hcard, pow_succ] at hnorm
  have v_le_bound_expr : (p : ℂ) ^ 12 * (∏ t ∈ s₀, L.derivWeierstrassP t) ^ 4 = W.Δ ^ (p ^ 2 - 1) :=
    mul_right_cancel₀ hΔ (by linear_combination hnorm)
  have h_integral_inj_hom : Set.InjOn φ s₀ := fun t ht t' ht' h ↦
    hinj t ht t' ht' ((phi_bound _).mp (by rw [map_sub, h, sub_self]))
  have h_factorization_3 : ∀ t ∈ s₀, weierstrass_cubic_polynomial W ((φ t).xRep 0) = L.derivWeierstrassP t ^ 2 := by
    intro t ht
    rw [h_phi_eval_eq t (hmem t ht).2, L.derivWeierstrassP_sq t (hmem t ht).2, weierstrass_cubic_polynomial, hL.1, hL.2]
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    ring
  refine ⟨s₀.image φ, fun T ↦ ?_, by rw [Finset.card_image_of_injOn h_integral_inj_hom, hcard], ?_⟩
  · rw [addOrderOf_eq_prime_iff, Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, fun h ↦ (hmem t ht).2 ((phi_bound t).mp h)⟩
      rw [← map_nsmul, phi_bound, nsmul_eq_mul]
      exact (hL' t).mp (hmem t ht).1
    · rintro ⟨hT, valuation_subring_integral_2⟩
      obtain ⟨z, rfl⟩ := phi_comp_i_eq_s T
      rw [← map_nsmul, phi_bound, nsmul_eq_mul] at hT
      obtain hz | ⟨t, ht, hzt⟩ := hcover z ((hL' z).mpr hT)
      · exact absurd ((phi_bound z).mpr hz) valuation_subring_integral_2
      · refine ⟨t, ht, ?_⟩
        rw [← sub_eq_zero, ← map_sub, phi_bound]
        simpa using neg_mem hzt
  · rw [Finset.prod_image h_integral_inj_hom, Finset.prod_congr rfl fun t ht ↦ by rw [h_factorization_3 t ht]]
    simp_rw [← pow_mul]
    rw [Finset.prod_pow]
    exact v_le_bound_expr

end valuation_height_bounds_4
