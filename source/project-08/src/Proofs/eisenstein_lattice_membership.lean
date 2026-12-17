module
public import Proofs.elliptic_torsion_specialization

@[expose] public section

namespace valuation_height_bounds_4

open PeriodPair

private lemma lattice_closed_under_integer_multiplication (L : PeriodPair) (k : ℤ) {x : ℂ} (hx : x ∈ L.lattice) :
    (k : ℂ) * x ∈ L.lattice := by
  rw [← zsmul_eq_mul]
  exact L.lattice.smul_mem k hx

private lemma eisenstein_integer_conjugate_factorization (ζ : ℂ) (a b : ℤ) (p : ℕ)
    (p_j_eq_two_false : (ζ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
      (ζ ^ 2 + ζ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p)) :
    ∃ ζ' : ℂ, (∃ m n : ℤ, ζ' = m + n * ζ) ∧ ((a : ℂ) + b * ζ) * (a + b * ζ') = p ∧
      starRingEnd ℂ ζ = ζ' := by
  rcases p_j_eq_two_false with ⟨hζ, hn⟩ | ⟨hζ, hn⟩
  · refine ⟨-ζ, ⟨0, -1, by push_cast; ring⟩, ?_, ?_⟩
    · have hn' : ((a : ℂ)) ^ 2 + (b : ℂ) ^ 2 = p := by exact_mod_cast hn
      linear_combination hn' - (b : ℂ) ^ 2 * hζ
    · have hw : (starRingEnd ℂ ζ) ^ 2 + 1 = 0 := by
        have := congrArg (starRingEnd ℂ) hζ
        simpa using this
      have H_product_rule : (starRingEnd ℂ ζ - ζ) * (starRingEnd ℂ ζ + ζ) = 0 := by
        linear_combination hw - hζ
      rcases mul_eq_zero.mp H_product_rule with h | h
      · exfalso
        have hasFDeriv_im_of_hasDerivAt : ζ.im = 0 := Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h)
        have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re hζ
        simp [sq, hasFDeriv_im_of_hasDerivAt] at hasFDeriv_re_of_hasDerivAt
        nlinarith [mul_self_nonneg ζ.re]
      · linear_combination h
  · refine ⟨-1 - ζ, ⟨-1, -1, by push_cast; ring⟩, ?_, ?_⟩
    · have hn' : ((a : ℂ)) ^ 2 - a * b + (b : ℂ) ^ 2 = p := by exact_mod_cast hn
      linear_combination hn' - (b : ℂ) ^ 2 * hζ
    · have hw : (starRingEnd ℂ ζ) ^ 2 + starRingEnd ℂ ζ + 1 = 0 := by
        have := congrArg (starRingEnd ℂ) hζ
        simpa using this
      have H_product_rule : (starRingEnd ℂ ζ - ζ) * (starRingEnd ℂ ζ + ζ + 1) = 0 := by
        linear_combination hw - hζ
      rcases mul_eq_zero.mp H_product_rule with h | h
      · exfalso
        have hasFDeriv_im_of_hasDerivAt : ζ.im = 0 := Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h)
        have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re hζ
        simp [sq, hasFDeriv_im_of_hasDerivAt] at hasFDeriv_re_of_hasDerivAt
        nlinarith [sq_nonneg (ζ.re + 1 / 2)]
      · linear_combination h

private lemma no_small_scalar_preserves_lattice (L : PeriodPair) (c : ℂ) (hc0 : c ≠ 0) (hc : ‖c‖ < 1) :
    ¬ ∀ w ∈ L.lattice, c * w ∈ L.lattice := by
  intro h
  have hω : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  have hmem : ∀ n : ℕ, c ^ n * L.ω₁ ∈ L.lattice := by
    intro n
    induction n with
    | zero => simpa using L.ω₁_mem_lattice
    | succ n ih => rw [pow_succ', mul_assoc]; exact h _ ih
  let s : ℕ → L.lattice := fun n => ⟨c ^ n * L.ω₁, hmem n⟩
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hs : Function.Injective s := by
    intro m n hmn
    have h1 : c ^ m * L.ω₁ = c ^ n * L.ω₁ := congrArg Subtype.val hmn
    have h2 : c ^ m = c ^ n := mul_right_cancel₀ hω h1
    have h3 : ‖c‖ ^ m = ‖c‖ ^ n := by rw [← norm_pow, ← norm_pow, h2]
    exact (pow_right_strictAnti₀ hpos hc).injective h3
  have hsum := (L.hasSum_sumInvPow 0 (r := 3) (by norm_num)).summable
  have ht := (hsum.tendsto_cofinite_zero.comp hs.tendsto_cofinite)
  rw [Nat.cofinite_eq_atTop] at ht
  have hε : (0 : ℝ) < (‖L.ω₁‖ ^ 3)⁻¹ := by positivity
  obtain ⟨n, hn⟩ := ((Metric.tendsto_atTop.mp ht) _ hε)
  have hn' := hn n le_rfl
  simp only [Function.comp_apply, s, sub_zero, dist_zero_right, norm_inv, norm_pow,
    norm_mul] at hn'
  have hle : (‖c‖ ^ n) ^ 3 ≤ 1 := pow_le_one₀ (by positivity)
    (pow_le_one₀ hpos.le hc.le)
  have h_omega_ge_half : 0 < ‖L.ω₁‖ ^ 3 := by positivity
  have : (‖L.ω₁‖ ^ 3)⁻¹ ≤ ((‖c‖ ^ n * ‖L.ω₁‖) ^ 3)⁻¹ := by
    rw [mul_pow]
    apply inv_anti₀ (by positivity)
    calc (‖c‖ ^ n) ^ 3 * ‖L.ω₁‖ ^ 3 ≤ 1 * ‖L.ω₁‖ ^ 3 := by gcongr
      _ = ‖L.ω₁‖ ^ 3 := one_mul _
  linarith

theorem lattice_membership_via_generator (L : PeriodPair) (ζ : ℂ) (hζ : ∀ z ∈ L.lattice, ζ * z ∈ L.lattice)
    (a b : ℤ) (p : ℕ) (hp : p.Prime)
    (p_j_eq_two_false : (ζ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
      (ζ ^ 2 + ζ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p))
    (t : ℂ) (ht : t ∉ L.lattice) (existence_special_eigenvector : (p : ℂ) * t ∈ L.lattice)
    (aeval_comp_eq : ((a : ℂ) + b * ζ) * t ∈ L.lattice) :
    ∀ z, ((a : ℂ) + b * ζ) * z ∈ L.lattice ↔ ∃ j : ℤ, z - j * t ∈ L.lattice := by
  obtain ⟨ζ', ⟨m, n, hζ'⟩, H_product_rule, hconj⟩ := eisenstein_integer_conjugate_factorization ζ a b p p_j_eq_two_false
  set κ : ℂ := (a : ℂ) + b * ζ with hκ
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h_lattice_mult : ∀ (u v : ℤ) (x : ℂ), (∀ w ∈ L.lattice, x * w ∈ L.lattice) →
      ∀ w ∈ L.lattice, ((u : ℂ) + v * x) * w ∈ L.lattice := by
    intro u v x hx w hw
    rw [add_mul, mul_assoc]
    exact add_mem (lattice_closed_under_integer_multiplication L u hw) (lattice_closed_under_integer_multiplication L v (hx w hw))
  have alg_map_compat : ∀ w ∈ L.lattice, κ * w ∈ L.lattice := h_lattice_mult a b ζ hζ
  have zeta_mul_lattice : ∀ w ∈ L.lattice, ζ' * w ∈ L.lattice := by
    intro w hw
    rw [hζ']
    exact h_lattice_mult m n ζ hζ w hw
  have h_lattice_mem_3 : ∀ w ∈ L.lattice, ((a : ℂ) + b * ζ') * w ∈ L.lattice := h_lattice_mult a b ζ' zeta_mul_lattice
  intro z
  constructor
  · intro hz
    have morphism_evaluation_at_points : (p : ℂ) * z ∈ L.lattice := by
      have := h_lattice_mem_3 _ hz
      rwa [← mul_assoc, mul_comm _ κ, H_product_rule] at this
    obtain ⟨t1, t2, hT⟩ := mem_lattice.mp existence_special_eigenvector
    obtain ⟨derivation_pair_in_closure, total_scale, hZc⟩ := mem_lattice.mp morphism_evaluation_at_points
    have hd : (p : ℤ) ∣ t1 * total_scale - t2 * derivation_pair_in_closure := by
      by_contra hnd
      obtain ⟨e, f, hef⟩ := (hirr.coprime_iff_not_dvd.mpr hnd).symm
      have h_nonneg_expression : κ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at H_product_rule
        exact hp0 H_product_rule.symm
      have hnorm : ‖κ‖ ^ 2 = p := by
        rw [← Complex.normSq_eq_norm_sq]
        have h1 := Complex.mul_conj κ
        rw [hκ, map_add, map_mul, map_intCast, map_intCast, hconj, ← hκ,
          H_product_rule] at h1
        exact_mod_cast h1.symm
      apply no_small_scalar_preserves_lattice L (κ / p) (div_ne_zero h_nonneg_expression hp0)
      · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
        have hn2 : ‖κ / p‖ ^ 2 = 1 / p := by
          rw [norm_div, div_pow, hnorm, Complex.norm_natCast]
          field_simp
        by_contra independent_on_Z
        push Not at independent_on_Z
        have : (1 : ℝ) ≤ ‖κ / p‖ ^ 2 := by nlinarith
        rw [hn2, le_div_iff₀ (by linarith)] at this
        linarith
      intro w hw
      obtain ⟨period_matrix_col0, between_points_inequality, hW⟩ := mem_lattice.mp hw
      have h_linear_comb_eq_one : (e : ℂ) * ((t1 : ℂ) * total_scale - t2 * derivation_pair_in_closure) + f * p = 1 := by exact_mod_cast hef
      have key : κ / p * w = (e : ℂ) * (((period_matrix_col0 * total_scale - between_points_inequality * derivation_pair_in_closure : ℤ) : ℂ) * (κ * t) +
          ((t1 * between_points_inequality - t2 * period_matrix_col0 : ℤ) : ℂ) * (κ * z)) + (f : ℂ) * (κ * w) := by
        rw [div_mul_eq_mul_div, div_eq_iff hp0]
        push_cast
        linear_combination (-(κ * w)) * h_linear_comb_eq_one + e * κ * ((period_matrix_col0 * total_scale - between_points_inequality * derivation_pair_in_closure) * hT +
          (t1 * between_points_inequality - t2 * period_matrix_col0) * hZc - (t1 * total_scale - t2 * derivation_pair_in_closure) * hW)
      rw [key]
      refine add_mem (lattice_closed_under_integer_multiplication L e (add_mem (lattice_closed_under_integer_multiplication L _ aeval_comp_eq) (lattice_closed_under_integer_multiplication L _ hz)))
        (lattice_closed_under_integer_multiplication L f (alg_map_compat w hw))
    have hnot : ¬ ((p : ℤ) ∣ t1 ∧ (p : ℤ) ∣ t2) := by
      rintro ⟨⟨u1, hu1⟩, ⟨primrec_snd_unpair, hu2⟩⟩
      apply ht
      rw [mem_lattice]
      refine ⟨u1, primrec_snd_unpair, mul_left_cancel₀ hp0 ?_⟩
      rw [← hT, hu1, hu2]
      push_cast
      ring
    obtain ⟨j, hj1, hj2⟩ : ∃ j : ℤ, (p : ℤ) ∣ derivation_pair_in_closure - j * t1 ∧ (p : ℤ) ∣ total_scale - j * t2 := by
      by_cases h1 : (p : ℤ) ∣ t1
      · have h2 : ¬ (p : ℤ) ∣ t2 := fun h2 => hnot ⟨h1, h2⟩
        obtain ⟨e, f, hef⟩ := hirr.coprime_iff_not_dvd.mpr h2
        have coordinate_satisfies_H : (p : ℤ) ∣ derivation_pair_in_closure := by
          have : (p : ℤ) ∣ t2 * derivation_pair_in_closure := by
            have h3 : (p : ℤ) ∣ t1 * total_scale := dvd_mul_of_dvd_left h1 total_scale
            have := dvd_sub h3 hd
            rwa [sub_sub_cancel] at this
          exact (hprime.dvd_or_dvd this).resolve_left h2
        refine ⟨f * total_scale, ?_, ?_⟩
        · exact dvd_sub coordinate_satisfies_H (dvd_mul_of_dvd_right h1 _)
        · exact ⟨total_scale * e, by linear_combination (-total_scale) * hef⟩
      · obtain ⟨e, f, hef⟩ := hirr.coprime_iff_not_dvd.mpr h1
        refine ⟨f * derivation_pair_in_closure, ⟨derivation_pair_in_closure * e, by linear_combination (-derivation_pair_in_closure) * hef⟩, ?_⟩
        have : (p : ℤ) ∣ t1 * (total_scale - f * derivation_pair_in_closure * t2) := by
          have h3 : t1 * (total_scale - f * derivation_pair_in_closure * t2) = (t1 * total_scale - t2 * derivation_pair_in_closure) + (e * derivation_pair_in_closure * t2) * p := by
            linear_combination (-(derivation_pair_in_closure * t2)) * hef
          rw [h3]
          exact dvd_add hd (dvd_mul_left _ _)
        exact (hprime.dvd_or_dvd this).resolve_left h1
    obtain ⟨u1, hu1⟩ := hj1
    obtain ⟨primrec_snd_unpair, hu2⟩ := hj2
    refine ⟨j, mem_lattice.mpr ⟨u1, primrec_snd_unpair, mul_left_cancel₀ hp0 ?_⟩⟩
    have e1 : (derivation_pair_in_closure : ℂ) - j * t1 = p * u1 := by exact_mod_cast hu1
    have e2 : (total_scale : ℂ) - j * t2 = p * primrec_snd_unpair := by exact_mod_cast hu2
    linear_combination (-L.ω₁) * e1 - L.ω₂ * e2 + hZc - (j : ℂ) * hT
  · rintro ⟨j, hj⟩
    have : κ * z = κ * (z - j * t) + j * (κ * t) := by ring
    rw [this]
    exact add_mem (alg_map_compat _ hj) (lattice_closed_under_integer_multiplication L j aeval_comp_eq)

end valuation_height_bounds_4
