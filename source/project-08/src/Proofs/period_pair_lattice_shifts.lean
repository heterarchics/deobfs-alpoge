module
public import Proofs.weierstrass_period_lattice_2

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma period_pair_linear_independent (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) :
    LinearIndependent ℝ ![2 * π / μ * (τ : ℂ), 2 * π / μ] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have is_homogeneous_2 : (2 * π / μ : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hμ
  have h1 : (2 * π / μ : ℂ) * ((s : ℂ) * τ + t) = 0 := by
    rw [← hst]; simp only [Complex.real_smul]; ring
  have h2 : (s : ℂ) * τ + t = 0 := (mul_eq_zero.mp h1).resolve_left is_homogeneous_2
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h2
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.zero_im] at hasFDeriv_im_of_hasDerivAt
  have hs : s = 0 := by
    rcases mul_eq_zero.mp hasFDeriv_im_of_hasDerivAt with h | h
    · exact h
    · exact absurd h τ.im_pos.ne'
  refine ⟨hs, ?_⟩
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h2
  simpa [hs] using hasFDeriv_re_of_hasDerivAt

private noncomputable def period_pair_from_tau_mu_valuation_height_bounds_5 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair :=
  ⟨2 * π / μ * τ, 2 * π / μ, period_pair_linear_independent τ μ hμ⟩

private lemma zmod_zero_implies_integer_multiple {p : ℕ} (d : ℤ) (h : (d : ZMod p) = 0) :
    ∃ k : ℤ, (d : ℂ) = p * k := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h
  exact ⟨k, by rw [hk]; push_cast; ring⟩

private lemma lattice_point_formula (L : PeriodPair) (p : ℕ) (c : Fin 2 → ZMod p) :
    sum_of_two_lattice_shifts L p c =
      (((c 0).val / p : ℚ) : ℂ) * L.ω₁ + (((c 1).val / p : ℚ) : ℂ) * L.ω₂ := by
  simp only [sum_of_two_lattice_shifts, Rat.cast_div, Rat.cast_natCast]
  ring

private lemma lattice_point_in_lattice_implies_zero {L : PeriodPair} {p : ℕ} [Fact p.Prime]
    {c : Fin 2 → ZMod p} (h : sum_of_two_lattice_shifts L p c ∈ L.lattice) : c = 0 := by
  rw [lattice_point_formula, PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at h
  have key : ∀ x : ZMod p, ((x.val / p : ℚ)).den = 1 → x = 0 := by
    intro x hx
    have hp : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hlt : (x.val : ℚ) < p := by exact_mod_cast x.val_lt
    set q : ℚ := x.val / p with hq
    have hnum : (q.num : ℚ) = q := by exact_mod_cast Rat.coe_int_num_of_den_eq_one hx
    have h0 : 0 ≤ q := by positivity
    have h1 : q < 1 := by rw [hq, div_lt_one hp]; exact hlt
    have hn : q.num = 0 := by
      have exponential_size_bound : (0 : ℚ) ≤ q.num := by rw [hnum]; exact h0
      have product_le_exponential : (q.num : ℚ) < 1 := by rw [hnum]; exact h1
      have c1 : 0 ≤ q.num := by exact_mod_cast exponential_size_bound
      have c2 : q.num < 1 := by exact_mod_cast product_le_exponential
      omega
    have zero_character_bounded_denominator : q = 0 := by rw [← hnum, hn]; simp
    rw [hq, div_eq_zero_iff] at zero_character_bounded_denominator
    rcases zero_character_bounded_denominator with h | h
    · exact (ZMod.val_eq_zero x).mp (by exact_mod_cast h)
    · exact absurd h hp.ne'
  funext i
  fin_cases i
  · exact key _ h.1
  · exact key _ h.2

private lemma lattice_point_difference_in_lattice (L : PeriodPair) (p : ℕ) [Fact p.Prime]
    (c c' : Fin 2 → ZMod p) :
    sum_of_two_lattice_shifts L p c - sum_of_two_lattice_shifts L p c' - sum_of_two_lattice_shifts L p (c - c') ∈ L.lattice := by
  have hd : ∀ i, ∃ k : ℤ, (((c i).val : ℤ) - (c' i).val - ((c - c') i).val : ℤ) = (p : ℂ) * k := by
    intro i
    obtain ⟨k, hk⟩ := zmod_zero_implies_integer_multiple (p := p)
      (((c i).val : ℤ) - (c' i).val - ((c - c') i).val) (by push_cast; simp)
    exact ⟨k, by exact_mod_cast hk⟩
  obtain ⟨k₀, hk₀⟩ := hd 0
  obtain ⟨k₁, hk₁⟩ := hd 1
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine PeriodPair.mem_lattice.mpr ⟨k₀, k₁, ?_⟩
  push_cast at hk₀ hk₁
  simp only [sum_of_two_lattice_shifts]
  rw [div_sub_div_same, div_sub_div_same, eq_div_iff hp]
  linear_combination (-L.ω₁) * hk₀ + (-L.ω₂) * hk₁

private lemma scalar_mult_nonzero_mod_p_valuation_height_bounds_5_3 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) (ha : a ≠ 0)
    (k : ℕ) (hk : k ∈ Finset.Ico 1 p) : k • a ≠ 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), Ne, smul_eq_zero, not_or]
  refine ⟨?_, ha⟩
  rw [ZMod.natCast_eq_zero_iff]
  rintro ⟨c, rfl⟩
  simp only [Finset.mem_Ico] at hk
  rcases c with _ | c
  · omega
  · nlinarith

private lemma product_weierstrass_p_discriminant_ratio (hD : lattice_index_discriminant_relation) (hML : eisenstein_g2_g3_formula)
    (W : WeierstrassCurve ℂ) (p : ℕ) [Fact p.Prime] (τ : ℍ) (μ : ℂ) (L : PeriodPair)
    (a : Fin 2 → ZMod p) (X : ℕ → ℂ) (hp : 3 ≤ p) (hM : is_scaled_eisenstein_pair W.c₄ W.c₆ τ μ)
    (h1 : L.ω₁ = 2 * π / μ * τ) (h2 : L.ω₂ = 2 * π / μ) (ha : a ≠ 0)
    (hX : ∀ k ∈ Finset.Ico 1 p, X k = L.weierstrassP (sum_of_two_lattice_shifts L p (k • a)) - W.b₂ / 12)
    (τ' : ℍ) (μ' : ℂ) (L' : PeriodPair) (hμ' : μ' ≠ 0) (h_coeff_eq_4 : L'.ω₁ = 2 * π / μ' * τ')
    (h2' : L'.ω₂ = 2 * π / μ') (hle : L.lattice ≤ L'.lattice)
    (opaque_X_property_from_group_data : ∀ c : ZMod p, sum_of_two_lattice_shifts L p (c • a) ∈ L'.lattice)
    (hcov : ∀ w ∈ L'.lattice, ∃ c : ZMod p, w - sum_of_two_lattice_shifts L p (c • a) ∈ L.lattice) :
    (∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W (X k)) ^ 2 / W.Δ ^ (p - 1) =
      μ ^ 12 * ModularForm.discriminant τ / (μ' ^ 12 * ModularForm.discriminant τ') := by
  have hμ := hM.1
  obtain ⟨hg₂, hg₃⟩ := hML τ μ L hμ h1 h2
  obtain ⟨lift_up_eq_zeta, last_component_3⟩ := hML τ' μ' L' hμ' h_coeff_eq_4 h2'
  have hDL : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = μ ^ 12 * ModularForm.discriminant τ := by
    rw [hg₂, hg₃, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]; ring
  have h_disc_bound_2 : L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2 = μ' ^ 12 * ModularForm.discriminant τ' := by
    rw [lift_up_eq_zeta, last_component_3, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]; ring
  have delta_eq_pow : W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
    have hc := W.c_relation
    rw [hM.2.1, hM.2.2] at hc
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    linear_combination hc / 1728
  have kernel_nonzero : μ ^ 12 * ModularForm.discriminant τ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hμ) (ModularForm.discriminant_ne_zero τ)
  have hne' : μ' ^ 12 * ModularForm.discriminant τ' ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hμ') (ModularForm.discriminant_ne_zero τ')
  set t : ℕ → ℂ := fun k => sum_of_two_lattice_shifts L p (k • a) with ht
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ k : ℕ, k • a = (k : ZMod p) • a := fun k =>
    (Nat.cast_smul_eq_nsmul (ZMod p) k a).symm
  have h_intro_26 : ∀ k ∈ Finset.Ico 1 p, t k ∉ L.lattice := fun k hk h =>
    scalar_mult_nonzero_mod_p_valuation_height_bounds_5_3 a ha k hk (lattice_point_in_lattice_implies_zero h)
  have shifted_poly_eq : ∀ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W (X k) = L.derivWeierstrassP (t k) ^ 2 := by
    intro k hk
    rw [hX k hk, L.derivWeierstrassP_sq _ (h_intro_26 k hk), hg₂, hg₃, ← hM.2.1, ← hM.2.2]
    simp only [weierstrass_cubic_polynomial, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring
  have hinj : ∀ k ∈ Finset.Ico 1 p, ∀ k' ∈ Finset.Ico 1 p, t k - t k' ∈ L.lattice → k = k' := by
    intro k hk k' hk' h
    have h3 := lattice_point_difference_in_lattice L p (k • a) (k' • a)
    have h4 : sum_of_two_lattice_shifts L p (k • a - k' • a) ∈ L.lattice := by
      have := L.lattice.sub_mem h h3
      simpa [ht] using this
    have h5 := lattice_point_in_lattice_implies_zero h4
    rw [aeval_scaling_homogeneous_norm_and_integral_dependence k, aeval_scaling_homogeneous_norm_and_integral_dependence k', ← sub_smul, smul_eq_zero] at h5
    have reduction_coordinate_height_dichotomy : (k : ZMod p) = k' := sub_eq_zero.mp (h5.resolve_right ha)
    rw [ZMod.natCast_eq_natCast_iff'] at reduction_coordinate_height_dichotomy
    simp only [Finset.mem_Ico] at hk hk'
    rwa [Nat.mod_eq_of_lt hk.2, Nat.mod_eq_of_lt hk'.2] at reduction_coordinate_height_dichotomy
  have h_inj_on : Set.InjOn t (Finset.Ico 1 p) := by
    intro k hk k' hk' h
    exact hinj k hk k' hk' (by rw [h, sub_self]; exact L.lattice.zero_mem)
  set s := (Finset.Ico 1 p).image t with hs
  have hcard : s.card = p - 1 := by
    rw [hs, Finset.card_image_of_injOn h_inj_on, Nat.card_Ico]
  have hodd : p ≠ 2 := by omega
  have heven : Even s.card := by
    rw [hcard]; exact (Fact.out : p.Prime).even_sub_one hodd
  have hmem : ∀ x ∈ s, x ∈ L'.lattice ∧ x ∉ L.lattice := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨?_, h_intro_26 k hk⟩
    have h := opaque_X_property_from_group_data (k : ZMod p)
    rw [← aeval_scaling_homogeneous_norm_and_integral_dependence k] at h
    exact h
  have hdist : ∀ x ∈ s, ∀ x' ∈ s, x - x' ∈ L.lattice → x = x' := by
    intro x hx x' hx' h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hx'
    rw [hinj k hk k' hk' h]
  have hcover : ∀ z ∈ L'.lattice, z ∈ L.lattice ∨ ∃ x ∈ s, z - x ∈ L.lattice := by
    intro z hz
    obtain ⟨c, hc⟩ := hcov z hz
    by_cases hc0 : c = 0
    · left
      simpa [hc0, sum_of_two_lattice_shifts] using hc
    · right
      refine ⟨t c.val, Finset.mem_image_of_mem _ ?_, ?_⟩
      · simp only [Finset.mem_Ico]
        exact ⟨Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero c).mpr hc0), ZMod.val_lt c⟩
      · simpa [ht, aeval_scaling_homogeneous_norm_and_integral_dependence, ZMod.natCast_zmod_val] using hc
  have hN := hD L L' s hle heven hmem hdist hcover
  rw [hcard, hDL, h_disc_bound_2] at hN
  have H_product_rule : (∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W (X k)) ^ 2 =
      (∏ x ∈ s, L.derivWeierstrassP x) ^ 4 := by
    rw [Finset.prod_congr rfl shifted_poly_eq, hs, Finset.prod_image (fun k hk k' hk' h => h_inj_on hk hk' h),
      Finset.prod_pow, ← pow_mul]
  rw [H_product_rule, delta_eq_pow, div_eq_div_iff (pow_ne_zero _ kernel_nonzero) hne']
  set D := μ ^ 12 * ModularForm.discriminant τ with hd_def
  set D' := μ' ^ 12 * ModularForm.discriminant τ' with hd'_def
  clear_value D D'
  have hp1 : p - 1 + 1 = p := by omega
  rw [hp1] at hN
  have house_pow_le_pow_house : D ^ p = D ^ (p - 1) * D := by
    rw [← pow_succ, hp1]
  linear_combination hN + house_pow_le_pow_house


theorem main_conjunction_prop_result : main_conjunction_prop_valuation_height_bounds_5 := by
  intro hD hML W p _ τ μ L a X hp hM h1 h2 ha hX
  have hμ : μ ≠ 0 := hM.1
  have h_map_algebra : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  by_cases h0 : a 0 = 0
  · have a_one_ne_zero : a 1 ≠ 0 := fun h => ha (by funext i; fin_cases i <;> simp [h0, h])
    set τ' : ℍ := prime_as_positive_real p • τ with def_tau_prime
    have hτ' : (τ' : ℂ) = p * τ := by
      rw [def_tau_prime, UpperHalfPlane.coe_pos_real_smul]
      simp [prime_as_positive_real, Complex.real_smul]
    have hμ' : μ * p ≠ 0 := mul_ne_zero hμ h_map_algebra
    set L' := period_pair_from_tau_mu_valuation_height_bounds_5 τ' (μ * p) hμ' with hL'
    have e1 : L'.ω₁ = L.ω₁ := by
      simp only [hL', period_pair_from_tau_mu_valuation_height_bounds_5, h1, hτ']; field_simp
    have e2 : L'.ω₂ * p = L.ω₂ := by
      simp only [hL', period_pair_from_tau_mu_valuation_height_bounds_5, h2]; field_simp
    have hle : L.lattice ≤ L'.lattice := by
      rw [PeriodPair.lattice, Submodule.span_le]
      rintro x (rfl | rfl)
      · exact PeriodPair.mem_lattice.mpr ⟨1, 0, by rw [e1]; simp⟩
      · exact PeriodPair.mem_lattice.mpr ⟨0, p, by rw [← e2]; push_cast; ring⟩
    have opaque_X_property_from_group_data : ∀ c : ZMod p, sum_of_two_lattice_shifts L p (c • a) ∈ L'.lattice := by
      intro c
      refine PeriodPair.mem_lattice.mpr ⟨0, (c * a 1).val, ?_⟩
      rw [sum_of_two_lattice_shifts, eq_div_iff h_map_algebra]
      simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero, ZMod.val_zero, Nat.cast_zero,
        zero_mul, Int.cast_zero, zero_add, Int.cast_natCast]
      linear_combination ((c * a 1).val : ℂ) * e2
    have hcov : ∀ w ∈ L'.lattice, ∃ c : ZMod p, w - sum_of_two_lattice_shifts L p (c • a) ∈ L.lattice := by
      intro w hw
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
      set c : ZMod p := (n : ZMod p) / a 1 with hc
      have c0 : (c • a) 0 = 0 := by simp [h0]
      have c1 : (c • a) 1 = n := by
        simp only [Pi.smul_apply, smul_eq_mul, hc]; field_simp
      obtain ⟨k, hk⟩ := zmod_zero_implies_integer_multiple (p := p) (n - ((n : ZMod p).val : ℤ))
        (by push_cast; simp)
      refine ⟨c, PeriodPair.mem_lattice.mpr ⟨m, k, ?_⟩⟩
      rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', sum_of_two_lattice_shifts, div_eq_iff h_map_algebra, c0, c1]
      simp only [ZMod.val_zero, Nat.cast_zero, zero_mul, zero_add]
      push_cast at hk
      linear_combination (-(m : ℂ) * p) * e1 - (n : ℂ) * e2 - L.ω₂ * hk
    rw [product_weierstrass_p_discriminant_ratio hD hML W p τ μ L a X hp hM h1 h2 ha hX τ' (μ * p) L' hμ' rfl rfl
      hle opaque_X_property_from_group_data hcov, discriminant_ratio_valuation_height_bounds_5, ← def_tau_prime]
    simp only [h0, ↓reduceIte]
    have hΔ := ModularForm.discriminant_ne_zero τ'
    field_simp
  · set b : ℕ := (a 1 / a 0).val with hb
    set τ' : ℍ := inverse_prime_as_positive_real p • ((b : ℝ) +ᵥ τ) with def_tau_prime
    have hτ' : (τ' : ℂ) * p = b + τ := by
      rw [def_tau_prime, UpperHalfPlane.coe_pos_real_smul, UpperHalfPlane.coe_vadd]
      simp only [inverse_prime_as_positive_real, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
      field_simp
    set L' := period_pair_from_tau_mu_valuation_height_bounds_5 τ' μ hμ with hL'
    have e1 : L'.ω₁ * p = L.ω₁ + b * L.ω₂ := by
      simp only [hL', period_pair_from_tau_mu_valuation_height_bounds_5, h1, h2]
      rw [mul_assoc, hτ']; ring
    have e2 : L'.ω₂ = L.ω₂ := by simp only [hL', period_pair_from_tau_mu_valuation_height_bounds_5, h2]
    have hbz : ((b : ℕ) : ZMod p) = a 1 / a 0 := by rw [hb, ZMod.natCast_zmod_val]
    have hle : L.lattice ≤ L'.lattice := by
      rw [PeriodPair.lattice, Submodule.span_le]
      rintro x (rfl | rfl)
      · refine PeriodPair.mem_lattice.mpr ⟨p, -(b : ℤ), ?_⟩
        push_cast
        linear_combination e1 - (b : ℂ) * e2
      · exact PeriodPair.mem_lattice.mpr ⟨0, 1, by rw [e2]; simp⟩
    have opaque_X_property_from_group_data : ∀ c : ZMod p, sum_of_two_lattice_shifts L p (c • a) ∈ L'.lattice := by
      intro c
      obtain ⟨k, hk⟩ := zmod_zero_implies_integer_multiple (p := p)
        (((c * a 1).val : ℤ) - ((c * a 0).val : ℤ) * b) (by
          push_cast
          simp only [ZMod.natCast_zmod_val, hbz]
          field_simp
          ring)
      refine PeriodPair.mem_lattice.mpr ⟨(c * a 0).val, k, ?_⟩
      rw [sum_of_two_lattice_shifts, eq_div_iff h_map_algebra]
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
      push_cast at hk
      linear_combination ((c * a 0).val : ℂ) * e1 + ((k : ℂ) * p) * e2 - L.ω₂ * hk
    have hcov : ∀ w ∈ L'.lattice, ∃ c : ZMod p, w - sum_of_two_lattice_shifts L p (c • a) ∈ L.lattice := by
      intro w hw
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
      set c : ZMod p := (m : ZMod p) / a 0 with hc
      have c0 : (c • a) 0 = m := by simp only [Pi.smul_apply, smul_eq_mul, hc]; field_simp
      obtain ⟨k₁, hk₁⟩ := zmod_zero_implies_integer_multiple (p := p) (m - ((m : ZMod p).val : ℤ))
        (by push_cast; simp)
      obtain ⟨k₂, hk₂⟩ := zmod_zero_implies_integer_multiple (p := p)
        (m * b + p * n - (((c • a) 1).val : ℤ)) (by
          push_cast
          simp only [ZMod.natCast_zmod_val, hbz, ZMod.natCast_self, zero_mul, add_zero,
            Pi.smul_apply, smul_eq_mul, hc]
          field_simp
          ring)
      refine ⟨c, PeriodPair.mem_lattice.mpr ⟨k₁, k₂, ?_⟩⟩
      rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', sum_of_two_lattice_shifts, div_eq_iff h_map_algebra, c0]
      push_cast at hk₁ hk₂
      linear_combination (-(m : ℂ)) * e1 - ((n : ℂ) * p) * e2 - L.ω₁ * hk₁ - L.ω₂ * hk₂
    rw [product_weierstrass_p_discriminant_ratio hD hML W p τ μ L a X hp hM h1 h2 ha hX τ' μ L' hμ rfl rfl
      hle opaque_X_property_from_group_data hcov, discriminant_ratio_valuation_height_bounds_5, ← def_tau_prime]
    simp only [h0, ↓reduceIte]
    have hΔ := ModularForm.discriminant_ne_zero τ'
    field_simp

end valuation_height_bounds_4
