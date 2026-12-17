module
public import Proofs.analytic_torsion_convergence
public import Proofs.period_pair_discriminant
public import Proofs.weierstrass_p_lattice_symmetry
public import Proofs.weierstrass_p_differential

@[expose] public section

namespace valuation_height_bounds_4

open PeriodPair

private lemma exists_matrix_inversion_for_tau_shift (p : ℕ) (hp : p.Prime) (e : ℤ) (τ₀ : ℂ)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (h_im_eq : τ₀.im ≠ 0) (β u v : ℤ)
    (hN : u ^ 2 - e * u * v + v ^ 2 = p) (h₁ : (p : ℤ) ∣ u - β * v)
    (h₂ : (p : ℤ) ∣ v + (u - e * v) * β) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      moebius_transform a' b' c' d' ((τ₀ + β) / p) = τ₀ := by
  obtain ⟨d', hd⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_map_algebra : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have boolean_component_weight : v ≠ 0 := by
    rintro rfl
    have hu : u ^ 2 = (p : ℤ) := by linear_combination hN
    have h2 : u.natAbs ^ 2 = p := by
      have := congrArg Int.natAbs hu
      simpa [Int.natAbs_pow] using this
    have hdvd : u.natAbs ∣ p := ⟨u.natAbs, by rw [← h2]; ring⟩
    have h_two_pow_bound := hp.two_le
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
    · rw [h] at h2
      omega
    · rw [h] at h2
      nlinarith
  refine ⟨u - e * v, -q, v, d', ?_, ?_⟩
  · apply mul_left_cancel₀ hp0
    linear_combination -(u - e * v) * hd - v * hq + hN
  · unfold moebius_transform
    generalize def_tau_prime : (τ₀ + β) / (p : ℂ) = τ'
    have hτ' : (p : ℂ) * τ' = τ₀ + β := by
      rw [← def_tau_prime]
      field_simp
    have h_bound_30 : (u : ℂ) - β * v = p * d' := by exact_mod_cast hd
    have h_smooth_bound : (v : ℂ) + (u - e * v) * β = p * q := by exact_mod_cast hq
    have hden : (v : ℂ) * τ' + d' ≠ 0 := by
      intro h0
      have h1 : (v : ℂ) * (τ₀ + β) + p * d' = 0 := by
        linear_combination (p : ℂ) * h0 - (v : ℂ) * hτ'
      have := congrArg Complex.im h1
      simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        add_zero, Complex.add_re, zero_mul, Complex.natCast_re, mul_zero, Complex.natCast_im,
        Complex.zero_im, mul_eq_zero, Int.cast_eq_zero] at this
      rcases this with h | h
      · exact boolean_component_weight (by exact_mod_cast h)
      · exact h_im_eq h
    push_cast
    rw [div_eq_iff hden]
    apply mul_left_cancel₀ h_map_algebra
    linear_combination (u - e * v - τ₀ * v) * hτ' + h_smooth_bound + τ₀ * h_bound_30 - v * hτ

private lemma lattice_membership_implies_divisibility_mod_p (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) (P Q : ℤ)
    (h : ((P : ℂ) * L.ω₁ + Q * L.ω₂) / p ∈ L.lattice) :
    (P : ZMod p) = 0 ∧ (Q : ZMod p) = 0 := by
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp h
  have h_map_algebra : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [eq_div_iff h_map_algebra] at hmn
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp L.indep ((p * m - P : ℤ) : ℝ)
    ((p * n - Q : ℤ) : ℝ) (by
      simp only [Complex.real_smul]
      push_cast
      linear_combination hmn)
  have h_coeff_eq_4 : (p : ℤ) * m - P = 0 := by exact_mod_cast h1
  have h2' : (p : ℤ) * n - Q = 0 := by exact_mod_cast h2
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨m, by linarith⟩,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨n, by linarith⟩⟩

private lemma tau_mul_lattice_element_expansion (e : ℤ) {τ₀ ω₁ ω₂ : ℂ} (hω : ω₁ = τ₀ * ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (A B : ℤ) :
    τ₀ * (A * ω₁ + B * ω₂) = ((B - e * A : ℤ) : ℂ) * ω₁ + ((-A : ℤ) : ℂ) * ω₂ := by
  subst hω
  push_cast
  linear_combination (A * ω₂) * hτ

private lemma neg_e_minus_tau_mul_lattice_element_expansion (e : ℤ) {τ₀ ω₁ ω₂ : ℂ} (hω : ω₁ = τ₀ * ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (A B : ℤ) :
    (-e - τ₀) * (A * ω₁ + B * ω₂) = ((-B : ℤ) : ℂ) * ω₁ + ((A - e * B : ℤ) : ℂ) * ω₂ := by
  subst hω
  push_cast
  linear_combination (-A * ω₂) * hτ

private lemma roots_of_quadratic_are_tau_or_conjugate {e : ℤ} {τ₀ θ : ℂ} (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0)
    (hθ : θ ^ 2 + e * θ + 1 = 0) : θ = τ₀ ∨ θ = -e - τ₀ := by
  have : (θ - τ₀) * (θ - (-e - τ₀)) = 0 := by linear_combination hθ - hτ
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

private lemma conjugate_root_preserves_lattice (L : PeriodPair) (e : ℤ) {τ₀ ζ : ℂ} (hω : L.ω₁ = τ₀ * L.ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hζ : ζ = τ₀ ∨ ζ = -e - τ₀) {v : ℂ}
    (boolean_component_weight : v ∈ L.lattice) : ζ * v ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp boolean_component_weight
  rcases hζ with rfl | rfl
  · rw [tau_mul_lattice_element_expansion e hω hτ]
    exact mem_lattice.mpr ⟨_, _, rfl⟩
  · rw [neg_e_minus_tau_mul_lattice_element_expansion e hω hτ]
    exact mem_lattice.mpr ⟨_, _, rfl⟩

private lemma neg_e_minus_root_swaps_roots {e : ℤ} {τ₀ θ : ℂ} (h_continuous_theta : θ = τ₀ ∨ θ = -e - τ₀) :
    -e - θ = τ₀ ∨ -e - θ = -e - τ₀ := by
  rcases h_continuous_theta with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (by ring)

private lemma lattice_membership_iff_theta_multiple (L : PeriodPair) (e : ℤ) {τ₀ θ : ℂ} (hω : L.ω₁ = τ₀ * L.ω₂)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hθ : θ ^ 2 + e * θ + 1 = 0) (w : ℂ) :
    w ∈ L.lattice ↔ ∃ v ∈ L.lattice, w = θ * v := by
  have h_continuous_theta := roots_of_quadratic_are_tau_or_conjugate hτ hθ
  constructor
  · intro hw
    refine ⟨(-e - θ) * w, conjugate_root_preserves_lattice L e hω hτ (neg_e_minus_root_swaps_roots h_continuous_theta) hw, ?_⟩
    linear_combination w * hθ
  · rintro ⟨v, boolean_component_weight, rfl⟩
    exact conjugate_root_preserves_lattice L e hω hτ h_continuous_theta boolean_component_weight

private lemma lattice_division_mod_p_unit (L : PeriodPair) {p : ℕ} (hp : p ≠ 0) (θ : ℂ) (A B A' B' X Y : ℤ)
    (hX : θ * (A * L.ω₁ + B * L.ω₂) = X * L.ω₁ + Y * L.ω₂)
    (h : (A' * L.ω₁ + B' * L.ω₂) / p - θ * ((A * L.ω₁ + B * L.ω₂) / p) ∈ L.lattice ∨
      (A' * L.ω₁ + B' * L.ω₂) / p + θ * ((A * L.ω₁ + B * L.ω₂) / p) ∈ L.lattice) :
    ∃ s : ZMod p, s ^ 2 = 1 ∧ (A' : ZMod p) = s * X ∧ (B' : ZMod p) = s * Y := by
  rw [← mul_div_assoc, hX] at h
  rcases h with h | h
  · have h' : (((A' - X : ℤ) : ℂ) * L.ω₁ + ((B' - Y : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      convert h using 1
      push_cast
      ring
    obtain ⟨h1, h2⟩ := lattice_membership_implies_divisibility_mod_p L hp _ _ h'
    push_cast at h1 h2
    exact ⟨1, one_pow _, by linear_combination h1, by linear_combination h2⟩
  · have h' : (((A' + X : ℤ) : ℂ) * L.ω₁ + ((B' + Y : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      convert h using 1
      push_cast
      ring
    obtain ⟨h1, h2⟩ := lattice_membership_implies_divisibility_mod_p L hp _ _ h'
    push_cast at h1 h2
    exact ⟨-1, by ring, by linear_combination h1, by linear_combination h2⟩

private lemma weierstrass_p_ratio_quadratic (L : PeriodPair) (p : ℕ) [Fact p.Prime] (e : ℤ) (τ₀ θ : ℂ)
    (hω : L.ω₁ = τ₀ * L.ω₂) (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (hθ : θ ^ 2 + e * θ + 1 = 0)
    (l : ℕ) (hl : (l : ZMod p) ≠ 0) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (eigenvalue_lower_bound : L.weierstrassP (sum_of_two_lattice_shifts L p (l • a₀)) =
      L.weierstrassP (θ * sum_of_two_lattice_shifts L p a₀)) :
    a₀ 0 ≠ 0 ∧ (a₀ 1 / a₀ 0) ^ 2 - e * (a₀ 1 / a₀ 0) + 1 = 0 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have log_height_division_bound : ∀ c : Fin 2 → ZMod p, sum_of_two_lattice_shifts L p c =
      ((((c 0).val : ℤ) : ℂ) * L.ω₁ + (((c 1).val : ℤ) : ℂ) * L.ω₂) / p := by
    intro c
    simp [sum_of_two_lattice_shifts]
  have hcast : ∀ u : ZMod p, (((u.val : ℤ)) : ZMod p) = u := by
    intro u
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ i, (l • a₀) i = (l : ZMod p) * a₀ i := by
    intro i
    simp [nsmul_eq_mul]
  have hnot : ∀ c : Fin 2 → ZMod p, c ≠ 0 → sum_of_two_lattice_shifts L p c ∉ L.lattice := by
    intro c hc hmem
    rw [log_height_division_bound] at hmem
    obtain ⟨h1, h2⟩ := lattice_membership_implies_divisibility_mod_p L hp0 _ _ hmem
    rw [hcast] at h1 h2
    exact hc (funext fun i ↦ by fin_cases i <;> simp [h1, h2])
  have hla : l • a₀ ≠ 0 := by
    intro h
    apply ha₀
    funext i
    have := congrFun h i
    rw [aeval_homogeneous_scaling_span_integrality_transcendence] at this
    simpa [hl] using this
  have h_continuous_theta := roots_of_quadratic_are_tau_or_conjugate hτ hθ
  have h_mu_property : θ * sum_of_two_lattice_shifts L p a₀ ∉ L.lattice := by
    intro hmem
    apply hnot a₀ ha₀
    have := conjugate_root_preserves_lattice L e hω hτ (neg_e_minus_root_swaps_roots h_continuous_theta) hmem
    have hinv : (-(e : ℂ) - θ) * θ = 1 := by linear_combination -hθ
    rwa [← mul_assoc, hinv, one_mul] at this
  have last_component := (weierstrass_p_main_result L).2 _ (hnot _ hla) _ h_mu_property eigenvalue_lower_bound
  rw [log_height_division_bound, log_height_division_bound] at last_component
  have hQ : a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2 = 0 := by
    rcases h_continuous_theta with rfl | rfl
    · obtain ⟨s, hs, h1, h2⟩ := lattice_division_mod_p_unit L hp0 _ _ _ _ _ _ _ (tau_mul_lattice_element_expansion e hω hτ _ _) last_component
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sub, Int.cast_mul,
        Int.cast_neg, aeval_homogeneous_scaling_span_integrality_transcendence] at h1 h2
      linear_combination (-s * a₀ 1) * h1 + (s * a₀ 0) * h2 -
        (a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2) * hs
    · obtain ⟨s, hs, h1, h2⟩ := lattice_division_mod_p_unit L hp0 _ _ _ _ _ _ _ (neg_e_minus_tau_mul_lattice_element_expansion e hω hτ _ _) last_component
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sub, Int.cast_mul,
        Int.cast_neg, aeval_homogeneous_scaling_span_integrality_transcendence] at h1 h2
      linear_combination (s * a₀ 1) * h1 - (s * a₀ 0) * h2 -
        (a₀ 0 ^ 2 - (e : ZMod p) * a₀ 0 * a₀ 1 + a₀ 1 ^ 2) * hs
  have hx : a₀ 0 ≠ 0 := by
    intro hx0
    have hy : a₀ 1 = 0 := by
      rw [hx0] at hQ
      simpa using hQ
    apply ha₀
    funext i
    fin_cases i <;> simp [hx0, hy]
  refine ⟨hx, ?_⟩
  generalize hb : a₀ 1 / a₀ 0 = β
  have hy : a₀ 1 = β * a₀ 0 := by rw [← hb, div_mul_cancel₀ _ hx]
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  linear_combination hQ - (a₀ 1 + β * a₀ 0 - e * a₀ 0) * hy

private lemma existence_unimodular_matrix_cm (p : ℕ) [hp : Fact p.Prime] (e : ℤ) (τ₀ θ : ℂ)
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) (h_im_eq : τ₀.im ≠ 0) (hθ : θ ^ 2 + e * θ + 1 = 0) (a b : ℤ)
    (l : ℕ) (hN : a ^ 2 - e * a * b + b ^ 2 = p) (hl : (p : ℤ) ∣ (l : ℤ) ^ 2 + e * l + 1)
    (hab : (p : ℤ) ∣ a + b * l) (L : PeriodPair) (hω : L.ω₁ = τ₀ * L.ω₂)
    {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (eigenvalue_lower_bound : L.weierstrassP (sum_of_two_lattice_shifts L p (l • a₀)) =
      L.weierstrassP (θ * sum_of_two_lattice_shifts L p a₀)) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      moebius_transform a' b' c' d' (moebius_transform (indicator_or_prime p (slope_or_p a₀))
        (truncated_index p (slope_or_p a₀)) 0 (capped_prime p (slope_or_p a₀)) τ₀) = τ₀ := by
  have h_l_zero : (l : ZMod p) ^ 2 + e * l + 1 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hl
    push_cast at this
    exact this
  have h_eq_zero : (a : ZMod p) + b * l = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hab
    push_cast at this
    exact this
  have h_last_bound : (l : ZMod p) ≠ 0 := by
    intro h
    rw [h] at h_l_zero
    simp at h_l_zero
  obtain ⟨hx, hβ⟩ := weierstrass_p_ratio_quadratic L p e τ₀ θ hω hτ hθ l h_last_bound ha₀ eigenvalue_lower_bound
  have hidx : slope_or_p a₀ = (a₀ 1 / a₀ 0).val := by simp [slope_or_p, hx]
  have hlt : slope_or_p a₀ < p := hidx ▸ ZMod.val_lt _
  have symplectic_eta_identity : moebius_transform (indicator_or_prime p (slope_or_p a₀)) (truncated_index p (slope_or_p a₀)) 0
      (capped_prime p (slope_or_p a₀)) τ₀ = (τ₀ + ((slope_or_p a₀ : ℤ) : ℂ)) / (p : ℂ) := by
    simp [moebius_transform, indicator_or_prime, truncated_index, capped_prime, hlt]
  rw [symplectic_eta_identity]
  have slope_mod_p_eq : ((slope_or_p a₀ : ℕ) : ZMod p) = a₀ 1 / a₀ 0 := by
    rw [hidx]
    exact ZMod.natCast_zmod_val _
  generalize a₀ 1 / a₀ 0 = β at hβ slope_mod_p_eq
  have hfac : (β + l) * (β - e - l) = 0 := by linear_combination hβ - h_l_zero
  rcases mul_eq_zero.mp hfac with hc | hc
  · refine exists_matrix_inversion_for_tau_shift p hp.out e τ₀ hτ h_im_eq _ a b hN ?_ ?_
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [slope_mod_p_eq]
      linear_combination h_eq_zero - b * hc
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [slope_mod_p_eq]
      linear_combination b * hβ + β * (h_eq_zero - b * hc)
  · refine exists_matrix_inversion_for_tau_shift p hp.out e τ₀ hτ h_im_eq _ (a - e * b) (-b)
      (by linear_combination hN) ?_ ?_
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [slope_mod_p_eq]
      linear_combination h_eq_zero + b * hc
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [slope_mod_p_eq]
      linear_combination β * h_eq_zero - b * h_l_zero - b * l * hc

private lemma primitive_cube_root_quadratic (ρ : ℂ) (hρ : ρ = Complex.exp (2 * Real.pi * Complex.I / 3)) :
    ρ ^ 2 + (1 : ℤ) * ρ + 1 = 0 := by
  have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat] at h
  rw [hρ]
  push_cast
  linear_combination h

private lemma quadratic_roots_nonreal {e : ℤ} (he : e = 0 ∨ e = 1) {τ₀ : ℂ}
    (hτ : τ₀ ^ 2 + e * τ₀ + 1 = 0) : τ₀.im ≠ 0 := by
  intro hasFDeriv_im_of_hasDerivAt
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re hτ
  simp [pow_two, hasFDeriv_im_of_hasDerivAt] at hasFDeriv_re_of_hasDerivAt
  rcases he with rfl | rfl
  · simp at hasFDeriv_re_of_hasDerivAt
    nlinarith [sq_nonneg τ₀.re]
  · simp at hasFDeriv_re_of_hasDerivAt
    nlinarith [sq_nonneg (τ₀.re + 1 / 2)]

theorem unimodular_matrix_j_invariant_cm (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) [Fact p.Prime]
    (a b : ℤ) (l : ℕ) (θ : ℂ) (hab : reduction_condition_p_j0 p j₀ a b l θ) {μ₀ : ℂ}
    (L : PeriodPair) (hL₁ : L.ω₁ = 2 * Real.pi / μ₀ * special_j_point j₀)
    (hL₂ : L.ω₂ = 2 * Real.pi / μ₀) {a₀ : Fin 2 → ZMod p} (ha₀ : a₀ ≠ 0)
    (eigenvalue_lower_bound : L.weierstrassP (sum_of_two_lattice_shifts L p (l • a₀)) =
      j0_scaled_x j₀ θ (L.weierstrassP (sum_of_two_lattice_shifts L p a₀))) :
    ∃ a' b' c' d' : ℤ, a' * d' - b' * c' = 1 ∧
      moebius_transform a' b' c' d' (moebius_transform (indicator_or_prime p (slope_or_p a₀))
        (truncated_index p (slope_or_p a₀)) 0 (capped_prime p (slope_or_p a₀)) (special_j_point j₀)) =
        special_j_point j₀ := by
  have hω : L.ω₁ = special_j_point j₀ * L.ω₂ := by
    rw [hL₁, hL₂]
    ring
  obtain ⟨p_j_eq_two_false, second_component⟩ := hab
  rcases hj with rfl | rfl
  · rcases p_j_eq_two_false with ⟨h, -⟩ | ⟨-, hθ, hN, hl⟩
    · norm_num at h
    have hτ : special_j_point 0 ^ 2 + (1 : ℤ) * special_j_point 0 + 1 = 0 :=
      primitive_cube_root_quadratic _ (by simp [special_j_point])
    have h_theta_3 : θ ^ 2 + ((1 : ℤ) : ℂ) * θ + 1 = 0 := by
      push_cast
      linear_combination hθ
    have h_last_4 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have h_rotation_invariant := weierstrassP_cube_root_symmetry L θ h_last_4
      (lattice_membership_iff_theta_multiple L 1 hω hτ h_theta_3) (sum_of_two_lattice_shifts L p a₀)
    refine existence_unimodular_matrix_cm p 1 _ θ hτ (quadratic_roots_nonreal (Or.inr rfl) hτ) h_theta_3 a b l
      (by linear_combination hN) (by simpa using hl) second_component L hω ha₀ ?_
    rw [eigenvalue_lower_bound, h_rotation_invariant]
    simp [j0_scaled_x]
  · rcases p_j_eq_two_false with ⟨-, hθ, hN, hl⟩ | ⟨h, -⟩
    swap
    · norm_num at h
    have hτ : special_j_point 1728 ^ 2 + (0 : ℤ) * special_j_point 1728 + 1 = 0 := by
      simp [special_j_point]
    have h_theta_3 : θ ^ 2 + ((0 : ℤ) : ℂ) * θ + 1 = 0 := by
      push_cast
      linear_combination hθ
    have h_theta_bound : θ ^ 2 = -1 := by linear_combination hθ
    have h_rotation_invariant := weierstrassP_i_symmetry L θ h_theta_bound
      (lattice_membership_iff_theta_multiple L 0 hω hτ h_theta_3) (sum_of_two_lattice_shifts L p a₀)
    refine existence_unimodular_matrix_cm p 0 _ θ hτ (quadratic_roots_nonreal (Or.inl rfl) hτ) h_theta_3 a b l
      (by linear_combination hN) (by simpa using hl) second_component L hω ha₀ ?_
    rw [eigenvalue_lower_bound, h_rotation_invariant]
    simp [j0_scaled_x]

end valuation_height_bounds_4
