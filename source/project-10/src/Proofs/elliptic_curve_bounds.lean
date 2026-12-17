module
public import Proofs.derivative_height_conjectures

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma log_height_positive (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have abs_disc_ge_one : (1 : ℝ) ≤ |(W.Δ : ℝ)| := by
    have h : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
    exact_mod_cast h
  have hsize : curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) =
      max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
    simp [curve_invariant_max_norm, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast]
  have h_det_norm_lower_bound : (864 : ℝ) ≤ curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) := by
    rw [hsize]
    have h1 : (1728 : ℝ) ≤ |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
      rw [← hrel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1728)]
      linarith
    have h2 := abs_sub ((W.c₄ : ℝ) ^ 3) ((W.c₆ : ℝ) ^ 2)
    rw [abs_pow, abs_pow] at h2
    by_contra h
    rw [not_le, max_lt_iff] at h
    linarith [h.1, h.2]
  rw [le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

open scoped Classical in
private lemma torsion_bound_by_finset_card (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ elliptic_curve_points_type A B) (N : ℕ)
    (hN : ∀ s : Finset (elliptic_curve_points_type A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    torsion_cardinality W ≤ N := by
  unfold torsion_cardinality
  by_cases hfin : Finite (AddCommGroup.torsion W.toAffine.Point)
  · obtain ⟨_⟩ := nonempty_fintype (AddCommGroup.torsion W.toAffine.Point)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hinj : Function.Injective
        (fun x : AddCommGroup.torsion W.toAffine.Point => e (x : W.toAffine.Point)) :=
      e.injective.comp Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply hN
    intro P hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨n, hn, hx⟩ := (x.2 : IsOfFinAddOrder (x : W.toAffine.Point)).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  · have : Infinite (AddCommGroup.torsion W.toAffine.Point) := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

private lemma divisibility_from_padic_valuation {n m : ℕ} {q : ℚ} {k : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hq : q ≠ 0) (hk : (m : ℚ) * q = k)
    (boolean_component_weight : ∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p q) :
    n ∣ k.natAbs := by
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hm) hq
    exact this (by exact_mod_cast hk)
  rw [← Nat.factorization_le_iff_dvd hn (Int.natAbs_ne_zero.mpr transition_matrix_existence), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hpn : p ∣ n
    · have := Fact.mk hp
      have h1 := boolean_component_weight p hp hpn
      have h2 : padicValRat p k = padicValRat p m + padicValRat p q := by
        rw [← hk, padicValRat.mul (by exact_mod_cast hm) hq]
      rw [padicValRat.of_int, padicValRat.of_nat] at h2
      have h3 : padicValInt p k = padicValNat p k.natAbs := rfl
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma log_sq_bound_by_power_valuation_height_bounds_5_3 {M : ℝ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    log (2 * M) ^ 2 ≤ 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by rw [hsq]; ring

private lemma quadratic_bound_interval {l : ℕ} (hl : 2 ≤ l) {a : ℤ} (h : a ^ 2 ≤ 4 * l) :
    0 < (l : ℤ) + 1 - a ∧ (l : ℤ) + 1 - a ≤ 3 * l := by
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  constructor
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

private lemma prime_div_disc_divides_conductor {W : WeierstrassCurve ℤ} {l : ℕ} (hl : l.Prime)
    (hΔ : W.Δ ≠ 0) (h : (l : ℤ) ∣ W.Δ) : l ∣ curve_radical_bound W := by
  have hmem : l ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold curve_radical_bound discriminant_radical_bound_valuation_height_bounds_5
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  split_ifs
  · exact dvd_pow_self l two_ne_zero
  · exact dvd_rfl

private lemma period_pair_real_generator (L : PeriodPair) :
    ∃ Ω : ℝ, ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω := by
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ z ∈ L.lattice, ‖z‖ < ε → z = 0 := by
    have hopen : IsOpen ({0} : Set L.lattice) := isOpen_discrete _
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hsub⟩ := hopen 0 rfl
    refine ⟨ε, hε, fun z hz h_embed_bound => ?_⟩
    have hmem : (⟨z, hz⟩ : L.lattice) ∈ Metric.ball (0 : L.lattice) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq]
      simpa using h_embed_bound
    have h0 := hsub hmem
    simpa using congrArg Subtype.val h0
  let H : AddSubgroup ℝ := L.lattice.toAddSubgroup.comap Complex.ofRealHom.toAddMonoidHom
  have hH : ∀ x : ℝ, x ∈ H ↔ (x : ℂ) ∈ L.lattice := fun x => Iff.rfl
  have hd : Disjoint (H : Set ℝ) (Set.Ioo 0 ε) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨hx0, h_remainder_2⟩
    have hx' : (x : ℂ) ∈ L.lattice := (hH x).1 hx
    have h0 := hball _ hx' (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact h_remainder_2)
    exact hx0.ne' (by exact_mod_cast h0)
  obtain ⟨b, hb⟩ := AddSubgroup.cyclic_of_isolated_zero hε hd
  refine ⟨b, fun x => ?_⟩
  rw [← hH, hb, AddSubgroup.mem_closure_singleton]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, zsmul_eq_mul _ _⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, zsmul_eq_mul _ _⟩

open scoped Classical in
private lemma derivative_L_function_bound (delta_mul_integral : lfunction_is_hasse) (hCoeff : local_root_bounds_and_continuity)
    (term_fedysb : conductor_divides_level_valuation_height_bounds_5_3) (h_main_bound : derivative_bound_normalized) (h_discriminant_bound : szpiro_discriminant_bound)
    (h_transfer_property : weierstrass_curve_rational_point_bound) (intro_hyp_2 : uniform_bounded_torsion_finset_valuation_height_bounds_5_3) (field_ext_intro : height_lower_bound_valuation_height_bounds_5_3) (r k : ℕ) (δ : ℝ)
    (hδ : 0 < δ) : ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
      (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), elliptic_cusp_form_setup W L f →
      analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G → valid_params_structure f G θ →
      ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 ≤
          K * (curve_radical_bound W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) *
            real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P := by
  obtain ⟨C₁, hC₁⟩ := h_main_bound r (δ / 2) (by linarith)
  obtain ⟨c₂, hc₂, hC₂⟩ := h_discriminant_bound (δ / 2) (by linarith)
  obtain ⟨c₃, hc₃, nd_coeff_result⟩ := field_ext_intro k
  obtain ⟨N₀, hN₀⟩ := intro_hyp_2
  obtain ⟨_, _, hSM⟩ := h_transfer_property
  have weight_bound : 0 ≤ max C₁ 0 := le_max_right _ _
  have h_binom_double_le : 0 < c₂ * c₃ := mul_pos hc₂ hc₃
  refine ⟨max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃), ?_⟩
  intro K hK W L M f G θ h_sequence_prop hG hθ P hP
  obtain ⟨hΔ, exists_orthogonal_nilpotent_element, -, hM, hf⟩ := h_sequence_prop
  have hE := delta_mul_integral W hΔ exists_orthogonal_nilpotent_element
  have commute_bound := hC₁ M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := term_fedysb W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := hSM W hΔ exists_orthogonal_nilpotent_element
  have hT : torsion_cardinality (W.baseChange ℚ) ≤ N₀ := torsion_bound_by_finset_card _ e N₀ (hN₀ A B hdisc)
  have sym_implies := (hC₂ W hΔ exists_orthogonal_nilpotent_element).1
  have hR := nd_coeff_result W hΔ exists_orthogonal_nilpotent_element P hP
  have nonvanishing_log_representation := log_height_positive W hΔ
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ curve_radical_bound W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hM
  have h_pos_n : (0 : ℝ) < curve_radical_bound W := by linarith
  have hR' : c₃ ≤ height_pairing_determinant (W.baseChange ℚ) P := by
    have h1 : (1 : ℝ) ≤ log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) ^ k := one_le_pow₀ nonvanishing_log_representation
    nlinarith
  have h_valuation_bound_7 : c₂ ≤ (curve_radical_bound W : ℝ) ^ (1 / 2 + δ) * real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) := by
    have hsplit : (curve_radical_bound W : ℝ) ^ (1 / 2 + δ) * (curve_radical_bound W : ℝ) ^ (-(1 / 2 + δ / 2)) =
        (curve_radical_bound W : ℝ) ^ (δ / 2) := by
      rw [← rpow_add h_pos_n]
      congr 1
      ring
    have h1 : (1 : ℝ) ≤ (curve_radical_bound W : ℝ) ^ (δ / 2) := one_le_rpow hN1 (by linarith)
    calc c₂ ≤ c₂ * (curve_radical_bound W : ℝ) ^ (δ / 2) := le_mul_of_one_le_right hc₂.le h1
      _ = (curve_radical_bound W : ℝ) ^ (1 / 2 + δ) *
            (c₂ * (curve_radical_bound W : ℝ) ^ (-(1 / 2 + δ / 2))) := by
          rw [← hsplit]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left sym_implies (rpow_nonneg h_pos_n.le _)
  have hPR : c₂ * c₃ ≤ (curve_radical_bound W : ℝ) ^ (1 / 2 + δ) *
      real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P :=
    mul_le_mul h_valuation_bound_7 hR' hc₃.le (hc₂.le.trans h_valuation_bound_7)
  have hMp : 0 ≤ (M : ℝ) ^ (θ + δ) := rpow_nonneg (by linarith) _
  have katz_pos_rpow : (M : ℝ) ^ (θ + δ / 2) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have h1 : ‖iteratedDeriv r G 1‖ ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ) :=
    commute_bound.trans (mul_le_mul (le_max_left _ _) katz_pos_rpow (rpow_nonneg (by linarith) _) weight_bound)
  have h2 : (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hK0 : 0 ≤ max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) :=
    div_nonneg (mul_nonneg weight_bound (sq_nonneg _)) h_binom_double_le.le
  calc ‖iteratedDeriv r G 1‖ * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2
      ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ) * (N₀ : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg weight_bound hMp)
    _ = max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * (c₂ * c₃) * (M : ℝ) ^ (θ + δ) := by
        rw [div_mul_cancel₀ _ h_binom_double_le.ne']
        ring
    _ ≤ K * ((curve_radical_bound W : ℝ) ^ (1 / 2 + δ) * real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) *
          height_pairing_determinant (W.baseChange ℚ) P) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hK hPR h_binom_double_le.le (hK0.trans hK)) hMp
    _ = _ := by ring

private lemma rational_point_denominator_bound (delta_mul_integral : lfunction_is_hasse) (hCoeff : local_root_bounds_and_continuity)
    (h_bound_25 : hasse_bound_local) (term_fedysb : conductor_divides_level_valuation_height_bounds_5_3) (h_coeff_bound_6 : logarithmic_coefficient_bound_valuation_height_bounds_5_3)
    (h_exists_8 : cusp_form_evaluation_bound) (h_2 : bounded_prime_not_dividing_valuation_height_bounds_5_3) (h_main_bound : derivative_bound_normalized)
    (h_applied_result : szpiro_discriminant_bound) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
      (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), elliptic_cusp_form_setup W L f →
      analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G → valid_params_structure f G θ → ∀ Ω : ℝ,
      (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p r) →
        (n : ℝ) ≤ K * (curve_radical_bound W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) := by
  obtain ⟨C₁, hC₁⟩ := h_coeff_bound_6
  obtain ⟨C₂, hC₂⟩ := h_2
  obtain ⟨C₃, nd_coeff_result⟩ := h_main_bound 0 (δ / 4) (by positivity)
  obtain ⟨c₄, hc₄, h_transfer_bound⟩ := h_applied_result (δ / 4) (by positivity)
  refine ⟨3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄, ?_⟩
  intro K hK W L M f G θ hW hG hθ Ω sym_implies r hr wronskian_valuation_bounds_2 n quadratic_form_real_part_nonnegativity hn
  obtain ⟨hΔ, exists_orthogonal_nilpotent_element, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : hecke_recurrence W a := delta_mul_integral W hΔ exists_orthogonal_nilpotent_element
  have hR : divisor_bound_coefficients a := hCoeff W a hE
  obtain ⟨c, hc1, h_witness_41, next_witness⟩ := hC₁ W L M f a hΔ hL hM hE hf
  obtain ⟨l, ring_equiv_mul_div_identity, w_bound, h_kernel_2⟩ := hC₂ M hM
  have hNM : curve_radical_bound W ∣ M := term_fedysb W M f a hΔ hE hf
  have h_not_dvd_delta : ¬ (l : ℤ) ∣ W.Δ := fun h => w_bound (dvd_trans (prime_div_disc_divides_conductor ring_equiv_mul_div_identity hΔ h) hNM)
  obtain ⟨γ, hγ, gamma_factorization⟩ := h_exists_8 W M l f a G hM hE hf hG ring_equiv_mul_div_identity w_bound h_not_dvd_delta
  obtain ⟨h_t_pos, h_div_le_self_2⟩ := quadratic_bound_interval ring_equiv_mul_div_identity.two_le ((h_bound_25 W l ring_equiv_mul_div_identity).1 h_not_dvd_delta)
  set t : ℤ := (l : ℤ) + 1 - hasse_count W l with ht
  have hmem := next_witness γ hγ I
  rw [← gamma_factorization] at hmem
  have finrank_eq_2 : (((c : ℝ) * t * r * Ω : ℝ) : ℂ) ∈ L.lattice := by
    convert hmem using 1
    rw [hr]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (sym_implies _).mp finrank_eq_2
  have h_omega_ne_zero : Ω ≠ 0 := by
    rintro rfl
    apply wronskian_valuation_bounds_2
    rw [hr]
    simp
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply wronskian_valuation_bounds_2
    rw [hr]
    simp
  have h_k_le_d : (c : ℝ) * t * r = k := mul_right_cancel₀ h_omega_ne_zero (by rw [hk])
  set m : ℕ := c * t.toNat with hm
  have hmt : (m : ℤ) = c * t := by
    rw [hm]
    push_cast
    rw [Int.toNat_of_nonneg h_t_pos.le]
  have h_abs_m_eq : (m : ℝ) = c * t := by exact_mod_cast hmt
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have h_int_approx_bound : (m : ℚ) * r = k := by
    have : ((m : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [h_abs_m_eq]
      exact h_k_le_d
    exact_mod_cast this
  have hdvd := divisibility_from_padic_valuation quadratic_form_real_part_nonnegativity hm0 hr0 h_int_approx_bound hn
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) hr0
    exact this (by rw [h_int_approx_bound]; simp)
  have hnk : (n : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr transition_matrix_existence) hdvd
    have h2 : (n : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have h_gap_strict : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have card_pos_2 : 0 < |Ω| := abs_pos.mpr h_omega_ne_zero
  have app_le_step_of_nonzero_pair : (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := by
    have final_assembly_result : |(k : ℝ)| = m * |(r : ℝ)| := by
      rw [← h_k_le_d, ← h_abs_m_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have prod_nonempty : |Ω| ≠ 0 := card_pos_2.ne'
    have heq : (m : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [h_gap_strict, final_assembly_result]
      field_simp
    rw [heq]
    exact hnk
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have omega1_relation : (0 : ℝ) < M := by linarith
  have hX : 0 < log (2 * (M : ℝ)) := log_pos (by linarith)
  have h_max_nonneg : 0 ≤ max C₁ 0 := le_max_right _ _
  have max_nonneg_2 : 0 ≤ max C₂ 0 := le_max_right _ _
  have max_nonneg : 0 ≤ max C₃ 0 := le_max_right _ _
  have hmb : (m : ℝ) ≤
      3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have max_coefficient_norm : (t : ℝ) ≤ 3 * l := by exact_mod_cast h_div_le_self_2
    have iterate_growth : (c : ℝ) ≤ max C₁ 0 * log (2 * M) :=
      h_witness_41.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le)
    have h_log_bound_27 : (l : ℝ) ≤ max C₂ 0 * log (2 * M) :=
      h_kernel_2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le)
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : (c : ℝ) * l ≤ (max C₁ 0 * log (2 * M)) * (max C₂ 0 * log (2 * M)) :=
      mul_le_mul iterate_growth h_log_bound_27 (Nat.cast_nonneg _) (mul_nonneg h_max_nonneg hX.le)
    have nonvanishing_log_representation := log_sq_bound_by_power_valuation_height_bounds_5_3 hM1 hδ
    rw [h_abs_m_eq]
    calc (c : ℝ) * t ≤ c * (3 * l) := mul_le_mul_of_nonneg_left max_coefficient_norm (Nat.cast_nonneg _)
      _ = 3 * (c * l) := by ring
      _ ≤ 3 * ((max C₁ 0 * log (2 * M)) * (max C₂ 0 * log (2 * M))) := by linarith
      _ = 3 * max C₁ 0 * max C₂ 0 * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
  have approx_comap_prop : ‖G 1‖ ≤ max C₃ 0 * (M : ℝ) ^ (θ + δ / 4) := by
    have := nd_coeff_result M f a G θ hM hf hE.2.1 hR hG hθ
    rw [iteratedDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg omega1_relation.le _))
  have hN1 : (1 : ℝ) ≤ curve_radical_bound W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have valuation_bound_submodule_2 : (0 : ℝ) < curve_radical_bound W := by linarith
  have discriminant_lower_bound : |Ω|⁻¹ ≤ (curve_radical_bound W : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
    have h_det_bound : (Ω : ℂ) ∈ L.lattice := (sym_implies Ω).mpr ⟨1, by simp⟩
    have h1 := (h_transfer_bound W hΔ exists_orthogonal_nilpotent_element).2 L hL (Ω : ℂ) h_det_bound (Complex.ofReal_ne_zero.mpr h_omega_ne_zero)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h4 : 0 < c₄ * (curve_radical_bound W : ℝ) ^ (-(1 / 2 + δ / 4)) := by positivity
    calc |Ω|⁻¹ ≤ (c₄ * (curve_radical_bound W : ℝ) ^ (-(1 / 2 + δ / 4)))⁻¹ := inv_anti₀ h4 h1
      _ = (curve_radical_bound W : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
        rw [rpow_neg valuation_bound_submodule_2.le]
        field_simp
  have house_pow_le_pow_house : (M : ℝ) ^ (θ + 3 * δ / 4) = (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) := by
    rw [← rpow_add omega1_relation]
    congr 1
    ring
  have hK0 : 0 ≤ 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄ := by
    positivity
  have h_intro_20 : (curve_radical_bound W : ℝ) ^ (1 / 2 + δ / 4) ≤ (curve_radical_bound W : ℝ) ^ (1 / 2 + δ) :=
    rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hMp : (M : ℝ) ^ (θ + 3 * δ / 4) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := app_le_step_of_nonzero_pair
    _ ≤ (3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2))) *
          (max C₃ 0 * (M : ℝ) ^ (θ + δ / 4)) *
            ((curve_radical_bound W : ℝ) ^ (1 / 2 + δ / 4) / c₄) := by
        apply mul_le_mul (mul_le_mul hmb approx_comap_prop (norm_nonneg _) (le_trans (Nat.cast_nonneg _) hmb))
          discriminant_lower_bound (inv_nonneg.mpr card_pos_2.le)
        exact mul_nonneg (le_trans (Nat.cast_nonneg _) hmb) (le_trans (norm_nonneg _) approx_comap_prop)
    _ = 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄ *
          (curve_radical_bound W : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (θ + 3 * δ / 4) := by
        rw [house_pow_le_pow_house]
        ring
    _ ≤ K * (curve_radical_bound W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul (mul_le_mul hK h_intro_20 (rpow_nonneg valuation_bound_submodule_2.le _) (hK0.trans hK)) hMp
          (rpow_nonneg omega1_relation.le _) (mul_nonneg (hK0.trans hK) (rpow_nonneg valuation_bound_submodule_2.le _))

theorem main_theorem_hypotheses_implication : main_theorem_hypotheses_implication_valuation_height_bounds_5 := by
  intro delta_mul_integral hCoeff h_bound_25 term_fedysb h_coeff_bound_6 h_exists_8 h_2 h_main_bound h_applied_result h_transfer_property intro_hyp_2 field_ext_intro r k δ hδ
  obtain ⟨K₁, hK₁⟩ :=
    derivative_L_function_bound delta_mul_integral hCoeff term_fedysb h_main_bound h_applied_result h_transfer_property intro_hyp_2 field_ext_intro r k δ hδ
  obtain ⟨K₂, hK₂⟩ :=
    rational_point_denominator_bound delta_mul_integral hCoeff h_bound_25 term_fedysb h_coeff_bound_6 h_exists_8 h_2 h_main_bound h_applied_result δ hδ
  refine ⟨max 1 (max K₁ K₂), le_max_left _ _, ?_⟩
  intro W L M f G θ B h_sequence_prop hG hθ hB
  have hle₁ : K₁ ≤ max 1 (max K₁ K₂) := (le_max_left _ _).trans (le_max_right _ _)
  have hle₂ : K₂ ≤ max 1 (max K₁ K₂) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨fun P hP => ?_, fun wronskian_valuation_bounds_2 => ?_⟩
  · rw [hB]
    exact hK₁ _ hle₁ W L M f G θ h_sequence_prop hG hθ P hP
  · obtain ⟨Ω, sym_implies⟩ := period_pair_real_generator L
    refine ⟨Ω, sym_implies, fun s hs n hn boolean_component_weight => ?_⟩
    rw [hB]
    exact hK₂ _ hle₂ W L M f G θ h_sequence_prop hG hθ Ω sym_implies s hs wronskian_valuation_bounds_2 n hn boolean_component_weight

end valuation_height_bounds_4
