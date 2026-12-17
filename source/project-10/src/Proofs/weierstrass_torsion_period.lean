module
public import Proofs.sieve_weight_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem log_height_positive (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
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

private theorem torsion_bound_by_finset_card (W : WeierstrassCurve ℚ) {A B : ℤ}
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

private lemma log_sq_bound_by_power_valuation_height_bounds_5_3 {M : ℝ} (hM : 1 ≤ M) (n : ℕ) {δ : ℝ}
    (hδ : δ = 1 / ((n : ℝ) + 1)) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * M ^ (δ / 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h_delta_nonneg : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by linarith)]; exact hn1
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  have h2 : (2 : ℝ) ^ (δ / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (δ / 2) ≤ 2 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have hinv : 16 / δ ^ 2 = 16 * ((n : ℝ) + 1) ^ 2 := by
    rw [hδ]
    field_simp
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * ((n : ℝ) + 1) ^ 2 * (2 ^ (δ / 2) * M ^ (δ / 2)) := by rw [hsq, hinv]
    _ ≤ 16 * ((n : ℝ) + 1) ^ 2 * (2 * M ^ (δ / 2)) := by gcongr
    _ = 32 * ((n : ℝ) + 1) ^ 2 * M ^ (δ / 2) := by ring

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
private lemma derivative_L_function_bound {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ} {s t : ℕ} (delta_mul_integral : lfunction_is_hasse)
    (hCoeff : local_root_bounds_and_continuity) (term_fedysb : conductor_divides_level_valuation_height_bounds_5_3) (h_main_bound : derivative_lfunction_bound C)
    (h_applied_result : weierstrass_period_lower_bound_valuation_height_bounds_5 P) (h_transfer_property : height_bound_exists_valuation_height_bounds_5 s) (intro_hyp_2 : torsion_subgroup_bounded t)
    (field_ext_intro : linear_independent_height_bound_valuation_height_bounds_5 R) (r k n : ℕ) {δ : ℝ} (hδ : δ = 1 / ((n : ℝ) + 1)) (K : ℝ)
    (hK : (sieve_error_term_def C P R t r k n : ℝ) ≤ K) (W : WeierstrassCurve ℤ) (L : PeriodPair)
    (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ) (h_sequence_prop : elliptic_cusp_form_setup W L f)
    (hG : analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G) (hθ : valid_params_structure f G θ)
    (Q : Fin k → (W.baseChange ℚ).toAffine.Point) (hQ : LinearIndependent ℤ Q) :
    ‖iteratedDeriv r G 1‖ * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 ≤
      K * (curve_radical_bound W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) *
        real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) Q := by
  obtain ⟨hΔ, exists_orthogonal_nilpotent_element, -, hM, hf⟩ := h_sequence_prop
  have hE := delta_mul_integral W hΔ exists_orthogonal_nilpotent_element
  have hidx : 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = δ / 2 := by
    rw [hδ]
    push_cast
    field_simp
    ring
  have commute_bound := h_main_bound r (2 * n + 1) M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  rw [hidx] at commute_bound
  have hdvd := term_fedysb W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := h_transfer_property W hΔ exists_orthogonal_nilpotent_element
  have hT : torsion_cardinality (W.baseChange ℚ) ≤ t := torsion_bound_by_finset_card _ e t (intro_hyp_2 A B hdisc)
  have sym_implies := (h_applied_result (2 * n + 1) W hΔ exists_orthogonal_nilpotent_element).1
  rw [hidx] at sym_implies
  have hR := field_ext_intro k W hΔ exists_orthogonal_nilpotent_element Q hQ
  have nonvanishing_log_representation := log_height_positive W hΔ
  have h_delta_nonneg : 0 < δ := by
    rw [hδ]
    positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ curve_radical_bound W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hM
  have h_pos_n : (0 : ℝ) < curve_radical_bound W := by linarith
  set Ω := real_archimedean_height_factor (W.map (Int.castRingHom ℝ))
  set ρ := height_pairing_determinant (W.baseChange ℚ) Q
  set N := (curve_radical_bound W : ℝ)
  have rho_r_eq_zero : 1 ≤ (R k : ℝ) * ρ := le_trans (one_le_pow₀ nonvanishing_log_representation) hR
  have h_maps_into : 1 ≤ (P (2 * n + 1) : ℝ) * (N ^ (1 / 2 + δ) * Ω) := by
    have hsplit : N ^ (1 / 2 + δ) * N ^ (-(1 / 2 + δ / 2)) = N ^ (δ / 2) := by
      rw [← rpow_add h_pos_n]
      congr 1
      ring
    have h1 : (1 : ℝ) ≤ N ^ (δ / 2) := one_le_rpow hN1 (by linarith)
    calc (1 : ℝ) ≤ N ^ (1 / 2 + δ) * N ^ (-(1 / 2 + δ / 2)) := by rw [hsplit]; exact h1
      _ ≤ N ^ (1 / 2 + δ) * ((P (2 * n + 1) : ℝ) * Ω) :=
          mul_le_mul_of_nonneg_left sym_implies (rpow_nonneg h_pos_n.le _)
      _ = _ := by ring
  have hX : 0 < N ^ (1 / 2 + δ) * Ω := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (P (2 * n + 1))) hc
    linarith
  have hρ : 0 < ρ := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (R k)) hc
    linarith
  have hMp : 0 ≤ (M : ℝ) ^ (θ + δ) := rpow_nonneg (by linarith) _
  have h1 : ‖iteratedDeriv r G 1‖ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) :=
    commute_bound.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hM1 (by linarith))
      (Nat.cast_nonneg _))
  have h2 : (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hY : 0 ≤ N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ := by
    have h : N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ =
        N ^ (1 / 2 + δ) * Ω * ρ * (M : ℝ) ^ (θ + δ) := by ring
    rw [h]
    exact mul_nonneg (mul_nonneg hX.le hρ.le) hMp
  calc ‖iteratedDeriv r G 1‖ * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2
      ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) * (t : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMp)
    _ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) * (t : ℝ) ^ 2 *
          (((P (2 * n + 1) : ℝ) * (N ^ (1 / 2 + δ) * Ω)) * ((R k : ℝ) * ρ)) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h_maps_into rho_r_eq_zero)
    _ = (sieve_error_term_def C P R t r k n : ℝ) *
          (N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ) := by
        unfold sieve_error_term_def
        push_cast
        ring
    _ ≤ K * (N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ) := mul_le_mul_of_nonneg_right hK hY
    _ = _ := by ring

private lemma rational_point_denominator_bound {m l : ℕ} {C : ℕ → ℕ → ℕ} {P : ℕ → ℕ} (delta_mul_integral : lfunction_is_hasse)
    (hCoeff : local_root_bounds_and_continuity) (h_bound_25 : hasse_bound_local) (term_fedysb : conductor_divides_level_valuation_height_bounds_5_3)
    (h_coeff_bound_6 : existence_small_period_lattice_point m) (h_exists_8 : cusp_form_evaluation_bound) (h_2 : small_prime_not_dividing l)
    (h_main_bound : derivative_lfunction_bound C) (h_applied_result : weierstrass_period_lower_bound_valuation_height_bounds_5 P) (n : ℕ) {δ : ℝ}
    (hδ : δ = 1 / ((n : ℝ) + 1)) (K : ℝ) (hK : (explicit_bound_coefficient m l C P n : ℝ) ≤ K)
    (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
    (θ : ℝ) (hW : elliptic_cusp_form_setup W L f) (hG : analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G)
    (hθ : valid_params_structure f G θ) (Ω : ℝ) (sym_implies : ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ j : ℤ, x = j * Ω)
    (r : ℚ) (hr : G 1 = r * Ω) (wronskian_valuation_bounds_2 : G 1 ≠ 0) (q : ℕ) (zero_character_bounded_denominator : q ≠ 0)
    (hq : ∀ p : ℕ, p.Prime → p ∣ q → (padicValNat p q : ℤ) ≤ padicValRat p r) :
    (q : ℝ) ≤ K * (curve_radical_bound W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) := by
  obtain ⟨hΔ, exists_orthogonal_nilpotent_element, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction
  have hE : hecke_recurrence W a := delta_mul_integral W hΔ exists_orthogonal_nilpotent_element
  have hR : divisor_bound_coefficients a := hCoeff W a hE
  obtain ⟨c, hc1, h_witness_41, next_witness⟩ := h_coeff_bound_6 W L M f a hΔ hL hM hE hf
  obtain ⟨p₀, ring_equiv_mul_div_identity, w_bound, h_kernel_2⟩ := h_2 M hM
  have hNM : curve_radical_bound W ∣ M := term_fedysb W M f a hΔ hE hf
  have h_not_dvd_delta : ¬ (p₀ : ℤ) ∣ W.Δ := fun h =>
    w_bound (dvd_trans (prime_div_disc_divides_conductor ring_equiv_mul_div_identity hΔ h) hNM)
  obtain ⟨γ, hγ, gamma_factorization⟩ := h_exists_8 W M p₀ f a G hM hE hf hG ring_equiv_mul_div_identity w_bound h_not_dvd_delta
  obtain ⟨h_t_pos, h_div_le_self_2⟩ := quadratic_bound_interval ring_equiv_mul_div_identity.two_le ((h_bound_25 W p₀ ring_equiv_mul_div_identity).1 h_not_dvd_delta)
  set t : ℤ := (p₀ : ℤ) + 1 - hasse_count W p₀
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
  set u : ℕ := c * t.toNat with hu
  have hut : (u : ℤ) = c * t := by
    rw [hu]
    push_cast
    rw [Int.toNat_of_nonneg h_t_pos.le]
  have h_u_in_r : (u : ℝ) = c * t := by exact_mod_cast hut
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have h_int_approx_bound : (u : ℚ) * r = k := by
    have : ((u : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [h_u_in_r]
      exact h_k_le_d
    exact_mod_cast this
  have hdvd := divisibility_from_padic_valuation zero_character_bounded_denominator hu0 hr0 h_int_approx_bound hq
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl
    have : (u : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hu0) hr0
    exact this (by rw [h_int_approx_bound]; simp)
  have q_in_weight_submodule : (q : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr transition_matrix_existence) hdvd
    have h2 : (q : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have h_gap_strict : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have card_pos_2 : 0 < |Ω| := abs_pos.mpr h_omega_ne_zero
  have h_size_bound_2 : (q : ℝ) ≤ u * ‖G 1‖ * |Ω|⁻¹ := by
    have hku : |(k : ℝ)| = u * |(r : ℝ)| := by
      rw [← h_k_le_d, ← h_u_in_r, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have prod_nonempty : |Ω| ≠ 0 := card_pos_2.ne'
    have heq : (u : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [h_gap_strict, hku]
      field_simp
    rw [heq]
    exact q_in_weight_submodule
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have omega1_relation : (0 : ℝ) < M := by linarith
  have hX : 0 < log (2 * (M : ℝ)) := log_pos (by linarith)
  have h_delta_nonneg : 0 < δ := by
    rw [hδ]
    positivity
  have hidx : 1 / (((4 * n + 3 : ℕ) : ℝ) + 1) = δ / 4 := by
    rw [hδ]
    push_cast
    field_simp
    ring
  have select_local_pick_structure : (u : ℝ) ≤ 3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have max_coefficient_norm : (t : ℝ) ≤ 3 * p₀ := by exact_mod_cast h_div_le_self_2
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : (c : ℝ) * p₀ ≤ (m * log (2 * M)) * (l * log (2 * M)) :=
      mul_le_mul h_witness_41 h_kernel_2 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hX.le)
    have nonvanishing_log_representation := log_sq_bound_by_power_valuation_height_bounds_5_3 hM1 n hδ
    rw [h_u_in_r]
    calc (c : ℝ) * t ≤ c * (3 * p₀) := mul_le_mul_of_nonneg_left max_coefficient_norm (Nat.cast_nonneg _)
      _ = 3 * (c * p₀) := by ring
      _ ≤ 3 * ((m * log (2 * M)) * (l * log (2 * M))) := by linarith
      _ = 3 * m * l * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
  have approx_comap_prop : ‖G 1‖ ≤ (C 0 (4 * n + 3) : ℝ) * (M : ℝ) ^ (θ + δ / 4) := by
    have := h_main_bound 0 (4 * n + 3) M f a G θ hM hf hE.2.1 hR hG hθ
    rw [iteratedDeriv_zero, hidx] at this
    exact this
  have hN1 : (1 : ℝ) ≤ curve_radical_bound W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have valuation_bound_submodule_2 : (0 : ℝ) < curve_radical_bound W := by linarith
  have discriminant_lower_bound : |Ω|⁻¹ ≤ (P (4 * n + 3) : ℝ) * (curve_radical_bound W : ℝ) ^ (1 / 2 + δ / 4) := by
    have h_det_bound : (Ω : ℂ) ∈ L.lattice := (sym_implies Ω).mpr ⟨1, by simp⟩
    have h1 := (h_applied_result (4 * n + 3) W hΔ exists_orthogonal_nilpotent_element).2 L hL (Ω : ℂ) h_det_bound (Complex.ofReal_ne_zero.mpr h_omega_ne_zero)
    rw [hidx, Complex.norm_real, Real.norm_eq_abs] at h1
    have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ (curve_radical_bound W : ℝ) ^ (1 / 2 + δ / 4) * ((P (4 * n + 3) : ℝ) * |Ω|) := by
      have h2 : (curve_radical_bound W : ℝ) ^ (1 / 2 + δ / 4) *
          (curve_radical_bound W : ℝ) ^ (-(1 / 2 + δ / 4)) = 1 := by
        rw [← rpow_add valuation_bound_submodule_2]
        simp
      calc (1 : ℝ) = (curve_radical_bound W : ℝ) ^ (1 / 2 + δ / 4) *
            (curve_radical_bound W : ℝ) ^ (-(1 / 2 + δ / 4)) := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (rpow_nonneg valuation_bound_submodule_2.le _)
    calc |Ω|⁻¹ = |Ω|⁻¹ * 1 := (mul_one _).symm
      _ ≤ |Ω|⁻¹ * ((curve_radical_bound W : ℝ) ^ (1 / 2 + δ / 4) * ((P (4 * n + 3) : ℝ) * |Ω|)) :=
          mul_le_mul_of_nonneg_left house_one_le_one_house_function_and_theta_polynomials (inv_nonneg.mpr card_pos_2.le)
      _ = (P (4 * n + 3) : ℝ) * (curve_radical_bound W : ℝ) ^ (1 / 2 + δ / 4) := by
          field_simp
  have house_pow_le_pow_house : (M : ℝ) ^ (θ + 3 * δ / 4) = (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) := by
    rw [← rpow_add omega1_relation]
    congr 1
    ring
  have hK0 : 0 ≤ (explicit_bound_coefficient m l C P n : ℝ) := Nat.cast_nonneg _
  have h_intro_20 : (curve_radical_bound W : ℝ) ^ (1 / 2 + δ / 4) ≤ (curve_radical_bound W : ℝ) ^ (1 / 2 + δ) :=
    rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hMp : (M : ℝ) ^ (θ + 3 * δ / 4) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc (q : ℝ) ≤ u * ‖G 1‖ * |Ω|⁻¹ := h_size_bound_2
    _ ≤ (3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          ((C 0 (4 * n + 3) : ℝ) * (M : ℝ) ^ (θ + δ / 4)) *
            ((P (4 * n + 3) : ℝ) * (curve_radical_bound W : ℝ) ^ (1 / 2 + δ / 4)) := by
        apply mul_le_mul (mul_le_mul select_local_pick_structure approx_comap_prop (norm_nonneg _) (le_trans (Nat.cast_nonneg _) select_local_pick_structure))
          discriminant_lower_bound (inv_nonneg.mpr card_pos_2.le)
        exact mul_nonneg (le_trans (Nat.cast_nonneg _) select_local_pick_structure) (le_trans (norm_nonneg _) approx_comap_prop)
    _ = (explicit_bound_coefficient m l C P n : ℝ) * (curve_radical_bound W : ℝ) ^ (1 / 2 + δ / 4) *
          (M : ℝ) ^ (θ + 3 * δ / 4) := by
        rw [house_pow_le_pow_house]
        unfold explicit_bound_coefficient
        push_cast
        ring
    _ ≤ K * (curve_radical_bound W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul (mul_le_mul hK h_intro_20 (rpow_nonneg valuation_bound_submodule_2.le _) (hK0.trans hK)) hMp
          (rpow_nonneg omega1_relation.le _) (mul_nonneg (hK0.trans hK) (rpow_nonneg valuation_bound_submodule_2.le _))

theorem main_counting_bound_valuation_height_bounds_5 : main_counting_bound_statement_valuation_height_bounds_5 := by
  intro m l C P R s t delta_mul_integral hCoeff h_bound_25 term_fedysb h_coeff_bound_6 h_exists_8 h_2 h_main_bound h_applied_result h_transfer_property intro_hyp_2 field_ext_intro
    r k n W L M f G θ B h_sequence_prop hG hθ hB
  have hA : (sieve_error_term_def C P R t r k n : ℝ) ≤ (combined_bound_valuation_height_bounds_5_4 m l C P R t r k n : ℝ) := by
    have h : sieve_error_term_def C P R t r k n ≤ combined_bound_valuation_height_bounds_5_4 m l C P R t r k n := by
      unfold combined_bound_valuation_height_bounds_5_4
      omega
    exact_mod_cast h
  have h_root_intro : (explicit_bound_coefficient m l C P n : ℝ) ≤ (combined_bound_valuation_height_bounds_5_4 m l C P R t r k n : ℝ) := by
    have h : explicit_bound_coefficient m l C P n ≤ combined_bound_valuation_height_bounds_5_4 m l C P R t r k n := by
      unfold combined_bound_valuation_height_bounds_5_4
      omega
    exact_mod_cast h
  refine ⟨fun Q hQ => ?_, fun wronskian_valuation_bounds_2 => ?_⟩
  · rw [hB]
    exact derivative_L_function_bound delta_mul_integral hCoeff term_fedysb h_main_bound h_applied_result h_transfer_property intro_hyp_2 field_ext_intro r k n rfl _ hA
      W L M f G θ h_sequence_prop hG hθ Q hQ
  · obtain ⟨Ω, sym_implies⟩ := period_pair_real_generator L
    refine ⟨Ω, sym_implies, fun q hq j hj boolean_component_weight => ?_⟩
    rw [hB]
    exact rational_point_denominator_bound delta_mul_integral hCoeff h_bound_25 term_fedysb h_coeff_bound_6 h_exists_8 h_2 h_main_bound h_applied_result n rfl _ h_root_intro
      W L M f G θ h_sequence_prop hG hθ Ω sym_implies q hq wronskian_valuation_bounds_2 j hj boolean_component_weight

end valuation_height_bounds_4
