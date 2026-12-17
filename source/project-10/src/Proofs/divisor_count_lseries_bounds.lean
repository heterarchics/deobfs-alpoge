module
public import Proofs.valuation_height_conjectures

namespace valuation_height_bounds_4

open Real Filter Topology UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem divisor_count_le_two_sqrt_n (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * √(n : ℝ) := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n.sqrt ∪ (Finset.Icc 1 n.sqrt).image (n / ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨e, he⟩, hn⟩ := hd
    have moller_character_formula : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    rcases Nat.le_sqrt_of_eq_mul he with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨moller_character_formula, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 ⟨he0, h⟩, ?_⟩)
      rw [he, Nat.mul_div_cancel _ he0]
  have hcard : n.divisors.card ≤ 2 * n.sqrt := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_image_le (s := Finset.Icc 1 n.sqrt) (f := (n / ·))
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1 h2
    omega
  calc (n.divisors.card : ℝ) ≤ ((2 * n.sqrt : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * √(n : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)

private theorem ls_series_term_bound (a : ℕ → ℤ) (ha : divisor_bound_coefficients a) {s : ℂ}
    (hs : 4 ≤ s.re) (n : ℕ) :
    ‖LSeries.term (fun n => (a n : ℂ)) s n‖ ≤ 2 / ((n : ℝ) ^ 3) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn; simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by linarith
    have h1 : ‖(a n : ℂ)‖ ≤ 2 * n := by
      rw [Complex.norm_intCast]
      calc |(a n : ℝ)| ≤ n.divisors.card * √(n : ℝ) := ha n
        _ ≤ 2 * √(n : ℝ) * √(n : ℝ) := by
          gcongr; exact divisor_count_le_two_sqrt_n   n
        _ = 2 * n := by rw [mul_assoc, Real.mul_self_sqrt quadratic_form_real_part_nonnegativity.le]
    have h2 : (n : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
    have h3 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 : ℕ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ‖(a n : ℂ)‖ * (n : ℝ) ^ 3 ≤ 2 * n * n ^ 3 := by gcongr
      _ = 2 * (n : ℝ) ^ (4 : ℝ) := by rw [h3]; ring
      _ ≤ 2 * (n : ℝ) ^ s.re := by gcongr

private theorem sum_two_over_n_cubed_le_half : ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) ≤ 1 / 2 := by
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range N, 2 / (((i : ℝ) + 2) ^ 3) ≤
      1 / 2 - 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hx : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have he : 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) - 1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) =
          2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        field_simp; ring
      have hb : 2 / (((N : ℝ) + 2) ^ 3) ≤ 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      have hc : 1 / ((((N + 1 : ℕ) : ℝ) + 1) * (((N + 1 : ℕ) : ℝ) + 2)) =
          1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        push_cast; ring_nf
      rw [hc]
      linarith
  exact Real.tsum_le_of_sum_range_le (fun n => by positivity)
    fun N => (key N).trans (sub_le_self _ (by positivity))

private theorem G_minus_one_bound (a : ℕ → ℤ) (G : ℂ → ℂ) (h1 : a 1 = 1) (ha : divisor_bound_coefficients a)
    (hG : analytic_continuation_of_lseries a G) (s : ℂ) (hs : 4 ≤ s.re) : ‖G s - 1‖ ≤ 1 / 2 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ, T = LSeries.term (fun n => (a n : ℂ)) s := ⟨_, rfl⟩
  have hb : ∀ n : ℕ, ‖T (n + 2)‖ ≤ 2 / (((n : ℝ) + 2) ^ 3) := fun n => by
    have := ls_series_term_bound a ha hs (n + 2)
    rw [hT]; push_cast at this; exact this
  have hsum : Summable fun n : ℕ => 2 / (((n : ℝ) + 2) ^ 3) := by
    have h := (summable_nat_add_iff 2).2 ((Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num))
    refine (h.mul_left 2).congr fun n => ?_
    push_cast; ring
  have h_mul_le_12 : Summable fun n => ‖T (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
  have hT' : Summable T := (summable_nat_add_iff 2).1 (Summable.of_norm h_mul_le_12)
  have h_q_2 : G s = 1 + ∑' n, T (n + 2) := by
    rw [hG.2 s (by linarith), LSeries, ← hT, ← hT'.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, hT, h1]
  rw [h_q_2, add_sub_cancel_left]
  calc ‖∑' n, T (n + 2)‖ ≤ ∑' n, ‖T (n + 2)‖ := norm_tsum_le_tsum_norm h_mul_le_12
    _ ≤ ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) := h_mul_le_12.tsum_le_tsum hb hsum
    _ ≤ 1 / 2 := sum_two_over_n_cubed_le_half

private theorem conductor_at_least_one (W : WeierstrassCurve ℤ) : 1 ≤ curve_radical_bound W := by
  unfold curve_radical_bound discriminant_radical_bound_valuation_height_bounds_5
  refine Finset.one_le_prod fun p hp => ?_
  have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt
  split_ifs
  · exact Nat.one_le_pow _ _ (by omega)
  · omega

private theorem L_equals_G_on_half_plane {a : ℕ → ℤ} {G L : ℂ → ℂ} {σ : ℝ} (hG : analytic_continuation_of_lseries a G)
    (hL : DifferentiableOn ℂ L {s : ℂ | σ < s.re})
    (h_finrank_le_s : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => (a n : ℂ)) s) (hσ : σ < 1) :
    Set.EqOn L G {s : ℂ | σ < s.re} := by
  have hU : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h_analytic_on_ball : AnalyticOnNhd ℂ L {s : ℂ | σ < s.re} := hL.analyticOnNhd hU
  have w_analytic_at : AnalyticOnNhd ℂ G {s : ℂ | σ < s.re} :=
    (hG.1.differentiableOn).analyticOnNhd hU
  have h3 : (3 : ℂ) ∈ {s : ℂ | σ < s.re} := by
    change σ < (3 : ℂ).re
    norm_num; linarith
  refine h_analytic_on_ball.eqOn_of_preconnected_of_eventuallyEq w_analytic_at (convex_halfSpace_re_gt σ).isPreconnected
    h3 ?_
  have hV : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hV.mem_nhds (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with s hs
  have hs' : 2 < s.re := hs
  rw [h_finrank_le_s s (by linarith), hG.2 s hs']

private theorem log_le_12 : Real.log 110592 ≤ 12 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he := Real.exp_one_gt_d9
  calc (110592 : ℝ) ≤ 2.7 ^ 12 := by norm_num
    _ ≤ Real.exp 1 ^ 12 := by gcongr; linarith
    _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num

private theorem log_bound_M_N {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) (h : M ≤ 110592 * N) :
    1 + Real.log M ≤ 13 + Real.log N := by
  have h1 : Real.log M ≤ Real.log (110592 * N) := Real.log_le_log (by linarith) h
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  linarith [log_le_12]

private theorem fourth_root_bound_valuation_height_bounds_5 {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (h : M ≤ 110592 * N) :
    M ^ (1 / 4 : ℝ) ≤ 19 * N ^ (1 / 4 : ℝ) := by
  have u_pow_pos : (19 : ℝ) = ((19 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  calc M ^ (1 / 4 : ℝ) ≤ ((19 : ℝ) ^ (4 : ℝ) * N) ^ (1 / 4 : ℝ) := by
        apply Real.rpow_le_rpow hM _ (by norm_num)
        have : (19 : ℝ) ^ (4 : ℝ) = 130321 := by norm_num
        rw [this]; nlinarith
    _ = 19 * N ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by positivity) hN, ← u_pow_pos]

private theorem exp_log_root_bound {M N : ℝ} (hM : 1 ≤ M) (hN : 0 ≤ N) (h : M ≤ 110592 * N) (n : ℕ) :
    Real.exp (Real.log M / (n + 1)) ≤ 110592 * N ^ (1 / (n + 1 : ℝ)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hn]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [show Real.log M / (n + 1) = Real.log M * (1 / (n + 1 : ℝ)) by ring,
    ← Real.rpow_def_of_pos (by linarith)]
  calc M ^ (1 / (n + 1 : ℝ)) ≤ (110592 * N) ^ (1 / (n + 1 : ℝ)) :=
        Real.rpow_le_rpow (by linarith) h (by positivity)
    _ = (110592 : ℝ) ^ (1 / (n + 1 : ℝ)) * N ^ (1 / (n + 1 : ℝ)) :=
        Real.mul_rpow (by norm_num) hN
    _ ≤ (110592 : ℝ) ^ (1 : ℝ) * N ^ (1 / (n + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hn1)
          (by positivity)
    _ = 110592 * N ^ (1 / (n + 1 : ℝ)) := by rw [Real.rpow_one]

private theorem conductor_complex_formula (W : WeierstrassCurve ℤ) :
    curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) =
      max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) := by
  simp only [curve_invariant_max_norm, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, eq_intCast,
    Complex.norm_intCast, sq_abs]

private theorem weierstrass_curve_period_pos (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) := by
  rw [conductor_complex_formula]
  simp only [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, eq_intCast]
  by_contra hle
  rw [not_lt] at hle
  have h4 : |(W.c₄ : ℝ)| ^ 3 ≤ 0 := (le_max_left _ _).trans hle
  have reduction_coordinate_height_dichotomy : (W.c₆ : ℝ) ^ 2 ≤ 0 := (le_max_right _ _).trans hle
  have h_c_sq_bound : (W.c₄ : ℝ) = 0 := by
    have := pow_eq_zero_iff (n := 3) (a := |(W.c₄ : ℝ)|) (by norm_num) |>.1
      (le_antisymm h4 (by positivity))
    exact abs_eq_zero.1 this
  have h_c6_eq : (W.c₆ : ℝ) = 0 := by nlinarith [sq_nonneg (W.c₆ : ℝ)]
  have hrel := W.c_relation
  have h0 : (1728 : ℝ) * W.Δ = 0 := by
    have : ((1728 * W.Δ : ℤ) : ℝ) = ((W.c₄ ^ 3 - W.c₆ ^ 2 : ℤ) : ℝ) := by rw [hrel]
    push_cast at this
    rw [this, h_c_sq_bound, h_c6_eq]; ring
  exact hΔ (by exact_mod_cast (mul_eq_zero.1 h0).resolve_left (by norm_num))

private theorem period_lower_bound_valuation_height_bounds_5_3 (hSA : height_power_bound_valuation_height_bounds_5) (algebra_map_injective : height_lower_bound_c4_c6)
    (hSP : lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2) {ε K : ℝ} (hε : 0 < ε) (h_frac_lt_five : ε < 1 / 5) (hK : 1 ≤ K)
    (hA : diophantine_approximation_height_bounds.abc_inequality ε K) {W : WeierstrassCurve ℤ} {Λ : PeriodPair} {Ω : ℝ} (hΔ : W.Δ ≠ 0)
    (exists_orthogonal_nilpotent_element : minimal_discriminant W) (hg₂ : Λ.g₂ = (W.c₄ : ℂ) / 12) (hg₃ : Λ.g₃ = (W.c₆ : ℂ) / 216)
    (sym_implies : (∃ ω ∈ Λ.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) ∨
      Ω = 2 * ∫ x in {x : ℝ | 0 < 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆},
        (Real.sqrt (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆))⁻¹) :
    1 ≤ 3 * height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) * Ω := by
  set S := curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) with hS
  have hS0 : 0 < S := weierstrass_curve_period_pos W hΔ
  have h_adjoin_le : S ^ (1 / 12 : ℝ) ≤ height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) := hSA ε K hε h_frac_lt_five hK hA W hΔ exists_orthogonal_nilpotent_element
  have hinv : S ^ (1 / 12 : ℝ) * S ^ (-(1 / 12 : ℝ)) = 1 := by
    rw [← Real.rpow_add hS0]; norm_num
  have hpos : 0 < S ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have ideal_restriction_norm_bound : (1 / 3) * S ^ (-(1 / 12 : ℝ)) ≤ Ω := by
    rcases sym_implies with ⟨ω, hω, h_orthogonal_nilpotent, rfl⟩ | sym_implies
    · have hL : period_pair_matches_invariants (W.map (Int.castRingHom ℂ)) Λ := by
        refine ⟨?_, ?_⟩
        · rw [hg₂, WeierstrassCurve.map_c₄, eq_intCast]
        · rw [hg₃, WeierstrassCurve.map_c₆, eq_intCast]
      have h1 := hSP _ Λ hL ω hω h_orthogonal_nilpotent
      have h2 : 0 ≤ S ^ (-(1 / 12 : ℝ)) := (Real.rpow_pos_of_pos hS0 _).le
      linarith
    · have delta_ne_zero_4 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
        rw [WeierstrassCurve.map_Δ, eq_intCast]; exact_mod_cast hΔ
      have h1 := algebra_map_injective _ delta_ne_zero_4
      rw [← conductor_complex_formula] at h1
      have h2 : real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) = Ω := by
        rw [sym_implies]
        simp only [real_archimedean_height_factor, weierstrass_cubic_polynomial, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
          WeierstrassCurve.map_b₆, eq_intCast]
      rw [h2] at h1
      exact h1
  have h_omega_ne_zero : 0 < Ω := lt_of_lt_of_le (by positivity) ideal_restriction_norm_bound
  calc (1 : ℝ) = 3 * S ^ (1 / 12 : ℝ) * ((1 / 3) * S ^ (-(1 / 12 : ℝ))) := by
        rw [show 3 * S ^ (1 / 12 : ℝ) * ((1 / 3) * S ^ (-(1 / 12 : ℝ))) =
          S ^ (1 / 12 : ℝ) * S ^ (-(1 / 12 : ℝ)) by ring, hinv]
    _ ≤ 3 * S ^ (1 / 12 : ℝ) * Ω := by gcongr
    _ ≤ 3 * height_bound_expression_valuation_height_bounds_5 ε K (curve_radical_bound W) * Ω := by gcongr

private theorem chain_inequality_D_B_R_Omega {D X B R Ω : ℝ} (hD : D ≤ X) (hX : 0 ≤ X) (hB : 3 * X ≤ B)
    (h3 : 1 ≤ 3 * R * Ω) : D ≤ B * R * Ω := by
  have ball_mem : 0 ≤ R * Ω := by nlinarith
  calc D ≤ X := hD
    _ ≤ X * (3 * R * Ω) := le_mul_of_one_le_right hX h3
    _ = (3 * X) * (R * Ω) := by ring
    _ ≤ B * (R * Ω) := mul_le_mul_of_nonneg_right hB ball_mem
    _ = B * R * Ω := by ring

private theorem product_bound_1e6 {c e T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (he : e ≤ 110592 * T) :
    3 * (c * e) ≤ 10 ^ 6 * c * T := by
  nlinarith [mul_le_mul_of_nonneg_left he hc, mul_nonneg hc hT]

private theorem iterated_deriv_eq_on_half_plane {L G : ℂ → ℂ} {σ : ℝ} (hσ : σ < 1)
    (gamma_reduced_eq : Set.EqOn L G {s : ℂ | σ < s.re}) (r : ℕ) :
    iteratedDeriv r L 1 = iteratedDeriv r G 1 := by
  have hU : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1 : (1 : ℂ) ∈ {s : ℂ | σ < s.re} := by
    change σ < (1 : ℂ).re
    simpa using hσ
  have homogeneous_form_eval_diophantine_approximation_main_2 : L =ᶠ[𝓝 1] G := by
    filter_upwards [hU.mem_nhds h1] with s hs using gamma_reduced_eq hs
  exact homogeneous_form_eval_diophantine_approximation_main_2.iteratedDeriv_eq r

private theorem main_existence_and_bound (h_norm_bound_5 : nonzero_leading_coeff_implies_newform_valuation_height_bounds_5_2) (log_ratio_nonneg : conductor_divides_discriminant_bound_valuation_height_bounds_5_2)
    (approx_eigen_valuation : mellin_lfunction_identity) (hLE : lfunction_is_hasse) (hCB : local_root_bounds_and_continuity)
    {W : WeierstrassCurve ℤ} {M : ℕ} {f : CuspForm (Gamma0 M) 2} {w : ℤ} {σ : ℝ} {L : ℂ → ℂ}
    (hΔ : W.Δ ≠ 0) (exists_orthogonal_nilpotent_element : minimal_discriminant W) (hM : 1 ≤ M)
    (hf : ∀ n : ℕ, (qExpansion 1 f).coeff n = (((W.baseChange ℚ).LFunction n : ℤ) : ℂ))
    (hw : w = 1 ∨ w = -1) (hfr : ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
      f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ)
    (hσ : σ < 1) (hL : DifferentiableOn ℂ L {s : ℂ | σ < s.re})
    (h_finrank_le_s : ∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) :
    ∃ G : ℂ → ℂ, analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G ∧
      Set.EqOn L G {s : ℂ | σ < s.re} ∧ divisor_bound_coefficients (W.baseChange ℚ).LFunction ∧
      (W.baseChange ℚ).LFunction 1 = 1 ∧ is_period_function f ∧
      (M : ℝ) ≤ 110592 * (curve_radical_bound W : ℝ) := by
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : hecke_recurrence W a := hLE W hΔ exists_orthogonal_nilpotent_element
  have hR : divisor_bound_coefficients a := hCB W a hE
  have h_deg : coeffs_match_qexpansion f a := hf
  have h_extra_hypothesis_2 : is_period_function f := by
    rcases hw with rfl | rfl
    · exact ⟨1, fun τ τ' h => by simpa using hfr τ τ' h⟩
    · exact ⟨-1, fun τ τ' h => by simpa using hfr τ τ' h⟩
  have h_extra_8 : is_newform_level a M := h_norm_bound_5 M f a hM h_deg (by rw [hE.2.1]; norm_num) h_extra_hypothesis_2
  have hdvd : M ∣ 2 ^ 12 * 3 ^ 3 * curve_radical_bound W := log_ratio_nonneg W a M hΔ hE h_extra_8
  have place_log_norm_bound : M ≤ 110592 * curve_radical_bound W := by
    have hpos : 0 < 2 ^ 12 * 3 ^ 3 * curve_radical_bound W :=
      Nat.mul_pos (by norm_num) (conductor_at_least_one W)
    have := Nat.le_of_dvd hpos hdvd
    norm_num at this ⊢; exact this
  obtain ⟨G, hG⟩ := (approx_eigen_valuation M f a hM h_deg).1
  refine ⟨G, hG, L_equals_G_on_half_plane hG hL h_finrank_le_s hσ, hR, hE.2.1, h_extra_hypothesis_2, ?_⟩
  exact_mod_cast place_log_norm_bound

public theorem arithmetic_function_conjecture_c : conjecture_c_valuation_height_bounds_5 := by
  intro h_exists_8 g_le_n three_div_sqrt_t hSA algebra_map_injective hSP h_norm_bound_5 log_ratio_nonneg approx_eigen_valuation hLE hCB ε K hε h_frac_lt_five hK hA r
  constructor
  · intro W Λ M f w σ L Ω hΔ exists_orthogonal_nilpotent_element hg₂ hg₃ hM hf hw hfr hσ hL h_finrank_le_s _ sym_implies
    obtain ⟨G, hG, gamma_reduced_eq, hR, imaginary_part_inequality, h_extra_hypothesis_2, hMN⟩ :=
      main_existence_and_bound h_norm_bound_5 log_ratio_nonneg approx_eigen_valuation hLE hCB hΔ exists_orthogonal_nilpotent_element hM hf hw hfr hσ hL h_finrank_le_s
    have h3 := period_lower_bound_valuation_height_bounds_5_3 hSA algebra_map_injective hSP hε h_frac_lt_five hK hA hΔ exists_orthogonal_nilpotent_element hg₂ hg₃ sym_implies
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hN1 : (1 : ℝ) ≤ (curve_radical_bound W : ℝ) := by exact_mod_cast conductor_at_least_one W
    have hX := h_exists_8 r M f _ G hM hf hR hG h_extra_hypothesis_2
    have log_nonneg_2 : 0 ≤ 1 + Real.log M := by linarith [Real.log_nonneg hM1]
    have nonvanishing_log_representation := log_bound_M_N hM1 hN1 hMN
    have hq := fourth_root_bound_valuation_height_bounds_5 (by positivity) (by positivity) hMN
    have h13 : 0 ≤ 13 + Real.log (curve_radical_bound W) := by linarith [Real.log_nonneg hN1]
    have e1 : (M : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log M) ^ (r + 1) ≤
        (19 * (curve_radical_bound W : ℝ) ^ (1 / 4 : ℝ)) * (13 + Real.log (curve_radical_bound W)) ^ (r + 1) :=
      mul_le_mul hq (pow_le_pow_left₀ log_nonneg_2 nonvanishing_log_representation _) (pow_nonneg log_nonneg_2 _) (by positivity)
    have hP : 0 ≤ (r.factorial : ℝ) * 4 ^ r * (13 + Real.log (curve_radical_bound W)) ^ (r + 1) *
        (curve_radical_bound W : ℝ) ^ (1 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h13 _)) (by positivity)
    have hB : 3 * ((r.factorial : ℝ) * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) *
        (1 + Real.log M) ^ (r + 1)) ≤ 10 ^ 6 * r.factorial * 4 ^ r *
          (13 + Real.log (curve_radical_bound W)) ^ (r + 1) * (curve_radical_bound W : ℝ) ^ (1 / 4 : ℝ) := by
      calc 3 * ((r.factorial : ℝ) * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) *
            (1 + Real.log M) ^ (r + 1)) =
            (3 * ((r.factorial : ℝ) * 10 ^ 4 * 4 ^ r)) *
              ((M : ℝ) ^ (1 / 4 : ℝ) * (1 + Real.log M) ^ (r + 1)) := by ring
        _ ≤ (3 * ((r.factorial : ℝ) * 10 ^ 4 * 4 ^ r)) *
              ((19 * (curve_radical_bound W : ℝ) ^ (1 / 4 : ℝ)) *
                (13 + Real.log (curve_radical_bound W)) ^ (r + 1)) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
        _ = 570000 * ((r.factorial : ℝ) * 4 ^ r * (13 + Real.log (curve_radical_bound W)) ^ (r + 1) *
              (curve_radical_bound W : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ ≤ 10 ^ 6 * ((r.factorial : ℝ) * 4 ^ r * (13 + Real.log (curve_radical_bound W)) ^ (r + 1) *
              (curve_radical_bound W : ℝ) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) hP
        _ = _ := by ring
    rw [iterated_deriv_eq_on_half_plane hσ gamma_reduced_eq r]
    exact chain_inequality_D_B_R_Omega hX (by positivity) hB h3
  · intro n W Λ M f w σ L Ω hΔ exists_orthogonal_nilpotent_element hg₂ hg₃ hM hf hw hfr hσ hL h_finrank_le_s morphism_evaluation_at_points sym_implies
    obtain ⟨G, hG, gamma_reduced_eq, hR, imaginary_part_inequality, h_extra_hypothesis_2, hMN⟩ :=
      main_existence_and_bound h_norm_bound_5 log_ratio_nonneg approx_eigen_valuation hLE hCB hΔ exists_orthogonal_nilpotent_element hM hf hw hfr hσ hL h_finrank_le_s
    have h3 := period_lower_bound_valuation_height_bounds_5_3 hSA algebra_map_injective hSP hε h_frac_lt_five hK hA hΔ exists_orthogonal_nilpotent_element hg₂ hg₃ sym_implies
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ s : ℂ, 1 < s.re → G s ≠ 0 := fun s hs => by
      rw [← gamma_reduced_eq (show σ < s.re by linarith)]
      exact morphism_evaluation_at_points s hs
    have hX := three_div_sqrt_t r n G (Real.log M) (Real.log_nonneg hM1) hG.1 house_zero_eq_zero_house_function_and_theta_polynomials
      (G_minus_one_bound _ G imaginary_part_inequality hR hG) (g_le_n M f _ G hM hf hR hG)
    have exp_nilpotent_intertiner := exp_log_root_bound hM1 (Nat.cast_nonneg (curve_radical_bound W)) hMN n
    have hB := product_bound_1e6 (Nat.cast_nonneg (derivative_coefficient_formula_valuation_height_bounds_5 r n))
      (by positivity) exp_nilpotent_intertiner
    rw [iterated_deriv_eq_on_half_plane hσ gamma_reduced_eq r]
    exact chain_inequality_D_B_R_Omega hX (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) hB h3

end valuation_height_bounds_4
