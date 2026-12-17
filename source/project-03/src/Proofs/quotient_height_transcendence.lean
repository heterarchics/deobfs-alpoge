module
public import Proofs.transcendence_case_types
public import Proofs.fast_growing_iterate_bounds

public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant NumberField Module diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data bounded_height_framework.V.number_field_p_adic_transfer MvPolynomial
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (combined_conclusion_height_bound_roth_theorem)
open case_type_variables case_type_two
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)

private lemma ht_div_le {F : Type} [Field F] [NumberField F] (x y : F) :
    diophantine_approximation_height_bounds.ht (x / y) ≤ diophantine_approximation_height_bounds.ht x + diophantine_approximation_height_bounds.ht y := by
  have h := Height.logHeight₁_mul_le x y⁻¹
  rw [Height.logHeight₁_inv, ← div_eq_mul_inv] at h
  unfold diophantine_approximation_height_bounds.ht
  rw [← add_div]
  gcongr

private lemma log_ceil_exp_le_two_x {x : ℝ} (hx : 1 ≤ x) : Real.log ⌈Real.exp x⌉₊ ≤ 2 * x := by
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := (Real.exp_pos x).trans_le (Nat.le_ceil _)
  rw [Real.log_le_iff_le_exp hpos]
  have h2 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hsq : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  have hlt := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

private lemma growth_function_iterate_bounds_ball_containment_transcendence {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g a b c : ℕ} (h : c + b + a ≤ g) :
    13 * a + 4 * a * b + c + 5 ≤ G (5 * g + 2) + 2 ∧ 2 * g + 2 * a + 6 ≤ G (5 * g + 2) + 2 ∧
      G (G (5 * g + 2) + 2) ≤ G^[99] g ∧
      2 * g * ((g + 1) * G (5 * g + 2) + 4 * g * g) ≤ G^[99] g := by
  have house_pow_le_pow_house := hG.2 (5 * g + 2)
  have hsq : (5 * g + 2 + 2) ^ 2 ≤ (5 * g + 2 + 2) ^ (5 * g + 2 + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hab : a * b ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨-, -, -, hmono, h_growth_4, h_sub_ne_zero, -⟩ := growth_hierarchy_axioms_holds G hG
  have up : ∀ {i j x}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij =>
    hx.trans (hmono _ _ g g hij le_rfl)
  have hg : ∀ i, g ≤ G^[i] g := fun i => up (i := 0) le_rfl (Nat.zero_le i)
  have hc : ∀ {m}, m ≤ 10 ^ 9 → ∀ i, 3 ≤ i → m ≤ G^[i] g := fun hm i hi => up (hm.trans (h_sub_ne_zero g)) hi
  have five_g_le_iterate : 5 * g ≤ G^[4] g := (h_growth_4 3 g 5 g (hc (by norm_num) 3 le_rfl) (hg 3)).2.1
  have hgm : 5 * g + 2 ≤ G^[5] g := (h_growth_4 4 g _ 2 five_g_le_iterate (hc (by norm_num) 4 (by norm_num))).1
  have hX : G (5 * g + 2) ≤ G^[6] g := (h_growth_4 5 g _ _ hgm hgm).2.2.2.2.2
  have hg₁ : G (5 * g + 2) + 2 ≤ G^[7] g := (h_growth_4 6 g _ 2 hX (hc (by norm_num) 6 (by norm_num))).1
  have h_iterate_le_6 : G (G (5 * g + 2) + 2) ≤ G^[8] g := (h_growth_4 7 g _ _ hg₁ hg₁).2.2.2.2.2
  have hg1 : g + 1 ≤ G^[7] g := (h_growth_4 6 g g 1 (hg 6) (hc (by norm_num) 6 (by norm_num))).1
  have h1 : (g + 1) * G (5 * g + 2) ≤ G^[8] g := (h_growth_4 7 g _ _ hg1 (up hX (by norm_num))).2.1
  have h4 : 4 * g ≤ G^[7] g := (h_growth_4 6 g 4 g (hc (by norm_num) 6 (by norm_num)) (hg 6)).2.1
  have pow_four_pos : 4 * g * g ≤ G^[8] g := (h_growth_4 7 g _ _ h4 (hg 7)).2.1
  have hs : (g + 1) * G (5 * g + 2) + 4 * g * g ≤ G^[9] g := (h_growth_4 8 g _ _ h1 pow_four_pos).1
  have h2 : 2 * g ≤ G^[9] g :=
    up ((h_growth_4 6 g 2 g (hc (by norm_num) 6 (by norm_num)) (hg 6)).2.1) (by norm_num)
  exact ⟨by nlinarith, by nlinarith, up h_iterate_le_6 (by norm_num),
    up (h_growth_4 9 g _ _ h2 hs).2.1 (by norm_num)⟩

private lemma auxiliary_height_bound_existence_ball_containment_transcendence {G : ℕ → ℕ} (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (merge : denominator_clearing_teichmuller_lift_construction G) {ζ φ : Type}
    [Fintype ζ] [Fintype φ] {g : ℕ} (hcard : card ζ + card φ ≤ g) {F : Type} [Field F]
    [NumberField F] (hd : finrank ℚ F ≤ g) {J r : ℝ} {z : φ → ζ → F} {β : φ → F}
    {a : InfinitePlace F → φ} {b : FinitePlace F → φ} (hr : discr_log_bound_height_bound_monomial_system F ≤ r) (r_in_j : r ≤ J)
    (hz : ∀ f i, diophantine_approximation_height_bounds.ht (z f i) ≤ g * J) (hβ : ∀ f, β f ≠ 0 ∧ diophantine_approximation_height_bounds.ht (β f) ≤ g * J)
    (hfin : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1)
    (hinf : ∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ Real.exp r) :
    ∃ N ≤ G (5 * g + 2), ∃ (n : φ × Bool → Bool → 𝓞 F) (w : φ × Bool → Bool → ζ → 𝓞 F)
      (y c : φ × Bool → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ log_house (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f.1 i ∧ log_house (w f s i) ≤ ν + 2 * r) ∧
      (∀ f, log_house (y f) ≤ ν' ∧ log_house (c f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ log_house U ≤ N * J ∧
      M ≠ 0 ∧ log_house M ≤ N * discr_log_bound_height_bound_monomial_system F ∧ log_house μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1 ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1 =
        U * (∑ f, (c f : F) * n f false ^ (2 * g) / β f.1 +
          μ * ∑ f, (y f : F) * n f true ^ (2 * g) / β f.1) ∧
      finrank ℚ F * (ν' + 2 * g * ν) + logarithmic_height_sum_diophantine_approximation_framework_2 β a b ≤ negation_vector (Algebra.norm ℤ U) + N * discr_log_bound_height_bound_monomial_system F := by
  obtain ⟨hD1, hlh⟩ := f_is_additive F
  have hr1 : 1 ≤ r := hD1.trans hr
  set q : ℕ := ⌈Real.exp r⌉₊
  have hq : Real.exp r ≤ q := Nat.le_ceil _
  have zero_character_bounded_denominator : (0 : ℝ) < q := (Real.exp_pos _).trans_le hq
  have h_log_height_bound_8 : log_house (q : 𝓞 F) ≤ 2 * r := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hint⟩ := hlh 0 0
    have h := hint q
    rw [Int.cast_natCast] at h
    rw [h, bounded_height_framework.negation_vector, Int.cast_natCast, abs_of_nonneg zero_character_bounded_denominator.le, max_eq_right (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))]
    exact log_ceil_exp_le_two_x hr1
  have ht_height_bound : diophantine_approximation_height_bounds.ht (q : F) ≤ 2 * r := by
    obtain ⟨-, -, -, -, -, h_approx_bound_11, -⟩ := hlh (q : 𝓞 F) 0
    simpa using h_approx_bound_11.trans h_log_height_bound_8
  let z' : φ × Bool → ζ → F := fun f i => if f.2 then z f.1 i / q else z f.1 i
  have hz' : ∀ f i, diophantine_approximation_height_bounds.ht (z' f i) ≤ ((g : ℝ) + 2) * J := by
    rintro ⟨f, _ | _⟩ i
    · simp only [z', Bool.false_eq_true, ↓reduceIte]
      nlinarith [hz f i]
    · simp only [z', ↓reduceIte]
      nlinarith [ht_div_le (z f i) q, hz f i]
  have ha' : ∀ (v : InfinitePlace F) i, v (z' (a v, true) i) ≤ 1 := by
    intro v i
    simp only [z', ↓reduceIte, map_div₀, InfinitePlace.map_natCast]
    exact (div_le_one zero_character_bounded_denominator).mpr ((hinf v i).trans hq)
  have hb' : ∀ (w : FinitePlace F) i, w (z' (b w, false) i) ≤ 1 := by
    simpa [z'] using hfin
  have card_option_le : card ζ + card (φ × Bool) + finrank ℚ F + 2 * g ≤ 5 * g + 2 := by
    rw [Fintype.card_prod, Fintype.card_bool]
    omega
  have h_span_insert : (g : ℝ) + 2 ≤ ((5 * g + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  obtain ⟨N, h_factorial_bound_3, hN⟩ := merge ζ (φ × Bool) _ (2 * g) _ _ card_option_le h_span_insert
  obtain ⟨n, w, y, c, U, M, μ, ν, ν', hn, hyc, hν, hν', -, h_remaining_25, hM, w_bound, twelve_sum_le_mu, hΘ, hrel, add_order_eq_n⟩ :=
    hN F rfl J z' (fun f => β f.1) (fun v => (a v, true)) (fun w => (b w, false))
      (hr.trans r_in_j) hz' (fun f => ⟨(hβ f.1).1, (hβ f.1).2.trans (by nlinarith)⟩) hb' ha'
  let w' : φ × Bool → Bool → ζ → 𝓞 F := fun f s i => if f.2 then (q : 𝓞 F) * w f s i else w f s i
  have hw' : ∀ f s i, (w' f s i : F) = n f s * z f.1 i ∧ log_house (w' f s i) ≤ ν + 2 * r := by
    rintro ⟨f, _ | _⟩ s i
    · refine ⟨by simpa [w', z'] using ((hn (f, false) s).2.2 i).1, ?_⟩
      simp only [w', Bool.false_eq_true, ↓reduceIte]
      linarith [((hn (f, false) s).2.2 i).2]
    · have h : (w (f, true) s i : F) = n (f, true) s * (z f i / q) := ((hn (f, true) s).2.2 i).1
      have hq' : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast zero_character_bounded_denominator.ne')
      refine ⟨?_, ?_⟩
      · calc ((w' (f, true) s i : 𝓞 F) : F) = (q : F) * (w (f, true) s i : F) := by
              simp only [w', ↓reduceIte]
              push_cast
              ring
          _ = _ := by rw [h]; field_simp
      · simp only [w', ↓reduceIte]
        linarith [(hlh (q : 𝓞 F) (w (f, true) s i)).1, ((hn (f, true) s).2.2 i).2]
  refine ⟨N, h_factorial_bound_3, n, w', y, c, U, M, μ, ν, ν', fun f s => ⟨(hn f s).1, (hn f s).2.1,
    fun i => hw' f s i⟩, hyc, hν, hν', h_remaining_25, hM, w_bound, twelve_sum_le_mu, hΘ, hrel, ?_⟩
  have horder : bounded_height_framework.V.logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => β f.1) (fun v => (a v, true)) (fun w => (b w, false)) =
      logarithmic_height_sum_diophantine_approximation_framework_2 β a b := rfl
  rw [horder] at add_order_eq_n
  push_cast at add_order_eq_n
  exact add_order_eq_n

private lemma real_inequality_g_O_lt_J {g d N X E J r L O P γ ν ν' g₁ : ℝ} (hg : 0 ≤ g) (hd : d ≤ g)
    (valuation_bound_submodule_2 : 0 ≤ N) (hNX : N ≤ X) (complexification_tensor_lift : 1 ≤ L) (hLr : L ≤ r) (h_alg_map_nonzero : E * r = J)
    (hT : 2 * g * ((g + 1) * X + 4 * g * g) ≤ E) (hg₁ : 2 * g ≤ g₁) (j_squared_eq_neg_one : 0 < J)
    (h_gamma_j_eq : γ * J = N * L + ν' + 2 * g * (ν + 2 * r)) (hP : P < d * γ * J + J / g₁)
    (add_order_eq_n : d * (ν' + 2 * g * ν) + O ≤ P + N * L) : g * O < J := by
  have h_d_card_le : d * γ * J = d * (N * L + ν' + 2 * g * (ν + 2 * r)) := by rw [mul_assoc, h_gamma_j_eq]
  have hO : O < (d + 1) * N * L + 4 * d * g * r + J / g₁ := by linarith
  rcases hg.eq_or_lt with hg0 | pow_g_plus_one_pos
  · rw [← hg0, zero_mul]
    exact j_squared_eq_neg_one
  have h_g1_pos : 0 < g₁ := by linarith
  have h1 : (d + 1) * N * L ≤ (g + 1) * X * r :=
    mul_le_mul (mul_le_mul (by linarith) hNX valuation_bound_submodule_2 (by linarith)) hLr (by linarith) (by nlinarith)
  have h2 : 4 * d * g * r ≤ 4 * g * g * r := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have h3 : g * (J / g₁) ≤ J / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ h_g1_pos two_pos]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ r)
  rw [h_alg_map_nonzero] at h4
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) pow_g_plus_one_pos.le
  calc g * O < g * ((d + 1) * N * L + 4 * d * g * r + J / g₁) := mul_lt_mul_of_pos_left hO pow_g_plus_one_pos
    _ ≤ J := by linarith

theorem point_step_height_bound : point_step := by
  intro f_is_additive iterated_exp_properties_hold G G' hL merge cross_integral ι ζ φ _ _ _ S z β g hcard hS h_bound_90 F _ _ hd J t a b left_kernel_of_one_minus_eps
    house_zero_eq_zero_house_function_and_theta_polynomials hz hβ hfin hinf
  obtain ⟨hsize, hnum, h_iterate_le_6, h_sq_bound_3⟩ := growth_function_iterate_bounds_ball_containment_transcendence hL.1 (a := card φ) (b := card ζ)
    (c := card ι) (by omega)
  obtain ⟨hD1, hlh⟩ := f_is_additive F
  have fourier_parity : (1 : ℝ) ≤ G' g := by
    obtain ⟨hlt, -, -, hmono, -⟩ := growth_hierarchy_axioms_holds G hL.1
    have h1 : G^[1] g ≤ G^[99] g := hmono 1 99 g g (by norm_num) le_rfl
    have h2 := hlt g
    simp only [Function.iterate_one] at h1
    exact_mod_cast (show 1 ≤ G' g by have := hL.2 g; omega)
  have h_e_eq_zero : (0 : ℝ) < G' g := by linarith
  have j_squared_eq_neg_one : 0 < J := by nlinarith
  obtain ⟨r, h_r_def⟩ : ∃ r : ℝ, r = J / G' g := ⟨_, rfl⟩
  have h_alg_map_nonzero : (G' g : ℝ) * r = J := by rw [h_r_def, mul_div_cancel₀ _ h_e_eq_zero.ne']
  have hr : discr_log_bound_height_bound_monomial_system F ≤ r := by rw [h_r_def, le_div_iff₀ h_e_eq_zero]; linarith
  have r_in_j : r ≤ J := by nlinarith
  have h_main_12 : ∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp r := by
    intro v i
    by_cases h0 : v (t (z (a v) i)) = 0
    · rw [h0]
      exact (Real.exp_pos r).le
    · have nonvanishing_log_representation : Real.log (v (t (z (a v) i))) ≤ r := by
        rw [h_r_def, le_div_iff₀ h_e_eq_zero]
        linarith [hinf v i]
      calc _ ≤ |v (t (z (a v) i))| := le_abs_self _
        _ = Real.exp (Real.log _) := (Real.exp_log_eq_abs h0).symm
        _ ≤ Real.exp r := Real.exp_le_exp.2 nonvanishing_log_representation
  obtain ⟨N, h_factorial_bound_3, n, w, y, c, U, M, μ, ν, ν', hn, hyc, hν, hν', h_remaining_25, hM, w_bound, twelve_sum_le_mu, hΘ, hrel,
    add_order_eq_n⟩ := auxiliary_height_bound_existence_ball_containment_transcendence f_is_additive merge (by omega) hd hr r_in_j hz hβ hfin h_main_12
  let x : case_type_variables ζ φ → 𝓞 F := Sum.elim (fun q => n q.1 q.2) <|
    Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]
  have hzero' := auxiliary_height_bound_transfer (S := S) (z := z) (A := 2 * g) house_zero_eq_zero_house_function_and_theta_polynomials (fun f => (hβ f).1)
    (fun f s => (hn f s).1) (fun f s i => ((hn f s).2.2 i).1) hM rfl hΘ hrel
  have hNX : (N : ℝ) ≤ G (5 * g + 2) := by exact_mod_cast h_factorial_bound_3
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hxs : ∀ l, log_house (x l) ≤ ((G (5 * g + 2) + 2 : ℕ) : ℝ) * J := by
    have abs_norm_pos_2 : (N : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ N * J := mul_le_mul_of_nonneg_left (hr.trans r_in_j) valuation_bound_submodule_2
    have h_det_norm_lower_bound : (N : ℝ) * J + 2 * J ≤ ((G (5 * g + 2) + 2 : ℕ) : ℝ) * J := by
      push_cast
      nlinarith
    rintro (⟨f, s⟩ | ⟨f, s, i⟩ | f | f | j)
    · exact ((hn f s).2.1.trans hν).trans (by linarith)
    · exact ((hn f s).2.2 i).2.trans (by linarith)
    · exact ((hyc f).1.trans hν').trans (by linarith)
    · exact (hyc f).2.trans (by linarith)
    · fin_cases j
      · exact h_remaining_25.trans (by linarith)
      · exact w_bound.trans (by linarith)
      · exact twelve_sum_le_mu.trans (by linarith)
  let τ : case_type_variables ζ φ → ℝ := fun l => log_house (x l) / J
  set γ : ℝ := (N * discr_log_bound_height_bound_monomial_system F + ν' + 2 * g * (ν + 2 * r)) / J with hγ
  have h_nonzero_conductor := main_height_bound_from_ideal (S := S) (z := z) (β := β) (k' := G (5 * g + 2) + 2)
    (τ := τ) (s := (ν + 2 * r) / J) (γ := γ) iterated_exp_properties_hold h_bound_90 (by omega) (fun f => ⟨?_, fun i => ?_⟩)
    (fun f => ?_)
  rotate_left
  · exact div_le_div_of_nonneg_right ((hn f true).2.1.trans (by linarith)) j_squared_eq_neg_one.le
  · exact div_le_div_of_nonneg_right ((hn f true).2.2 i).2 j_squared_eq_neg_one.le
  · have key : log_house M + log_house (y f) + 2 * g * (ν + 2 * r) ≤ N * discr_log_bound_height_bound_monomial_system F + ν' + 2 * g * (ν + 2 * r) := by
      linarith [(hyc f).1]
    calc log_house M / J + log_house (y f) / J + 2 * (g : ℕ) * ((ν + 2 * r) / J)
        = (log_house M + log_house (y f) + 2 * g * (ν + 2 * r)) / J := by ring
      _ ≤ γ := div_le_div_of_nonneg_right key j_squared_eq_neg_one.le
  obtain ⟨f₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hΘ
  have h_nonneg_8 : 0 ≤ ν := (hlh _ 0).2.2.2.1.trans (hn f₀ true).2.1
  have h_sum_nonneg_4 : 0 ≤ ν' := (hlh _ 0).2.2.2.1.trans (hyc f₀).1
  have h_diag_bound : 0 ≤ γ := by
    have : 0 ≤ (N : ℝ) * discr_log_bound_height_bound_monomial_system F := mul_nonneg valuation_bound_submodule_2 (by linarith)
    exact div_nonneg (add_nonneg (add_nonneg this h_sum_nonneg_4) (mul_nonneg (by positivity)
      (by linarith))) j_squared_eq_neg_one.le
  have h_in_vanishing_ideal_2 : ((G (G (5 * g + 2) + 2) : ℕ) : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h_iterate_le_6.trans (hL.2 g)) (by linarith)).trans left_kernel_of_one_minus_eps
  have hU : negation_vector (Algebra.norm ℤ U) < _ := cross_integral (case_type_variables ζ φ) (case_type_two ι φ)
    (extended_set S z β (2 * g)) var_zero_case_type_variables (G (5 * g + 2) + 2) (by rw [card_sum_formula]; exact hsize)
    (growth_ball_containment_transcendence hS (by omega) (by rw [Fintype.card_prod, Fintype.card_bool]; omega))
    F (by omega) J γ x _ τ h_in_vanishing_ideal_2 hzero'
    (fun l => ⟨by rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne'], by rw [div_le_iff₀ j_squared_eq_neg_one]; exact hxs l⟩) h_diag_bound h_nonzero_conductor
  have hT : ((2 * g * ((g + 1) * G (5 * g + 2) + 4 * g * g) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast h_sq_bound_3.trans (hL.2 g)
  push_cast at hT
  refine real_inequality_g_O_lt_J (Nat.cast_nonneg g) (by exact_mod_cast hd) valuation_bound_submodule_2 hNX hD1 hr h_alg_map_nonzero hT
    (g₁ := ((G (5 * g + 2) + 2 : ℕ) : ℝ)) (γ := γ) (P := negation_vector (Algebra.norm ℤ U))
    (by exact_mod_cast (show 2 * g ≤ G (5 * g + 2) + 2 by omega)) j_squared_eq_neg_one
    (by rw [hγ, div_mul_cancel₀ _ j_squared_eq_neg_one.ne']) (by rw [add_mul, one_div_mul_eq_div] at hU; exact hU)
    add_order_eq_n

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
