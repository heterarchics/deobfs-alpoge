import Proofs.integral_trace_approximation
import Proofs.house_approximation_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module bounded_height_framework.algebraic_number_theory_minkowski.house_approximation_bounds

variable {F : Type} [Field F] [NumberField F]

private lemma integral_dependence_with_house_bound {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G)
    (hb : bounded_dual_basis_condition b G) (a : 𝓞 F) (ha : a ≠ 0) (D g : ℕ) (hg : 1 ≤ g) (t : Fin (D + 1) → 𝓞 F)
    (ite_choice : ℕ → Fin (D + 1) → Bool) (M : ℕ → 𝓞 F) (omega1_relation : ∀ k, M k ≠ 0) (hdvd : ∀ k, a ∣ M k)
    (matrix_product_formula : ∀ k, k < 2 ^ D → M k = (∏ j ∈ Finset.univ.filter (fun j => ite_choice k j = true), t j) *
      (g : 𝓞 F) ^ (Finset.univ.filter (fun j => ¬ ite_choice k j = true)).card)
    (R X : ℝ) (h_ratio_in_oval : ∀ k (w : InfinitePlace F), w (M k : F) ≤ R * w (M (k + 1) : F))
    (first_map_eq : ∀ w : InfinitePlace F, 1 ≤ w (M 0 : F))
    (hlast : ∀ w : InfinitePlace F,
      2 * finrank ℚ F * G * w (M (2 ^ D - 1) : F) ≤ X * w (a : F)) (x : 𝓞 F) :
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (D + 1)) → ℤ) (x₁ : 𝓞 F),
      a * x = ∑ i, tensor_table_evaluate t (c i) * b i + a * x₁ ∧ house (x₁ : F) ≤ X ∧
      ∀ i J, |(c i J : ℝ)| ≤ 2 ^ D * ((4 * finrank ℚ F * max (house ((a * x : 𝓞 F) : F))
        (2 * finrank ℚ F * G * R) + 1) * (g : ℝ) ^ (D + 1)) := by
  classical
  have h_alg_indep_apply : 0 ≤ house ((a * x : 𝓞 F) : F) := house_nonneg _
  have hy : ∀ w : InfinitePlace F,
      w ((a * x : 𝓞 F) : F) ≤ house ((a * x : 𝓞 F) : F) * w (M 0 : F) := by
    intro w
    have h1 := first_map_eq w
    have h3 := infinitePlace_le_house w ((a * x : 𝓞 F) : F)
    nlinarith
  obtain ⟨n, ρ, norm_yt_bound, hρ, hn⟩ :=
    bounded_coefficient_decomposition_house_approximation_bounds hG hb M omega1_relation R _ h_ratio_in_oval (a * x) hy (2 ^ D - 1)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at norm_yt_bound
  have h_a_dvd_rho : a ∣ ρ := by
    have : ρ = a * x - ∑ k ∈ Finset.range (2 ^ D), M k * ∑ i, (n k i : 𝓞 F) * b i := by
      rw [norm_yt_bound]; ring
    rw [this]
    exact dvd_sub (dvd_mul_right a x) (Finset.dvd_sum fun k _ => (hdvd k).mul_right _)
  obtain ⟨x₁, hx₁⟩ := h_a_dvd_rho
  refine ⟨fun i J => ∑ k ∈ Finset.range (2 ^ D),
    if J = Finset.univ.filter (fun j => ite_choice k j = true) then
      n k i * (g : ℤ) ^ (Finset.univ.filter (fun j => ¬ ite_choice k j = true)).card else 0,
    x₁, ?_, ?_, fun i J => ?_⟩
  · have complex_sign_to_zmod2 : ∀ i, tensor_table_evaluate t (fun J => ∑ k ∈ Finset.range (2 ^ D),
        if J = Finset.univ.filter (fun j => ite_choice k j = true) then
          n k i * (g : ℤ) ^ (Finset.univ.filter (fun j => ¬ ite_choice k j = true)).card else 0) =
        ∑ k ∈ Finset.range (2 ^ D), (n k i : 𝓞 F) * M k := by
      intro i
      simp only [tensor_table_evaluate, subset_product_x, Finset.empty_subset, ite_true, Finset.sdiff_empty]
      push_cast
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [matrix_product_formula k (Finset.mem_range.mp hk)]
      ring
    simp_rw [complex_sign_to_zmod2]
    rw [← hx₁]
    nth_rw 1 [norm_yt_bound]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  · apply house_bound_from_places
    intro w
    have hwa : 0 < w (a : F) := by
      rw [InfinitePlace.pos_iff]; exact_mod_cast ha
    have h1 := hρ w
    have h2 := hlast w
    have h_aeval_zero_11 : w (ρ : F) = w (a : F) * w (x₁ : F) := by
      rw [hx₁]; push_cast; exact map_mul w _ _
    rw [h_aeval_zero_11] at h1
    exact le_of_mul_le_mul_left (by nlinarith) hwa
  · have hcard : ∀ k, (Finset.univ.filter (fun j : Fin (D + 1) => ¬ ite_choice k j = true)).card ≤ D + 1 :=
      fun k => (Finset.card_filter_le _ _).trans (by simp)
    have hg0 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ Finset.range (2 ^ D), (4 * finrank ℚ F * max (house ((a * x : 𝓞 F) : F))
          (2 * finrank ℚ F * G * R) + 1) * (g : ℝ) ^ (D + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · rw [abs_mul, abs_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ g) _)]
            have h1 := pow_le_pow_right₀ hg0 (hcard k)
            have h3 := hn k i
            have : 0 ≤ (g : ℝ) ^ (Finset.univ.filter (fun j => ¬ ite_choice k j = true)).card := by
              positivity
            calc _ ≤ (4 * finrank ℚ F * max (house ((a * x : 𝓞 F) : F))
                  (2 * finrank ℚ F * G * R) + 1) *
                  (g : ℝ) ^ (Finset.univ.filter (fun j => ¬ ite_choice k j = true)).card := by gcongr
              _ ≤ _ := by gcongr
          · simp only [abs_zero]
            have : 0 ≤ 4 * (finrank ℚ F : ℝ) * max (house ((a * x : 𝓞 F) : F))
                (2 * finrank ℚ F * G * R) + 1 := by
              have := le_max_left (house ((a * x : 𝓞 F) : F)) (2 * finrank ℚ F * G * R)
              positivity
            positivity
      _ = _ := by simp

private lemma quantity_identities (G A : ℝ) (hG : 1 ≤ G)
    (hsize : log_three_times_bound_plus_house F + Real.log (2 * G) ≤ A) :
    (1 : ℝ) ≤ finrank ℚ F ∧ 2 * (finrank ℚ F : ℝ) ^ 2 ≤ approximation_constant F ∧
      6 * approximation_constant F * G ≤ Real.exp A ∧ 0 ≤ A := by
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have log_disc_le_degree_const : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    unfold normalized_log_discriminant_algebraic_number_theory_minkowski
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have := NumberField.discr_ne_zero F
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs this
  have h_mu_prop : 2 * (finrank ℚ F : ℝ) ^ 2 ≤ approximation_constant F := by
    rw [approximation_constant]
    have := Real.one_le_exp_iff.mpr log_disc_le_degree_const
    nlinarith [sq_nonneg (finrank ℚ F : ℝ)]
  have d_pow_ineq : 2 ≤ approximation_constant F := by nlinarith
  have h_approx_bound_12 : 6 * approximation_constant F * G ≤ Real.exp A := by
    have h1 : Real.log (3 * approximation_constant F) + Real.log (2 * G) ≤ A := by
      have : Real.log (3 * approximation_constant F) ≤ log_three_times_bound_plus_house F := by
        rw [log_three_times_bound_plus_house]; linarith
      linarith
    rw [← Real.log_mul (by positivity) (by positivity)] at h1
    have := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by positivity)] at this
    linarith
  refine ⟨moller_column_decomposition, h_mu_prop, h_approx_bound_12, Real.one_le_exp_iff.mp (by nlinarith)⟩

private lemma combined_polynomial_inequalities (d G μ e H g : ℝ) (D : ℕ) (hd : 1 ≤ d) (hG : 1 ≤ G)
    (hμ : 2 * d ^ 2 ≤ μ) (he : 6 * μ * G ≤ e) (hD : 2 ≤ D) (hg : g ≤ μ * e + 1) (hg1 : 1 ≤ g)
    (hH : 0 ≤ H) :
    2 * d * G * (4 * (μ * e)) ^ (D + 1) ≤ e ^ (10 * D) ∧
      2 ^ D * ((4 * d * max H (2 * d * G * (4 ^ (D + 1) * e)) + 1) * g ^ (D + 1)) ≤
        e ^ (10 * D) * (1 + H) := by
  have d_pow_ineq : 2 ≤ μ := by nlinarith
  have he1 : 1 ≤ e := by nlinarith
  have e_ge_four : 4 ≤ e := by nlinarith
  have z_sub_x_ne_zero : 4 * (μ * e) ≤ e ^ 2 := by nlinarith
  have d_hyp : 2 * d * G ≤ e := by nlinarith
  constructor
  · calc 2 * d * G * (4 * (μ * e)) ^ (D + 1) ≤ e * (e ^ 2) ^ (D + 1) := by gcongr
      _ = e ^ (2 * D + 3) := by ring
      _ ≤ e ^ (10 * D) := pow_le_pow_right₀ he1 (by omega)
  · set R := (4 : ℝ) ^ (D + 1) * e with h_rho_def
    have q_lam_sq_nonneg : (1 : ℝ) ≤ 4 ^ (D + 1) := one_le_pow₀ (by norm_num)
    have hR1 : 1 ≤ R := by nlinarith
    have hc0 : 1 ≤ 2 * d * G * R := by
      have : 1 ≤ 2 * d * G := by nlinarith
      nlinarith
    have hmax : 4 * d * max H (2 * d * G * R) + 1 ≤ (4 * d * (2 * d * G * R) + 1) * (1 + H) := by
      rcases le_total H (2 * d * G * R) with h | h
      · have hp : 0 ≤ 4 * d * (2 * d * G * R) := by positivity
        rw [max_eq_right h]; nlinarith [mul_nonneg hp hH]
      · have hp : 0 ≤ 4 * d * H := by positivity
        rw [max_eq_left h]; nlinarith [mul_le_mul_of_nonneg_left hc0 hp]
    have h4 : 4 * d * (2 * d * G * R) + 1 ≤ e ^ (D + 3) := by
      have h_derived_series_le : (4 : ℝ) ^ (D + 1) ≤ e ^ (D + 1) := pow_le_pow_left₀ (by norm_num) e_ge_four _
      have eval_sum_result : 10 * d ^ 2 * G ≤ e := by nlinarith
      have modular_difference_expression_derivative : (1 : ℝ) ≤ d ^ 2 := one_le_pow₀ hd
      have h1 : 1 ≤ 2 * d ^ 2 * G * 4 ^ (D + 1) * e := by
        have : 1 ≤ 2 * d ^ 2 * G := by nlinarith
        have : 1 ≤ 2 * d ^ 2 * G * 4 ^ (D + 1) := by nlinarith
        nlinarith
      calc 4 * d * (2 * d * G * R) + 1 = 8 * d ^ 2 * G * 4 ^ (D + 1) * e + 1 := by
            rw [h_rho_def]; ring
        _ ≤ 10 * d ^ 2 * G * 4 ^ (D + 1) * e := by nlinarith
        _ ≤ e * e ^ (D + 1) * e := by gcongr
        _ = e ^ (D + 3) := by ring
    have h2_applied : (2 : ℝ) ^ D ≤ e ^ D := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h_witt_in_filter : g ≤ e ^ 2 := by nlinarith
    calc (2 : ℝ) ^ D * ((4 * d * max H (2 * d * G * R) + 1) * g ^ (D + 1))
        ≤ e ^ D * ((e ^ (D + 3) * (1 + H)) * (e ^ 2) ^ (D + 1)) := by
          gcongr
          exact hmax.trans (by gcongr)
      _ = e ^ (4 * D + 5) * (1 + H) := by ring
      _ ≤ e ^ (10 * D) * (1 + H) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ he1 (by omega)) (by linarith)

omit [NumberField F] in
private lemma sequence_size_and_valuation_bounds (a : 𝓞 F) (M : ℕ → 𝓞 F) (D : ℕ) (E A : ℝ) (hE : 1 ≤ E)
    (lam : InfinitePlace F → ℝ) (is_homogeneous_2 : ∀ w, lam w = A - Real.log (w (a : F)))
    (hpos : ∀ w : InfinitePlace F, 0 < w (a : F)) (h_lam_nonneg : ∀ w, 0 ≤ lam w)
    (h_lam_bound_2 : ∀ w, lam w / 2 ^ D ≤ A) (cut : ℕ → ℕ) (h_k_g_snd : ∀ k, cut k = min k (2 ^ D - 1))
    (hMb : ∀ k (w : InfinitePlace F),
      E ^ (D + 1) * Real.exp (-(lam w * cut k / 2 ^ D)) ≤ w (M k : F) ∧
        w (M k : F) ≤ (4 * E) ^ (D + 1) * Real.exp (-(lam w * cut k / 2 ^ D))) :
    (∀ k (w : InfinitePlace F), w (M k : F) ≤ 4 ^ (D + 1) * Real.exp A * w (M (k + 1) : F)) ∧
      (∀ w : InfinitePlace F, 1 ≤ w (M 0 : F)) ∧
      ∀ w : InfinitePlace F, w (M (2 ^ D - 1) : F) ≤ (4 * E) ^ (D + 1) * w (a : F) := by
  have h2D : (0 : ℝ) < 2 ^ D := by positivity
  refine ⟨fun k w => ?_, fun w => ?_, fun w => ?_⟩
  · have hc : (cut (k + 1) : ℝ) ≤ cut k + 1 := by
      exact_mod_cast (show cut (k + 1) ≤ cut k + 1 by rw [h_k_g_snd, h_k_g_snd]; omega)
    have hl := h_lam_nonneg w
    have h1 := (hMb k w).2
    have h2 := (hMb (k + 1) w).1
    have h3 : E ^ (D + 1) * Real.exp (-(lam w * (cut k + 1) / 2 ^ D)) ≤
        E ^ (D + 1) * Real.exp (-(lam w * cut (k + 1) / 2 ^ D)) := by
      gcongr
    have h4 : Real.exp (-(lam w * cut k / 2 ^ D)) =
        Real.exp (lam w / 2 ^ D) * Real.exp (-(lam w * (cut k + 1) / 2 ^ D)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 : Real.exp (lam w / 2 ^ D) ≤ Real.exp A := Real.exp_le_exp.mpr (h_lam_bound_2 w)
    calc w (M k : F) ≤ (4 * E) ^ (D + 1) * Real.exp (-(lam w * cut k / 2 ^ D)) := h1
      _ = 4 ^ (D + 1) * Real.exp (lam w / 2 ^ D) *
          (E ^ (D + 1) * Real.exp (-(lam w * (cut k + 1) / 2 ^ D))) := by rw [h4, mul_pow]; ring
      _ ≤ 4 ^ (D + 1) * Real.exp A * w (M (k + 1) : F) := by gcongr; linarith
  · have h1 := (hMb 0 w).1
    have hc0 : cut 0 = 0 := by rw [h_k_g_snd]; simp
    rw [hc0] at h1
    simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one] at h1
    have h2 : 1 ≤ E ^ (D + 1) := one_le_pow₀ hE
    linarith
  · have hwa := hpos w
    have h2 := (hMb (2 ^ D - 1) w).2
    have hc : (cut (2 ^ D - 1) : ℝ) = 2 ^ D - 1 := by
      have h1 : cut (2 ^ D - 1) = 2 ^ D - 1 := by rw [h_k_g_snd]; simp
      rw [h1, Nat.cast_sub Nat.one_le_two_pow]
      push_cast; ring
    rw [hc] at h2
    have h3 : Real.exp (-(lam w * (2 ^ D - 1) / 2 ^ D)) ≤ w (a : F) := by
      have h4 : -(lam w * (2 ^ D - 1) / 2 ^ D) = (Real.log (w (a : F)) - A) + lam w / 2 ^ D := by
        rw [is_homogeneous_2]; field_simp; ring
      rw [h4, Real.exp_add, Real.exp_sub, Real.exp_log hwa]
      have h5 : Real.exp (lam w / 2 ^ D) ≤ Real.exp A := Real.exp_le_exp.mpr (h_lam_bound_2 w)
      rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos A)]
      gcongr
    calc w (M (2 ^ D - 1) : F)
        ≤ (4 * E) ^ (D + 1) * Real.exp (-(lam w * (2 ^ D - 1) / 2 ^ D)) := h2
      _ ≤ (4 * E) ^ (D + 1) * w (a : F) := by gcongr

theorem main_integral_dependence_result : relative_decomposition_statement := by
  intro F _ _ b G a A hG hb ha hA hsize
  classical
  obtain ⟨moller_column_decomposition, h_mu_prop, h_approx_bound_12, h_poly_coeff_nonneg⟩ := quantity_identities G A hG hsize
  have local_cont_diff_congruence : 2 ≤ scaled_convolution_partition_identity F := by unfold scaled_convolution_partition_identity; omega
  have h_finrank_pos : (finrank ℚ F : ℝ) ≤ 2 ^ scaled_convolution_partition_identity F := by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (finrank ℚ F)
    have h2 : 2 ^ Nat.clog 2 (finrank ℚ F) ≤ 2 ^ scaled_convolution_partition_identity F :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ 2)
    exact_mod_cast h1.trans h2
  obtain ⟨hpos, hsum⟩ := ideal_defect_bounded_by_n a ha A hA
  obtain ⟨lam, is_homogeneous_2⟩ : ∃ lam : InfinitePlace F → ℝ, lam = fun w => A - Real.log (w (a : F)) :=
    ⟨_, rfl⟩
  have h_lam_nonneg : ∀ w, 0 ≤ lam w := fun w => by rw [is_homogeneous_2]; exact (hpos w).2
  have hsum' : ∑ w : InfinitePlace F, (w.mult : ℝ) * lam w ≤ finrank ℚ F * A := by
    rw [is_homogeneous_2]; exact hsum
  have h2D : (0 : ℝ) < 2 ^ scaled_convolution_partition_identity F := by positivity
  have h_lam_bound_2 : ∀ w, lam w / 2 ^ scaled_convolution_partition_identity F ≤ A := by
    intro w
    have hm : (1 : ℝ) ≤ w.mult := by exact_mod_cast w.one_le_mult
    have := Finset.single_le_sum (f := fun w : InfinitePlace F => (w.mult : ℝ) * lam w)
      (fun w _ => mul_nonneg (Nat.cast_nonneg _) (h_lam_nonneg w)) (Finset.mem_univ w)
    rw [div_le_iff₀ h2D]
    nlinarith [h_lam_nonneg w]
  obtain ⟨z, hz⟩ := exists_common_top_time a ha A hA
  have h_bit_decode_eq : ∀ i : Fin (scaled_convolution_partition_identity F), ∃ u : 𝓞 F, ∀ w : InfinitePlace F,
      approximation_constant F * Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ scaled_convolution_partition_identity F) ≤ w (u : F) ∧
      w (u : F) ≤ 3 * approximation_constant F * Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ scaled_convolution_partition_identity F) := by
    intro i
    apply exists_u_from_weighted_sum
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) hsum'
    have hq : (2 : ℝ) ^ (i : ℕ) / 2 ^ scaled_convolution_partition_identity F ≤ 1 := by
      rw [div_le_one h2D]
      exact pow_le_pow_right₀ (by norm_num) i.2.le
    have := h_lam_nonneg w
    have hm : (0 : ℝ) ≤ w.mult := Nat.cast_nonneg _
    calc (w.mult : ℝ) * (lam w * 2 ^ (i : ℕ) / 2 ^ scaled_convolution_partition_identity F)
        = (w.mult : ℝ) * lam w * (2 ^ (i : ℕ) / 2 ^ scaled_convolution_partition_identity F) := by ring
      _ ≤ (w.mult : ℝ) * lam w * 1 := by gcongr
      _ = _ := by ring
  choose u hu using h_bit_decode_eq
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = approximation_constant F * Real.exp A := ⟨_, rfl⟩
  have fourier_parity : 1 ≤ E := by rw [hE]; nlinarith [Real.add_one_le_exp A]
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = ⌈E⌉₊ := ⟨_, rfl⟩
  have hg1 : E ≤ g := hg ▸ Nat.le_ceil E
  have hg2 : (g : ℝ) ≤ E + 1 := hg ▸ (Nat.ceil_lt_add_one (by linarith)).le
  obtain ⟨t, ht⟩ : ∃ t : Fin (scaled_convolution_partition_identity F + 1) → 𝓞 F, t = Fin.lastCases (a * z) u := ⟨_, rfl⟩
  obtain ⟨ite_choice, generic_point_eq⟩ : ∃ ite_choice : ℕ → Fin (scaled_convolution_partition_identity F + 1) → Bool,
      ite_choice = fun k => Fin.lastCases true (fun i => k.testBit i) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Fin (scaled_convolution_partition_identity F + 1) → 𝓞 F,
      f = fun k j => if ite_choice k j then t j else (g : 𝓞 F) := ⟨_, rfl⟩
  obtain ⟨cut, h_k_g_snd⟩ : ∃ cut : ℕ → ℕ, cut = fun k => min k (2 ^ scaled_convolution_partition_identity F - 1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → 𝓞 F, M = fun k => ∏ j, f (cut k) j := ⟨_, rfl⟩
  obtain ⟨scaled_card_term, hxw⟩ : ∃ scaled_card_term : InfinitePlace F → ℕ → Fin (scaled_convolution_partition_identity F + 1) → ℝ, scaled_card_term = fun w k =>
      Fin.lastCases 0
        (fun i => if k.testBit i then lam w * 2 ^ (i : ℕ) / 2 ^ scaled_convolution_partition_identity F else 0) := ⟨_, rfl⟩
  have hfac : ∀ k w j, E * Real.exp (-scaled_card_term w k j) ≤ w (f k j : F) ∧
      w (f k j : F) ≤ 4 * E * Real.exp (-scaled_card_term w k j) := by
    intro k w j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [hf, generic_point_eq, hxw, ht, Fin.lastCases_last, ite_true, neg_zero, Real.exp_zero, mul_one]
      obtain ⟨h1, h2⟩ := hz w
      rw [hE]
      constructor <;> nlinarith [Real.exp_pos A]
    · by_cases hb' : k.testBit i
      · simp only [hf, generic_point_eq, hxw, ht, Fin.lastCases_castSucc, hb', ite_true]
        obtain ⟨h1, h2⟩ := hu i w
        have hx : Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ scaled_convolution_partition_identity F) =
            Real.exp A * Real.exp (-(lam w * 2 ^ (i : ℕ) / 2 ^ scaled_convolution_partition_identity F)) := by
          rw [← Real.exp_add]; ring_nf
        rw [hx] at h1 h2
        have := Real.exp_pos (-(lam w * 2 ^ (i : ℕ) / 2 ^ scaled_convolution_partition_identity F))
        rw [hE]
        constructor <;> nlinarith [Real.exp_pos A]
      · simp only [hf, generic_point_eq, hxw, ht, Fin.lastCases_castSucc, hb', Bool.false_eq_true, ite_false,
          neg_zero, Real.exp_zero, mul_one]
        have hw : w (((g : 𝓞 F)) : F) = g := by
          rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]; simp
        rw [hw]
        constructor <;> linarith
  have h_scaled_card_sum : ∀ w k, k < 2 ^ scaled_convolution_partition_identity F → ∑ j, scaled_card_term w k j = lam w * k / 2 ^ scaled_convolution_partition_identity F := by
    intro w k hk
    rw [Fin.sum_univ_castSucc]
    simp only [hxw, Fin.lastCases_last, Fin.lastCases_castSucc, add_zero]
    have h' := congrArg (Nat.cast (R := ℝ)) (bit_decomposition_sum (scaled_convolution_partition_identity F) k hk)
    push_cast at h'
    rw [← h', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have cut_lt_bit_decode : ∀ k, cut k < 2 ^ scaled_convolution_partition_identity F := by
    intro k; rw [h_k_g_snd]; have : 0 < 2 ^ scaled_convolution_partition_identity F := by positivity
    simp only; omega
  have hMb : ∀ k (w : InfinitePlace F),
      E ^ (scaled_convolution_partition_identity F + 1) * Real.exp (-(lam w * cut k / 2 ^ scaled_convolution_partition_identity F)) ≤ w (M k : F) ∧
      w (M k : F) ≤ (4 * E) ^ (scaled_convolution_partition_identity F + 1) * Real.exp (-(lam w * cut k / 2 ^ scaled_convolution_partition_identity F)) := by
    intro k w
    have := product_valuation_exp_bound (f (cut k)) w E (scaled_card_term w (cut k)) (by linarith) (hfac (cut k) w)
    rw [h_scaled_card_sum w _ (cut_lt_bit_decode k)] at this
    rw [hM]
    exact this
  have omega1_relation : ∀ k, M k ≠ 0 := by
    intro k hk
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have h1 := (hMb k w).1
    rw [hk] at h1
    have : 0 < E ^ (scaled_convolution_partition_identity F + 1) * Real.exp (-(lam w * cut k / 2 ^ scaled_convolution_partition_identity F)) := by positivity
    simp at h1
    linarith
  obtain ⟨h_ratio_in_oval, first_map_eq, hlast⟩ := sequence_size_and_valuation_bounds a M (scaled_convolution_partition_identity F) E A fourier_parity lam
    (fun w => by rw [is_homogeneous_2]) (fun w => (hpos w).1) h_lam_nonneg h_lam_bound_2 cut (fun k => by rw [h_k_g_snd]) hMb
  have h_a_divides_mk : ∀ k, a ∣ M k := by
    intro k
    have h : f (cut k) (Fin.last (scaled_convolution_partition_identity F)) = a * z := by simp [hf, generic_point_eq, ht]
    rw [hM]
    exact (dvd_mul_right a z).trans (h ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  have matrix_product_formula : ∀ k, k < 2 ^ scaled_convolution_partition_identity F →
      M k = (∏ j ∈ Finset.univ.filter (fun j => ite_choice k j = true), t j) *
        (g : 𝓞 F) ^ (Finset.univ.filter (fun j => ¬ ite_choice k j = true)).card := by
    intro k hk
    have h_pair_elim : cut k = k := by rw [h_k_g_snd]; simp only; omega
    rw [hM]
    simp only [h_pair_elim, hf]
    rw [Finset.prod_ite, Finset.prod_const]
  have inv_g_succ_le_one : 1 ≤ g := by exact_mod_cast fourier_parity.trans hg1
  have hlast' : ∀ w : InfinitePlace F, 2 * finrank ℚ F * G * w (M (2 ^ scaled_convolution_partition_identity F - 1) : F) ≤
      2 * finrank ℚ F * G * (4 * E) ^ (scaled_convolution_partition_identity F + 1) * w (a : F) := by
    intro w
    have : (0 : ℝ) ≤ 2 * finrank ℚ F * G := by positivity
    calc 2 * finrank ℚ F * G * w (M (2 ^ scaled_convolution_partition_identity F - 1) : F)
        ≤ 2 * finrank ℚ F * G * ((4 * E) ^ (scaled_convolution_partition_identity F + 1) * w (a : F)) := by
          gcongr; exact hlast w
      _ = _ := by ring
  have h_sub_ne_zero : Real.exp (10 * scaled_convolution_partition_identity F * A) = Real.exp A ^ (10 * scaled_convolution_partition_identity F) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have approx_const_exp_bound : 3 * approximation_constant F ≤ Real.exp A := by nlinarith
  refine ⟨t, fun i => ?_, fun x => ?_⟩
  · apply house_bound_from_places
    intro w
    have h3 : Real.exp (3 * A) = Real.exp A ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have he1 : 1 ≤ Real.exp A := Real.one_le_exp_iff.mpr h_poly_coeff_nonneg
    have hee : Real.exp A * Real.exp A ≤ Real.exp A ^ 3 := by nlinarith
    rw [h3]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [ht, Fin.lastCases_last]
      have h1 := (hz w).2
      have : 3 * approximation_constant F * Real.exp A ≤ Real.exp A * Real.exp A := by
        gcongr
      linarith
    · simp only [ht, Fin.lastCases_castSucc]
      have h1 := (hu i w).2
      have hx : Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ scaled_convolution_partition_identity F) ≤ Real.exp A := by
        apply Real.exp_le_exp.mpr
        have := h_lam_nonneg w
        have : 0 ≤ lam w * 2 ^ (i : ℕ) / 2 ^ scaled_convolution_partition_identity F := by positivity
        linarith
      have : 3 * approximation_constant F * Real.exp (A - lam w * 2 ^ (i : ℕ) / 2 ^ scaled_convolution_partition_identity F) ≤
          Real.exp A * Real.exp A := by
        gcongr
      linarith
  obtain ⟨c, x₁, heq, hx₁, hc⟩ := integral_dependence_with_house_bound hG hb a ha (scaled_convolution_partition_identity F) g inv_g_succ_le_one t ite_choice M omega1_relation h_a_divides_mk
    matrix_product_formula _ _ h_ratio_in_oval first_map_eq hlast' x
  obtain ⟨nonlattice_tuple_shift, h_minkowski_growth⟩ := combined_polynomial_inequalities (finrank ℚ F) G (approximation_constant F) (Real.exp A)
    (house ((a * x : 𝓞 F) : F)) g (scaled_convolution_partition_identity F) moller_column_decomposition hG h_mu_prop h_approx_bound_12 local_cont_diff_congruence (by rw [← hE]; linarith)
    (by exact_mod_cast inv_g_succ_le_one) (house_nonneg _)
  refine ⟨c, x₁, heq, hx₁.trans ?_, fun i J => (hc i J).trans ?_⟩
  · rw [h_sub_ne_zero, hE]; exact nonlattice_tuple_shift
  · rw [h_sub_ne_zero]; exact h_minkowski_growth

end bounded_height_framework.algebraic_number_theory_minkowski
