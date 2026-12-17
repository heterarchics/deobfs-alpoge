import Proofs.height_defect_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame

open Module

namespace grid_point

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

lemma limit_bound_quadratic {X M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (h : ∀ η : ℝ, 0 < η → X ≤ M * (δ + η) ^ 2) : X ≤ 4 * M * δ ^ 2 := by
  rcases hδ.lt_or_eq with hδ | hδ
  · have := h δ hδ
    nlinarith
  · subst hδ
    by_contra hX
    push Not at hX
    have h_log_height_nonneg_4 : 0 < X := by nlinarith
    have h_cc_nonzero : 0 < min 1 (X / (M + 1)) := lt_min one_pos (div_pos h_log_height_nonneg_4 (by linarith))
    have eta_le_one_2 : min 1 (X / (M + 1)) ≤ 1 := min_le_left _ _
    have h_lift_solution : min 1 (X / (M + 1)) ≤ X / (M + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h_lift_solution
    have := h _ h_cc_nonzero
    nlinarith [mul_le_mul_of_nonneg_left eta_le_one_2 (mul_nonneg hM h_cc_nonzero.le)]

lemma basic_inequality_step {ρ r1 t g d d1 δ η : ℝ} (hρ : 0 < ρ) (height_of_finite_family_nonneg : 0 ≤ t) (height_eq_one_when_in_ring : t ≤ r1)
    (hr1 : r1 ≤ ρ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hB : ρ * g - t * d ≤ δ)
    (h1 : δ - η ≤ ρ * d1 - r1 * d) : r1 * g ≤ t * d1 + (δ + η) := by
  have h_coeff_eq_9 : 0 ≤ r1 := height_of_finite_family_nonneg.trans height_eq_one_when_in_ring
  have k : ρ * (r1 * g) ≤ ρ * (t * d1 + (δ + η)) := by
    nlinarith [mul_le_mul_of_nonneg_left hB h_coeff_eq_9, mul_le_mul_of_nonneg_left h1 height_of_finite_family_nonneg,
      mul_nonneg (by linarith : (0:ℝ) ≤ ρ - r1 + t) hδ,
      mul_nonneg (by linarith : (0:ℝ) ≤ ρ - t) hη]
  exact le_of_mul_le_mul_left k hρ

lemma extended_inequality_step {r1 r2 u g d1 d2 δ η : ℝ} (hr1 : 0 ≤ r1) (norm_inv_two_real_le_one : 0 < r2) (hu0 : 0 ≤ u)
    (hu1 : u ≤ r2) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hB : (r1 + r2) * (d1 + g) - (r1 + u) * (d1 + d2) ≤ δ)
    (h1 : δ - η ≤ (r1 + r2) * d1 - r1 * (d1 + d2)) : r2 * g ≤ u * d2 + (δ + η) := by
  have hρ : 0 < r1 + r2 := by linarith
  have k : (r1 + r2) * (r2 * g) ≤ (r1 + r2) * (u * d2 + (δ + η)) := by
    nlinarith [mul_le_mul_of_nonneg_left hB norm_inv_two_real_le_one.le,
      mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ r2 - u),
      mul_nonneg (by linarith : (0:ℝ) ≤ r1 + r2 - u) hδ,
      mul_nonneg (by linarith : (0:ℝ) ≤ r1 + u) hη]
  exact le_of_mul_le_mul_left k hρ

lemma core_conjunction {P P0 r1 r2 R C X d1 d2 taylor_expand_map E : ℝ} (hP0 : 0 < P0) (h_closed_ball_prop : P0 ≤ P) (hr1 : 1 ≤ r1)
    (norm_inv_two_real_le_one : 1 ≤ r2) (hR : r1 + r2 ≤ R) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (fiber_product_construction : r1 * r2 * X = (r1 + r2) * r2 * d1 + (r1 + r2) * r1 * d2 + taylor_expand_map)
    (h1 : P * d1 ≤ C * E) (h2 : P * d2 ≤ C * E) (h3 : P * taylor_expand_map ≤ E) :
    P0 * X ≤ (2 * R ^ 2 * C + 1) * E := by
  have r_nonneg : 0 ≤ R := by linarith
  have hCE : 0 ≤ C * E := mul_nonneg hC hE
  have h_sq_mul_nonneg : 0 ≤ R ^ 2 * (C * E) := mul_nonneg (sq_nonneg R) hCE
  rcases le_or_gt X 0 with hX | hX
  · nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hP0.le, hX⟩)]
  · have hP : 0 < P := hP0.trans_le h_closed_ball_prop
    have a1 : P0 * X ≤ P * X := mul_le_mul_of_nonneg_right h_closed_ball_prop hX.le
    have a2 : P * X ≤ P * (r1 * r2 * X) := by
      have h12 : 1 ≤ r1 * r2 := by nlinarith
      have : X ≤ r1 * r2 * X := by nlinarith
      exact mul_le_mul_of_nonneg_left this hP.le
    have a3 : P * (r1 * r2 * X) =
        (r1 + r2) * r2 * (P * d1) + (r1 + r2) * r1 * (P * d2) + P * taylor_expand_map := by
      rw [fiber_product_construction]; ring
    have exponential_size_bound : (r1 + r2) * r2 ≤ R ^ 2 := by nlinarith
    have product_le_exponential : (r1 + r2) * r1 ≤ R ^ 2 := by nlinarith
    have c1 : (r1 + r2) * r2 * (P * d1) ≤ R ^ 2 * (C * E) :=
      (mul_le_mul_of_nonneg_left h1 (by nlinarith)).trans (mul_le_mul_of_nonneg_right exponential_size_bound hCE)
    have c2 : (r1 + r2) * r1 * (P * d2) ≤ R ^ 2 * (C * E) :=
      (mul_le_mul_of_nonneg_left h2 (by nlinarith)).trans (mul_le_mul_of_nonneg_right product_le_exponential hCE)
    nlinarith

lemma finrank_monotone (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) :
    (finrank K A : ℝ) ≤ finrank K B := by
  have := hf
  exact_mod_cast Submodule.finrank_mono h

lemma index_nonneg (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) : 0 ≤ rank_in_subset A B := by
  unfold rank_in_subset; linarith [finrank_monotone hf h]

lemma volume_monotone (hf : Module.Finite K W) {A B C : Submodule K W} (h : B ≤ C) :
    rank_in_subset A B ≤ rank_in_subset A C := by
  unfold rank_in_subset; linarith [finrank_monotone hf h]

lemma index_additive_index_inequality_bounds (A B C : Submodule K W) : rank_in_subset A C = rank_in_subset A B + rank_in_subset B C := by
  unfold rank_in_subset; ring

lemma index_integer_valued (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) :
    ∃ n : ℕ, rank_in_subset A B = n ∧ (n = 0 → A = B) := by
  have := hf
  have hm : finrank K A ≤ finrank K B := Submodule.finrank_mono h
  refine ⟨finrank K B - finrank K A, ?_, fun h0 => Submodule.eq_of_le_of_finrank_eq h (by omega)⟩
  unfold rank_in_subset; push_cast [hm]; ring

lemma weighted_index_additive (Z : height_data_structure_scheme_height_bounds K W N) (s : ℝ) (A B C : Submodule K W) :
    sup_value Z s A C = sup_value Z s A B + sup_value Z s B C := by
  simp only [sup_value, map_sub]; ring

lemma bilinear_expansion_index_inequality_bounds {Z : height_data_structure_scheme_height_bounds K W N} (morphism_evaluation_at_points : Z.entropy_admissibility) (a b : ℚ) (x y : N) :
    Z.B (a • x - b • y) (a • x - b • y) =
      (a : ℝ) ^ 2 * Z.B x x - 2 * a * b * Z.B x y + (b : ℝ) ^ 2 * Z.B y y := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
  rw [morphism_evaluation_at_points.symm y x]; ring

lemma cross_term_identity (Z : height_data_structure_scheme_height_bounds K W N) (A B C : Submodule K W) (s : ℝ) (a b : ℚ) :
    Z.B Z.H (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) +
      s * Z.B Z.f (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) =
      a * sup_value Z s A B - b * sup_value Z s B C := by
  simp only [sup_value, map_sub, map_smul, Rat.smul_def]; ring

lemma index_product_identity {Z : height_data_structure_scheme_height_bounds K W N} (morphism_evaluation_at_points : Z.entropy_admissibility) (A B C : Submodule K W) (a b : ℚ)
    (ha : (a : ℝ) = rank_in_subset B C) (hb : (b : ℝ) = rank_in_subset A B) :
    rank_in_subset A B * rank_in_subset B C * affine_ratio_map Z A C = (rank_in_subset A B + rank_in_subset B C) * rank_in_subset B C * affine_ratio_map Z A B +
      (rank_in_subset A B + rank_in_subset B C) * rank_in_subset A B * affine_ratio_map Z B C +
      Z.B (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B))
        (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) := by
  rw [bilinear_expansion_index_inequality_bounds morphism_evaluation_at_points, ha, hb]
  have hc : Z.c C - Z.c A = (Z.c B - Z.c A) + (Z.c C - Z.c B) := by abel
  have hr : rank_in_subset A C = rank_in_subset A B + rank_in_subset B C := index_additive_index_inequality_bounds A B C
  simp only [affine_ratio_map, hc, hr, map_add, LinearMap.add_apply]
  rw [morphism_evaluation_at_points.symm (Z.c C - Z.c B) (Z.c B - Z.c A)]
  ring


lemma hermitian_bound_base (Z : height_data_structure_scheme_height_bounds K W N) (morphism_evaluation_at_points : Z.entropy_admissibility) {s : ℝ} (hs : 0 ≤ s) {A A' : Submodule K W}
    (exp_cancel : A ≤ A') (cubic_diophantine_bound_for_helper_fn : ∀ A'', A ≤ A'' → A'' ≤ A' →
      rank_in_subset A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ rank_in_subset A A'' * Z.B Z.f (Z.c A' - Z.c A)) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * affine_ratio_map Z A A' ≤ 0 := by
  have hb := morphism_evaluation_at_points.monotone_cond A A' exp_cancel cubic_diophantine_bound_for_helper_fn
  have hd : affine_ratio_map Z A A' ≤ 0 := by unfold affine_ratio_map; linarith
  have hP0 : 0 ≤ Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H := by nlinarith [morphism_evaluation_at_points.q_cross_term.1, morphism_evaluation_at_points.q_cross_term.2]
  nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hP0, hd⟩)]

lemma borel_step (Z : height_data_structure_scheme_height_bounds K W N) (morphism_evaluation_at_points : Z.entropy_admissibility) (he : 0 < Z.B Z.f Z.H)
    (hidx : ∀ s : ℝ, 0 ≤ s → ∀ D, (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤
      (Z.B Z.H D + s * Z.B Z.f D) ^ 2)
    (r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (ih : ∀ s δ : ℝ, 0 ≤ s → 0 ≤ δ → ∀ A A', A ≤ A' → rank_in_subset A A' ≤ (r : ℝ) →
      (∀ A'', A ≤ A'' → A'' ≤ A' → rank_in_subset A A' * sup_value Z s A A'' ≤ rank_in_subset A A'' * sup_value Z s A A' + δ) →
      (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * affine_ratio_map Z A A' ≤ C * δ ^ 2)
    (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ δ) (A A' : Submodule K W) (exp_cancel : A ≤ A')
    (hr : rank_in_subset A A' ≤ ((r + 1 : ℕ) : ℝ))
    (hyp : ∀ A'', A ≤ A'' → A'' ≤ A' → rank_in_subset A A' * sup_value Z s A A'' ≤ rank_in_subset A A'' * sup_value Z s A A' + δ) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * affine_ratio_map Z A A' ≤
      4 * (2 * ((r : ℝ) + 1) ^ 2 * C + 1) * δ ^ 2 := by
  have hf := morphism_evaluation_at_points.fin
  push_cast at hr
  have hM : 0 ≤ 2 * ((r : ℝ) + 1) ^ 2 * C + 1 := by
    linarith [mul_nonneg (sq_nonneg ((r : ℝ) + 1)) hC]
  have h_delta_bound_3 : 0 ≤ rank_in_subset A A' := index_nonneg hf exp_cancel
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ A'', A ≤ A'' → A'' ≤ A' →
      rank_in_subset A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ rank_in_subset A A'' * Z.B Z.f (Z.c A' - Z.c A)
  · have := hermitian_bound_base Z morphism_evaluation_at_points hs exp_cancel cubic_diophantine_bound_for_helper_fn
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hM) (sq_nonneg δ)]
  push Not at cubic_diophantine_bound_for_helper_fn
  obtain ⟨e_two_arg_function, spectrum_bound, h_spect, h_result_10⟩ := cubic_diophantine_bound_for_helper_fn
  obtain ⟨e1, he1⟩ : ∃ e1 : Submodule K W → ℝ, ∀ B, e1 B =
      rank_in_subset A A' * Z.B Z.f (Z.c B - Z.c A) - rank_in_subset A B * Z.B Z.f (Z.c A' - Z.c A) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ → Submodule K W → ℝ, ∀ t B, x t B =
      rank_in_subset A A' * sup_value Z t A B - rank_in_subset A B * sup_value Z t A A' := ⟨_, fun _ _ => rfl⟩
  have h_linear_map_2 : ∀ t B, x t B = x 0 B + t * e1 B := by
    intro t B; rw [hx, hx, he1]; simp only [sup_value]; ring
  have h_e_le_e_pow_10 : 0 < e1 e_two_arg_function := by rw [he1]; linarith
  obtain ⟨C0, valuation_compat_4⟩ := morphism_evaluation_at_points.bound
  obtain ⟨computable_function_closure_3, closure_nonneg, h_aeval_eq_6⟩ : ∃ computable_function_closure_3 : ℝ, 0 ≤ computable_function_closure_3 ∧ ∀ B, A ≤ B → B ≤ A' → e1 B ≤ computable_function_closure_3 := by
    refine ⟨max (rank_in_subset A A' * (C0 - Z.B Z.f (Z.c A)) + rank_in_subset A A' * |Z.B Z.f (Z.c A' - Z.c A)|) 0,
      le_max_right _ _, fun B h1 h2 => ?_⟩
    refine le_trans ?_ (le_max_left _ _)
    have hsub : Z.B Z.f (Z.c B - Z.c A) = Z.B Z.f (Z.c B) - Z.B Z.f (Z.c A) := map_sub _ _ _
    have hr0 := index_nonneg hf h1
    have hr1 : rank_in_subset A B ≤ rank_in_subset A A' := volume_monotone hf h2
    rw [he1, hsub]
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right (valuation_compat_4 B) (Z.B Z.f (Z.c A))) h_delta_bound_3,
      mul_le_mul_of_nonneg_left (neg_abs_le (Z.B Z.f (Z.c A' - Z.c A))) hr0,
      mul_le_mul_of_nonneg_right hr1 (abs_nonneg (Z.B Z.f (Z.c A' - Z.c A)))]
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, ∀ t, t ∈ S ↔ s ≤ t ∧ ∀ B, A ≤ B → B ≤ A' → x t B ≤ δ :=
    ⟨{t | s ≤ t ∧ ∀ B, A ≤ B → B ≤ A' → x t B ≤ δ}, fun _ => Iff.rfl⟩
  have hsS : s ∈ S := (hS s).2 ⟨le_rfl, fun B h1 h2 => by rw [hx]; linarith [hyp B h1 h2]⟩
  have hbdd : BddAbove S := by
    refine ⟨(δ - x 0 e_two_arg_function) / e1 e_two_arg_function, fun t ht => ?_⟩
    have := ((hS t).1 ht).2 e_two_arg_function spectrum_bound h_spect
    rw [h_linear_map_2 t e_two_arg_function] at this
    rw [le_div_iff₀ h_e_le_e_pow_10]; linarith
  have hs1 : s ≤ sSup S := le_csSup hbdd hsS
  have h_x_ssup_le_delta : ∀ B, A ≤ B → B ≤ A' → x (sSup S) B ≤ δ := by
    intro B h1 h2
    rcases le_or_gt (e1 B) 0 with hb | hb
    · have := ((hS s).1 hsS).2 B h1 h2
      rw [h_linear_map_2 s B] at this; rw [h_linear_map_2 (sSup S) B]
      linarith [mul_le_mul_of_nonpos_right hs1 hb]
    · have : sSup S ≤ (δ - x 0 B) / e1 B := by
        refine csSup_le ⟨s, hsS⟩ fun t ht => ?_
        have := ((hS t).1 ht).2 B h1 h2
        rw [h_linear_map_2 t B] at this
        rw [le_div_iff₀ hb]; linarith
      rw [le_div_iff₀ hb] at this; rw [h_linear_map_2 (sSup S) B]; linarith
  have h_s1_ne_zero : 0 ≤ sSup S := hs.trans hs1
  refine limit_bound_quadratic hM hδ fun η hη => ?_
  have ht : 0 < η / (computable_function_closure_3 + 1) := div_pos hη (by linarith)
  have h_trdeg_bound : η / (computable_function_closure_3 + 1) * computable_function_closure_3 ≤ η := by
    have : η / (computable_function_closure_3 + 1) * (computable_function_closure_3 + 1) = η := div_mul_cancel₀ _ (by linarith)
    linarith
  have hnot : sSup S + η / (computable_function_closure_3 + 1) ∉ S := fun h => by
    have := le_csSup hbdd h; linarith
  rw [hS] at hnot
  push Not at hnot
  obtain ⟨B, hB1, etale_lifting_3, hb_ne_zero⟩ := hnot (by linarith)
  have hlo : δ - η ≤ x (sSup S) B := by
    rw [h_linear_map_2 (sSup S) B]; rw [h_linear_map_2 _ B] at hb_ne_zero
    linarith [mul_le_mul_of_nonneg_left (h_aeval_eq_6 B hB1 etale_lifting_3) ht.le]
  have hhi : x (sSup S) B ≤ δ := h_x_ssup_le_delta B hB1 etale_lifting_3
  obtain ⟨n1, hn1, omega_independence⟩ := index_integer_valued hf hB1
  obtain ⟨shift_two_2, hn2, integer_valued_bound⟩ := index_integer_valued hf etale_lifting_3
  have hr1 : 1 ≤ rank_in_subset A B := by
    rcases Nat.eq_zero_or_pos n1 with h0 | h0
    · exfalso
      have hAB := omega_independence h0
      subst hAB
      rw [hx] at hb_ne_zero
      simp [sup_value, rank_in_subset] at hb_ne_zero
      linarith
    · rw [hn1]; exact_mod_cast h0
  have norm_inv_two_real_le_one : 1 ≤ rank_in_subset B A' := by
    rcases Nat.eq_zero_or_pos shift_two_2 with h0 | h0
    · exfalso
      have hAB := integer_valued_bound h0
      subst hAB
      rw [hx, sub_self] at hb_ne_zero
      linarith
    · rw [hn2]; exact_mod_cast h0
  have hsplit : rank_in_subset A A' = rank_in_subset A B + rank_in_subset B A' := index_additive_index_inequality_bounds A B A'
  have digit_weight_additivity : sup_value Z (sSup S) A A' = sup_value Z (sSup S) A B + sup_value Z (sSup S) B A' :=
    weighted_index_additive Z _ A B A'
  have h_log_ratio := hlo
  rw [hx, hsplit, digit_weight_additivity] at h_log_ratio
  have log_ratio_bound_snd := hhi
  rw [hx, hsplit, digit_weight_additivity] at log_ratio_bound_snd
  have ih1 := ih (sSup S) (δ + η) h_s1_ne_zero (by linarith) A B hB1 (by linarith)
    (fun B' h1 h2 => by
      have := h_x_ssup_le_delta B' h1 (h2.trans etale_lifting_3)
      rw [hx] at this
      have hl := hlo
      rw [hx] at hl
      exact basic_inequality_step (by linarith) (index_nonneg hf h1) (volume_monotone hf h2) (by linarith) hδ hη.le
        this hl)
  have ih2 := ih (sSup S) (δ + η) h_s1_ne_zero (by linarith) B A' etale_lifting_3 (by linarith)
    (fun B' h1 h2 => by
      have := h_x_ssup_le_delta B' (hB1.trans h1) h2
      rw [hx, hsplit, digit_weight_additivity, weighted_index_additive Z _ A B B', index_additive_index_inequality_bounds A B B'] at this
      have hu1 : rank_in_subset B B' ≤ rank_in_subset B A' := volume_monotone hf h2
      exact extended_inequality_step (by linarith) (by linarith) (index_nonneg hf h1) hu1 hδ hη.le this h_log_ratio)
  have ha : ((shift_two_2 : ℚ) : ℝ) = rank_in_subset B A' := by rw [hn2]; push_cast; rfl
  have hb : ((n1 : ℚ) : ℝ) = rank_in_subset A B := by rw [hn1]; push_cast; rfl
  have fiber_product_construction := index_product_identity morphism_evaluation_at_points A B A' (shift_two_2 : ℚ) (n1 : ℚ) ha hb
  have hxi := hidx (sSup S) h_s1_ne_zero ((shift_two_2 : ℚ) • (Z.c B - Z.c A) - (n1 : ℚ) • (Z.c A' - Z.c B))
  rw [cross_term_identity Z A B A' (sSup S) (shift_two_2 : ℚ) (n1 : ℚ), ha, hb] at hxi
  have hsq : (rank_in_subset B A' * sup_value Z (sSup S) A B - rank_in_subset A B * sup_value Z (sSup S) B A') ^ 2 ≤ (δ + η) ^ 2 := by
    apply sq_le_sq' <;> linarith
  refine core_conjunction (P := Z.B Z.H Z.H + 2 * sSup S * Z.B Z.f Z.H)
    (by linarith [morphism_evaluation_at_points.q_cross_term.1, mul_nonneg hs he.le])
    (by linarith [mul_le_mul_of_nonneg_right hs1 he.le]) hr1 norm_inv_two_real_le_one (by linarith) hC (sq_nonneg _)
    ?_ ih1 ih2 (hxi.trans hsq)
  exact fiber_product_construction

end grid_point

theorem grid_point : implication_axioms_to_approximation := by
  intro hI K W N _ _ _ _ _ Z morphism_evaluation_at_points
  obtain ⟨he, hidx, -, -⟩ := hI K W N Z morphism_evaluation_at_points
  intro r
  induction r with
  | zero =>
    refine ⟨0, le_refl _, fun s δ hs hδ A A' exp_cancel hr _ => ?_⟩
    have hr0 : rank_in_subset A A' = 0 :=
      le_antisymm (by exact_mod_cast hr) (grid_point.index_nonneg morphism_evaluation_at_points.fin exp_cancel)
    have := grid_point.hermitian_bound_base Z morphism_evaluation_at_points hs exp_cancel (fun B h1 h2 => by
      have hB : rank_in_subset A B = 0 :=
        le_antisymm (hr0 ▸ grid_point.volume_monotone morphism_evaluation_at_points.fin h2) (grid_point.index_nonneg morphism_evaluation_at_points.fin h1)
      rw [hr0, hB]; simp)
    simpa using this
  | succ r ih =>
    obtain ⟨C, hC, cramer_rule_det⟩ := ih
    refine ⟨4 * (2 * ((r : ℝ) + 1) ^ 2 * C + 1), ?_, fun s δ hs hδ A A' exp_cancel hr hyp =>
      grid_point.borel_step Z morphism_evaluation_at_points he hidx r C hC cramer_rule_det s δ hs hδ A A' exp_cancel hr hyp⟩
    nlinarith [mul_nonneg (sq_nonneg ((r : ℝ) + 1)) hC]

end bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame
