import Proofs.relation_power_laws
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)

theorem inf_dist_to_finite_set_positive {P : Set ℂ} (hP : P.Finite) (hn : P.Nonempty) {s : ℂ} (hs : s ∉ P) : 0 < infDist s P :=
  (hP.isClosed.notMem_iff_infDist_pos hn).1 hs

theorem close_pair_from_inf_dist_bound {P : Set ℂ} (hP : P.Finite) (hn : P.Nonempty) {s t : ℂ} (hs : s ∉ P)
    (h : ‖s - t‖ ≤ infDist s P / 11) : close_to_complement P s t := by
  have h0 := inf_dist_to_finite_set_positive hP hn hs
  have h1 := infDist_le_infDist_add_dist (x := s) (y := t) (s := P)
  rw [dist_eq_norm] at h1
  refine ⟨hs, fun ht => ?_, ?_⟩
  · rw [infDist_zero_of_mem ht] at h1; linarith
  · rw [le_div_iff₀ (by norm_num), le_min_iff]
    constructor <;> linarith

theorem close_to_complement.symm {P : Set ℂ} (s t : ℂ) (h : close_to_complement P s t) : close_to_complement P t s :=
  ⟨h.2.1, h.1, by rw [norm_sub_rev, min_comm]; exact h.2.2⟩

theorem arsinh_gap_inequality (v w : ℝ) (h : v + √(1 + v ^ 2) / 11 ≤ w) : Real.arsinh v + 1 / 12 ≤ Real.arsinh w := by
  rw [← Real.sinh_le_sinh, Real.sinh_arsinh, Real.sinh_add, Real.sinh_arsinh, Real.cosh_arsinh]
  have h1 : v ≤ √(1 + v ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 := Real.one_le_cosh (1 / 12 : ℝ)
  have h3 := Real.cosh_add_sinh (1 / 12 : ℝ)
  have h4 : Real.exp (1 / 12) ≤ 12 / 11 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 12) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  have h5 := Real.sqrt_nonneg (1 + v ^ 2)
  nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 h2), mul_le_mul_of_nonneg_left h4 h5]

theorem arsinh_log_upper_bound (v w : ℝ) (hw : 0 ≤ w) (h : v ≤ 2 * w) : Real.arsinh v ≤ 2 * Real.log (2 + w) := by
  refine (Real.arsinh_le_arsinh.2 h).trans ?_
  have h1 : √(1 + (2 * w) ^ 2) ≤ 1 + 2 * w := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  rw [Real.arsinh, show 2 * Real.log (2 + w) = Real.log ((2 + w) ^ 2) by rw [Real.log_pow]; norm_num]
  exact Real.log_le_log (by positivity) (by nlinarith)

theorem finite_set_linear_traversal_holds : finite_set_linear_traversal := by
  intro P a u η L x k hP hn hu hη hp hx0 hxL hk
  let c : ℂ → ℂ := fun p => (p - a) * (starRingEnd ℂ) u
  have hc : ∀ (s : ℝ) p, ‖a + s * u - p‖ = ‖c p - s‖ := fun s p => by
    have h1 : u * (starRingEnd ℂ) u = 1 := by rw [mul_conj, normSq_eq_norm_sq, hu]; simp
    rw [show c p - s = (p - (a + s * u)) * (starRingEnd ℂ) u by simp only [c]; linear_combination (s : ℂ) * h1,
      norm_mul, Complex.norm_conj, hu, mul_one, norm_sub_rev]
  have ideal_restriction_norm_bound : ∀ s : ℝ, ∀ p ∈ P, η * √(1 + ((s - (c p).re) / η) ^ 2) ≤ ‖a + s * u - p‖ := fun s p hpP => by
    rw [hc, ← le_div_iff₀' hη]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 : η ^ 2 ≤ (c p).im ^ 2 := by rw [← sq_abs (c p).im]; gcongr; exact (hp p hpP).1
    rw [div_pow, div_pow, Complex.sq_norm, normSq_apply, le_div_iff₀ (by positivity), add_mul,
      div_mul_cancel₀ _ (by positivity)]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im]
    nlinarith
  have hnot : ∀ s : ℝ, a + s * u ∉ P := fun s hs => by
    have := ideal_restriction_norm_bound s _ hs
    rw [sub_self, norm_zero] at this
    exact absurd this (not_le.2 (by positivity))
  let Φ : ℝ → ℝ := fun s => ∑ p ∈ hP.toFinset, Real.arsinh ((s - (c p).re) / η)
  have key : ∀ j : ℕ, ∃ s : ℝ, 0 ≤ s ∧ s ≤ x ∧ relation_path_of_length (close_to_complement P) j a (a + s * u) ∧ (s = x ∨ Φ 0 + j / 12 ≤ Φ s) := by
    intro j
    induction j with
    | zero => exact ⟨0, le_rfl, hx0, relation_base_case_iff_equality.2 (by simp), Or.inr (by simp)⟩
    | succ j ih =>
      obtain ⟨s, s0, sum_x_coords, hs, hΦ⟩ := ih
      have cross_ratio_field := inf_dist_to_finite_set_positive hP hn (hnot s)
      obtain ⟨p, hpP, hR⟩ := hP.isCompact.exists_infDist_eq_dist hn (a + s * u)
      have base_result_concludes_main_package : ∀ s' : ℝ, s ≤ s' → s' ≤ s + infDist (a + s * u) P / 11 →
          relation_path_of_length (close_to_complement P) (j + 1) a (a + s' * u) := fun s' a1 a2 => by
        refine relation_path_successor_decomposition.2 ⟨_, hs, close_pair_from_inf_dist_bound hP hn (hnot s) ?_⟩
        rw [norm_sub_rev, show a + s' * u - (a + s * u) = ((s' - s : ℝ) : ℂ) * u by push_cast; ring, norm_mul, hu,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      by_cases hx : x ≤ s + infDist (a + s * u) P / 11
      · exact ⟨x, hx0, le_rfl, base_result_concludes_main_package x sum_x_coords hx, Or.inl rfl⟩
      refine ⟨_, by linarith, (not_le.1 hx).le, base_result_concludes_main_package _ (by linarith) le_rfl, Or.inr ?_⟩
      have h1 := hΦ.resolve_left fun e => hx (by linarith)
      have h2 := ideal_restriction_norm_bound s p hpP
      rw [← dist_eq_norm, ← hR] at h2
      generalize infDist (a + s * u) P = R at cross_ratio_field h2
      have h3 : Φ s + 1 / 12 ≤ Φ (s + R / 11) := by
        simp only [Φ]
        rw [← Finset.add_sum_erase _ _ (hP.mem_toFinset.2 hpP), ← Finset.add_sum_erase _ _ (hP.mem_toFinset.2 hpP),
          add_right_comm]
        refine add_le_add (arsinh_gap_inequality _ _ ?_) (Finset.sum_le_sum fun p' _ => Real.arsinh_le_arsinh.2 ?_)
        · rw [← le_div_iff₀' hη] at h2
          have : (s + R / 11 - (c p).re) / η = (s - (c p).re) / η + R / η / 11 := by ring
          linarith
        · gcongr; linarith
      push_cast
      linarith
  obtain ⟨s, s0, sum_x_coords, hs, hΦ⟩ := key k
  rcases hΦ with rfl | hΦ
  · exact hs
  exfalso
  have kronecker_delta_index : 0 ≤ L / η := div_nonneg (hx0.trans hxL) hη.le
  have integral_operator_analytic : 0 < Real.log (2 + L / η) := Real.log_pos (by linarith)
  have hasFDeriv_re_of_hasDerivAt : ∀ p ∈ hP.toFinset, |(c p).re| ≤ L := fun p hpP => by
    refine (abs_re_le_norm _).trans ?_
    simp only [c]
    rw [norm_mul, Complex.norm_conj, hu, mul_one]
    exact (hp p (hP.mem_toFinset.1 hpP)).2
  have h1 : Φ s - Φ 0 ≤ hP.toFinset.card • (4 * Real.log (2 + L / η)) := by
    simp only [Φ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_card_nsmul _ _ _ fun p hpP => ?_
    have a0 := abs_le.1 (hasFDeriv_re_of_hasDerivAt p hpP)
    have a1 := arsinh_log_upper_bound ((s - (c p).re) / η) _ kronecker_delta_index (by rw [← mul_div_assoc]; gcongr; linarith)
    have a2 := arsinh_log_upper_bound (-((0 - (c p).re) / η)) _ kronecker_delta_index (by rw [← mul_div_assoc, ← neg_div]; gcongr; linarith)
    rw [Real.arsinh_neg] at a2
    linarith
  rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card P hP] at h1
  have n0 : (0 : ℝ) < P.ncard := by exact_mod_cast (Set.ncard_pos hP).2 hn
  nlinarith [mul_pos n0 integral_operator_analytic]

theorem exists_close_index {P : Set ℂ} (hP : P.Finite) (f : ℂ → ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ j : ℕ, j ≤ P.ncard ∧ ∀ p ∈ P, η ≤ |f p - 2 * j * η| := by
  by_contra hc
  push Not at hc
  choose! φ h1 h2 using hc
  obtain ⟨i, hi, j, hj, kernel_nonzero, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (P.ncard + 1))
    (t := hP.toFinset) (f := φ) (by rw [Finset.card_range, Set.ncard_eq_toFinset_card P hP]; omega)
    fun j hj => hP.mem_toFinset.2 (h1 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
  have a1 := abs_lt.1 (h2 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have a2 := abs_lt.1 (h2 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
  rw [e] at a1
  rcases lt_or_gt_of_ne kernel_nonzero with h | h
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    nlinarith [a1.1, a1.2, a2.1, a2.2]
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    nlinarith [a1.1, a1.2, a2.1, a2.2]

theorem complex_traversal_chain_holds : complex_traversal_chain := by
  intro _ slice_by_index
  refine ⟨80804, fun P ρ Y t k hP hn ⟨h0, h1, h2, _⟩ hY h_sep_4 hρ ht hk => ?_⟩
  have rho_cont_diff : 1 ≤ 1 / ρ := by rw [le_div_iff₀ h0]; linarith
  have e2 : 2 / ρ = 2 * (1 / ρ) := by ring
  have bounded_rational_projection_from_linear_map : 4 / ρ = 4 * (1 / ρ) := by ring
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ρ / (100 * (P.ncard + 1)) := ⟨_, rfl⟩
  have eta_pos : 0 < η := by rw [hη]; positivity
  have small : ∀ j : ℕ, j ≤ P.ncard → 2 * j * η ≤ ρ / 50 := fun j hj => by
    have : (j : ℝ) ≤ P.ncard := by exact_mod_cast hj
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨k₁, hk₁, hk₂⟩ : ∃ k₁ : ℕ, 100 * P.ncard * Real.log (2 + 4 / ρ / η) ≤ k₁ ∧ 1 + k₁ + k₁ + 1 ≤ k := by
    refine ⟨⌈40400 * Y ^ 2⌉₊, le_trans ?_ (Nat.le_ceil _), ?_⟩
    · have a1 : 1 / ρ ≤ Real.exp Y := by
        rw [div_le_iff₀ h0]
        have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have a2 : (P.ncard : ℝ) + 1 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
      have a3 : (402 : ℝ) ≤ Real.exp (401 * Y) := by linarith [Real.add_one_le_exp (401 * Y)]
      have a_le_t_minus_invR_times_J_with_Q : 1 ≤ (P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by simp) rho_cont_diff) rho_cont_diff
      have iterated_double_bound_ackermann_five : Real.log (2 + 4 / ρ / η) ≤ 404 * Y := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        calc 2 + 4 / ρ / η = 2 + 400 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by rw [hη]; field_simp; ring
          _ ≤ 402 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by linarith
          _ ≤ Real.exp (401 * Y) * (Real.exp Y * Real.exp Y * Real.exp Y) := by gcongr
          _ = _ := by simp only [← Real.exp_add]; congr 1; ring
      calc _ ≤ 100 * (P.ncard : ℝ) * (404 * Y) := by gcongr
        _ ≤ 100 * Y * (404 * Y) := by gcongr
        _ = _ := by ring
    · have a1 := Nat.ceil_lt_add_one (show 0 ≤ 40400 * Y ^ 2 by positivity)
      have a2 : (1 : ℝ) + ⌈40400 * Y ^ 2⌉₊ + ⌈40400 * Y ^ 2⌉₊ + 1 ≤ k := by push_cast at hk; nlinarith
      exact_mod_cast a2
  have h_norm_bound_28 : ∀ (a u : ℂ) (x : ℝ), ‖u‖ = 1 → (∀ p ∈ P, η ≤ |((p - a) * (starRingEnd ℂ) u).im|) → ‖a‖ ≤ 3 * (1 / ρ) →
      |x| ≤ 4 / ρ → relation_path_of_length (close_to_complement P) k₁ a (a + x * u) := by
    intro a u x hu hp ha hx
    have hL : ∀ p ∈ P, ‖p - a‖ ≤ 4 / ρ := fun p hpP => by linarith [norm_sub_le p a, (h2 p hpP).2]
    rcases le_total 0 x with x0 | x0
    · exact slice_by_index P a u η _ x k₁ hP hn hu eta_pos (fun p hpP => ⟨hp p hpP, hL p hpP⟩) x0 (abs_le.1 hx).2 hk₁
    · have := slice_by_index P a (-u) η _ (-x) k₁ hP hn (by rwa [norm_neg]) eta_pos
        (fun p hpP => ⟨by rw [map_neg, mul_neg, neg_im, abs_neg]; exact hp p hpP, hL p hpP⟩) (by linarith)
        (by linarith [(abs_le.1 hx).1]) hk₁
      simpa using this
  have base_result_concludes_main_package : ∀ s s' : ℂ, (∀ p ∈ P, ρ / 4 ≤ ‖s - p‖) → ‖s - s'‖ ≤ ρ / 50 → close_to_complement P s s' := fun s s' hs hd => by
    refine close_pair_from_inf_dist_bound hP hn (fun h => by have := hs s h; rw [sub_self, norm_zero] at this; linarith) ?_
    have : ρ / 4 ≤ infDist s P := (le_infDist hn).2 fun p hp => by rw [dist_eq_norm]; exact hs p hp
    linarith
  have four_vector_interleave : ∀ p ∈ P, ρ / 4 ≤ ‖0 - p‖ := fun p hp => by rw [zero_sub, norm_neg]; linarith [(h2 p hp).1]
  obtain ⟨j, hj, h_mem_p⟩ := exists_close_index hP (fun p => p.im - t.im) η eta_pos
  obtain ⟨i, hi, perm_avoiding_bound⟩ := exists_close_index hP (fun p => p.re) η eta_pos
  have hy := small j hj
  have hx := small i hi
  have residual_vector : 0 ≤ 2 * j * η := by positivity
  have x0 : 0 ≤ 2 * i * η := by positivity
  generalize 2 * j * η = y at hy residual_vector h_mem_p
  generalize 2 * i * η = x at hx x0 perm_avoiding_bound
  have ny : ‖(y : ℂ) * I‖ = y := by simp [abs_of_nonneg residual_vector]
  have iterate_99 : ‖(x : ℂ)‖ = x := by simp [abs_of_nonneg x0]
  have tr := abs_le.1 ((abs_re_le_norm t).trans ht.1)
  have sc_inv_lam_pow_c := abs_le.1 ((abs_im_le_norm t).trans ht.1)
  have s1 : close_to_complement P t (t + y * I) := base_result_concludes_main_package _ _ ht.2 (by rw [sub_add_cancel_left, norm_neg, ny]; exact hy)
  have s2 := h_norm_bound_28 (t + y * I) 1 (x - t.re) norm_one (fun p hp => by simpa [sub_sub] using h_mem_p p hp)
    (by linarith [norm_add_le t (y * I), ht.1]) (abs_le.2 ⟨by linarith [tr.2], by linarith [tr.1]⟩)
  have main_theorem_chain_2_main_implication_chains := h_norm_bound_28 x I (t.im + y) norm_I (fun p hp => by simpa [abs_sub_comm] using perm_avoiding_bound p hp)
    (by linarith) (abs_le.2 ⟨by linarith [sc_inv_lam_pow_c.1], by linarith [sc_inv_lam_pow_c.2]⟩)
  have main_theorem_chain_3_main_implication_chains : close_to_complement P 0 x := base_result_concludes_main_package _ _ four_vector_interleave (by rw [zero_sub, norm_neg, iterate_99]; exact hx)
  rw [show (x : ℂ) + ((t.im + y : ℝ) : ℂ) * I = t + y * I + ((x - t.re : ℝ) : ℂ) * 1 from
    Complex.ext (by simp) (by simp)] at main_theorem_chain_2_main_implication_chains
  exact ((((relation_path_length_one_iff.2 s1).trans s2).trans (main_theorem_chain_2_main_implication_chains.symm close_to_complement.symm)).trans (relation_path_length_one_iff.2 (main_theorem_chain_3_main_implication_chains.symm _ _))).pad_prefix hk₂
    (base_result_concludes_main_package _ _ four_vector_interleave (by rw [sub_self, norm_zero]; positivity))

end matrix_quadratic_form_bounds.number_theoretic_transfer
