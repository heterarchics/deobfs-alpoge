module
public import Proofs.gaussian_norm_degree_bounds
public import Proofs.gaussian_theta_transformations_10
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

private theorem degree_preservation_under_projection {M d : ℕ} {G F : localized_ring_gaussian_theta_transformations g} (hG : G ∈ generated_subalgebra_closure g M)
    (Γ : automorphism_data_structure g M) (hΓ : Γ.comap_alg_hom G = F) (hF : is_polynomial_of_degree d F) : is_polynomial_of_degree d G := by
  obtain ⟨D, H, hH, rfl⟩ := existence_of_degree_bound_gaussian_theta_transformations g M G hG
  set H' : ℕ → localized_ring_gaussian_theta_transformations g := fun e => if e < D then H e else 0 with h_apply_14
  have poly_degree_h : ∀ e, is_polynomial_of_degree e (H' e) := fun e => by
    by_cases he : e < D
    · simpa [h_apply_14, he] using (hH e).2
    · simpa [h_apply_14, he] using zero_element_has_degree_zero_in_localized_ring (g := g) e
  have hsum : ∑ e ∈ Finset.range D, H e = ∑ e ∈ Finset.range (max D (d + 1)), H' e := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_left D (d + 1)),
      Finset.sum_eq_zero (s := Finset.Ico D _) fun e he => by
        simp [h_apply_14, not_lt.2 (Finset.mem_Ico.1 he).1], add_zero]
    exact Finset.sum_congr rfl fun e he => by simp [h_apply_14, Finset.mem_range.1 he]
  set K : ℕ → localized_ring_gaussian_theta_transformations g := fun e => Γ.comap_alg_hom (H' e) + (-1 : ℂ) • (if e = d then F else 0) with hK
  have hKf : ∀ e, is_polynomial_of_degree e (K e) := fun e => by
    refine (Γ.preserves_degree_bound (poly_degree_h e)).add (is_polynomial_of_degree.smul ?_ _)
    split_ifs with h
    · subst h
      exact hF
    · exact zero_element_has_degree_zero_in_localized_ring e
  have h_sum_log_factorial : ∑ e ∈ Finset.range (max D (d + 1)), K e = 0 := by
    have hd : d ∈ Finset.range (max D (d + 1)) := Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))
    simp only [hK, Finset.sum_add_distrib, ← map_sum, ← hsum, hΓ, neg_one_smul]
    rw [Finset.sum_neg_distrib, Finset.sum_ite_eq']
    simp [hd]
  have hK0 := sum_zero_implies_each_zero hKf h_sum_log_factorial
  rw [hsum, Finset.sum_eq_single d]
  · exact poly_degree_h d
  · intro e he hed
    apply Γ.action_injective
    have h0 := hK0 e (Finset.mem_range.1 he)
    simpa [hK, hed] using h0
  · intro hd
    exact absurd (Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))) hd

private theorem membership_implies_degree_property {M d : ℕ} {G : localized_ring_gaussian_theta_transformations g} (hG : G ∈ span_of_bounded_degree_elements g M d) :
    is_polynomial_of_degree d G := by
  induction hG using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => exact zero_element_has_degree_zero_in_localized_ring d
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.smul a

private theorem uniform_bound_from_degree_property {M d : ℕ}
    (hb : ∀ F : localized_ring_gaussian_theta_transformations g, F ∈ generated_subalgebra_closure g M → is_polynomial_of_degree d F →
      ∃ C : ℝ, ∀ x : invertible_matrix_opens g, ‖F.1 x‖ ≤ C * ‖fun a => (theta_series_with_characteristic M a).1 x‖ ^ d)
    {G : localized_ring_gaussian_theta_transformations g} (hG : G ∈ span_of_bounded_degree_elements g M d) :
    ∃ C : ℝ, ∀ x : invertible_matrix_opens g, ‖G.1 x‖ ≤ C * ‖fun a => (theta_series_with_characteristic M a).1 x‖ ^ d := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact hb F hF.1 hF.2
  | zero => exact ⟨0, fun x => by
      rw [show (0 : localized_ring_gaussian_theta_transformations g).1 x = 0 from rfl, norm_zero, zero_mul]⟩
  | add F G _ _ hF hG =>
    obtain ⟨C, hC⟩ := hF
    obtain ⟨D, hD⟩ := hG
    refine ⟨C + D, fun x => ?_⟩
    show ‖F.1 x + G.1 x‖ ≤ _
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))
  | smul a F _ hF =>
    obtain ⟨C, hC⟩ := hF
    refine ⟨‖a‖ * C, fun x => ?_⟩
    show ‖a * F.1 x‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg a)

private theorem finite_decomposition_of_degree_set {M d : ℕ} {F : localized_ring_gaussian_theta_transformations g}
    (hF : F ∈ span_of_bounded_degree_elements g M d) : ∃ T : Finset (localized_ring_gaussian_theta_transformations g), (∀ G ∈ T, G ∈ span_of_bounded_degree_elements g M d) ∧
      ∀ Γ : automorphism_data_structure g M, ∃ G ∈ T, Γ.comap_alg_hom G = F := by
  classical
  obtain ⟨n, a, P, rfl⟩ := Submodule.mem_span_set'.1 hF
  have hS : ∀ i, ∃ S : Finset (localized_ring_gaussian_theta_transformations g), (∀ G ∈ S, G ∈ span_of_bounded_degree_elements g M d) ∧
      ∀ Γ : automorphism_data_structure g M, ∃ G ∈ S, Γ.comap_alg_hom G = (P i).1 := by
    intro i
    obtain ⟨hPR, h_divides_2⟩ := (P i).2
    obtain ⟨S, hSR, hS⟩ := galois_finite_orbit_existence hPR
    refine ⟨S.filter fun G => is_polynomial_of_degree d G, fun G hG => ?_, fun Γ => ?_⟩
    · obtain ⟨h_log_height_7, h_log_height_bound_17⟩ := Finset.mem_filter.1 hG
      exact Submodule.subset_span ⟨hSR G h_log_height_7, h_log_height_bound_17⟩
    · obtain ⟨G, h_log_height_7, h_option_equiv_eq⟩ := hS Γ
      exact ⟨G, Finset.mem_filter.2 ⟨h_log_height_7, degree_preservation_under_projection (hSR G h_log_height_7) Γ h_option_equiv_eq h_divides_2⟩, h_option_equiv_eq⟩
  choose S h_choose_prop hS using hS
  refine ⟨(Fintype.piFinset S).image fun G => ∑ i, a i • G i, fun G hG => ?_, fun Γ => ?_⟩
  · obtain ⟨G', hG', rfl⟩ := Finset.mem_image.1 hG
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_choose_prop i _ (Fintype.mem_piFinset.1 hG' i))
  · choose G h_log_height_7 h_option_equiv_eq using fun i => hS i Γ
    refine ⟨∑ i, a i • G i, Finset.mem_image.2 ⟨G, Fintype.mem_piFinset.2 h_log_height_7, rfl⟩, ?_⟩
    simp only [map_sum, map_smul, h_option_equiv_eq]

theorem nonvanishing_point_with_norm_bound {g M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) :
    ∀ (d : ℕ) (F : localized_ring_gaussian_theta_transformations g), F ∈ span_of_bounded_degree_elements g M d → F ≠ 0 →
      ∃ (Γ : automorphism_data_structure g M) (G : localized_ring_gaussian_theta_transformations g) (x₀ : invertible_matrix_opens g) (S : ℝ),
        G ∈ span_of_bounded_degree_elements g M d ∧ Γ.comap_alg_hom G = F ∧ x₀.1 none = 1 ∧ positive_definite_imaginary_bound c (matrix_from_extended_function x₀.1) ∧ G.1 x₀ ≠ 0 ∧
        S / 2 * ‖fun a => (theta_series_with_characteristic M a).1 x₀‖ ^ d ≤ ‖G.1 x₀‖ ∧
        ∀ y : invertible_matrix_opens g, ‖G.1 y‖ ≤ S * ‖fun a => (theta_series_with_characteristic M a).1 y‖ ^ d := by
  classical
  intro d F hF hF0
  have h_main_bound_3 : uniform_density_condition g M c := hL.good_pair_subproperty le_rfl
  have hden : ∀ x : invertible_matrix_opens g, 0 ≤ ‖fun a => (theta_series_with_characteristic M a).1 x‖ ^ d := fun x => by positivity
  have h_ratio_in_oval : ∀ G ∈ span_of_bounded_degree_elements g M d, BddAbove (Set.range fun x : invertible_matrix_opens g =>
      ‖G.1 x‖ / ‖fun a => (theta_series_with_characteristic M a).1 x‖ ^ d) ∧ ∀ x : invertible_matrix_opens g,
      ‖G.1 x‖ = ‖G.1 x‖ / ‖fun a => (theta_series_with_characteristic M a).1 x‖ ^ d * ‖fun a => (theta_series_with_characteristic M a).1 x‖ ^ d := by
    intro G hG
    obtain ⟨C, hC⟩ := uniform_bound_from_degree_property (norm_bound_from_family hL d) hG
    refine ⟨⟨max C 0, ?_⟩, fun x => ?_⟩
    · rintro _ ⟨x, rfl⟩
      dsimp only
      rcases (hden x).eq_or_lt with hx | hx
      · rw [← hx, div_zero]
        exact le_max_right _ _
      · exact (div_le_iff₀ hx).2 ((hC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le))
    · rcases (hden x).eq_or_lt with hx | hx
      · have h1 := hC x
        rw [← hx, mul_zero] at h1
        rw [← hx, mul_zero]
        exact le_antisymm h1 (norm_nonneg _)
      · rw [div_mul_cancel₀ _ hx.ne']
  let s : localized_ring_gaussian_theta_transformations g → ℝ := fun G => ⨆ x : invertible_matrix_opens g, ‖G.1 x‖ / ‖fun a => (theta_series_with_characteristic M a).1 x‖ ^ d
  have hs : ∀ G ∈ span_of_bounded_degree_elements g M d, ∀ x : invertible_matrix_opens g,
      ‖G.1 x‖ ≤ s G * ‖fun a => (theta_series_with_characteristic M a).1 x‖ ^ d :=
    fun G hG x => ((h_ratio_in_oval G hG).2 x).trans_le
      (mul_le_mul_of_nonneg_right (le_ciSup (h_ratio_in_oval G hG).1 x) (hden x))
  obtain ⟨T, h_linear_indep_3, hT⟩ := finite_decomposition_of_degree_set hF
  set T' := T.filter fun G => ∃ Γ : automorphism_data_structure g M, Γ.comap_alg_hom G = F with hT'
  have hmem : ∀ (Γ : automorphism_data_structure g M) (G : localized_ring_gaussian_theta_transformations g), G ∈ T → Γ.comap_alg_hom G = F → G ∈ T' :=
    fun Γ G hG h_option_equiv_eq => Finset.mem_filter.2 ⟨hG, Γ, h_option_equiv_eq⟩
  obtain ⟨t, ht⟩ := positive_definite_set_nonempty (g := g)
  let x₁ : invertible_matrix_opens g := ⟨fun o => o.elim 0 t, ht⟩
  have : Nonempty (invertible_matrix_opens g) := ⟨x₁⟩
  obtain ⟨Γ₀, -⟩ := h_main_bound_3 (matrix_from_extended_function x₁.1) x₁.2
  obtain ⟨G₀, g_zero_exists, h_g0_property⟩ := hT Γ₀
  have kernel_nonzero : T'.Nonempty := ⟨G₀, hmem Γ₀ G₀ g_zero_exists h_g0_property⟩
  obtain ⟨G₁, hG₁, hS⟩ := Finset.exists_mem_eq_sup' kernel_nonzero s
  set S := T'.sup' kernel_nonzero s with h_s_def_3
  have hle : ∀ G ∈ T', s G ≤ S := fun G hG => Finset.le_sup' s hG
  obtain ⟨y₀, hy₀⟩ : ∃ y : invertible_matrix_opens g, G₀.1 y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hF0
    have h0 : G₀ = 0 := Subtype.ext (funext fun y => (hcon y).trans rfl)
    rw [← h_g0_property, h0, map_zero]
  have h_u_pos : 0 < S := by
    have h_applied_result_4 := h_linear_indep_3 G₀ g_zero_exists
    have hpos : 0 < ‖G₀.1 y₀‖ := norm_pos_iff.2 hy₀
    have moller_character_formula : 0 < ‖fun a => (theta_series_with_characteristic M a).1 y₀‖ ^ d := by
      refine (hden y₀).lt_of_ne fun h0 => hpos.ne' ?_
      rw [(h_ratio_in_oval G₀ h_applied_result_4).2 y₀, ← h0, mul_zero]
    calc 0 < ‖G₀.1 y₀‖ / ‖fun a => (theta_series_with_characteristic M a).1 y₀‖ ^ d := div_pos hpos moller_character_formula
      _ ≤ s G₀ := le_ciSup (h_ratio_in_oval G₀ h_applied_result_4).1 y₀
      _ ≤ S := hle G₀ (hmem Γ₀ G₀ g_zero_exists h_g0_property)
  obtain ⟨y, hy⟩ : ∃ y : invertible_matrix_opens g, S / 2 < ‖G₁.1 y‖ / ‖fun a => (theta_series_with_characteristic M a).1 y‖ ^ d :=
    exists_lt_of_lt_ciSup (show S / 2 < s G₁ by rw [← hS]; exact half_lt_self h_u_pos)
  obtain ⟨Γ₁, h_equiv_2⟩ := (Finset.mem_filter.1 hG₁).2
  have g1_mem_apply := h_linear_indep_3 G₁ (Finset.mem_filter.1 hG₁).1
  have hy2 : S / 2 * ‖fun a => (theta_series_with_characteristic M a).1 y‖ ^ d ≤ ‖G₁.1 y‖ :=
    (mul_le_mul_of_nonneg_right hy.le (hden y)).trans_eq ((h_ratio_in_oval G₁ g1_mem_apply).2 y).symm
  have hy1 : G₁.1 y ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_div] at hy
    linarith
  obtain ⟨Γ', h_step_infimum⟩ := h_main_bound_3 (matrix_from_extended_function y.1) y.2
  obtain ⟨G, subordinate_pair_2, h_option_equiv_eq⟩ := hT (Γ'.compose_gaussian_theta_transformations Γ₁)
  have h_preimage_indices : Γ'.comap_alg_hom G = G₁ :=
    Γ₁.action_injective (by rw [← automorphism_data_structure.action_composition_law_gaussian_theta_transformations_3, h_option_equiv_eq, h_equiv_2])
  have h_q_6 := h_linear_indep_3 G subordinate_pair_2
  obtain ⟨f, hf⟩ := membership_implies_degree_property h_q_6
  let y' : invertible_matrix_opens g := ⟨Γ'.map y.1, Γ'.mapsTo y.2⟩
  have h_matrix_galois_equiv : matrix_from_extended_function y'.1 = Γ'.act (matrix_from_extended_function y.1) := Γ'.matrix_commutes y
  obtain ⟨x₀, h_inv_matrix, term_lhuwdg⟩ := extend_invertible_matrix (τ := matrix_from_extended_function y'.1) y'.2 1
  have h_g_exists_2 : G.1 y' = G₁.1 y := by
    rw [← h_preimage_indices]
    rfl
  have hθ : (fun a => (theta_series_with_characteristic M a).1 y') = y'.1 none • fun a => (theta_series_with_characteristic M a).1 x₀ := by
    funext a
    rw [Pi.smul_apply, smul_eq_mul, eval_of_single_coefficient, eval_of_single_coefficient, h_inv_matrix, term_lhuwdg, one_mul]
  have h_g_y_eq : G.1 y' = y'.1 none ^ d * G.1 x₀ := by
    rw [hf y', hf x₀, h_inv_matrix, term_lhuwdg, one_pow, one_mul]
  have scaled_denominator_result : y'.1 none ^ d * G.1 x₀ ≠ 0 := h_g_y_eq ▸ h_g_exists_2 ▸ hy1
  have hκ : 0 < ‖y'.1 none‖ ^ d := by
    rw [← norm_pow]
    exact norm_pos_iff.2 (left_ne_zero_of_mul scaled_denominator_result)
  have h1 : S / 2 * ‖fun a => (theta_series_with_characteristic M a).1 y'‖ ^ d ≤ ‖G.1 y'‖ := by
    rw [h_g_exists_2, show ‖fun a => (theta_series_with_characteristic M a).1 y'‖ = ‖fun a => (theta_series_with_characteristic M a).1 y‖ from
      Γ'.norm_invariance_under_map y]
    exact hy2
  refine ⟨Γ'.compose_gaussian_theta_transformations Γ₁, G, x₀, S, h_q_6, h_option_equiv_eq, term_lhuwdg, ?_, right_ne_zero_of_mul scaled_denominator_result, ?_, fun z => ?_⟩
  · rw [h_inv_matrix, h_matrix_galois_equiv]
    exact h_step_infimum
  · refine le_of_mul_le_mul_left ?_ hκ
    calc ‖y'.1 none‖ ^ d * (S / 2 * ‖fun a => (theta_series_with_characteristic M a).1 x₀‖ ^ d)
        = S / 2 * ‖fun a => (theta_series_with_characteristic M a).1 y'‖ ^ d := by
          rw [hθ, norm_smul, mul_pow]
          ring
      _ ≤ ‖G.1 y'‖ := h1
      _ = ‖y'.1 none‖ ^ d * ‖G.1 x₀‖ := by rw [h_g_y_eq, norm_mul, norm_pow]
  · exact (hs G h_q_6 z).trans (mul_le_mul_of_nonneg_right (hle G (hmem _ G subordinate_pair_2 h_option_equiv_eq)) (hden z))

theorem uniform_nonvanishing_for_large_M (h : global_uniform_bound_gaussian_theta_transformations) (g : ℕ) : ∃ (c : ℝ) (M₀ : ℕ), 0 < c ∧
    ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → ∀ (d : ℕ) (F : localized_ring_gaussian_theta_transformations g), F ∈ span_of_bounded_degree_elements g M d → F ≠ 0 →
      ∃ (Γ : automorphism_data_structure g M) (G : localized_ring_gaussian_theta_transformations g) (x₀ : invertible_matrix_opens g) (S : ℝ),
        G ∈ span_of_bounded_degree_elements g M d ∧ Γ.comap_alg_hom G = F ∧ x₀.1 none = 1 ∧ positive_definite_imaginary_bound c (matrix_from_extended_function x₀.1) ∧ G.1 x₀ ≠ 0 ∧
        S / 2 * ‖fun a => (theta_series_with_characteristic M a).1 x₀‖ ^ d ≤ ‖G.1 x₀‖ ∧
        ∀ y : invertible_matrix_opens g, ‖G.1 y‖ ≤ S * ‖fun a => (theta_series_with_characteristic M a).1 y‖ ^ d := by
  obtain ⟨c, M₀, hL⟩ := prop_holds_for_divisible_M h g
  have hc : 0 < c := (hL (4 * (M₀ + 1)) (by omega) (by omega) (dvd_mul_right 4 _)).good_pair_c_positive
  exact ⟨c, M₀, hc, fun M m_le_m_sq hM h4 => nonvanishing_point_with_norm_bound (hL M m_le_m_sq hM h4)⟩

end bounded_height_framework_2.gaussian_theta_transformations
