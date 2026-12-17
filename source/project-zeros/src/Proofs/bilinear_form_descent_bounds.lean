module

public import Proofs.empty_module_2
public import Proofs.ball_composition_properties
public import Proofs.parameter_inequality_bundle

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
open scoped NNReal

variable {𝔏 : Type*} [valued_complete_lattice 𝔏] {X : Type*} [MetricSpace X]

def good_pair_set_condition (Y : Finset (step_function_structure_entropy_decomposition_determinant 𝔏)) (P : Finset (step_function_structure_entropy_decomposition_determinant 𝔏 × step_function_structure_entropy_decomposition_determinant 𝔏)) (r : ℝ) : Prop :=
  (∀ y ∈ Y, is_zero_element y ∧ norm_from_origin y ≤ r) ∧ ∀ p ∈ P, p.1 ∈ Y ∧ p.2 ∈ Y ∧ is_regular_point p.2

def approximation_set_condition (Y : Finset (step_function_structure_entropy_decomposition_determinant 𝔏)) (r' κ : ℝ) (is_admissible_packing : Set (step_function_structure_entropy_decomposition_determinant 𝔏)) : Prop :=
  ∀ z ∈ is_admissible_packing, is_zero_element z ∧ is_regular_point z ∧ norm_from_origin z ≤ r' ∧ ∀ y ∈ Y, |inner_product_form y z| ≤ κ

namespace retraction_structure

structure descent_target_property (S : retraction_structure 𝔏 X) (is_admissible_packing : Set (step_function_structure_entropy_decomposition_determinant 𝔏)) (Y : Finset (step_function_structure_entropy_decomposition_determinant 𝔏))
    (P : Finset (step_function_structure_entropy_decomposition_determinant 𝔏 × step_function_structure_entropy_decomposition_determinant 𝔏)) (e ε : ℝ) (Λ : X) : Prop where
  degree_difference_bound : ∀ μ ∈ S.reachable_set_iterate is_admissible_packing Λ 2, ∀ y ∈ Y, S.defect_term Λ y μ ≤ e
  b_shift_bound : ∀ μ ∈ S.reachable_set_iterate is_admissible_packing Λ 2, ∀ p ∈ P, |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ ε

namespace Choice

open spectral_character_approximation.matroid_extension.retraction_structure.ball_composition_properties

variable (S : retraction_structure 𝔏 X)

variable {Y : Finset (step_function_structure_entropy_decomposition_determinant 𝔏)} {P : Finset (step_function_structure_entropy_decomposition_determinant 𝔏 × step_function_structure_entropy_decomposition_determinant 𝔏)} {is_admissible_packing : Set (step_function_structure_entropy_decomposition_determinant 𝔏)} {r r' κ : ℝ}

theorem bilinear_form_lower_bound_single_step (hA : approximation_set_condition Y r' κ is_admissible_packing) {n : X} (hn : n ∈ S.term_index_type) {y : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : y ∈ Y)
    (hyc : is_zero_element y) {z : step_function_structure_entropy_decomposition_determinant 𝔏} (hz : z ∈ is_admissible_packing) : -κ ≤ S.defect_term n y (S.R n z) := by
  obtain ⟨coeff_complex_height_bound, -, -, h_invertible_ext⟩ := hA z hz
  have h1 := S.inner_product_bound_3 n hn y z hyc coeff_complex_height_bound
  have h2 := (abs_le.mp (h_invertible_ext y hy)).1
  simp only [defect_term]
  linarith

theorem bilinear_form_lower_bound_two_step (hL : good_pair_set_condition Y P r) (hA : approximation_set_condition Y r' κ is_admissible_packing) (hκ : 0 ≤ κ) {Λ : X}
    (hΛ : Λ ∈ S.term_index_type) {μ : X} (hμ : μ ∈ S.reachable_set_iterate is_admissible_packing Λ 2) {y : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : y ∈ Y) :
    -(2 * κ) ≤ S.defect_term Λ y μ := by
  have hyc := (hL.1 y hy).1
  rcases ball_radius_two_characterization S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · simp only [defect_term, sub_self]
    linarith
  · linarith [bilinear_form_lower_bound_single_step S hA hΛ hy hyc hz]
  · obtain ⟨coeff_complex_height_bound, ⟨a, ha⟩, -⟩ := hA z hz
    have hn1 : S.R Λ z ∈ S.term_index_type := S.cartan_closure Λ hΛ z coeff_complex_height_bound a ha
    have h1 := bilinear_form_lower_bound_single_step S hA hΛ hy hyc hz
    have h2 := bilinear_form_lower_bound_single_step S hA hn1 hy hyc hw
    simp only [defect_term] at h1 h2 ⊢
    linarith

theorem distance_bound_two_step (hA : approximation_set_condition Y r' κ is_admissible_packing) (hr' : 0 ≤ r') {Λ : X} (hΛ : Λ ∈ S.term_index_type)
    {μ : X} (hμ : μ ∈ S.reachable_set_iterate is_admissible_packing Λ 2) : dist μ Λ ≤ 2 * r' := by
  rcases ball_radius_two_characterization S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · rw [dist_self]
    linarith
  · obtain ⟨coeff_complex_height_bound, -, hzr, -⟩ := hA z hz
    rw [S.dist_eq_norm_2 Λ hΛ z coeff_complex_height_bound]
    linarith
  · obtain ⟨coeff_complex_height_bound, ⟨a, ha⟩, hzr, -⟩ := hA z hz
    obtain ⟨hwc, -, hwr, -⟩ := hA w hw
    have hn1 : S.R Λ z ∈ S.term_index_type := S.cartan_closure Λ hΛ z coeff_complex_height_bound a ha
    have h := dist_triangle (S.R (S.R Λ z) w) (S.R Λ z) Λ
    rw [S.dist_eq_norm_2 _ hn1 w hwc, S.dist_eq_norm_2 Λ hΛ z coeff_complex_height_bound] at h
    linarith

theorem pair_evaluation_difference_bound (hL : good_pair_set_condition Y P r) (hA : approximation_set_condition Y r' κ is_admissible_packing) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    {Λ : X} (hΛ : Λ ∈ S.term_index_type) {μ : X} (hμ : μ ∈ S.reachable_set_iterate is_admissible_packing Λ 2) {p : step_function_structure_entropy_decomposition_determinant 𝔏 × step_function_structure_entropy_decomposition_determinant 𝔏} (hp : p ∈ P) :
    |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ r * (2 * r') := by
  have h_sieve_bound_4 : ∀ z ∈ is_admissible_packing, is_zero_element z ∧ is_regular_point z := fun z hz => ⟨(hA z hz).1, (hA z hz).2.1⟩
  have hμB := S.reachable_set_in_domain h_sieve_bound_4 hΛ 2 hμ
  obtain ⟨hy, hu, -⟩ := hL.2 p hp
  obtain ⟨hyc, hyr⟩ := hL.1 _ hy
  have huc := (hL.1 _ hu).1
  have hl := bilipschitz_bilinear_form S (S.mem_z μ hμB _ huc) (S.mem_z Λ hΛ _ huc) hyc
  have hd := (S.retraction_lipschitz_3 μ hμB Λ hΛ _ huc).trans (distance_bound_two_step S hA hr' hΛ hμ)
  exact hl.trans (mul_le_mul hyr hd dist_nonneg hr)

theorem pair_evaluation_lower_bound_one_step (hL : good_pair_set_condition Y P r) (hA : approximation_set_condition Y r' κ is_admissible_packing) (hr' : 1 ≤ r') {n : X}
    (hn : n ∈ S.term_index_type) {p : step_function_structure_entropy_decomposition_determinant 𝔏 × step_function_structure_entropy_decomposition_determinant 𝔏} (hp : p ∈ P) {z : step_function_structure_entropy_decomposition_determinant 𝔏} (hz : z ∈ is_admissible_packing) {e' : ℝ}
    (coroot_commutes_with_other_e : S.defect_term n p.2 (S.R n z) ≤ e') (h_eps_bound_4 : e' + κ ≤ 1) :
    S.b p.1 (S.R n p.2) - (κ + r * (5 * √r' * (e' + κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R (S.R n z) p.2) := by
  obtain ⟨hy, hu, select_local_pick_structure⟩ := hL.2 p hp
  obtain ⟨hyc, hyr⟩ := hL.1 _ hy
  have huc := (hL.1 _ hu).1
  obtain ⟨coeff_complex_height_bound, hzb, hzr, h_invertible_ext⟩ := hA z hz
  have hnz : S.R n z ∈ S.term_index_type := by
    obtain ⟨a, ha⟩ := hzb
    exact S.cartan_closure n hn z coeff_complex_height_bound a ha
  have norm_sq_eq_3 : S.R n p.2 ∈ S.term_index_type := by
    obtain ⟨a, ha⟩ := select_local_pick_structure
    exact S.cartan_closure n hn _ huc a ha
  have hd := S.dist_bound_fourth_root hn huc coeff_complex_height_bound select_local_pick_structure hzb (h_invertible_ext _ hu) coroot_commutes_with_other_e h_eps_bound_4 hzr hr'
  have hl := bilipschitz_bilinear_form S (S.mem_z _ hnz _ huc) (S.mem_z _ norm_sq_eq_3 _ coeff_complex_height_bound) hyc
  have h_ceil_bound_13 := S.inner_product_bound_3 _ norm_sq_eq_3 p.1 z hyc coeff_complex_height_bound
  have hip := (abs_le.mp (h_invertible_ext _ hy)).1
  have hr0 : 0 ≤ r := (dist_nonneg : (0 : ℝ) ≤ dist p.1 0).trans hyr
  have hm := mul_le_mul hyr hd dist_nonneg hr0
  have hl' := (abs_le.mp hl).1
  linarith

theorem pair_evaluation_lower_bound_two_step (hL : good_pair_set_condition Y P r) (hA : approximation_set_condition Y r' κ is_admissible_packing) (hr : 0 ≤ r) (hr' : 1 ≤ r')
    (hκ : 0 ≤ κ) {e : ℝ} (he : 0 ≤ e) (identity_decompose : e + 2 * κ ≤ 1) {Λ : X} (hΛ : Λ ∈ S.term_index_type)
    (hS1 : ∀ μ ∈ S.reachable_set_iterate is_admissible_packing Λ 2, ∀ y ∈ Y, S.defect_term Λ y μ ≤ e) {μ : X} (hμ : μ ∈ S.reachable_set_iterate is_admissible_packing Λ 2)
    {p : step_function_structure_entropy_decomposition_determinant 𝔏 × step_function_structure_entropy_decomposition_determinant 𝔏} (hp : p ∈ P) :
    S.b p.1 (S.R Λ p.2) - 2 * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R μ p.2) := by
  have hu : p.2 ∈ Y := (hL.2 p hp).2.1
  have huc := (hL.1 _ hu).1
  have hw0 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hc0 : 0 ≤ κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) :=
    add_nonneg hκ (mul_nonneg hr (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hw0))
  have hmono : r * (5 * √r' * (e + κ) ^ (1 / 4 : ℝ)) ≤ r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) hr
  have house_one_le_one_house_function_and_theta_polynomials : ∀ z ∈ is_admissible_packing, S.b p.1 (S.R Λ p.2) - (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R (S.R Λ z) p.2) := by
    intro z hz
    have hmem : S.R Λ z ∈ S.reachable_set_iterate is_admissible_packing Λ 2 := Or.inl (Or.inr ⟨Λ, Set.mem_singleton Λ, z, hz, rfl⟩)
    have h := pair_evaluation_lower_bound_one_step S hL hA hr' hΛ hp hz (hS1 _ hmem _ hu) (by linarith)
    linarith
  rcases ball_radius_two_characterization S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · linarith
  · linarith [house_one_le_one_house_function_and_theta_polynomials z hz]
  · obtain ⟨coeff_complex_height_bound, ⟨a, ha⟩, -⟩ := hA z hz
    have hn1 : S.R Λ z ∈ S.term_index_type := S.cartan_closure Λ hΛ z coeff_complex_height_bound a ha
    have h1 := hS1 _ hμ _ hu
    have h2 := bilinear_form_lower_bound_single_step S hA hΛ hu huc hz
    have hg : S.defect_term (S.R Λ z) p.2 (S.R (S.R Λ z) w) ≤ e + κ := by
      simp only [defect_term] at h1 h2 ⊢
      linarith
    have h3 := pair_evaluation_lower_bound_one_step S hL hA hr' hn1 hp hw hg (by linarith)
    rw [show e + κ + κ = e + 2 * κ by ring] at h3
    linarith [house_one_le_one_house_function_and_theta_polynomials z hz]

def weighted_objective_function (Y : Finset (step_function_structure_entropy_decomposition_determinant 𝔏)) (P : Finset (step_function_structure_entropy_decomposition_determinant 𝔏 × step_function_structure_entropy_decomposition_determinant 𝔏)) (a : ℝ) (n : X) : ℝ :=
  a * ∑ y ∈ Y, S.b y n + ∑ p ∈ P, S.b p.1 (S.R n p.2)

theorem objective_function_upper_bound (hL : good_pair_set_condition Y P r) {N H a : ℝ} (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N)
    (hH : 0 ≤ H) (ha : 0 ≤ a) (hr : 0 ≤ r) {n : X} (hn : n ∈ S.term_index_type) (hb : ∀ y ∈ Y, S.b y n ≤ H) :
    weighted_objective_function S Y P a n ≤ a * (N * H) + N * (H + r * r) := by
  have h1 : ∑ y ∈ Y, S.b y n ≤ N * H := by
    calc ∑ y ∈ Y, S.b y n ≤ ∑ _y ∈ Y, H := Finset.sum_le_sum hb
      _ = Y.card * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * H := mul_le_mul_of_nonneg_right hY hH
  have h2 : ∑ p ∈ P, S.b p.1 (S.R n p.2) ≤ N * (H + r * r) := by
    calc ∑ p ∈ P, S.b p.1 (S.R n p.2) ≤ ∑ _p ∈ P, (H + r * r) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hy, hu, -⟩ := hL.2 p hp
          obtain ⟨hyc, hyr⟩ := hL.1 _ hy
          obtain ⟨huc, nonvanishing_on_closed_ball⟩ := hL.1 _ hu
          have hl := bilipschitz_bilinear_form S (S.mem_z n hn _ huc) (S.cartan_matrix_subset hn) hyc
          rw [S.dist_eq_norm_2 n hn _ huc] at hl
          have hm := mul_le_mul hyr nonvanishing_on_closed_ball (dist_nonneg : (0 : ℝ) ≤ dist p.2 0) hr
          have number_field_height_bound_main := hb _ hy
          have hl' := (abs_le.mp hl).2
          linarith
      _ = P.card * (H + r * r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (H + r * r) := mul_le_mul_of_nonneg_right hP (by nlinarith)
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  simp only [weighted_objective_function]
  linarith

theorem objective_function_lower_bound_at_origin (hL : good_pair_set_condition Y P r) {N a : ℝ} (hP : (P.card : ℝ) ≤ N) (hr : 0 ≤ r) {o : X}
    (ho : o ∈ S.term_index_type) (corollary_Q : ∀ y ∈ Y, S.b y o = 0) : -(N * (r * r)) ≤ weighted_objective_function S Y P a o := by
  have h1 : ∑ y ∈ Y, S.b y o = 0 := Finset.sum_eq_zero corollary_Q
  have h2 : ∑ _p ∈ P, (-(r * r)) ≤ ∑ p ∈ P, S.b p.1 (S.R o p.2) := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hy, hu, -⟩ := hL.2 p hp
    obtain ⟨hyc, hyr⟩ := hL.1 _ hy
    obtain ⟨huc, nonvanishing_on_closed_ball⟩ := hL.1 _ hu
    have hl := bilipschitz_bilinear_form S (S.mem_z o ho _ huc) (S.cartan_matrix_subset ho) hyc
    rw [S.dist_eq_norm_2 o ho _ huc, corollary_Q _ hy] at hl
    have hm := mul_le_mul hyr nonvanishing_on_closed_ball (dist_nonneg : (0 : ℝ) ≤ dist p.2 0) hr
    have hl' := (abs_le.mp hl).1
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right hP (mul_self_nonneg r)
  simp only [weighted_objective_function]
  rw [h1, mul_zero, zero_add]
  linarith

theorem descent_step_exists (hL : good_pair_set_condition Y P r) (hA : approximation_set_condition Y r' κ is_admissible_packing) {N a e ε : ℝ}
    (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N) (hN : 1 ≤ N) (hr : 0 ≤ r) (hr' : 1 ≤ r')
    (hκ : 0 ≤ κ) (he : 0 ≤ e) (ha : 0 ≤ a) (identity_decompose : e + 2 * κ ≤ 1)
    (h1 : 2 * N * r * r' + ε / 2 + 2 * κ * N * a ≤ a * e)
    (h2 : 2 * N * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) + 2 * κ * N * a ≤ ε / 2)
    {Λ : X} (hΛ : Λ ∈ S.term_index_type) (hns : ¬ S.descent_target_property is_admissible_packing Y P e ε Λ) :
    ∃ μ ∈ S.reachable_set_iterate is_admissible_packing Λ 2, weighted_objective_function S Y P a Λ + ε / 2 ≤ weighted_objective_function S Y P a μ := by
  have hdiff : ∀ μ, weighted_objective_function S Y P a μ - weighted_objective_function S Y P a Λ =
      a * ∑ y ∈ Y, S.defect_term Λ y μ + ∑ p ∈ P, (S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)) := by
    intro μ
    simp only [weighted_objective_function, defect_term, Finset.sum_sub_distrib]
    ring
  have h_nonneg_product_9 := mul_le_mul_of_nonneg_right hY (by linarith : (0 : ℝ) ≤ 2 * κ)
  have h_kappa_bound_5 : 0 ≤ 2 * κ * N * a := mul_nonneg (mul_nonneg (by linarith) (by linarith)) ha
  by_cases hS1 : ∀ μ ∈ S.reachable_set_iterate is_admissible_packing Λ 2, ∀ y ∈ Y, S.defect_term Λ y μ ≤ e
  · have hS2 : ¬ ∀ μ ∈ S.reachable_set_iterate is_admissible_packing Λ 2, ∀ p ∈ P,
        |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ ε := fun h => hns ⟨hS1, h⟩
    push_neg at hS2
    obtain ⟨μ, hμ, p0, hp0, hlt⟩ := hS2
    have ideal_restriction_norm_bound := fun p (hp : p ∈ P) => pair_evaluation_lower_bound_two_step S hL hA hr hr' hκ he identity_decompose hΛ hS1 hμ hp
    set c := κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) with hc
    have hc0 : 0 ≤ c := by
      have hw0 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
      exact add_nonneg hκ (mul_nonneg hr (mul_nonneg (mul_nonneg (by norm_num)
        (Real.sqrt_nonneg _)) hw0))
    have pow_le_house_pow : 2 * c ≤ 2 * N * c := by nlinarith
    have h_det_norm_lower_bound : ε < S.b p0.1 (S.R μ p0.2) - S.b p0.1 (S.R Λ p0.2) := by
      rcases lt_abs.mp hlt with h | h
      · exact h
      · have := ideal_restriction_norm_bound p0 hp0
        linarith
    have hs := Finset.single_le_sum
      (f := fun p => S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2) + 2 * c)
      (fun p hp => by have := ideal_restriction_norm_bound p hp; linarith) hp0
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have hPc := mul_le_mul_of_nonneg_right hP (by linarith : (0 : ℝ) ≤ 2 * c)
    have h_fiberwise_renaming : ∑ _y ∈ Y, (-(2 * κ)) ≤ ∑ y ∈ Y, S.defect_term Λ y μ :=
      Finset.sum_le_sum fun y hy => bilinear_form_lower_bound_two_step S hL hA hκ hΛ hμ hy
    rw [Finset.sum_const, nsmul_eq_mul] at h_fiberwise_renaming
    have h_sum_le_tower := mul_le_mul_of_nonneg_left h_fiberwise_renaming ha
    have h_nonneg_product_29 := mul_le_mul_of_nonneg_left h_nonneg_product_9 ha
    refine ⟨μ, hμ, ?_⟩
    have := hdiff μ
    linarith
  · push_neg at hS1
    obtain ⟨μ, hμ, residual_vector, hy0, hlt⟩ := hS1
    have hs := Finset.single_le_sum (f := fun y => S.defect_term Λ y μ + 2 * κ)
      (fun y hy => by have := bilinear_form_lower_bound_two_step S hL hA hκ hΛ hμ hy; linarith) hy0
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have hsP : ∑ _p ∈ P, (-(r * (2 * r'))) ≤
        ∑ p ∈ P, (S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)) :=
      Finset.sum_le_sum fun p hp => by
        have := (abs_le.mp (pair_evaluation_difference_bound S hL hA hr (by linarith) hΛ hμ hp)).1
        linarith
    rw [Finset.sum_const, nsmul_eq_mul] at hsP
    have h_t_2 := mul_le_mul_of_nonneg_right hP (mul_nonneg hr (by linarith) : (0 : ℝ) ≤ r * (2 * r'))
    have hgs : e - 2 * κ * N ≤ ∑ y ∈ Y, S.defect_term Λ y μ := by linarith
    have h_sum_le_tower := mul_le_mul_of_nonneg_left hgs ha
    refine ⟨μ, hμ, ?_⟩
    have := hdiff μ
    linarith

end Choice

theorem descent_convergence_with_explicit_constant (S : retraction_structure 𝔏 X) (o : X) (Y : Finset (step_function_structure_entropy_decomposition_determinant 𝔏)) (P : Finset (step_function_structure_entropy_decomposition_determinant 𝔏 × step_function_structure_entropy_decomposition_determinant 𝔏))
    (is_admissible_packing : Set (step_function_structure_entropy_decomposition_determinant 𝔏)) (N r r' H ε e κ : ℝ) (K : ℕ)
    (ho : o ∈ S.term_index_type) (hL : good_pair_set_condition Y P r) (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N)
    (hA : approximation_set_condition Y r' κ is_admissible_packing) (hH : ∀ n ∈ S.reachable_set_iterate is_admissible_packing o (2 * K), ∀ y ∈ Y, S.b y n ≤ H)
    (corollary_Q : ∀ y ∈ Y, S.b y o = 0) (hN : 1 ≤ N) (hr : 1 ≤ r) (hr' : 1 ≤ r') (h_alg_indep_apply : 0 ≤ H)
    (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) (he : 0 < e) (h_norm_le_eps : e ≤ (ε / (40 * N * r * r')) ^ 4) (hκ : 0 ≤ κ)
    (hK1 : (152 : ℝ) * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1)
    (hK2 : (152 : ℝ) * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) ≤ K) :
    ∃ Λ ∈ S.reachable_set_iterate is_admissible_packing o (2 * K), S.descent_target_property is_admissible_packing Y P e ε Λ := by
  obtain ⟨identity_decompose, h1, h2, h_det_norm_lower_bound⟩ := parameter_inequality_bundle_2.parameter_inequality_bundle hN hr hr' h_alg_indep_apply hε epsilon_minus_one_mem he h_norm_le_eps hκ hK1 hK2
  have h_sieve_bound_4 : ∀ z ∈ is_admissible_packing, is_zero_element z ∧ is_regular_point z := fun z hz => ⟨(hA z hz).1, (hA z hz).2.1⟩
  have ha0 : 0 ≤ 8 * N * r * r' / e :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) he.le
  have hr0 : 0 ≤ r := by linarith
  have derivation_coefficient_uniqueness : ∀ k ≤ K, (∃ Λ ∈ S.reachable_set_iterate is_admissible_packing o (2 * K), S.descent_target_property is_admissible_packing Y P e ε Λ) ∨
      ∃ Λ ∈ S.reachable_set_iterate is_admissible_packing o (2 * k), Choice.weighted_objective_function S Y P (8 * N * r * r' / e) o + k * (ε / 2) ≤
        Choice.weighted_objective_function S Y P (8 * N * r * r' / e) Λ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Or.inr ⟨o, Set.mem_singleton o, by simp⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with h | ⟨Λ, hΛ, hΨ⟩
      · exact Or.inl h
      · by_cases hst : S.descent_target_property is_admissible_packing Y P e ε Λ
        · exact Or.inl ⟨Λ, ball_composition_properties.ball_monotone_in_radius_ball_composition_properties S is_admissible_packing o (by omega) hΛ, hst⟩
        · obtain ⟨μ, hμ, h_descent_step_exists⟩ := Choice.descent_step_exists S hL hA hY hP hN hr0 hr' hκ he.le
            ha0 identity_decompose h1 h2 (S.reachable_set_in_domain h_sieve_bound_4 ho _ hΛ) hst
          refine Or.inr ⟨μ, ?_, ?_⟩
          · have h := ball_composition_properties.ball_triangle_composition S is_admissible_packing hΛ 2 hμ
            rwa [show 2 * k + 2 = 2 * (k + 1) by ring] at h
          · push_cast
            linarith
  rcases derivation_coefficient_uniqueness K le_rfl with h | ⟨Λ, hΛ, hΨ⟩
  · exact h
  · exfalso
    have bound_monotone_exponent := Choice.objective_function_upper_bound S hL hY hP h_alg_indep_apply ha0 hr0 (S.reachable_set_in_domain h_sieve_bound_4 ho _ hΛ) (hH Λ hΛ)
    have ideal_restriction_norm_bound := Choice.objective_function_lower_bound_at_origin S hL (a := 8 * N * r * r' / e) hP hr0 ho corollary_Q
    linarith

theorem descent_convergence_with_universal_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (S : retraction_structure 𝔏 X) (o : X) (Y : Finset (step_function_structure_entropy_decomposition_determinant 𝔏)) (P : Finset (step_function_structure_entropy_decomposition_determinant 𝔏 × step_function_structure_entropy_decomposition_determinant 𝔏))
      (is_admissible_packing : Set (step_function_structure_entropy_decomposition_determinant 𝔏)) (N r r' H ε e κ : ℝ) (K : ℕ),
      o ∈ S.term_index_type →
      good_pair_set_condition Y P r → (Y.card : ℝ) ≤ N → (P.card : ℝ) ≤ N → approximation_set_condition Y r' κ is_admissible_packing →
      (∀ n ∈ S.reachable_set_iterate is_admissible_packing o (2 * K), ∀ y ∈ Y, S.b y n ≤ H) →
      (∀ y ∈ Y, S.b y o = 0) →
      1 ≤ N → 1 ≤ r → 1 ≤ r' → 0 ≤ H → 0 < ε → ε ≤ 1 → 0 < e →
      e ≤ (ε / (40 * N * r * r')) ^ 4 → 0 ≤ κ →
      C * (N * (H + 1) * r * r' / e) ^ C * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1 →
      C * (N * (H + 1) * r * r' / e) ^ C ≤ K →
      ∃ Λ ∈ S.reachable_set_iterate is_admissible_packing o (2 * K), S.descent_target_property is_admissible_packing Y P e ε Λ :=
  ⟨152, by norm_num, fun S o Y P is_admissible_packing N r r' H ε e κ K ho hL hY hP hA hH corollary_Q hN hr hr' h_alg_indep_apply hε epsilon_minus_one_mem he
    h_norm_le_eps hκ hK1 hK2 => descent_convergence_with_explicit_constant S o Y P is_admissible_packing N r r' H ε e κ K ho hL hY hP hA hH corollary_Q hN hr hr' h_alg_indep_apply
    hε epsilon_minus_one_mem he h_norm_le_eps hκ hK1 hK2⟩


end retraction_structure

end spectral_character_approximation.matroid_extension

