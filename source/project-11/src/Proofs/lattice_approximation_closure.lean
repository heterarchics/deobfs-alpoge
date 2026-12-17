import Proofs.distance_approximation_monotone
import Proofs.perturbation_isometry_bounds
import Proofs.telescoping_integral_bounds
import Proofs.submodule_vanishing_filter
import Proofs.entropy_step_convolution

open scoped NNReal BigOperators

noncomputable section

namespace multivariate_polynomial_homogeneous.lattice_approximation

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

section section_name_26

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {S : siegel_lemma_data_multivariate_polynomial_homogeneous d n} {σ : Type} [Fintype σ] [DecidableEq
    σ]

private theorem lattice_point_distance_bound_lattice_approximation {P : Nat.Primes} (hP : P ∈ S.prime_count_in_range)
    {E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)} (hU : uniform_random_variable fun ω α => E α ω) {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} (hd : dist (A.res_functorial_map P y) (S.construct_jacket_instance P E a) ≤ e) : |y.step_mean| ≤ e := by
  have h := step_function_structure_entropy_decomposition_determinant.abs_coord_le_dist (L := (A.res P).M.Sub Unit) (A.res P).mass (A.res_functorial_map P y)
    (S.construct_jacket_instance P E a)
  rw [adelic_structure.projection_preserves_mean_and_support, (S.minkowski_axiom P hP).mean E a hU, sub_zero] at h
  exact h.trans hd

private theorem simultaneous_lattice_approximation {Z : σ → integer_field_index} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' p m m' m'' : ℝ} (h : divisibility_pair S Z a y e p m)
    (h' : divisibility_pair S Z b y' e' p m') (hy : S.is_meet_generated y) (hy' : S.is_meet_generated y')
    (hF : siegel_lemma_approximation_property S Z p m'') (hlt : m + m' + m'' + S.alpha_real_definition < S.prime_count_in_range.card) :
    ∃ P ∈ S.prime_count_in_range, ∃ E : σ → product_finite_type → ZMod ((P : ℕ) ^ n), (uniform_random_variable fun ω α => E α ω) ∧
      dist (A.res_functorial_map P y) (S.construct_jacket_instance P E a) ≤ e ∧ dist (A.res_functorial_map P y') (S.construct_jacket_instance P E b) ≤ e' ∧
      dist y y' ≤ dist (A.res_functorial_map P y) (A.res_functorial_map P y') + S.beta_real_definition ∧
      inner_product_form (A.res_functorial_map P y) (A.res_functorial_map P y') ≤ inner_product_form y y' + S.beta_real_definition ^ 2 / 2 := by
  have hM := approx_additive_proof S _ _ _ _ (approx_additive_proof S _ _ _ _ (approx_additive_proof S _ _ _ _ h h') hF)
    (approximation_property_proof S y y' hy hy')
  obtain ⟨P, hP, ⟨⟨h₁, h₂⟩, E, hE⟩, -, -, hd, hip⟩ := approx_nonempty_below_card_multivariate_polynomial_homogeneous_3 S _ _ hM (by linarith)
  exact ⟨P, hP, E, hE.1, h₁ E hE, h₂ E hE, hd, hip⟩

end section_name_26

def lattice_sum_closure_prop : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    divisibility_pair S Z a y e p m → divisibility_pair S Z b y' e' p m' → S.is_meet_generated y → S.is_meet_generated y' →
    divisibility_pair S Z (a + b) (y ⊞₂ y') (e + e' + S.beta_real_definition) p (m + m' + S.alpha_real_definition)

theorem lattice_sum_closure_proof : lattice_sum_closure_prop := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := sum_of_approximations_proof S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP theta_in_nonunits E hE => ?_⟩
  change dist (A.res_functorial_map P (y ⊞₂ y')) (S.construct_jacket_instance P E (a + b)) ≤ _
  rw [(S.minkowski_axiom P hP).add E a b hE.1]
  exact hT P hP theta_in_nonunits E hE

def lattice_distance_approximation_prop : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    divisibility_pair S Z a y e p m → divisibility_pair S Z b y' e' p m' → S.is_meet_generated y → S.is_meet_generated y' →
        siegel_lemma_approximation_property S Z p m'' →
    m + m' + m'' + S.alpha_real_definition < S.prime_count_in_range.card →
    |dist y y' - sqrt_bilinear_difference_lattice_approximation S a b| ≤ e + e' + S.beta_real_definition ∧
      |inner_product_form y y' - bilinear_form_sum_lattice_approximation S (fun x => (a x : ℝ)) fun x =>
                          (b x : ℝ)| ≤ e * sqrt_bilinear_difference_lattice_approximation S b 0 + e' * norm_from_origin y + S.beta_real_definition ^ 2 / 2

theorem lattice_distance_approximation_proof : lattice_distance_approximation_prop := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, E, hU, d₁, d₂, hd, hip⟩ := simultaneous_lattice_approximation h h' hy hy' hF hlt
  obtain ⟨hdist, -, gram_det_result⟩ := isometry_property_proved S P E a b hP hU
  have hnb := (isometry_property_proved S P E b a hP hU).2.1
  have hlip : dist (A.res_functorial_map P y) (A.res_functorial_map P y') ≤ dist y y' := by
    simpa using (adelic_structure.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul y y'
  have h_triple_bound_2 := adelic_structure.distance_increases_under_map_lattice_configuration_box_element P y y'
  constructor
  · have q := dist_dist_dist_le (A.res_functorial_map P y) (A.res_functorial_map P y') (S.construct_jacket_instance P E a) (S.construct_jacket_instance P E b)
    rw [Real.dist_eq] at q
    replace q := abs_le.1 q
    rw [← hdist, abs_le]
    constructor <;> linarith [q.1, q.2]
  · have i₁ := abs_le.1 (bregman_abs_lipschitz (A.res_functorial_map P y) (A.res_functorial_map P y') (S.construct_jacket_instance P E b))
    have i₂ := abs_le.1 (bregman_abs_lipschitz (S.construct_jacket_instance P E b) (A.res_functorial_map P y) (S.construct_jacket_instance P E a))
    rw [dist_symm_normed_cone_structure (S.construct_jacket_instance P E b), dist_symm_normed_cone_structure (S.construct_jacket_instance P E b), hnb] at i₂
    rw [adelic_structure.map_preserves_lattice_configuration_box_element_4] at i₁
    have m₁ : norm_from_origin y * dist (A.res_functorial_map P y') (S.construct_jacket_instance P E b) ≤ e' * norm_from_origin y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₂ (norm_nonneg_normed_cone_structure_2 _)
    have m₂ : sqrt_bilinear_difference_lattice_approximation S b 0 * dist (A.res_functorial_map P y) (S.construct_jacket_instance P E a) ≤ e * sqrt_bilinear_difference_lattice_approximation S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₁ (Real.sqrt_nonneg _)
    rw [← gram_det_result, abs_le]
    generalize S.beta_real_definition ^ 2 / 2 = t at hip ⊢
    constructor <;> linarith [i₁.1, i₁.2, i₂.1, i₂.2]

def lattice_single_point_bound_prop : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    divisibility_pair S Z a y e p m → siegel_lemma_approximation_property S Z p m'' → m + m'' < S.prime_count_in_range.card →
    |norm_from_origin y - sqrt_bilinear_difference_lattice_approximation S a 0| ≤ e ∧ |norm_from_origin y.shift_by_neg_mean - sqrt_bilinear_difference_lattice_approximation S a 0| ≤ e ∧ |y.step_mean| ≤ e

theorem lattice_single_point_bound_proof : lattice_single_point_bound_prop := by
  intro A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := approx_nonempty_below_card_multivariate_polynomial_homogeneous_3 S _ _ (approx_additive_proof S _ _ _ _ h hF) hlt
  have hd : dist (A.res_functorial_map P y) (S.construct_jacket_instance P E a) ≤ e := hT E hE
  have hn := (isometry_property_proved S P E a a hP hE.1).2.1
  have hm : (S.construct_jacket_instance P E a).step_mean = 0 := (S.minkowski_axiom P hP).mean E a hE.1
  have hyc : A.res_functorial_map P y.shift_by_neg_mean = (A.res_functorial_map P y).shift_by_neg_mean := by
    rw [show y.shift_by_neg_mean = y.bounded_shift (-y.step_mean) from rfl, adelic_structure.proj_translation, ← adelic_structure.projection_preserves_mean_and_support P y]
    rfl
  have h_valuation_bound_7 : (S.construct_jacket_instance P E a).shift_by_neg_mean = S.construct_jacket_instance P E a := by
    rw [show (S.construct_jacket_instance P E a).shift_by_neg_mean = (S.construct_jacket_instance P E a).bounded_shift (-(S.construct_jacket_instance P E a).step_mean) from rfl, hm,
        neg_zero]
    simp
  refine ⟨?_, ?_, lattice_point_distance_bound_lattice_approximation hP hE.1 hd⟩
  · rw [← adelic_structure.map_preserves_lattice_configuration_box_element_4 P y, ← hn]
    exact (abs_dist_sub_le _ _ 0).trans hd
  · rw [← adelic_structure.map_preserves_lattice_configuration_box_element_4 P y.shift_by_neg_mean, hyc, ← hn, ← h_valuation_bound_7]
    exact (abs_dist_sub_le _ _ 0).trans
      ((step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance (L := (A.res P).M.Sub Unit) (A.res P).mass _ _).trans hd)

def lattice_bilinear_form_approximation_prop : Prop :=
  ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → integer_field_index) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    divisibility_pair S Z a y e p m → divisibility_pair S Z b y' e' p m' → S.is_meet_generated y → S.is_meet_generated y' →
        siegel_lemma_approximation_property S Z p m'' →
    m + m' + m'' + S.alpha_real_definition < S.prime_count_in_range.card →
    |inner_product_form y.shift_by_neg_mean y'.shift_by_neg_mean - bilinear_form_sum_lattice_approximation S (fun x => (a x : ℝ)) fun x =>
                        (b x : ℝ)| ≤ e * sqrt_bilinear_difference_lattice_approximation S b 0 + e' * norm_from_origin y + S.beta_real_definition ^ 2 / 2 + e * e'

theorem lattice_bilinear_form_approximation_prop_proved : lattice_bilinear_form_approximation_prop := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  have hip := abs_le.1 (lattice_distance_approximation_proof S Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt).2
  obtain ⟨P, hP, E, hU, d₁, d₂, -⟩ := simultaneous_lattice_approximation h h' hy hy' hF hlt
  have integrality_result := lattice_point_distance_bound_lattice_approximation hP hU d₁
  have H_product_rule := abs_le.1 <| (abs_mul y.step_mean y'.step_mean).trans_le <|
    mul_le_mul integrality_result (lattice_point_distance_bound_lattice_approximation hP hU d₂) (abs_nonneg _) ((abs_nonneg _).trans integrality_result)
  rw [step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction (show entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 from A.mass), abs_le]
  generalize S.beta_real_definition ^ 2 / 2 = t at hip ⊢
  constructor <;> linarith [hip.1, hip.2, H_product_rule.1, H_product_rule.2]

end multivariate_polynomial_homogeneous.lattice_approximation
