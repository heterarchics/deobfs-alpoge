import Proofs.message_encoding_function
import Proofs.scheme_section_evaluation_2

namespace matrix_quadratic_forms_2.height_approximation_main.surjectivity_of_witness_map

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_spec CategoryTheory

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {m g k : ℕ} {c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)}
  {u : (Fin g → ℂ) →+ valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))}

private abbrev coeff_in_W_of_sum_mem (c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)) : affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private theorem ex_add_homomorphism_gauss_sum_cover_periodicity (s t : ℂ) : ex (s + t) = ex s * ex t := by rw [ex, ex, ex, mul_add, Complex.exp_add]

private theorem ex_neg_inverse (t : ℂ) : ex t * ex (-t) = 1 := by
  rw [← ex_add_homomorphism_gauss_sum_cover_periodicity, add_neg_cancel, ex, mul_zero, Complex.exp_zero]

private theorem exponent_zero_equals_one : ex 0 = 1 := by rw [ex, mul_zero, Complex.exp_zero]

private theorem ex_mul_four (t : ℂ) : ex (4 * t) = ex t ^ 4 := by
  rw [show (4 : ℂ) * t = t + t + t + t by ring]
  simp only [ex_add_homomorphism_gauss_sum_cover_periodicity]
  ring

private theorem sym_antisymmetric_theta_exponential_symmetry (a b : V (Fin g)) : sym a b = -sym b a := by simp [sym, dotProduct_comm]

private theorem sym_neg_neg (a b : V (Fin g)) : sym (-a) (-b) = sym a b := by simp [sym]

theorem witness_nonzero (Z : abelian_cover_data c u k) (a : V (Fin g)) : (fun i => Z.form i a) ≠ 0 := by
  obtain ⟨j, -, hj, -⟩ := Z.variable_inclusion_map_substitution_polynomial_construction a
  intro h
  exact hj.ne_zero (congrFun h j)

theorem cover_equal_if_forms_proportional (Z : abelian_cover_data c u k) {a b : V (Fin g)} {κ : ℂ} (h : ∀ i, Z.form i a = κ * Z.form i b) :
    Z.cover a = Z.cover b := by
  have infinite_place_coefficient_data : κ ≠ 0 := by
    rintro rfl
    exact witness_nonzero Z a (funext fun i => by simpa using h i)
  have hb : (coeff_in_W_of_sum_mem c).tale_point_data (Z.cover b).additive_spec_hom_left_component fun i => Z.form i a :=
    (affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul (coeff_in_W_of_sum_mem c) (Z.variable_inclusion_map_substitution_polynomial_construction b)).2 ⟨Units.mk0 κ infinite_place_coefficient_data, funext fun i => by
      simp [h i, Units.smul_def]⟩
  exact valuation_ring_structure.ext (congrArg (·.left) (affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.ext (coeff_in_W_of_sum_mem c) (P := (Z.cover a).hom) (Q := (Z.cover b).hom)
    (Z.variable_inclusion_map_substitution_polynomial_construction a) hb))

theorem ring_aut_form_scaling (Z : abelian_cover_data c u k) {σ : RingAut ℂ} {a a' : V (Fin g)}
    (h : Z.row_op_closed_property σ a a') : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i, σ (Z.form i a) = κ * Z.form i a' := by
  have k₁ := affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.map (coeff_in_W_of_sum_mem c) (σ : ℂ →+* ℂ) (Z.variable_inclusion_map_substitution_polynomial_construction a)
  have k₂ : (coeff_in_W_of_sum_mem c).tale_point_data (Z.cover a').additive_spec_hom_left_component fun i => (σ : ℂ →+* ℂ) (Z.form i a) := by
    unfold abelian_cover_data.row_op_closed_property at h
    rw [h]
    exact k₁
  obtain ⟨κ, hκ⟩ := (affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul (coeff_in_W_of_sum_mem c) (Z.variable_inclusion_map_substitution_polynomial_construction a')).1 k₂
  exact ⟨κ, κ.ne_zero, fun i => by simpa [Units.smul_def] using congrFun hκ i⟩

private theorem form_translation_formula (Z : abelian_cover_data c u k) {l : V (Fin g)} {χ : ℂ} (hχ : ∀ i, sqrt_eight_lambda_eta 1 l (Z.form i) = χ • Z.form i)
    (i : Fin m) (x : V (Fin g)) : Z.form i (x + l) = χ * ex (sym x l) * Z.form i x := by
  have e₁ := congrFun (hχ i) x
  simp only [sqrt_eight_lambda_eta, Complex.ofReal_one, one_mul, Pi.smul_apply, smul_eq_mul] at e₁
  rw [sym_antisymmetric_theta_exponential_symmetry l x, Complex.ofReal_neg] at e₁
  have e₂ := ex_neg_inverse (sym x l : ℂ)
  linear_combination ex (sym x l : ℂ) * e₁ - Z.form i (x + l) * e₂

theorem multi_form_translation_formula (Z : abelian_cover_data c u k) {l : V (Fin g)} (hl : Z.cover l = 0) (i : Fin 4 → Fin m) (a : V (Fin g)) :
    Z.quartic_form_product i (a + l) = ex (4 * sym a l) * Z.quartic_form_product i a := by
  obtain ⟨χ, hχ⟩ := Z.periodic l hl
  obtain ⟨χ', hχ'⟩ := Z.periodic (-l) (by rw [map_neg, hl, neg_zero])
  have one : χ * χ' = 1 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (witness_nonzero Z 0)
    have e₁ := form_translation_formula Z hχ' j l
    have e₂ := form_translation_formula Z hχ j 0
    rw [add_neg_cancel] at e₁
    rw [zero_add] at e₂
    have s₁ : sym l (-l) = 0 := by
      unfold sym
      rw [Prod.snd_neg, Prod.fst_neg, dotProduct_neg, dotProduct_neg, dotProduct_comm l.2 l.1]
      ring
    have s₂ : sym (0 : V (Fin g)) l = 0 := by simp [sym]
    rw [s₁, Complex.ofReal_zero, exponent_zero_equals_one] at e₁
    rw [s₂, Complex.ofReal_zero, exponent_zero_equals_one] at e₂
    have : (χ * χ' - 1) * Z.form j 0 = 0 := by linear_combination -e₁ - χ' * e₂
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hj)
  have fa (x : Fin m) : Z.form x (a + l) = χ * ex (sym a l) * Z.form x a := form_translation_formula Z hχ x a
  have fb (x : Fin m) : Z.form x (-(a + l)) = χ' * ex (sym a l) * Z.form x (-a) := by
    rw [neg_add, form_translation_formula Z hχ' x (-a), sym_neg_neg]
  simp only [abelian_cover_data.quartic_form_product, fa, fb, ex_mul_four]
  linear_combination (χ * χ' + 1) * ex (sym a l) ^ 4 * (Z.form (i 0) a * Z.form (i 1) (-a) *
    (Z.form (i 2) a * Z.form (i 3) (-a))) * one

theorem multi_form_nonvanishing (Z : abelian_cover_data c u k) (a : V (Fin g)) : ∃ i, Z.quartic_form_product i a ≠ 0 := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 (witness_nonzero Z a)
  obtain ⟨i₁, h₁⟩ := Function.ne_iff.1 (witness_nonzero Z (-a))
  refine ⟨![i₀, i₁, i₀, i₁], ?_⟩
  simp only [abelian_cover_data.quartic_form_product, Matrix.cons_val] at *
  simp_all

theorem cover_equal_if_multi_forms_proportional (Z : abelian_cover_data c u k) {a b : V (Fin g)} {μ : ℂ}
    (h : ∀ i, Z.quartic_form_product i a = μ * Z.quartic_form_product i b) : Z.cover a = Z.cover b := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 (witness_nonzero Z b)
  obtain ⟨i₁, h₁⟩ := Function.ne_iff.1 (witness_nonzero Z (-b))
  have hx (x : Fin m) : Z.form x a * (Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a)) =
      μ * (Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b)) * Z.form x b := by
    have := h ![x, i₁, i₀, i₁]
    simp only [abelian_cover_data.quartic_form_product, Matrix.cons_val] at this
    linear_combination this
  have β₀ : Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b) ≠ 0 := by simp_all
  have μ₀ : μ ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := multi_form_nonvanishing Z a
    exact hi (by simpa using h i)
  have α₀ : Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a) ≠ 0 := by
    refine right_ne_zero_of_mul (a := Z.form i₀ a) fun q => ?_
    rw [hx i₀] at q
    simp_all
  refine cover_equal_if_forms_proportional Z (κ := μ * (Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b)) /
    (Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a))) fun x => ?_
  rw [div_mul_eq_mul_div, eq_div_iff α₀]
  exact hx x

end matrix_quadratic_forms_2.height_approximation_main.surjectivity_of_witness_map
