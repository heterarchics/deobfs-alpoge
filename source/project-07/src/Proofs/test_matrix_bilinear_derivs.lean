module
public import Proofs.bivariate_poly_density
public import Proofs.bilinear_expansion_coefficients

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main.test_matrix_bilinear_expansion
open MvPolynomial

def test_matrix_r (r : ℝ) : ℕ → ℕ → ℝ := fun i j =>
  if i = 3 ∧ j = 1 then 1 else if i = 0 ∧ j = 3 then -r else 0

def coeff_matrix_from_poly (g : lie_adjoint_and_bilinear_forms) : ℕ → ℕ → ℝ := fun i j =>
  ((g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) : ℚ) : ℝ)

theorem test_matrix_weighted_degree_bound_54 (r : ℝ) : weighted_degree_bound_test_matrix_bilinear_expansion (test_matrix_r r) 54 := by
  intro i j h
  simp only [test_matrix_r] at h
  split_ifs at h with h1 h2
  · omega
  · omega
  · exact absurd rfl h

theorem test_matrix_eval (r u v : ℝ) : bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r) u v = u ^ 3 * v - r * v ^ 3 := by
  simp [bilinear_form_eval_test_matrix_bilinear_expansion, test_matrix_r, Finset.sum_range_succ]
  ring

theorem test_matrix_partial_deriv_10 (r u v : ℝ) :
    partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r) 1 0 u v = 3 * u ^ 2 * v := by
  simp [partial_derivative_coeff_test_matrix_bilinear_expansion, test_matrix_r, Finset.sum_range_succ]

theorem test_matrix_partial_deriv_01 (r u v : ℝ) :
    partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r) 0 1 u v = u ^ 3 - 3 * r * v ^ 2 := by
  simp [partial_derivative_coeff_test_matrix_bilinear_expansion, test_matrix_r, Finset.sum_range_succ]
  ring

theorem bilinear_form_2_0_eval (r u v : ℝ) :
    partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r) 2 0 u v = 3 * u * v := by
  simp [partial_derivative_coeff_test_matrix_bilinear_expansion, test_matrix_r, Finset.sum_range_succ]

theorem bilinear_form_1_1_eval (r u v : ℝ) :
    partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r) 1 1 u v = 3 * u ^ 2 := by
  simp [partial_derivative_coeff_test_matrix_bilinear_expansion, test_matrix_r, Finset.sum_range_succ]

theorem bilinear_form_0_2_eval (r u v : ℝ) :
    partial_derivative_coeff_test_matrix_bilinear_expansion (test_matrix_r r) 0 2 u v = -(3 * r * v) := by
  simp only [partial_derivative_coeff_test_matrix_bilinear_expansion, test_matrix_r, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]
  exact Or.inl (mul_comm r 3)

theorem finsupp_single_sum_eval_test_matrix_bilinear_expansion (i j : ℕ) :
    (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 0 = i ∧
      (Finsupp.single 0 i + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = j := by
  simp

theorem support_bound_implies_degree_bound {g : lie_adjoint_and_bilinear_forms} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) :
    weighted_degree_bound_test_matrix_bilinear_expansion (coeff_matrix_from_poly g) 48 := by
  intro i j h
  have hc : g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) ≠ 0 := by
    intro h0
    exact h (by simp [coeff_matrix_from_poly, h0])
  have hm := hg _ (MvPolynomial.mem_support_iff.mpr hc)
  obtain ⟨h0, h1⟩ := finsupp_single_sum_eval_test_matrix_bilinear_expansion i j
  rw [h0, h1] at hm
  omega

theorem eval_as_double_sum {g : lie_adjoint_and_bilinear_forms} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) (a b : ℚ) :
    eval ![a, b] g = ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 4,
      g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * a ^ i * b ^ j := by
  classical
  set e : ℕ × ℕ → (Fin 2 →₀ ℕ) := fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2
  have he : Set.InjOn e ↑(Finset.range 5 ×ˢ Finset.range 4) := by
    intro p _ q _ h
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
    have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simp only [e, (finsupp_single_sum_eval_test_matrix_bilinear_expansion _ _).1, (finsupp_single_sum_eval_test_matrix_bilinear_expansion _ _).2] at h0 h1
    exact Prod.ext h0 h1
  have hsub : g.support ⊆ (Finset.range 5 ×ˢ Finset.range 4).image e := by
    intro m hm
    have := hg m hm
    refine Finset.mem_image.mpr ⟨(m 0, m 1), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · ext k
      fin_cases k <;> simp [e]
  rw [MvPolynomial.eval_eq', ← Finset.sum_product' (f := fun i j =>
    g.coeff (Finsupp.single 0 i + Finsupp.single 1 j) * a ^ i * b ^ j)]
  rw [Finset.sum_subset hsub, Finset.sum_image he]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [e, Fin.prod_univ_two, (finsupp_single_sum_eval_test_matrix_bilinear_expansion _ _).1,
      (finsupp_single_sum_eval_test_matrix_bilinear_expansion _ _).2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]

theorem val_eq_2 {g : lie_adjoint_and_bilinear_forms} (hg : ∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) (r : ℚ) (z : ℤ × ℤ) :
    ((val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) z : ℚ) : ℝ) =
      bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + coeff_matrix_from_poly g) (z.1 : ℝ) (z.2 : ℝ) := by
  rw [base_additive, test_matrix_eval]
  have complex_sign_to_zmod2 : val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) z =
      (z.2 : ℚ) * ((z.1 : ℚ) ^ 3 - r * (z.2 : ℚ) ^ 2) + eval ![(z.1 : ℚ), (z.2 : ℚ)] g := by
    simp [val, ev]
  rw [complex_sign_to_zmod2, eval_as_double_sum hg]
  simp only [bilinear_form_eval_test_matrix_bilinear_expansion, coeff_matrix_from_poly]
  push_cast
  ring

def sandwich_condition (e s u v : ℝ) : Prop :=
  e * s ^ 12 ≤ u ∧ e * u ≤ s ^ 12 ∧ e * s ^ 18 ≤ v ∧ e * v ≤ s ^ 18

theorem abs_bound_from_sandwich {e t x : ℝ} (he : 0 < e) (ht : 0 ≤ t) (hx : e * t ≤ x)
    (hx' : e * x ≤ t) : |x| ≤ (1 + 1 / e) * t := by
  have hx0 : 0 ≤ x := le_trans (mul_nonneg he.le ht) hx
  rw [abs_of_nonneg hx0]
  have h1 : x ≤ 1 / e * t := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ he, mul_comm]
    exact hx'
  nlinarith

theorem sandwich_condition.bounded_by_card_product {e s u v : ℝ} (he : 0 < e) (hs : 1 ≤ s) (h : sandwich_condition e s u v) :
    |u| ≤ (1 + 1 / e) * s ^ 12 ∧ |v| ≤ (1 + 1 / e) * s ^ 18 := by
  have hs0 : 0 ≤ s := by linarith
  exact ⟨abs_bound_from_sandwich he (pow_nonneg hs0 _) h.1 h.2.1,
    abs_bound_from_sandwich he (pow_nonneg hs0 _) h.2.2.1 h.2.2.2⟩

theorem cubic_form_bound_test_matrix_bilinear_expansion {γ : ℕ → ℕ → ℝ} (hγ : weighted_degree_bound_test_matrix_bilinear_expansion γ 48) {e : ℝ} (he : 0 < e) (r : ℝ) :
    ∃ K₁ : ℝ, ∀ s u v : ℝ, 1 ≤ s → sandwich_condition e s u v → |bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) u v| ≤ s ^ 27 →
      |u ^ 3 - r * v ^ 2| ≤ K₁ * s ^ 30 := by
  set K : ℝ := 1 + 1 / e with h_k_def_2
  set B : ℝ := norm_sum_coefficients γ * K ^ 7 with b_def
  refine ⟨(1 + B) / e, fun s u v hs height_product_bound_height_invariance_and_dependence complex_sign_to_zmod2 => ?_⟩
  obtain ⟨hu, boolean_component_weight⟩ := height_product_bound_height_invariance_and_dependence.bounded_by_card_product he hs
  have hK : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hP : |bilinear_form_eval_test_matrix_bilinear_expansion γ u v| ≤ B * s ^ 48 := by
    have := bilinear_coefficient_bound hγ 0 0 hK hs hu boolean_component_weight
    simpa [coefficient_00_equals_base, b_def] using this
  have hsplit : bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) u v = v * (u ^ 3 - r * v ^ 2) + bilinear_form_eval_test_matrix_bilinear_expansion γ u v := by
    rw [base_additive, test_matrix_eval]
    ring
  have hs0 : 0 < s := by linarith
  have transcendence_linear_dependence_from_unique_derivation : 0 < e * s ^ 18 := by positivity
  have cons_le_sum_pairs : 0 < v := lt_of_lt_of_le transcendence_linear_dependence_from_unique_derivation height_product_bound_height_invariance_and_dependence.2.2.1
  have h_exp_lower_bound : s ^ 27 ≤ s ^ 48 := pow_le_pow_right₀ hs (by norm_num)
  have log_bound : v * |u ^ 3 - r * v ^ 2| ≤ (1 + B) * s ^ 48 := by
    have habs : |v * (u ^ 3 - r * v ^ 2)| ≤
        |bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) u v| + |bilinear_form_eval_test_matrix_bilinear_expansion γ u v| := by
      have : v * (u ^ 3 - r * v ^ 2) = bilinear_form_eval_test_matrix_bilinear_expansion (test_matrix_r r + γ) u v - bilinear_form_eval_test_matrix_bilinear_expansion γ u v := by
        rw [hsplit]
        ring
      rw [this]
      exact abs_sub _ _
    rw [abs_mul, abs_of_pos cons_le_sum_pairs] at habs
    linarith
  have ideal_restriction_norm_bound : e * s ^ 18 * |u ^ 3 - r * v ^ 2| ≤ v * |u ^ 3 - r * v ^ 2| :=
    mul_le_mul_of_nonneg_right height_product_bound_height_invariance_and_dependence.2.2.1 (abs_nonneg _)
  have hgoal : |u ^ 3 - r * v ^ 2| * (e * s ^ 18) ≤ (1 + B) / e * s ^ 30 * (e * s ^ 18) := by
    have fiber_product_construction : (1 + B) / e * s ^ 30 * (e * s ^ 18) = (1 + B) * s ^ 48 := by
      field_simp
    rw [fiber_product_construction]
    linarith
  exact le_of_mul_le_mul_right hgoal transcendence_linear_dependence_from_unique_derivation

end bounded_height_framework.valid_construction.hilbert_irreducibility_main.test_matrix_bilinear_expansion
