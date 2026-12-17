import Proofs.deriv_eval_leibniz
import Proofs.poly_coefficient_norm_bounds

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle.mv_poly_derivations_coefficient_bounds

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

abbrev flat_data_structure (ι κ μ ν : Type) : Type := (ι × ι) ⊕ ((κ × μ) × ι) ⊕ ν

structure matrix_step_function_data_structure (ι κ μ ν F : Type) [Field F] where
  p : κ → μ → MvPolynomial ι ℤ
  e : κ → ℕ
  f : ν → MvPolynomial ι ℤ × MvPolynomial ι ℤ
  n : ν → ℕ
  y : ι → F
  b₀ : ι
  hb₀ : y b₀ ≠ 0

namespace matrix_step_function_data_structure

variable {ι κ μ ν F : Type} [Field F] (D : matrix_step_function_data_structure ι κ μ ν F)

def color_count : flat_data_structure ι κ μ ν → MvPolynomial ι ℤ :=
  Sum.elim (fun c => X c.1) (Sum.elim (fun c => D.p c.1.1 c.1.2) fun i => (D.f i).1)

def den : flat_data_structure ι κ μ ν → MvPolynomial ι ℤ :=
  Sum.elim (fun c => X c.2) (Sum.elim (fun c => X c.2 ^ D.e c.1.1) fun i => (D.f i).2)

def degree_2 : flat_data_structure ι κ μ ν → ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun c => D.e c.1.1) D.n)

def T : Type := {c : flat_data_structure ι κ μ ν // aeval D.y (D.color_count c) ≠ 0 ∧ aeval D.y (D.den c) ≠ 0}

open Classical in
instance [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] : Fintype D.T := Subtype.fintype _

def x (l : D.T) : F := aeval D.y (D.color_count l.1) / aeval D.y (D.den l.1)

theorem eval_ratio_nonzero (l : D.T) : D.x l ≠ 0 := div_ne_zero l.2.1 l.2.2

theorem eval_ratio_mul_denom (l : D.T) : D.x l * aeval D.y (D.den l.1) = aeval D.y (D.color_count l.1) :=
  div_mul_cancel₀ _ l.2.2

def t : ι → F := (D.y D.b₀)⁻¹ • D.y

theorem scaled_t_equals_y : D.y D.b₀ • D.t = D.y := smul_inv_smul₀ D.hb₀ D.y

theorem t_pointwise (a : ι) : D.t a = D.y a / D.y D.b₀ := by
  simp [t, div_eq_inv_mul]

def ratio_def (a : ι) (h : D.y a ≠ 0) : D.T := ⟨.inl (a, D.b₀), by simp [color_count, den, h, D.hb₀]⟩

theorem eval_T_from_nonzero_eq_t (a : ι) (h : D.y a ≠ 0) : D.x (D.ratio_def a h) = D.t a := by
  simp [x, ratio_def, color_count, den, t_pointwise]

open Classical in
def φ (a : ι) : MvPolynomial D.T ℤ := if h : D.y a ≠ 0 then X (D.ratio_def a h) else 0

theorem phi_is_zero_or_X (a : ι) : D.φ a = 0 ∨ ∃ l, D.φ a = X l := by
  unfold φ
  split_ifs with h
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

theorem aeval_phi_eq_t (a : ι) : aeval D.x (D.φ a) = D.t a := by
  unfold φ
  split_ifs with h
  · rw [aeval_X, eval_T_from_nonzero_eq_t]
  · rw [map_zero, t_pointwise, not_not.mp h, zero_div]

def v_aux [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (V : D.T → F) (a : ι) : F := one_point_from_gamma D.x V (D.φ a)

def v [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (V : D.T → F) : ι → F := D.y D.b₀ • D.v_aux V

def rel (l : D.T) : MvPolynomial D.T ℤ := X l * bind₁ D.φ (D.den l.1) - bind₁ D.φ (D.color_count l.1)

section Fin

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem derivative_nonzero_index_eq_substitution (V : D.T → F) (a : ι) (h : D.y a ≠ 0) : D.v_aux V a = V (D.ratio_def a h) := by
  unfold v_aux φ
  rw [dif_pos h, formal_derivative_eval_X]

theorem derivative_nonzero_index_zero_case (V : D.T → F) (a : ι) (h : D.y a = 0) : D.v_aux V a = 0 := by
  unfold v_aux φ
  rw [dif_neg (not_not.mpr h), ← C_0, formal_derivative_eval_const]

theorem aeval_bind_one_eq_aeval_t (P : MvPolynomial ι ℤ) : aeval D.x (bind₁ D.φ P) = aeval D.t P := by
  rw [aeval_bind₁, show (fun a => aeval D.x (D.φ a)) = D.t from funext D.aeval_phi_eq_t]

theorem valuation_bind_one_commutes (V : D.T → F) (P : MvPolynomial ι ℤ) : one_point_from_gamma D.x V (bind₁ D.φ P) = one_point_from_gamma D.t (D.v_aux V) P := by
  rw [derivative_commutes_with_bind, show (fun a => aeval D.x (D.φ a)) = D.t from funext D.aeval_phi_eq_t]
  rfl

theorem aeval_homogeneous_degree_scaling {m : ℕ} {P : MvPolynomial ι ℤ} (hP : P.IsHomogeneous m) :
    aeval D.y P = D.y D.b₀ ^ m * aeval D.t P := by
  have h := aeval_homogeneous_scaling hP (D.y D.b₀) D.t
  rw [D.scaled_t_equals_y] at h
  exact h

theorem valuation_homogeneous_degree_scaling (V : D.T → F) {m : ℕ} {P : MvPolynomial ι ℤ} (hP : P.IsHomogeneous m) :
    one_point_from_gamma D.y (D.v V) P = D.y D.b₀ ^ m * one_point_from_gamma D.t (D.v_aux V) P := by
  have h := derivative_homogeneous_scaling hP (D.y D.b₀) D.t (D.v_aux V)
  rw [D.scaled_t_equals_y] at h
  exact h

theorem num_den_homogeneous (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j))
    (hf : ∀ i, (D.f i).1.IsHomogeneous (D.n i) ∧ (D.f i).2.IsHomogeneous (D.n i)) (c : flat_data_structure ι κ μ ν) :
    (D.color_count c).IsHomogeneous (D.degree_2 c) ∧ (D.den c).IsHomogeneous (D.degree_2 c) := by
  rcases c with ⟨a, b⟩ | ⟨⟨j, k⟩, b⟩ | i
  · exact ⟨isHomogeneous_X ℤ a, isHomogeneous_X ℤ b⟩
  · have h := (isHomogeneous_X ℤ b).pow (D.e j)
    rw [one_mul] at h
    exact ⟨hp j k, h⟩
  · exact hf i

theorem num_den_divisibility {g : ℕ} (hg : 1 ≤ g) (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ bounded_height_number_field_structure g (D.p j k))
    (hf : ∀ i, bounded_height_number_field_structure g (D.f i).1 ∧ bounded_height_number_field_structure g (D.f i).2) (c : flat_data_structure ι κ μ ν) (hc : D.color_count c ≠ 0) :
    bounded_height_number_field_structure g (D.color_count c) ∧ bounded_height_number_field_structure g (D.den c) := by
  rcases c with ⟨a, b⟩ | ⟨⟨j, k⟩, b⟩ | i
  · exact ⟨degree_of_variable a hg, degree_of_variable b hg⟩
  · refine ⟨(hp j k).2, monomial_genericity b ?_⟩
    have h := (hp j k).1.totalDegree hc
    rw [← h]
    exact (hp j k).2.1
  · exact hf i

theorem numerator_nonzero_diophantine_height_ratio_construction (l : D.T) : D.color_count l.1 ≠ 0 := fun h => l.2.1 (by rw [h, map_zero])

theorem relation_divisibility_increment {g : ℕ} (hg : 1 ≤ g) (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ bounded_height_number_field_structure g (D.p j k))
    (hf : ∀ i, bounded_height_number_field_structure g (D.f i).1 ∧ bounded_height_number_field_structure g (D.f i).2) (l : D.T) : bounded_height_number_field_structure (g + 1) (D.rel l) :=
  have h := D.num_den_divisibility hg hp hf l.1 (D.numerator_nonzero_diophantine_height_ratio_construction l)
  sum_equiv_valuation_bound (bounded_degree_bind1 h.1 D.φ D.phi_is_zero_or_X) (bounded_degree_bind1 h.2 D.φ D.phi_is_zero_or_X) l

theorem relation_vanishes_under_aeval (hom : ∀ c, (D.color_count c).IsHomogeneous (D.degree_2 c) ∧ (D.den c).IsHomogeneous (D.degree_2 c)) (l : D.T) :
    aeval D.x (D.rel l) = 0 := by
  obtain ⟨hN, hD⟩ := hom l.1
  unfold rel
  rw [map_sub, map_mul, aeval_X, D.aeval_bind_one_eq_aeval_t, D.aeval_bind_one_eq_aeval_t]
  have h : D.y D.b₀ ^ D.degree_2 l.1 * (D.x l * aeval D.t (D.den l.1) - aeval D.t (D.color_count l.1)) = 0 := by
    have hx := D.eval_ratio_mul_denom l
    rw [D.aeval_homogeneous_degree_scaling hD, D.aeval_homogeneous_degree_scaling hN] at hx
    linear_combination hx
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ D.hb₀)

theorem matrix_extension (hom : ∀ c, (D.color_count c).IsHomogeneous (D.degree_2 c) ∧ (D.den c).IsHomogeneous (D.degree_2 c)) {g : ℕ}
    (V : D.T → F) (hV : tangent_direction_condition g D.x V) (hrel : ∀ l, bounded_height_number_field_structure g (D.rel l)) (l : D.T) :
    V l = (one_point_from_gamma D.y (D.v V) (D.color_count l.1) * aeval D.y (D.den l.1) -
      aeval D.y (D.color_count l.1) * one_point_from_gamma D.y (D.v V) (D.den l.1)) / aeval D.y (D.den l.1) ^ 2 := by
  obtain ⟨hN, hD⟩ := hom l.1
  have h0 := hV _ (hrel l) (D.relation_vanishes_under_aeval hom l)
  unfold rel at h0
  rw [evaluation_subtractive_mv_poly_derivations_coefficient_bounds, evaluation_leibniz_rule, formal_derivative_eval_X, aeval_X, D.aeval_bind_one_eq_aeval_t, D.valuation_bind_one_commutes, D.valuation_bind_one_commutes] at h0
  have h1 : V l * aeval D.y (D.den l.1) + D.x l * one_point_from_gamma D.y (D.v V) (D.den l.1) -
      one_point_from_gamma D.y (D.v V) (D.color_count l.1) = 0 := by
    rw [D.aeval_homogeneous_degree_scaling hD, D.valuation_homogeneous_degree_scaling V hD, D.valuation_homogeneous_degree_scaling V hN]
    linear_combination D.y D.b₀ ^ D.degree_2 l.1 * h0
  rw [eq_div_iff (pow_ne_zero 2 l.2.2)]
  linear_combination aeval D.y (D.den l.1) * h1 - one_point_from_gamma D.y (D.v V) (D.den l.1) * D.eval_ratio_mul_denom l

theorem valuation_vanishing_homogeneous {g : ℕ} (V : D.T → F) (hV : tangent_direction_condition g D.x V) {r : MvPolynomial ι ℤ} {m : ℕ}
    (hr : r.IsHomogeneous m) (hb : bounded_height_number_field_structure g r) (h0 : aeval D.y r = 0) : one_point_from_gamma D.y (D.v V) r = 0 := by
  have h1 : aeval D.x (bind₁ D.φ r) = 0 := by
    rw [D.aeval_bind_one_eq_aeval_t]
    have h := D.aeval_homogeneous_degree_scaling hr
    rw [h0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ D.hb₀)
  have h2 := hV _ (bounded_degree_bind1 hb D.φ D.phi_is_zero_or_X) h1
  rw [D.valuation_bind_one_commutes] at h2
  rw [D.valuation_homogeneous_degree_scaling V hr, h2, mul_zero]

end Fin

end matrix_step_function_data_structure

end bounded_height_framework.height_conjecture_bundle.mv_poly_derivations_coefficient_bounds
