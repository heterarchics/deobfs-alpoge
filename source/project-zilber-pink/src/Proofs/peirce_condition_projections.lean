import Proofs.adjoint_trace_form

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace almost_complex_lattice_automorphic.L
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H H' W g g' : 𝔸}

def p_plus (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H + H * H)
def p_minus (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H * H - H)
def peirce_condition (H v : 𝔸) : Prop := p_plus H * v * (1 - p_plus H) = 0 ∧ (1 - p_minus H) * v * p_minus H = 0

theorem h_times_p_minus_identity (h : H * H * H = H) : H * p_minus H = -p_minus H := by
  linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • h
theorem h_times_p_plus_identity (h : H * H * H = H) : H * p_plus H = p_plus H := by
  linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • h
theorem indicator_energy_bound (h : H * H * H = H) (e : H * W - W * H = -W) : W * p_minus H = 0 ∧ p_plus H * W = 0 ∧ W ^ 3 = 0 := by
  have matrix_right_inverse : W * p_minus H = 0 := by
    linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + H * H * e + H * e * (H - 1) + e * (H - 1) * (H - 1) - e)
  have matrix_left_inverse : W * W * H = W * W := by
    linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      W * matrix_right_inverse - matrix_right_inverse * W + (2 : ℂ)⁻¹ • (W * H * e + W * e * (H - 1) - W * e)
  refine ⟨matrix_right_inverse, ?_, ?_⟩
  · linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + e * H * H + (H + 1) * e * H + (H + 1) * (H + 1) * e - e)
  · linear_combination (norm := noncomm_ring) W * matrix_left_inverse - matrix_left_inverse * W + W * W * e
theorem to_module_map (h : H * H * H = H) (e : H * H' - H' * H = H - H') : p_plus H * p_plus H' = p_plus H ∧ p_minus H' * p_minus H = p_minus H := by
  obtain ⟨matrix_right_inverse, matrix_left_inverse, -⟩ := indicator_energy_bound (W := H' - H) h (by linear_combination (norm := noncomm_ring) e)
  have a : p_plus H * H' = p_plus H := by
    linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) matrix_left_inverse + (2 : ℂ)⁻¹ • h
  have b : H' * p_minus H = -p_minus H := by
    linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) matrix_right_inverse + (2 : ℂ)⁻¹ • h
  generalize p_plus H = P at a ⊢
  generalize p_minus H = Q at b ⊢
  constructor
  · linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (a + a * H' + a)
  · linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (H' * b - b - b)
theorem swap_flag (e : H * H' - H' * H = H - H') : H' * H - H * H' = H' - H := by rw [← neg_sub, e, neg_sub]
theorem peirce_condition.transpose_2 (h : H * H * H = H) (h' : H' * H' * H' = H') (e : H * H' - H' * H = H - H') {v : 𝔸} (k : peirce_condition H v) : peirce_condition H' v := by
  obtain ⟨f1, f2⟩ := to_module_map h e
  obtain ⟨l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := to_module_map h' (swap_flag e)
  constructor
  · linear_combination (norm := noncomm_ring) p_plus H' * k.1 * (1 - p_plus H') - l_fixes_vector_c * v * (1 - p_plus H') - p_plus H' * p_plus H * v * f1
  · linear_combination (norm := noncomm_ring) (1 - p_minus H') * k.2 * p_minus H' - (1 - p_minus H') * v * bracket_mul_vec_commute_phi - f2 * v * p_minus H * p_minus H'
theorem conjugation_preserves_cubic (e : g' * g = 1) (h : H * H * H = H) : g * H * g' * (g * H * g') * (g * H * g') = g * H * g' := by
  linear_combination (norm := noncomm_ring) g * h * g' + g * H * e * H * g' * g * H * g' + g * H * H * e * H * g'
theorem conjugation_equivariance_simultaneous_diagonalization_lie_2 (e : g' * g = 1) : p_plus (g * H * g') = g * p_plus H * g' := by
  linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (g * H * e * H * g')
theorem conjugation_equivariance_simultaneous_diagonalization_lie_3 (e : g' * g = 1) : p_minus (g * H * g') = g * p_minus H * g' := by
  linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (g * H * e * H * g')
theorem conjugated_predicate_equivalence (e : g' * g = 1) (e' : g * g' = 1) (v : 𝔸) : peirce_condition (g * H * g') v ↔ peirce_condition H (g' * v * g) := by
  have z : ∀ X, g * X * g' = 0 ↔ X = 0 := fun X => ⟨fun h => by
    linear_combination (norm := noncomm_ring) g' * h * g - e * X * g' * g - X * e, fun h => by rw [h, mul_zero, zero_mul]⟩
  rw [peirce_condition, peirce_condition, conjugation_equivariance_simultaneous_diagonalization_lie_2 e, conjugation_equivariance_simultaneous_diagonalization_lie_3 e, ← z (p_plus H * _ * _), ← z ((1 - p_minus H) * _ * _)]
  generalize p_plus H = P
  generalize p_minus H = Q
  refine and_congr (Eq.congr_left ?_) (Eq.congr_left ?_)
  · linear_combination (norm := noncomm_ring) -(g * P * g' * v * e')
  · linear_combination (norm := noncomm_ring) -(e' * v * g * Q * g')

def truncated_expansion (A : 𝔸) : 𝔸 := 1 + A + (2 : ℂ)⁻¹ • A ^ 2
theorem truncated_expansion_inverse {A : 𝔸} (h : A ^ 3 = 0) : truncated_expansion A * truncated_expansion (-A) = 1 := by
  simp only [truncated_expansion]
  linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (4 : ℂ)⁻¹ • (h * A)
theorem truncated_expansion_additive {A B : 𝔸} (c : A * B = B * A) (t1 : A * B * B = 0) (t2 : A * A * B = 0) : truncated_expansion (A + B) = truncated_expansion A * truncated_expansion B := by
  simp only [truncated_expansion]
  linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) -((2 : ℂ)⁻¹ • (c + t1 + t2)) - (4 : ℂ)⁻¹ • (t2 * B)
theorem truncated_expansion_conjugation_formula {A X : 𝔸} (h : A ^ 3 = 0)
    (a : A * (A * (A * X - X * A) - (A * X - X * A) * A) - (A * (A * X - X * A) - (A * X - X * A) * A) * A = 0) :
    truncated_expansion A * X = (X + (A * X - X * A) + (2 : ℂ)⁻¹ • (A * (A * X - X * A) - (A * X - X * A) * A)) * truncated_expansion A := by
  have r : A * A * X * A = A * X * A * A := by
    linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (3 : ℂ)⁻¹ • (h * X - X * h - a)
  simp only [truncated_expansion]
  linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) -((2 : ℂ)⁻¹ • r) - (4 : ℂ)⁻¹ • (r * A - A * X * h + X * h * A)

end almost_complex_lattice_automorphic.L
