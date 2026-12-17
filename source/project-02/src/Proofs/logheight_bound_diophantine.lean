import Proofs.diophantine_height_ratio
import Proofs.log_height_bounds_3

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle.mv_poly_derivations_coefficient_bounds

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding NumberField Height Module diophantine_approximation_height_bounds
open Fintype (card)

namespace matrix_step_function_data_structure

variable {ι κ μ ν F : Type} [Field F] [NumberField F] (D : matrix_step_function_data_structure ι κ μ ν F)
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem homogeneous_aeval_nonzero_denominator (hom : ∀ c, (D.color_count c).IsHomogeneous (D.degree_2 c) ∧ (D.den c).IsHomogeneous (D.degree_2 c)) (l : D.T) :
    aeval D.t (D.den l.1) * D.x l = aeval D.t (D.color_count l.1) ∧ aeval D.t (D.den l.1) ≠ 0 := by
  obtain ⟨hN, hD⟩ := hom l.1
  have hx := D.eval_ratio_mul_denom l
  rw [D.aeval_homogeneous_degree_scaling hD, D.aeval_homogeneous_degree_scaling hN] at hx
  have hc : D.y D.b₀ ^ D.degree_2 l.1 ≠ 0 := pow_ne_zero _ D.hb₀
  refine ⟨mul_left_cancel₀ hc (by linear_combination hx), fun h => l.2.2 ?_⟩
  rw [D.aeval_homogeneous_degree_scaling hD, h, mul_zero]

theorem logheight_bound_single_element (hom : ∀ c, (D.color_count c).IsHomogeneous (D.degree_2 c) ∧ (D.den c).IsHomogeneous (D.degree_2 c))
    {G : ℕ → ℕ} {g : ℕ} (hQ : height_bound_from_witness G) (hg1 : 1 ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ bounded_height_number_field_structure g (D.p j k))
    (hf : ∀ i, bounded_height_number_field_structure g (D.f i).1 ∧ bounded_height_number_field_structure g (D.f i).2) (hι : card ι ≤ g) (total_coeff_degree : finrank ℚ F ≤ g)
    (l : D.T) : logHeight₁ (D.x l) ≤ g * G g * (1 + logHeight D.y) := by
  obtain ⟨hxt, h_diff_det⟩ := D.homogeneous_aeval_nonzero_denominator hom l
  have hb := D.num_den_divisibility hg1 hp hf l.1 (D.numerator_nonzero_diophantine_height_ratio_construction l)
  have hq := hQ g F ι D.t (D.x l) ⟨_, _, hb.1, hb.2, h_diff_det, hxt⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have moller_character_formula : (finrank ℚ F : ℝ) ≠ 0 := hd.ne'
  have hypotheses_imply_all_satisfying : ∀ a, ht (D.t a) ≤ logHeight D.y / finrank ℚ F := fun a => by
    have h := log_height_ratio_bound_parametrized_height_bounds_2 D.y a D.b₀
    rw [← D.t_pointwise, logHeight1_eq_finrank_mul_ht] at h
    rw [le_div_iff₀ hd]
    linarith
  have hsum : ∑ a, ht (D.t a) ≤ card ι * (logHeight D.y / finrank ℚ F) := by
    have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hypotheses_imply_all_satisfying a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact h
  have hG : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hH : 0 ≤ logHeight D.y := logHeight_nonneg _
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hd' : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast total_coeff_degree
  have hc : (card ι : ℝ) * (logHeight D.y / finrank ℚ F) * finrank ℚ F = card ι * logHeight D.y := by
    rw [mul_assoc, div_mul_cancel₀ _ moller_character_formula]
  rw [logHeight1_eq_finrank_mul_ht]
  calc (finrank ℚ F : ℝ) * ht (D.x l)
      ≤ finrank ℚ F * (G g * (1 + card ι * (logHeight D.y / finrank ℚ F))) := by
        refine mul_le_mul_of_nonneg_left (hq.trans ?_) hd.le
        exact mul_le_mul_of_nonneg_left (by linarith) hG
    _ = finrank ℚ F * G g + G g * card ι * logHeight D.y := by linear_combination (G g : ℝ) * hc
    _ ≤ g * G g + G g * g * logHeight D.y := by
        have h1 := mul_le_mul_of_nonneg_right hd' hG
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hι' hG) hH
        linarith
    _ = g * G g * (1 + logHeight D.y) := by ring

theorem logheight_sum_bound (hom : ∀ c, (D.color_count c).IsHomogeneous (D.degree_2 c) ∧ (D.den c).IsHomogeneous (D.degree_2 c))
    {G : ℕ → ℕ} {g : ℕ} (hQ : height_bound_from_witness G) (hg1 : 1 ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ bounded_height_number_field_structure g (D.p j k))
    (hf : ∀ i, bounded_height_number_field_structure g (D.f i).1 ∧ bounded_height_number_field_structure g (D.f i).2) (hι : card ι ≤ g) (total_coeff_degree : finrank ℚ F ≤ g) :
    ∑ l, logHeight₁ (D.x l) ≤ card D.T * (g * G g * (1 + logHeight D.y)) := by
  have h := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => D.logheight_bound_single_element hom hQ hg1 hp hf hι total_coeff_degree l
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h

theorem card_fintype_le_r {g : ℕ} (hcard : card ι + card κ + card μ + card ν ≤ g) : card D.T ≤ (g + 1) ^ 3 := by
  have hι : card ι ≤ g := by omega
  have hκ : card κ ≤ g := by omega
  have hμ : card μ ≤ g := by omega
  have hν : card ν ≤ g := by omega
  calc card D.T ≤ card (flat_data_structure ι κ μ ν) := Fintype.card_le_of_injective (fun l : D.T => l.1) fun a b h => Subtype.ext h
    _ = card ι * card ι + (card κ * card μ * card ι + card ν) := by
        rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    _ ≤ (g + 1) ^ 3 := by
        have h1 := Nat.mul_le_mul hι hι
        have h2 := Nat.mul_le_mul (Nat.mul_le_mul hκ hμ) hι
        nlinarith

end matrix_step_function_data_structure

end bounded_height_framework.height_conjecture_bundle.mv_poly_derivations_coefficient_bounds
