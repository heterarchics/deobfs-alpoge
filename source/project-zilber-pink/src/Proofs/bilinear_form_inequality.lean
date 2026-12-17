module
public import Proofs.gaussian_theta_summability_3

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix

variable {g : ℕ}

private lemma bilinear_form_matrix_expansion (Y : Matrix (Fin g) (Fin g) ℝ) (x y : Fin g → ℝ) :
    x ⬝ᵥ Y *ᵥ y = ∑ i, ∑ j, x i * Y i j * y j := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

private lemma symmetric_matrix_bilinear_symmetry_gaussian_theta_transformations_3 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.IsSymm)
    (x y : Fin g → ℝ) : y ⬝ᵥ Y *ᵥ x = x ⬝ᵥ Y *ᵥ y := by
  rw [bilinear_form_matrix_expansion, bilinear_form_matrix_expansion, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hY.apply i j]
  ring

private lemma quadratic_form_expansion_symmetric {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.IsSymm)
    (w v : Fin g → ℝ) (N : ℝ) :
    (w + N • v) ⬝ᵥ Y *ᵥ (w + N • v) - w ⬝ᵥ Y *ᵥ w =
      2 * N * (w ⬝ᵥ Y *ᵥ v) + N ^ 2 * (v ⬝ᵥ Y *ᵥ v) := by
  have hc := symmetric_matrix_bilinear_symmetry_gaussian_theta_transformations_3 hY w v
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul] at hc ⊢
  rw [hc]
  ring

private lemma abs_le_sq_gaussian_theta_transformations (n : ℤ) : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    nlinarith [sq_abs (n : ℝ), abs_nonneg (n : ℝ)]

private lemma good_matrix_conditions.diagonal_coefficient_nonneg {c C : ℝ} {Y : Matrix (Fin g) (Fin g) ℝ} (hc : 0 < c)
    (hY : good_matrix_conditions c C Y) (i : Fin g) : 0 ≤ C := by
  obtain ⟨-, hoff, -, hdiag⟩ := hY
  have h := hoff i i
  rw [min_self] at h
  by_contra hC'
  have hC := not_le.mp hC'
  have := mul_neg_of_neg_of_pos hC (lt_of_lt_of_le hc (hdiag i))
  linarith [abs_nonneg (Y i i)]

private lemma bounded_sum_inequality {c C R : ℝ} {Y : Matrix (Fin g) (Fin g) ℝ} (hc : 0 < c)
    (hY : good_matrix_conditions c C Y) (w : Fin g → ℝ) (hw : ∀ i, |w i| ≤ R) (k : Fin g → ℤ) :
    |w ⬝ᵥ Y *ᵥ fun i => (k i : ℝ)| ≤
      g * R * C * (((fun i => (k i : ℝ)) ⬝ᵥ Y *ᵥ fun i => (k i : ℝ)) / c) := by
  obtain ⟨hsymm, hoff, group_convolution_form, hdiag⟩ := hY
  have hY : good_matrix_conditions c C Y := ⟨hsymm, hoff, group_convolution_form, hdiag⟩
  set S := ∑ j, Y j j * (k j : ℝ) ^ 2 with hS
  have log_height_bound_2 : ∀ i j, |w i * Y i j * (k j : ℝ)| ≤ R * C * (Y j j * (k j : ℝ) ^ 2) := by
    intro i j
    have hR : 0 ≤ R := (abs_nonneg _).trans (hw i)
    have hC : 0 ≤ C := hY.diagonal_coefficient_nonneg hc i
    have h_diag_nonneg_2 : 0 ≤ Y j j := hc.le.trans (hdiag j)
    have h_y_bound_3 : |Y i j| ≤ C * Y j j :=
      (hoff i j).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
    rw [abs_mul, abs_mul]
    calc |w i| * |Y i j| * |(k j : ℝ)| ≤ R * (C * Y j j) * (k j : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul (hw i) h_y_bound_3 (abs_nonneg _) hR) (abs_le_sq_gaussian_theta_transformations (k j))
            (abs_nonneg _) (mul_nonneg hR (mul_nonneg hC h_diag_nonneg_2))
      _ = R * C * (Y j j * (k j : ℝ) ^ 2) := by ring
  have hsum : |w ⬝ᵥ Y *ᵥ fun i => (k i : ℝ)| ≤ g * R * C * S := by
    rw [bilinear_form_matrix_expansion]
    calc |∑ i, ∑ j, w i * Y i j * (k j : ℝ)|
        ≤ ∑ i, |∑ j, w i * Y i j * (k j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |w i * Y i j * (k j : ℝ)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin g, ∑ j, R * C * (Y j j * (k j : ℝ) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => log_height_bound_2 i j
      _ = g * R * C * S := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hS,
            ← Finset.mul_sum]
          ring
  have h_deg : 0 ≤ (g : ℝ) * R * C := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · simp [hg]
    · have i : Fin g := ⟨0, hg⟩
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hw i)))
        (hY.diagonal_coefficient_nonneg hc i)
  have h_s_le_bound : S ≤ ((fun i => (k i : ℝ)) ⬝ᵥ Y *ᵥ fun i => (k i : ℝ)) / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact group_convolution_form _
  exact hsum.trans (mul_le_mul_of_nonneg_left h_s_le_bound h_deg)

public theorem main_result_60 : quadratic_shift_inequality := by
  intro g c C R N Y w k hc hN hY hw
  set v : Fin g → ℝ := fun i => (k i : ℝ) with boolean_component_weight
  have hshift : shifted_rational_index w N k = w + N • v := by
    funext i
    simp [shifted_rational_index, boolean_component_weight]
  refine ⟨?_, ?_⟩
  · rw [hshift, quadratic_form_expansion_symmetric hY.1]
    have h_shift_degree_eq := bounded_sum_inequality hc hY w hw k
    have diag_conjugator_low_eigenvalue := neg_abs_le (w ⬝ᵥ Y *ᵥ v)
    have h : 0 ≤ N * (w ⬝ᵥ Y *ᵥ v + g * R * C * ((v ⬝ᵥ Y *ᵥ v) / c)) :=
      mul_nonneg hN (by linarith)
    have e : N * (N - 2 * g * C * R / c) * (v ⬝ᵥ Y *ᵥ v) =
        2 * N * (w ⬝ᵥ Y *ᵥ v) + N ^ 2 * (v ⬝ᵥ Y *ᵥ v) -
          2 * (N * (w ⬝ᵥ Y *ᵥ v + g * R * C * ((v ⬝ᵥ Y *ᵥ v) / c))) := by
      field_simp
      ring
    linarith
  · obtain ⟨-, -, group_convolution_form, hdiag⟩ := hY
    calc c ^ 2 * ∑ i, (k i : ℝ) ^ 2 = c * ∑ i, c * v i ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [boolean_component_weight]
          ring
      _ ≤ c * ∑ i, Y i i * v i ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)) hc.le
      _ ≤ v ⬝ᵥ Y *ᵥ v := group_convolution_form v

end bounded_height_framework.gaussian_theta_transformations
