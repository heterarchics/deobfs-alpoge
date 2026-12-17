module
public import Proofs.gaussian_theta_transformations_8

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

private lemma quadratic_form_parity {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (hB : B.IsSymm) (n : Fin g → ℤ) :
    Even (n ⬝ᵥ B *ᵥ n - n ⬝ᵥ fun j => B j j) := by
  set L : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j => if j < i then B i j else 0
  have h_frobenius_defect_eq : B = L + Lᵀ + diagonal (fun j => B j j) := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [L, h, not_lt.mpr h.le, h.ne, hB.apply]
    · simp [L]
    · simp [L, h, not_lt.mpr h.le, h.ne']
  have hT : n ⬝ᵥ Lᵀ *ᵥ n = n ⬝ᵥ L *ᵥ n := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hsplit : n ⬝ᵥ B *ᵥ n =
      2 * (n ⬝ᵥ L *ᵥ n) + n ⬝ᵥ diagonal (fun j => B j j) *ᵥ n := by
    conv_lhs => rw [h_frobenius_defect_eq]
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hT]
    ring
  have hD : n ⬝ᵥ diagonal (fun j => B j j) *ᵥ n - (n ⬝ᵥ fun j => B j j) =
      ∑ i, B i i * (n i * (n i - 1)) := by
    rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]
    ring
  rw [hsplit, add_sub_assoc, hD]
  refine (even_two_mul _).add (even_iff_two_dvd.mpr (Finset.dvd_sum fun i _ => ?_))
  exact Dvd.dvd.mul_left (even_iff_two_dvd.mp (Int.even_mul_pred_self (n i))) _

private lemma symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_4 {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ)
    (hA : Aᵀ = A) (v w : Fin g → ℂ) : v ⬝ᵥ A *ᵥ w = w ⬝ᵥ A *ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]

theorem theta_shift_by_integer_matrix_holds : theta_shift_by_integer_matrix := by
  intro g τ _ B hB α β
  unfold theta_series_with_shift_gaussian_theta_transformations_2
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨m, hm⟩ := quadratic_form_parity B hB n
  refine ⟨m, ?_⟩
  set u : Fin g → ℂ := fun j => (n j : ℂ) + α j
  set centralizer_extension : Matrix (Fin g) (Fin g) ℂ := B.map (Int.cast : ℤ → ℂ)
  set primrec_composition_preserves_relation : Fin g → ℂ := fun j => (n j : ℂ)
  set ac : Fin g → ℂ := fun j => (α j : ℂ)
  set commutator_N_d : Fin g → ℂ := fun j => (B j j : ℂ)
  have hsymm : centralizer_extensionᵀ = centralizer_extension := by
    ext i j
    simp [centralizer_extension, hB.apply i j]
  have huv : u = primrec_composition_preserves_relation + ac := rfl
  have h1 : u ⬝ᵥ (τ + centralizer_extension) *ᵥ u = u ⬝ᵥ τ *ᵥ u +
      (primrec_composition_preserves_relation ⬝ᵥ centralizer_extension *ᵥ primrec_composition_preserves_relation + 2 * (primrec_composition_preserves_relation ⬝ᵥ centralizer_extension *ᵥ ac) + ac ⬝ᵥ centralizer_extension *ᵥ ac) := by
    rw [add_mulVec, dotProduct_add]
    congr 1
    rw [huv, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_4 centralizer_extension hsymm ac primrec_composition_preserves_relation]
    ring
  have discrete_gaussian_lattice :
      (fun j => ((β + B.map (Int.cast : ℤ → ℝ) *ᵥ α + fun j => (B j j : ℝ) / 2) j : ℂ)) =
        (fun j => (β j : ℂ)) + centralizer_extension *ᵥ ac + (1 / 2 : ℂ) • commutator_N_d := by
    ext j
    simp [centralizer_extension, ac, commutator_N_d, mulVec, dotProduct]
    ring
  have h2 : u ⬝ᵥ (fun j => ((β + B.map (Int.cast : ℤ → ℝ) *ᵥ α +
      fun j => (B j j : ℝ) / 2) j : ℂ)) = u ⬝ᵥ (fun j => (β j : ℂ)) +
      (primrec_composition_preserves_relation ⬝ᵥ centralizer_extension *ᵥ ac + ac ⬝ᵥ centralizer_extension *ᵥ ac) + (primrec_composition_preserves_relation ⬝ᵥ commutator_N_d + ac ⬝ᵥ commutator_N_d) / 2 := by
    rw [discrete_gaussian_lattice, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, huv]
    simp only [add_dotProduct]
    ring
  have h3 : (((α ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ α : ℝ)) : ℂ) = ac ⬝ᵥ centralizer_extension *ᵥ ac := by
    simp [centralizer_extension, ac, mulVec, dotProduct]
  have h4 : (((α ⬝ᵥ fun j => (B j j : ℝ) : ℝ)) : ℂ) = ac ⬝ᵥ commutator_N_d := by
    simp [ac, commutator_N_d, dotProduct]
  have h5 : primrec_composition_preserves_relation ⬝ᵥ centralizer_extension *ᵥ primrec_composition_preserves_relation - primrec_composition_preserves_relation ⬝ᵥ commutator_N_d = 2 * (m : ℂ) := by
    have := congrArg (Int.cast : ℤ → ℂ) hm
    push_cast [dotProduct, mulVec] at this
    simp only [centralizer_extension, primrec_composition_preserves_relation, commutator_N_d, dotProduct, mulVec, Matrix.map_apply]
    rw [this]
    ring
  linear_combination (Real.pi * I) * h1 - (2 * Real.pi * I) * h2 + (Real.pi * I) * h3 +
    (Real.pi * I) * h4 + (Real.pi * I) * h5

end bounded_height_framework_2.gaussian_theta_transformations
