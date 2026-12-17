module

public import Proofs.quadratic_form_coefficients

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace projective_line_submodule_rank
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
variable {K : Type} [Field K]

theorem inverse_matrix_column_polynomials {H : Matrix (Fin 3) (Fin 3) K} (hH : H.det ≠ 0) :
    cons_derivations H (linear_map_preserves_reduction (H⁻¹ 0)) = X * C X ∧ cons_derivations H (linear_map_preserves_reduction (H⁻¹ 1)) = X ∧ cons_derivations H (linear_map_preserves_reduction (H⁻¹ 2)) = 1 := by
  have h : ∀ r, Matrix.vecMul (H⁻¹ r) H = (1 : Matrix (Fin 3) (Fin 3) K) r := fun r =>
    congrFun (Matrix.nonsing_inv_mul H hH.isUnit) r
  simp [quadratic_form_map_evaluation, h]

theorem divisibility_product_minus_one {A : Type} [CommRing A] {t a b : A} (ha : t ∣ a - 1) (hb : t ∣ b - 1) : t ∣ a * b - 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact dvd_add (hb.mul_left a) ha

theorem homogeneous_vector_existence {H H' : Matrix (Fin 3) (Fin 3) K} (hH : H.det ≠ 0) {l : Fin 3 → K}
    (h₁ : Matrix.vecMul l H 2 = 1) (h₀ : Matrix.vecMul l H' 2 = 0) (q : ℕ) :
    ∃ u : poly3 K, u.IsHomogeneous q ∧ X ^ q ∣ cons_derivations H u - 1 ∧ X ∣ cons_derivations H' u := by
  refine ⟨linear_map_preserves_reduction (H⁻¹ 2) ^ q - (linear_map_preserves_reduction (H⁻¹ 2) - linear_map_preserves_reduction l) ^ q, ?_, ?_, ?_⟩
  · refine (linear_form_pow_is_homogeneous _ q).sub ?_
    simpa using ((linear_form_is_homogeneous_projective_line_submodule_rank_2 _).sub (linear_form_is_homogeneous_projective_line_submodule_rank_2 l)).pow q
  · simp only [map_sub, _root_.map_pow, (inverse_matrix_column_polynomials hH).2.2, one_pow, sub_sub_cancel_left, dvd_neg, quadratic_form_map_evaluation H l, h₁,
      C_1, sub_add_cancel_left]
    exact pow_dvd_pow_of_dvd (dvd_neg.2 (dvd_mul_right _ _)) q
  · have h := map_dvd (cons_derivations H') (sub_dvd_pow_sub_pow (linear_map_preserves_reduction (H⁻¹ 2)) (linear_map_preserves_reduction (H⁻¹ 2) - linear_map_preserves_reduction l) q)
    rw [sub_sub_cancel, quadratic_form_map_evaluation, h₀, C_0, C_0, zero_add] at h
    exact (dvd_mul_right _ _).trans h

variable {P : Type} [Fintype P] [DecidableEq P] {H : P → Matrix (Fin 3) (Fin 3) K} (hH : ∀ x, (H x).det ≠ 0)
  (reduced_matrix_construction : ∀ x y, x ≠ y → ∃ l, Matrix.vecMul l (H x) 2 = 1 ∧ Matrix.vecMul l (H y) 2 = 0)
include hH reduced_matrix_construction

theorem separation_two_valuations (q : ℕ) (x : P) : ∃ u : poly3 K, u.IsHomogeneous ((Fintype.card P - 1) * (q * q)) ∧
    ∀ y, X ^ q ∣ cons_derivations (H y) u - if y = x then 1 else 0 := by
  have h : ∀ y, ∃ u : poly3 K, y ≠ x → u.IsHomogeneous q ∧ X ^ q ∣ cons_derivations (H x) u - 1 ∧ X ∣ cons_derivations (H y) u := fun y => by
    by_cases hy : y = x
    · exact ⟨0, fun h => absurd hy h⟩
    · obtain ⟨l, h₁, h₀⟩ := reduced_matrix_construction x y (Ne.symm hy)
      obtain ⟨u, hu⟩ := homogeneous_vector_existence (hH x) h₁ h₀ q
      exact ⟨u, fun _ => hu⟩
  choose u hu using h
  refine ⟨∏ y ∈ Finset.univ.erase x, u y ^ q, ?_, fun y => ?_⟩
  · have := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase x) (fun y => u y ^ q) (fun _ => q * q)
      fun y hy => (hu y (Finset.ne_of_mem_erase hy)).1.pow q
    simpa using this
  rw [map_prod]
  split_ifs with hy
  · subst hy
    refine Finset.prod_induction _ (fun a => X ^ q ∣ a - 1) (fun _ _ => divisibility_product_minus_one) (by simp) fun w hw => ?_
    rw [_root_.map_pow]
    exact (hu w (Finset.ne_of_mem_erase hw)).2.1.trans (sub_one_dvd_pow_sub_one _ q)
  · rw [sub_zero]
    refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩))
    rw [_root_.map_pow]
    exact pow_dvd_pow_of_dvd (hu y hy).2.2 q

theorem matrix_inverse_existence_from_polynomials (q : ℕ) {n : ℕ} (hn : (Fintype.card P - 1) * (q * q) + q ≤ n) :
    ∃ S : P → Matrix (spanning_communicator_condition n) (local_chart_data_theta_series_lie_algebra q) K, ∀ x y, quadratic_form_monomial_coefficient_matrix (H x) q n * S y = if x = y then 1 else 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
  choose u hu hu' using separation_two_valuations hH reduced_matrix_construction q
  let F : P → local_chart_data_theta_series_lie_algebra q → poly3 K := fun y a => u y * product_of_linear_forms_projective_line_submodule_rank (H y)⁻¹ ![a.2, a.1 - a.2, q + s - a.1]
  have hom : ∀ y a, (F y a).IsHomogeneous ((Fintype.card P - 1) * (q * q) + q + s) := fun y a => by
    have := a.1.2
    have := a.2.2
    rw [add_assoc]
    refine (hu y).mul (matrix_substituted_monomial_is_homogeneous _ ⟨_, Finset.mem_piAntidiag.2 ⟨?_, by simp⟩⟩)
    rw [Fin.sum_univ_three]
    change (a.2 : ℕ) + (a.1 - a.2) + (q + s - a.1) = q + s
    omega
  refine ⟨fun y => coeff_matrix_projective_line_submodule_rank (F y) _, fun x y => ?_⟩
  rw [homogeneous_coeff_identity _ _ (hom y)]
  ext a b
  have h := X_pow_dvd_iff.1 ((hu' y x).mul_right (cons_derivations (H x) (product_of_linear_forms_projective_line_submodule_rank (H y)⁻¹ ![b.2, b.1 - b.2, q + s - b.1]))) a.1 a.1.2
  rw [sub_mul, ← map_mul, coeff_sub, sub_eq_zero] at h
  rw [quadratic_form_coefficient_matrix, h]
  split_ifs with hxy
  · subst hxy
    have e : cons_derivations (H x) (product_of_linear_forms_projective_line_submodule_rank (H x)⁻¹ ![b.2, b.1 - b.2, q + s - b.1]) = C (X ^ (b.2 : ℕ)) * X ^ (b.1 : ℕ) := by
      obtain ⟨h₀, h₁, h₂⟩ := inverse_matrix_column_polynomials (hH x)
      simp only [product_of_linear_forms_projective_line_submodule_rank, Fin.prod_univ_three, map_mul, _root_.map_pow, h₀, h₁, h₂, one_pow, mul_one, mul_pow,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_comm (X ^ _), mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 b.2.2)]
    obtain ⟨d, i⟩ := a
    obtain ⟨d', i'⟩ := b
    rw [one_mul, e, coeff_C_mul_X_pow]
    by_cases hd : d = d'
    · subst hd
      simp [Matrix.one_apply, coeff_X_pow, Fin.ext_iff]
    · simp [hd, Fin.val_ne_of_ne hd]
  · simp

end projective_line_submodule_rank
end entropy_decomposition_determinant.probabilistic_independence_bounds
