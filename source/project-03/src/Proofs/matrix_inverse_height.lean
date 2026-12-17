module
public import Proofs.scaled_height_bounds
public import Proofs.height_inverse_bound

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain diophantine_approximation_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {G : ℕ → ℕ} {i b : ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ}

theorem matrix_inverse_height_bound (hG : good_function_structure_probabilistic_independence_bounds G) {ι : Type} [Finite ι] {m : ℕ} {A : Matrix ι (Fin m) F}
    (hm : m ≤ G^[i] b) (hA : LinearIndependent F A.col) (hsize : ∀ e a, (make_size_from_height_scaled F J).size (A e a) ≤ G^[i] b) :
    ∃ (I : Fin m → ι) (M : Matrix (Fin m) (Fin m) F), M * A.submatrix I id = 1 ∧
      ∀ a c, (make_size_from_height_scaled F J).size (M a c) ≤ G^[i + 5] b := by
  classical
  obtain ⟨I, hI⟩ := exists_nonsingular_eval_matrix A hA
  set B := A.submatrix I id
  have det_bound_divisibility : IsUnit B.det := isUnit_iff_ne_zero.2 hI
  have hcard : Nat.card (Fin m) ≤ G^[i] b := hG.fin_card_le_iterated_growth hm
  have hB : ∀ k l, (make_size_from_height_scaled F J).size (B k l) ≤ G^[i] b := fun k l => hsize _ _
  refine ⟨I, B⁻¹, B.nonsing_inv_mul det_bound_divisibility, fun a c => ?_⟩
  have hM : B⁻¹ a c = B.adjugate a c / B.det := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hM]
  refine (size_div_le_add _ _).trans (hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings ?_ ?_) (show i + 3 + 1 ≤ i + 5 by omega))
  · exact (make_size_from_height_scaled F J).size_adjugate_entry_le_iterated_bound hG hcard hB a c
  · exact (make_size_from_height_scaled F J).size_matrix_det_le_iterated_bound hG hcard hB

theorem denominator_bound_for_finite_family (hG : good_function_structure_probabilistic_independence_bounds G) {α : Type} [Finite α] (y : α → F) (hd : finrank ℚ F ≤ G^[i] b)
    (hα : Nat.card α ≤ G^[i] b) (hy : ∀ a, (make_size_from_height_scaled F J).size (y a) ≤ G^[i] b) :
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ (G^[i + 5] b : ℕ) * max 1 J ∧
      (∀ (l : HeightOneSpectrum (𝓞 F)) a, l.valuation F (N * y a) ≤ 1) ∧
      ∀ (v : InfinitePlace F) a, v (y a) ≤ N := by
  classical
  let := Fintype.ofFinite α
  have hs : (1 : ℝ) ≤ max 1 J := le_max_left _ _
  have hH : (0 : ℝ) ≤ (G^[i] b : ℕ) * max 1 J := by positivity
  obtain ⟨N, hN, nonvanishing_log_representation, complex_sign_to_zmod2, hinf⟩ :=
    clear_denominators_with_log_bound y hH fun a => size_from_height_scaled_le_iff.mp (hy a)
  refine ⟨N, hN, nonvanishing_log_representation.trans ?_, complex_sign_to_zmod2, hinf⟩
  have hc : Fintype.card α + 1 ≤ G^[i + 1] b := hG.iterate_succ_strict_growth (by rwa [← Nat.card_eq_fintype_card])
  have h1 : finrank ℚ F * (Fintype.card α + 1) ≤ G^[i + 2] b := hG.dual_scalar_mul_le (hG.up hd (by omega)) hc
  have h2 : finrank ℚ F * (Fintype.card α + 1) * G^[i] b ≤ G^[i + 3] b :=
    hG.dual_scalar_mul_le h1 (hG.up le_rfl (by omega))
  have hK : ((finrank ℚ F * (Fintype.card α + 1) * G^[i] b + 1 : ℕ) : ℝ) ≤ (G^[i + 5] b : ℕ) := by
    exact_mod_cast hG.up (hG.iterate_succ_strict_growth h2) (by omega)
  push_cast at hK
  calc _ ≤ ((finrank ℚ F : ℝ) * (Fintype.card α + 1) * (G^[i] b : ℕ) + 1) * max 1 J := by nlinarith
    _ ≤ (G^[i + 5] b : ℕ) * max 1 J := mul_le_mul_of_nonneg_right hK (by linarith)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
