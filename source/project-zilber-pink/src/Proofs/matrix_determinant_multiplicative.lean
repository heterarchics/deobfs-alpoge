import Mathlib
import Proofs.quadratic_form_bounds_7
import Proofs.tau_matrix_decomposition
import Proofs.symplectic_mobius_action
import Proofs.hermitian_pos_semidefinite
import Proofs.quadratic_form_bounds_6
import Proofs.kronecker_span_surjectivity
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix

variable {g : ℕ}

private lemma determinant_mul_lie_lattice_entry_bounds {κ : Type} [Fintype κ] (A B : Matrix κ κ ℤ) :
    int_matrix_to_real_matrix_quadratic_form_bounds (A * B) = int_matrix_to_real_matrix_quadratic_form_bounds A * int_matrix_to_real_matrix_quadratic_form_bounds B := by
  unfold int_matrix_to_real_matrix_quadratic_form_bounds
  exact Matrix.map_mul (f := Int.castRingHom ℝ) (L := A) (M := B)

private lemma determinant_of_identity {κ : Type} [DecidableEq κ] : int_matrix_to_real_matrix_quadratic_form_bounds (1 : Matrix κ κ ℤ) = 1 := by
  unfold int_matrix_to_real_matrix_quadratic_form_bounds
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma conjugate_J_identity (γ : multiplicative_submultiplicative g) :
    (int_matrix_to_real_matrix_quadratic_form_bounds γ.1)ᵀ * J (Fin g) ℝ * int_matrix_to_real_matrix_quadratic_form_bounds γ.1 = J (Fin g) ℝ := by
  have h := congrArg (fun M : matrix_over g ℤ => M.map (Int.castRingHom ℝ))
    (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, transpose_map, map_J] at h
  simpa [int_matrix_to_real_matrix_quadratic_form_bounds] using h

private lemma toR_map_int_cast (A : matrix_over g ℤ) : toR (omega_is_good A) = int_matrix_to_real_matrix_quadratic_form_bounds A := by
  ext i j
  simp [toR, omega_is_good, int_matrix_to_real_matrix_quadratic_form_bounds]

theorem opaque_bracket_submodule_result : ackermann_dominating_class := by
  intro g c hc
  obtain ⟨c', hc', alg_dep_matroid_closure⟩ := root_counting_bound_unconditional g c hc
  obtain ⟨C, hC⟩ := span_surjectivity_main_result (fin_g_coproduct g ⊕ fin_g_coproduct g) c' hc'
  have hν : (0 : ℝ) < 4 * g + 1 := by positivity
  have key : ∀ γ ∈ {γ : multiplicative_submultiplicative g | ∃ τ, hermite_reduction_conditions c τ ∧ hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ)}, ∀ i j,
      |(γ.1 i j : ℝ)| ≤ C * (4 * g + 1) := by
    rintro γ ⟨τ, hτ, hden_2⟩ i j
    obtain ⟨hW, -⟩ := alg_dep_matroid_closure τ hτ
    obtain ⟨hW', -⟩ := alg_dep_matroid_closure _ hden_2
    have hP := ((condition_implies_tau_property_matrix_quadratic_form_bounds _ _ c' (neg_j_times_tau τ) _ hc' hW).2 (neg_j_times_tau (multiplicative_action_instance γ.1 τ)) _ hW').2
    set G := int_matrix_to_real_matrix_quadratic_form_bounds γ.1 with hG
    set H := int_matrix_to_real_matrix_quadratic_form_bounds (γ⁻¹).1 with hH
    set K := cast_to_complex τ with hK
    have hGH : G * H = 1 := by
      rw [hG, hH, ← determinant_mul_lie_lattice_entry_bounds, ← determinant_of_identity]
      exact congrArg (fun γ : multiplicative_submultiplicative g => int_matrix_to_real_matrix_quadratic_form_bounds γ.1) (mul_inv_cancel γ)
    have hHG : H * G = 1 := by
      rw [hG, hH, ← determinant_mul_lie_lattice_entry_bounds, ← determinant_of_identity]
      exact congrArg (fun γ : multiplicative_submultiplicative g => int_matrix_to_real_matrix_quadratic_form_bounds γ.1) (inv_mul_cancel γ)
    obtain ⟨h_helper_result_3, h_second_comp_3, -, h_helper_result⟩ := helper_lemma g
    have hcx : cast_to_complex (multiplicative_action_instance γ.1 τ) = G * K * H := by
      rw [h_helper_result_3, (h_helper_result _ (h_second_comp_3 γ).1).2 τ hτ.1 |>.2.1, toR_map_int_cast, inv_eq_right_inv hGH]
    have hS := conjugate_J_identity γ
    rw [← hG] at hS
    have h_height_nonneg_5 : Hᵀ * J (Fin g) ℝ = J (Fin g) ℝ * G := by
      calc Hᵀ * J (Fin g) ℝ = Hᵀ * ((Gᵀ * J (Fin g) ℝ) * G) := by rw [hS]
        _ = (G * H)ᵀ * J (Fin g) ℝ * G := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = J (Fin g) ℝ * G := by rw [hGH, transpose_one, Matrix.one_mul]
    have h1 : Gᵀ * neg_j_times_tau (multiplicative_action_instance γ.1 τ) = neg_j_times_tau τ * H := by
      simp only [neg_j_times_tau, hcx, ← hK]
      calc Gᵀ * -(J (Fin g) ℝ * (G * K * H)) = -((Gᵀ * J (Fin g) ℝ * G) * K * H) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(J (Fin g) ℝ * K) * H := by rw [hS, Matrix.neg_mul]
    have h2 : Hᵀ * neg_j_times_tau τ = neg_j_times_tau (multiplicative_action_instance γ.1 τ) * G := by
      simp only [neg_j_times_tau, hcx, ← hK]
      calc Hᵀ * -(J (Fin g) ℝ * K) = -((Hᵀ * J (Fin g) ℝ) * K) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(J (Fin g) ℝ * (G * K * H)) * G := by
            rw [h_height_nonneg_5, Matrix.neg_mul]
            simp only [Matrix.mul_assoc, hHG, Matrix.mul_one]
    set A : Matrix (fin_g_coproduct g ⊕ fin_g_coproduct g) (fin_g_coproduct g ⊕ fin_g_coproduct g) ℤ := fromBlocks 0 (γ⁻¹).1 γ.1 0 with hA
    set P := fromBlocks (neg_j_times_tau τ) 0 0 (neg_j_times_tau (multiplicative_action_instance γ.1 τ)) with h_p_def_2
    have hR : int_matrix_to_real_matrix_quadratic_form_bounds A = fromBlocks 0 H G 0 := by
      simp only [hA, hG, hH, int_matrix_to_real_matrix_quadratic_form_bounds, fromBlocks_map, Matrix.map_zero _ Int.cast_zero]
    have hcomm : (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * P = P * int_matrix_to_real_matrix_quadratic_form_bounds A := by
      rw [hR, h_p_def_2, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
      simp [h1, h2]
    have h_matrix_eq : int_matrix_to_real_matrix_quadratic_form_bounds A * int_matrix_to_real_matrix_quadratic_form_bounds A = 1 := by
      rw [hR, fromBlocks_multiply]
      simp [hGH, hHG]
    obtain ⟨complexification_tensor_lift_2, -⟩ := period_domain_axiom_holds_matrix_quadratic_form_bounds g
    have differentiability_of_matrix_determinant : IsUnit P.det := by
      rw [h_p_def_2, det_fromBlocks_zero₂₁, (complexification_tensor_lift_2 τ hτ.1).2.2.2.1, (complexification_tensor_lift_2 _ hden_2.1).2.2.2.1, mul_one]
      exact isUnit_one
    have pred_trace : ((int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * P * int_matrix_to_real_matrix_quadratic_form_bounds A * P⁻¹).trace ≤ 4 * g + 1 := by
      rw [hcomm, Matrix.mul_assoc P, h_matrix_eq, Matrix.mul_one, mul_nonsing_inv P differentiability_of_matrix_determinant, trace_one]
      simp only [Fintype.card_sum, Fintype.card_fin]
      push_cast
      linarith
    have h_deformation : P⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * P ∈ Submodule.span ℝ (int_matrix_to_real_matrix_quadratic_form_bounds '' {A}) := by
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, nonsing_inv_mul P differentiability_of_matrix_determinant, Matrix.one_mul]
      exact Submodule.subset_span (Set.mem_image_of_mem _ rfl)
    have hb := hC P _ _ {A} hP hν (by rintro B rfl; exact pred_trace) A rfl h_deformation (Sum.inr i) (Sum.inl j)
    simpa [hA] using hb
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (4 * g + 1))
  have hfin : ((Set.univ : Set (fin_g_coproduct g)).pi fun _ =>
      (Set.univ : Set (fin_g_coproduct g)).pi fun _ => Set.Icc (-(N : ℤ)) N).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hfin.preimage (f := fun γ : multiplicative_submultiplicative g => (γ.1 : fin_g_coproduct g → fin_g_coproduct g → ℤ))
    Subtype.val_injective.injOn).subset ?_
  intro γ hγ i _ j _
  have h := (key γ hγ i j).trans hN
  rw [Set.mem_Icc, ← abs_le]
  exact_mod_cast h

end matrix_quadratic_form_bounds
