import Proofs.symmetric_quadratic_transfer
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)
variable {g : ℕ}

theorem rep_mul_is_mul (γ δ : multiplicative_submultiplicative g) : coord_is_special ℝ (γ * δ) = coord_is_special ℝ γ * coord_is_special ℝ δ := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem rep_one_is_one : coord_is_special ℝ (1 : multiplicative_submultiplicative g) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem rep_preserves_symplectic_form (γ : multiplicative_submultiplicative g) : (coord_is_special ℝ γ)ᵀ * J (Fin g) ℝ * coord_is_special ℝ γ = J (Fin g) ℝ := by
  have hm : ∀ a b : matrix_over g ℤ, (a * b).map (Int.cast : ℤ → ℝ) = a.map Int.cast * b.map Int.cast :=
    fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  have left_kernel_of_one_minus_eps : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
  unfold coord_is_special
  rw [← left_kernel_of_one_minus_eps, ← transpose_map, ← hm, ← hm, SymplecticGroup.mem_iff'.1 γ.2]

theorem rep_action_invariant_pairing (choice_q_H_pi_bound : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) (τ : triplet_structure g) (hτ : τ ∈ symm_implies g) (x : fin_g_coproduct g → ℝ) :
    quadratic_form_prop_consequence (multiplicative_action_instance γ.1 τ) (coord_is_special ℝ γ *ᵥ x) = quadratic_form_prop_consequence τ x := by
  have e0 : toR (omega_is_good γ.1) = coord_is_special ℝ γ := by ext i j; simp [toR, omega_is_good, coord_is_special]
  have e1 : coord_is_special ℝ γ⁻¹ * coord_is_special ℝ γ = 1 := by rw [← rep_mul_is_mul, inv_mul_cancel, rep_one_is_one]
  have e := (((choice_q_H_pi_bound g).2.2.2 _ ((choice_q_H_pi_bound g).2.1 γ).1).2 τ hτ).2.1
  rw [← (choice_q_H_pi_bound g).1, e0, inv_eq_left_inv e1] at e
  have g_inverse_lipschitz : (coord_is_special ℝ γ)ᵀ * (neg_j_times_tau (multiplicative_action_instance γ.1 τ) * coord_is_special ℝ γ) = neg_j_times_tau τ := by
    unfold neg_j_times_tau
    rw [e]
    calc _ = -((coord_is_special ℝ γ)ᵀ * J (Fin g) ℝ * coord_is_special ℝ γ * cast_to_complex τ * (coord_is_special ℝ γ⁻¹ * coord_is_special ℝ γ)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = _ := by rw [e1, rep_preserves_symplectic_form, Matrix.mul_one]
  unfold quadratic_form_prop_consequence
  rw [← g_inverse_lipschitz, mulVec_mulVec, ← mulVec_mulVec x (coord_is_special ℝ γ)ᵀ, dotProduct_mulVec x, vecMul_transpose]

theorem diag_bound_implies {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (hQ : Q.PosDef) (B : ℝ)
    (h : ∀ i, Q i i ≤ B) : shift_le_out B Q := by
  intro i j
  have hs : Q j i = Q i j := by simpa using hQ.isHermitian.apply i j
  have h1 := hQ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have h2 := hQ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
    mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, hs] at h1 h2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h i, h j]

theorem right_J_multiplication (B : ℝ) (A : matrix_over g ℝ) (h : shift_le_out B A) : shift_le_out B (J (Fin g) ℝ * A) := by
  rintro (i | i) j
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h (.inr i) j
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h (.inl i) j

theorem left_J_multiplication (B : ℝ) (A : matrix_over g ℝ) (h : shift_le_out B A) : shift_le_out B (A * J (Fin g) ℝ) := by
  rintro i (j | j)
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h i (.inr j)
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h i (.inl j)

theorem quadratic_form_single_basis_eq_diagonal (τ : triplet_structure g) (i : fin_g_coproduct g) : quadratic_form_prop_consequence τ (Pi.single i 1) = neg_j_times_tau τ i i := by simp [quadratic_form_prop_consequence]

theorem quadratic_form_single_basis_bounded (τ : triplet_structure g) (B : ℝ) (h : shift_le_out B (cast_to_complex τ)) (i : fin_g_coproduct g) : quadratic_form_prop_consequence τ (Pi.single i 1) ≤ B := by
  rw [quadratic_form_single_basis_eq_diagonal]
  exact (neg_le_abs _).trans (right_J_multiplication B _ h i i)

theorem cauchy_schwarz_like_inequality_number_theoretic_transfer (l1 : inverse_sq_list) (τ : triplet_structure g) (hτ : τ ∈ symm_implies g) (B : ℝ) (h : shift_le_out B (cast_to_complex τ)) (y : fin_g_coproduct g → ℝ) (i : fin_g_coproduct g) :
    0 < B ∧ y i ^ 2 ≤ B * quadratic_form_prop_consequence τ y := by
  obtain ⟨h1, -, hP, -⟩ := (l1 g).1 τ hτ
  have hB : 0 < B := lt_of_lt_of_le (by rw [quadratic_form_single_basis_eq_diagonal]; exact hP.diag_pos) (quadratic_form_single_basis_bounded τ B h i)
  have e : neg_j_times_tau τ * -(cast_to_complex τ * J (Fin g) ℝ) = 1 := by
    unfold neg_j_times_tau
    rw [neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (cast_to_complex τ), h1, neg_one_mul, Matrix.mul_neg, J_squared, neg_neg]
  have e0 : neg_j_times_tau τ *ᵥ (-(cast_to_complex τ * J (Fin g) ℝ) *ᵥ Pi.single i 1) = Pi.single i 1 := by rw [mulVec_mulVec, e, one_mulVec]
  have hz : (-(cast_to_complex τ * J (Fin g) ℝ) *ᵥ Pi.single i 1) i ≤ B := by
    rw [mulVec_single_one]
    exact (neg_le_abs _).trans (left_J_multiplication B _ h i i)
  generalize -(cast_to_complex τ * J (Fin g) ℝ) *ᵥ Pi.single i 1 = z at e0 hz
  have hs : (neg_j_times_tau τ)ᵀ = neg_j_times_tau τ := by simpa using hP.isHermitian.eq
  have e2 : z ⬝ᵥ neg_j_times_tau τ *ᵥ y = y i := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e0]; simp
  have g_inverse_lipschitz := hP.posSemidef.dotProduct_mulVec_nonneg (B • y - y i • z)
  simp only [star_trivial, mulVec_sub, mulVec_smul, e0, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, e2, dotProduct_single, mul_one, Pi.sub_apply, Pi.smul_apply] at g_inverse_lipschitz
  refine ⟨hB, le_of_mul_le_mul_left ?_ hB⟩
  unfold quadratic_form_prop_consequence
  nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (y i))]

theorem operator_norm_bound_composition_number_theoretic_transfer (l1 : inverse_sq_list) (τ τ' : triplet_structure g) (hτ' : τ' ∈ symm_implies g) (B μ : ℝ) (A : matrix_over g ℝ) (hμ : 0 ≤ μ) (h : shift_le_out B (cast_to_complex τ))
    (h' : shift_le_out B (cast_to_complex τ')) (hA : ∀ x, quadratic_form_prop_consequence τ' (A *ᵥ x) ≤ μ ^ 2 * quadratic_form_prop_consequence τ x) (C : ℝ) (hC : 1 ≤ C) : shift_le_out (C * B * μ) A := by
  intro i j
  obtain ⟨hB, h1⟩ := cauchy_schwarz_like_inequality_number_theoretic_transfer l1 τ' hτ' B h' (A *ᵥ Pi.single j 1) i
  have h2 := (hA (Pi.single j 1)).trans (mul_le_mul_of_nonneg_left (quadratic_form_single_basis_bounded τ B h j) (sq_nonneg μ))
  have h3 : A i j ^ 2 ≤ (B * μ) ^ 2 := by
    have e : (A *ᵥ Pi.single j 1) i = A i j := by simp
    rw [e] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hB.le]
  have h4 := abs_le_of_sq_le_sq' h3 (by positivity)
  have h5 : B * μ ≤ C * B * μ := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hC
  rw [Real.norm_eq_abs]
  exact (abs_le.2 h4).trans h5

theorem quadratic_form_bounded_by_scaled_bound (τ : triplet_structure g) (hτ : τ ∈ symm_implies g) (B : ℝ) (hB : 1 ≤ B) (h : shift_le_out B (cast_to_complex τ)) : shift_le_out ((g + 1) * B ^ 2) τ := by
  have hY : shift_le_out B (τ.map im) := by
    refine diag_bound_implies _ hτ.2 B fun i => le_trans ?_ (quadratic_form_single_basis_bounded τ B h (.inr i))
    have e : (Pi.single (.inr i) 1 : fin_g_coproduct g → ℝ) = Sum.elim (0 : Fin g → ℝ) (Pi.single i 1) := by
      ext (j | j) <;> simp [Pi.single_apply]
    have := hτ.2.inv.posSemidef.dotProduct_mulVec_nonneg (0 - τ.map re *ᵥ Pi.single i 1)
    rw [star_trivial] at this
    rw [e, symm_quadratic_form_decomposition τ hτ.1]
    refine le_add_of_nonneg_of_le this (le_of_eq ?_)
    simp
  intro i j
  have e : τ.map re = τ.map re * (τ.map im)⁻¹ * τ.map im := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hτ.2.det_pos.ne'.isUnit, Matrix.mul_one]
  have hX : |(τ i j).re| ≤ g * B ^ 2 := by
    have e1 : (τ i j).re = ∑ k, (τ.map re * (τ.map im)⁻¹) i k * τ.map im k j := congrFun (congrFun e i) j
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (B ^ 2) fun k _ => ?_).trans (by simp))
    rw [abs_mul, sq]
    exact mul_le_mul (h (.inl i) (.inl k)) (hY k j) (abs_nonneg _) (by linarith)
  have hY' : |(τ i j).im| ≤ B := hY i j
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  nlinarith

theorem equiv_preserves_unit_coordinate : main_implication_2_number_theoretic_transfer := by
  intro l1 choice_q_H_pi_bound g
  have hC : (1 : ℝ) ≤ g + 1 := by simp
  have hn : ∀ τ ∈ symm_implies g, ∀ x, 0 ≤ quadratic_form_prop_consequence τ x := fun τ hτ x =>
    ((l1 g).1 τ hτ).2.2.1.posSemidef.dotProduct_mulVec_nonneg x
  have hx : ∀ (γ : multiplicative_submultiplicative g) (x : fin_g_coproduct g → ℝ), coord_is_special ℝ γ *ᵥ (coord_is_special ℝ γ⁻¹ *ᵥ x) = x := fun γ x => by
    rw [mulVec_mulVec, ← rep_mul_is_mul, mul_inv_cancel, rep_one_is_one, one_mulVec]
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ (γ : multiplicative_submultiplicative g) (B : ℝ), shift_le_out B (coord_is_special ℝ γ) → shift_le_out B γ.1 := fun γ B h i j => by
    rw [← Int.norm_cast_real]
    exact h i j
  refine ⟨g + 1, hC, fun τ hτ => ⟨fun γ x => rep_action_invariant_pairing choice_q_H_pi_bound γ τ hτ x, quadratic_form_bounded_by_scaled_bound τ hτ, fun x => by simp, fun τ' hτ' =>
    ⟨fun B μ A hμ h h' hA => operator_norm_bound_composition_number_theoretic_transfer l1 τ τ' hτ' B μ A hμ h h' hA _ hC, fun κ hκ hE =>
      ⟨fun x => (hE x).symm, fun κ' hκ' x => ⟨?_, ?_⟩, fun κ' τ'' hκ' h_k_exists_3 x => ⟨?_, ?_⟩, fun γ x => ?_,
        fun B h => ?_, fun B γ e h => ⟨one_point_weighted_sum_probabilistic_independence_bounds _ _ ?_, one_point_weighted_sum_probabilistic_independence_bounds _ _ ?_⟩⟩⟩⟩⟩
  · exact (hE x).1.trans (mul_le_mul_of_nonneg_right hκ' (hn τ hτ x))
  · exact (hE x).2.trans (mul_le_mul_of_nonneg_right hκ' (hn τ' hτ' x))
  · refine (h_k_exists_3 x).1.trans ((mul_le_mul_of_nonneg_left (hE x).1 hκ').trans (le_of_eq ?_))
    ring
  · refine (hE x).2.trans ((mul_le_mul_of_nonneg_left (h_k_exists_3 x).2 (by linarith)).trans (le_of_eq ?_))
    ring
  · change quadratic_form_prop_consequence _ _ ≤ κ * quadratic_form_prop_consequence _ _ ∧ quadratic_form_prop_consequence _ _ ≤ κ * quadratic_form_prop_consequence _ _
    rw [← hx γ x, rep_action_invariant_pairing choice_q_H_pi_bound γ τ hτ, rep_action_invariant_pairing choice_q_H_pi_bound γ τ' hτ']
    exact hE _
  · have e : cast_to_complex τ' = J (Fin g) ℝ * neg_j_times_tau τ' := by
      unfold neg_j_times_tau
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, neg_one_mul, neg_neg]
    rw [e]
    refine right_J_multiplication _ _ (diag_bound_implies _ ((l1 g).1 τ' hτ').2.2.1 _ fun i => ?_)
    rw [← quadratic_form_single_basis_eq_diagonal]
    exact (hE _).1.trans (mul_le_mul_of_nonneg_left (quadratic_form_single_basis_bounded τ B h i) (by linarith))
  · refine operator_norm_bound_composition_number_theoretic_transfer l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    have h1 : quadratic_form_prop_consequence τ _ ≤ κ * quadratic_form_prop_consequence τ' _ := (hE (coord_is_special ℝ γ *ᵥ x)).2
    rw [e, rep_action_invariant_pairing choice_q_H_pi_bound γ τ hτ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
  · refine operator_norm_bound_composition_number_theoretic_transfer l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    rw [← rep_action_invariant_pairing choice_q_H_pi_bound γ τ hτ, hx, ← e]
    exact (hE x).1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))

end matrix_quadratic_form_bounds.number_theoretic_transfer
