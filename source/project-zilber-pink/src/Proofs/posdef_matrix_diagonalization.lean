import Proofs.quadratic_form_bounds_7
import Proofs.symplectic_embedding_props
set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.R
open Matrix matrix_quadratic_form_bounds
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}

theorem idempotent_matrix_trace_is_integer_matrix_lie_algebra_results {e : Matrix κ κ ℝ} (h : e * e = e) : ∃ k : ℕ, k ≤ Fintype.card κ ∧ e.trace = k := by
  have : LinearMap.IsProj (LinearMap.range (toLin' e)) (toLin' e) := ⟨fun x => LinearMap.mem_range_self _ x, by
    rintro _ ⟨y, rfl⟩; rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  exact ⟨_, (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℝ), by
    rw [← this.trace, trace_toLin'_eq]⟩
theorem posdef_separated_set_is_finite {Q : Matrix (Fin n) (Fin n) ℝ} (h : Q.PosDef) {S : Set (Fin n → ℝ)} {R : ℝ} (h1 : ∀ z ∈ S, z ⬝ᵥ Q *ᵥ z = R)
    (h2 : ∀ z ∈ S, ∀ w ∈ S, (z - w) ⬝ᵥ Q *ᵥ (z - w) < 4 → z = w) : S.Finite := by
  obtain ⟨c, hc, H⟩ := torus_fourier_theta_series.posdef_matrix_lower_bound_torus_fourier_theta_series h
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0 : Fin n → ℝ) (|R / c| + 1)).elim_nhds_subcover
    (fun x => {w | (w - x) ⬝ᵥ Q *ᵥ (w - x) < 1}) fun x _ =>
      (isOpen_lt (by unfold dotProduct mulVec dotProduct; fun_prop) continuous_const).mem_nhds (by simp)
  refine (t.finite_toSet.biUnion (t := fun x => S ∩ {w | (w - x) ⬝ᵥ Q *ᵥ (w - x) < 1}) fun x _ =>
    Set.Subsingleton.finite fun a p b q => h2 a p.1 b q.1 ?_).subset fun z hz => ?_
  · have e := (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (H (a - x + (b - x)))
    have p2 : (a - x) ⬝ᵥ Q *ᵥ (a - x) < 1 := p.2
    have pm_identity : (b - x) ⬝ᵥ Q *ᵥ (b - x) < 1 := q.2
    rw [← sub_sub_sub_cancel_right a b x]
    generalize a - x = u at *
    generalize b - x = v at *
    simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at e ⊢
    linarith
  · obtain ⟨x, a, b⟩ := Set.mem_iUnion₂.1 (ht (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (x := z)
      (by positivity)).2 fun i => by
        have := (le_div_iff₀' hc).2 ((mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => z i ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hc.le).trans ((H z).trans_eq (h1 z hz)))
        rw [Real.norm_eq_abs]
        nlinarith [le_abs_self (R / c), sq_abs (z i), sq_nonneg (|z i| - 1), abs_nonneg (z i)])))
    exact Set.mem_iUnion₂.2 ⟨x, a, hz, b⟩
omit [DecidableEq κ] in
theorem map_preserves_matrix_multiplication (A B : Matrix κ κ ℤ) : int_matrix_to_real_matrix_quadratic_form_bounds (A * B) = int_matrix_to_real_matrix_quadratic_form_bounds A * int_matrix_to_real_matrix_quadratic_form_bounds B := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem property_B_monotone_in_R (iterated_ack_right_bound : ring_hom_row_transfer) (κ : Type) [Fintype κ] [DecidableEq κ] {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q : Matrix κ κ ℝ)
    (A P P' : Matrix κ κ ℤ) χ (ν : ℝ), P * P' = 1 → p_adic_condition c ((int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ * Q * int_matrix_to_real_matrix_quadratic_form_bounds P) χ → Q.det ≠ 0 →
      (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ * Q = Q * int_matrix_to_real_matrix_quadratic_form_bounds A → 0 < ν → (int_matrix_to_real_matrix_quadratic_form_bounds A * int_matrix_to_real_matrix_quadratic_form_bounds A).trace ≤ ν → ∀ i j, |((P' * A * P) i j : ℝ)| ≤ C * ν := by
  refine (iterated_ack_right_bound κ c hc).imp fun C H Q A P P' χ ν e w d s h0 t => ?_
  have e1 : int_matrix_to_real_matrix_quadratic_form_bounds P * int_matrix_to_real_matrix_quadratic_form_bounds P' = 1 := by rw [← map_preserves_matrix_multiplication, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e2 : ∀ X, int_matrix_to_real_matrix_quadratic_form_bounds P * (int_matrix_to_real_matrix_quadratic_form_bounds P' * X) = X := fun X => by rw [← mul_assoc, e1, one_mul]
  have g_inverse_lipschitz : ∀ X, (int_matrix_to_real_matrix_quadratic_form_bounds P')ᵀ * ((int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ * X) = X := fun X => by rw [← mul_assoc, ← transpose_mul, e1, transpose_one, one_mul]
  have u : IsUnit ((int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ * Q * int_matrix_to_real_matrix_quadratic_form_bounds P).det := by
    have := isUnit_det_of_right_inverse e1
    rw [det_mul, det_mul, det_transpose]; exact (this.mul d.isUnit).mul this
  have s' : (int_matrix_to_real_matrix_quadratic_form_bounds (P' * A * P))ᵀ * ((int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ * Q * int_matrix_to_real_matrix_quadratic_form_bounds P) = (int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ * Q * int_matrix_to_real_matrix_quadratic_form_bounds P * int_matrix_to_real_matrix_quadratic_form_bounds (P' * A * P) := by
    simp only [map_preserves_matrix_multiplication, transpose_mul, mul_assoc, e2, g_inverse_lipschitz]
    rw [← mul_assoc _ Q, s, mul_assoc]
  refine H _ χ ν {P' * A * P} w h0 (fun _ h => ?_) _ rfl (Submodule.subset_span ⟨_, rfl, ?_⟩)
  · rw [h, s', trace_mul_comm, mul_assoc _ _ (int_matrix_to_real_matrix_quadratic_form_bounds (P' * A * P)), nonsing_inv_mul_cancel_left _ _ u]
    simp only [map_preserves_matrix_multiplication, mul_assoc, e2]
    rwa [trace_mul_comm, mul_assoc, mul_assoc, e1, mul_one]
  · rw [mul_assoc _⁻¹, s', nonsing_inv_mul_cancel_left _ _ u]
theorem level3_element_fixes_z (red : self_referential_property) (choice_q_H_pi_bound : symplectic_action_axiom) (n : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
    ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), p_adic_condition c ((int_matrix_to_real_matrix_quadratic_form_bounds P.1)ᵀ * Q * int_matrix_to_real_matrix_quadratic_form_bounds P.1) χ := by
  refine (red n).imp fun c ⟨hc, H⟩ => ⟨hc, fun Q hQ => ?_⟩
  obtain ⟨l, hl, L⟩ := torus_fourier_theta_series.posdef_matrix_lower_bound_torus_fourier_theta_series hQ
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ c ^ 2 * (t * l) = 2 := ⟨2 / (c ^ 2 * l), by positivity, by field_simp⟩
  have prime_ideal := hQ.smul ht
  have im : (Complex.I • (t • Q).map Complex.ofReal).map Complex.im = t • Q := by ext; simp
  have re : (Complex.I • (t • Q).map Complex.ofReal).map Complex.re = 0 := by ext; simp
  have hτ : Complex.I • (t • Q).map Complex.ofReal ∈ symm_implies n :=
    ⟨((show (t • Q).IsSymm from prime_ideal.1).map _).smul _, im.symm ▸ prime_ideal⟩
  obtain ⟨γ, ⟨witt_trunc_lift, indexed_family_pullback_along_sigma⟩, r1, r2, minimum_exponential_sum_implies_zero_derivative, -⟩ := H _ hτ
  have x := (torus_fourier_theta_series.integral_conj_preserves_set_and_commutation choice_q_H_pi_bound γ hτ).2
  have sp := SymplecticGroup.mem_iff.1 γ.2
  have sY : ((multiplicative_action_instance γ.1 (Complex.I • (t • Q).map Complex.ofReal)).map Complex.im).IsSymm := indexed_family_pullback_along_sigma.1
  generalize multiplicative_action_instance γ.1 _ = τ at *
  rw [← fromBlocks_toBlocks γ.1] at x sp
  generalize γ.1.toBlocks₁₁ = A, γ.1.toBlocks₁₂ = B, γ.1.toBlocks₂₁ = C, γ.1.toBlocks₂₂ = D at x sp
  rw [show torus_fourier_theta_series.over_morphism_component_properties (fromBlocks A B C D) = fromBlocks (int_matrix_to_real_matrix_quadratic_form_bounds A) (int_matrix_to_real_matrix_quadratic_form_bounds B) (int_matrix_to_real_matrix_quadratic_form_bounds C) (int_matrix_to_real_matrix_quadratic_form_bounds D) from fromBlocks_map _ _ _ _ _,
    cast_to_complex, cast_to_complex, im, re] at x
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero] at x sp
  change ∀ i, c ≤ (τ.map Complex.im) i i at r1
  change ∀ i j, c * |(τ.map Complex.im) i j| ≤ (τ.map Complex.im) i i at r2
  change ∀ m : Fin n → ℝ, c * ∑ i, (τ.map Complex.im) i i * m i ^ 2 ≤ _ at minimum_exponential_sum_implies_zero_derivative
  generalize τ.map Complex.im = Y, τ.map Complex.re = X at *
  have h_indep_8 := indexed_family_pullback_along_sigma.det_pos.ne'.isUnit
  have s1 : int_matrix_to_real_matrix_quadratic_form_bounds B * (int_matrix_to_real_matrix_quadratic_form_bounds C)ᵀ + -(int_matrix_to_real_matrix_quadratic_form_bounds A * (int_matrix_to_real_matrix_quadratic_form_bounds D)ᵀ) = -1 := by
    have := congrArg torus_fourier_theta_series.over_morphism_component_properties sp.2.1
    simp only [map_add, map_neg, map_mul, map_one] at this; exact this
  have s2 : int_matrix_to_real_matrix_quadratic_form_bounds D * (int_matrix_to_real_matrix_quadratic_form_bounds C)ᵀ + -(int_matrix_to_real_matrix_quadratic_form_bounds C * (int_matrix_to_real_matrix_quadratic_form_bounds D)ᵀ) = 0 := by
    have := congrArg torus_fourier_theta_series.over_morphism_component_properties sp.2.2.2
    simp only [map_add, map_neg, map_mul, map_zero] at this; exact this
  have S : int_matrix_to_real_matrix_quadratic_form_bounds D * (t • Q)⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds D)ᵀ + int_matrix_to_real_matrix_quadratic_form_bounds C * (t • Q) * (int_matrix_to_real_matrix_quadratic_form_bounds C)ᵀ = Y⁻¹ := by
    linear_combination (norm := noncomm_ring) x.2.2.1 * (int_matrix_to_real_matrix_quadratic_form_bounds D)ᵀ - x.2.2.2 * (int_matrix_to_real_matrix_quadratic_form_bounds C)ᵀ - Y⁻¹ * s1 + Y⁻¹ * X * s2
  obtain rfl : C = 0 := by
    ext i j
    by_contra h0
    have a1 : (1 : ℝ) ≤ int_matrix_to_real_matrix_quadratic_form_bounds C i j ^ 2 := by
      simpa [int_matrix_to_real_matrix_quadratic_form_bounds] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
    have a2 := (mul_le_mul_of_nonneg_left (a1.trans (Finset.single_le_sum (f := fun j => int_matrix_to_real_matrix_quadratic_form_bounds C i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))) hl.le).trans (L (int_matrix_to_real_matrix_quadratic_form_bounds C i))
    have a3 : 0 ≤ (int_matrix_to_real_matrix_quadratic_form_bounds D * (t • Q)⁻¹ * (int_matrix_to_real_matrix_quadratic_form_bounds D)ᵀ) i i := (prime_ideal.inv.posSemidef.mul_mul_conjTranspose_same _).diag_nonneg
    have a_le_t_minus_invR_times_J_with_Q : (int_matrix_to_real_matrix_quadratic_form_bounds C * (t • Q) * (int_matrix_to_real_matrix_quadratic_form_bounds C)ᵀ) i i = t * (int_matrix_to_real_matrix_quadratic_form_bounds C i ⬝ᵥ Q *ᵥ int_matrix_to_real_matrix_quadratic_form_bounds C i) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]; rfl
    have ackermann_bound_by_A := congrFun (congrFun S i) i
    have iterate_ack_four_le_ack_six := minimum_exponential_sum_implies_zero_derivative (Y⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ h_indep_8, one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at iterate_ack_four_le_ack_six
    have a7 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => Y k k * Y⁻¹.col i k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (r1 k)) (sq_nonneg _)) (Finset.mem_univ i)) hc.le).trans iterate_ack_four_le_ack_six
    rw [Matrix.add_apply, a_le_t_minus_invR_times_J_with_Q] at ackermann_bound_by_A
    have iterated_ackermann_bound_galois_descent_iterated_bounds : t * l ≤ Y⁻¹ i i := by nlinarith
    have a_9_le_g_r := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (r1 i) (sq_nonneg (Y⁻¹ i i))) hc.le
    change c * (Y i i * Y⁻¹ i i ^ 2) ≤ Y⁻¹ i i at a7
    have := mul_pos ht hl
    nlinarith [mul_le_mul_of_nonneg_left iterated_ackermann_bound_galois_descent_iterated_bounds (mul_nonneg (sq_nonneg c) (this.le.trans iterated_ackermann_bound_galois_descent_iterated_bounds))]
  have z : int_matrix_to_real_matrix_quadratic_form_bounds (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have i_two_ge_one : D * Aᵀ = 1 := by simpa using sp.2.2.1
  have inv_gamma_mul_eq_one : int_matrix_to_real_matrix_quadratic_form_bounds D * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ = 1 := (map_preserves_matrix_multiplication D Aᵀ).symm.trans (i_two_ge_one ▸ map_one torus_fourier_theta_series.over_morphism_component_properties)
  have y : int_matrix_to_real_matrix_quadratic_form_bounds A * Q * (int_matrix_to_real_matrix_quadratic_form_bounds A)ᵀ = t⁻¹ • Y := by
    have := x.2.2.1
    rw [z, Matrix.mul_zero, neg_zero, add_zero] at this
    rw [eq_inv_smul_iff₀ ht.ne', ← Matrix.smul_mul, ← Matrix.mul_smul]
    nth_rewrite 1 [← mul_nonsing_inv_cancel_left _ (int_matrix_to_real_matrix_quadratic_form_bounds A) h_indep_8]
    rw [← this, mul_assoc Y, nonsing_inv_mul_cancel_right _ _ prime_ideal.det_pos.ne'.isUnit, mul_assoc, inv_gamma_mul_eq_one, mul_one]
  have sc_inv_lam_pow_c := inv_pos.2 ht
  refine ⟨⟨Aᵀ, D, mul_eq_one_comm.1 i_two_ge_one, i_two_ge_one⟩, fun i => t⁻¹ * Y i i, (show _ = _ from y).symm ▸
    ⟨sY.smul _, fun i => mul_pos sc_inv_lam_pow_c (hc.trans_le (r1 i)), fun i j => ?_, fun m => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos sc_inv_lam_pow_c, mul_left_comm]; exact mul_le_mul_of_nonneg_left (r2 i j) sc_inv_lam_pow_c.le
  · simp only [mul_assoc, ← Finset.mul_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (minimum_exponential_sum_implies_zero_derivative m) sc_inv_lam_pow_c.le

end almost_complex_lattice_automorphic.R
