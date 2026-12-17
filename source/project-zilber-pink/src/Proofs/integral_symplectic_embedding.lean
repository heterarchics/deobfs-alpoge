import Proofs.idempotent_factorization_bound
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.integral_symplectic_embedding
open Matrix Finset Polynomial

def reduced_theta_data (m c : ℕ) : Prop := ∀ (ψ e : Matrix (Fin m) (Fin m) ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → data_structure_height_bounds_and_theta_series_approximation B ψ → data_structure_height_bounds_and_theta_series_approximation B ψ⁻¹ → data_structure_height_bounds_and_theta_series_approximation B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (Fin g ⊕ Fin g) (Fin m) ℚ) (σ' : Matrix (Fin m) (Fin g ⊕ Fin g) ℚ), σ * σ' = 1 ∧
    σ' * σ = e ∧ σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ data_structure_height_bounds_and_theta_series_approximation ((B + 2) ^ c) σ ∧ data_structure_height_bounds_and_theta_series_approximation ((B + 2) ^ c) σ'
variable {m c g d T T' : ℕ} {a π ψ : Matrix (Fin m) (Fin m) ℚ} {Q j : Matrix (Fin m) (Fin m) ℝ}
theorem real_map_preserves_symplectic_form : R (J (Fin g) ℚ) = J (Fin g) ℝ := map_J (Fin g) (Rat.castHom ℝ)
theorem bad_reduction_condition {n n' : Type} [Fintype n] [DecidableEq n'] {Y : Matrix n' n ℚ} {K : Matrix n n' ℚ} (h : Y * K = 1) : R Y * R K = 1 := by
  simpa using congrArg R h
theorem lift_factorization_existence {n n' : Type} [Fintype n] [Fintype n'] [DecidableEq n'] {Y : Matrix n' n ℝ} {K : Matrix n n' ℝ} (h : Y * K = 1)
    {A B : Matrix n' n' ℝ} (e : K * A = K * B) : A = B := by
  simpa [← Matrix.mul_assoc, h] using congrArg (Y * ·) e
theorem adjoint_pair_integral_symplectic_embedding.polynomial_nat_bounded_by_power {F n n' : Type} [CommRing F] [Fintype n] [Fintype n'] {G A : Matrix n n F} {K : Matrix n n' F} {C : Matrix n' n' F}
    (s : adjoint_pair_integral_symplectic_embedding G A (-A)) (e : A * K = K * C) : adjoint_pair_integral_symplectic_embedding (Kᵀ * G * K) C (-C) := by
  rw [adjoint_pair_integral_symplectic_embedding, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← e, transpose_mul, Matrix.mul_assoc Kᵀ, s, mul_neg, mul_neg,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc _ K, ← e]
  simp only [Matrix.mul_assoc]
theorem row_update_single [NeZero (digit_weighted_with_piecewise_gamma a)] {C : Matrix (Fin (digit_weighted_with_piecewise_gamma a)) (Fin (digit_weighted_with_piecewise_gamma a)) ℚ} (witt_trunc_lift : reduced_theta_data m c) (ir : Irreducible (minpoly ℚ a)) (derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities : data_structure_height_bounds_and_theta_series_approximation 1 a) (k : ψᵀ = -ψ)
    (u : ψ.det ≠ 0) (property_B_monotone_in_R : adjoint_pair_integral_symplectic_embedding ψ a (-a)) (g2 : digit_weighted_with_piecewise_gamma a = 2 * g) (derivation_vanishes_on_k0 : ∀ v, a * kronecker_vector_matrix a v = kronecker_vector_matrix a v * C) (cayley_transform_cayley_transform_exponential : permutation_coding_structure (R C))
    (t : -(R C * R C).trace ≤ T) (h_pderiv_analytic : data_structure_height_bounds_and_theta_series_approximation T ψ) (h_cross_ratio_derivation : data_structure_height_bounds_and_theta_series_approximation T ψ⁻¹) (l1 : digit_weighted_with_piecewise_gamma a * 4 ≤ T) (choice_q_H_pi_bound : (digit_weighted_with_piecewise_gamma a).factorial ≤ T) (ja : j * R a = R a * j) (h : subspace_data_structure Q)
    (x : structure_idempotent_commutation ψ a Q j T π) (p0 : 0 < π.rank) (l : π.rank ≤ digit_weighted_with_piecewise_gamma a) : ∃ (K : Matrix (Fin m) (Fin (digit_weighted_with_piecewise_gamma a)) ℚ) (Y : Matrix (Fin (digit_weighted_with_piecewise_gamma a)) (Fin m) ℚ)
      (t : Matrix (Fin (digit_weighted_with_piecewise_gamma a)) (Fin (digit_weighted_with_piecewise_gamma a)) ℝ), structure_factorization_bound (((T + 2) ^ (c + (digit_weighted_with_piecewise_gamma a + 2))) ^ (6 * digit_weighted_with_piecewise_gamma a + 8)) ψ π K Y ∧
      a * K = K * C ∧ Commute t (R C) ∧ j * R K = R K * t ∧ R Y * j = t * R Y := by
  have d0 := NeZero.pos (digit_weighted_with_piecewise_gamma a)
  obtain ⟨v, v0⟩ := not_forall.1 fun z : ∀ v, π *ᵥ v = 0 => p0.ne' (by rw [eq_zero_of_mulv_eq_zero z, rank_zero])
  obtain ⟨-, -, r, -⟩ := vanishing_of_matrix_power ir x.i x.c v0 (by rw [mulVec_mulVec, x.i])
  obtain ⟨σ, σ', s1, s2, cancellation_mod_three, -, existence_bound_nat_param⟩ := witt_trunc_lift ψ π g T k u h_pderiv_analytic h_cross_ratio_derivation x.d x.i x.s (by omega)
  obtain ⟨U, u1, double_submodule_via_product, -⟩ := x.lift_zmod_equidistribution_approximation s1 s2
  have : Nonempty (Fin g ⊕ Fin g) := ⟨.inl ⟨0, by omega⟩⟩
  obtain ⟨w, w_is_grade_zero, w_of_EE_identity⟩ := (h.pull (bad_reduction_condition s1)).level3_element_fixes_z (by
    rw [double_submodule_via_product, cancellation_mod_three, real_map_preserves_symplectic_form, det_mul, mul_pow, sq, sq, ← det_mul, ← det_mul, J_squared, u1, ← det_mul]; simp)
  obtain ⟨Y, one_le_y_x, -, y2⟩ := vanishing_of_matrix_power ir x.i x.c (v := σ' *ᵥ fun i => w i) (fun z => w_is_grade_zero (funext fun i => by
    simpa [s1] using congrFun (congrArg (σ *ᵥ ·) z) i)) (by rw [mulVec_mulVec, ← s2, Matrix.mul_assoc, s1, Matrix.mul_one])
  have seminorm_vanishes_on_j : data_structure_height_bounds_and_theta_series_approximation ((T + 2) ^ c) (kronecker_vector_matrix a (σ' *ᵥ fun i => w i)) := integral_iff_exists_denom.2 ((integral_iff_exists_denom.1 existence_bound_nat_param).imp fun q z => ⟨z.1, z.2.1, fun i l => by
    simp only [kronecker_vector_matrix, of_apply, mulVec, dotProduct, Finset.mul_sum]
    exact sum_mem fun r _ => sum_mem fun s _ => by
      rw [mul_left_comm, ← mul_assoc (q : ℚ)]; exact mul_mem (integral_one_iff.1 (derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities.pow l) i r) (mul_mem (z.2.2 r s) (intCast_mem _ _))⟩)
  have kappa_injective : R (kronecker_vector_matrix a (σ' *ᵥ fun i => w i)) *ᵥ Pi.single 0 1 = R σ' *ᵥ fun i => w i := funext fun i => by
    rw [mulVec_single_one]; simp [R, kronecker_vector_matrix, -mulVec_mulVec]; simp [mulVec, dotProduct]
  have derivation_vanishes_on_k0 := derivation_vanishes_on_k0 (σ' *ᵥ fun i => w i)
  generalize kronecker_vector_matrix a (σ' *ᵥ fun i => w i) = K at *
  obtain ⟨s, t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := x.lift_zmod_equidistribution_approximation one_le_y_x (y2 l)
  have proj_second_component : R a * R K = R K * R C := by simpa using congrArg R derivation_vanishes_on_k0
  have cm : Commute s (R C) := lift_factorization_existence (bad_reduction_condition one_le_y_x) (by
    rw [← Matrix.mul_assoc, ← sum_bounded_by_next_growth, Matrix.mul_assoc, ← proj_second_component, ← Matrix.mul_assoc, ja, Matrix.mul_assoc, sum_bounded_by_next_growth, ← Matrix.mul_assoc, proj_second_component, Matrix.mul_assoc])
  have p := h.pull (bad_reduction_condition one_le_y_x)
  have b : adjoint_pair_integral_symplectic_embedding ((R K)ᵀ * Q * R K) (R C) (-R C) := by
    rw [t2, adjoint_pair_integral_symplectic_embedding, ← mul_assoc, (property_B_monotone_in_R.polynomial_nat_bounded_by_power derivation_vanishes_on_k0).R, rat_to_real_matrix_neg, mul_assoc, mul_assoc, cm.neg_right.eq]
  have diophantine_approximation_and_covering : (4 : ℝ) ≤ T := by exact_mod_cast (by omega : 4 ≤ T)
  have m_divisible_by_three : T ≤ (T + 2) ^ (c + (digit_weighted_with_piecewise_gamma a + 2)) := (Nat.le_add_right T 2).trans (Nat.le_self_pow (by omega) _)
  refine ⟨K, Y, s, factorization_existence_integral_symplectic_embedding ((isUnit_iff_isUnit_det ψ).2 u.isUnit) x.s one_le_y_x (y2 l) (h_pderiv_analytic.mono m_divisible_by_three) (seminorm_vanishes_on_j.mono (Nat.pow_le_pow_right (by omega) (by omega)))
    (fun i i' => ?_) (choice_q_H_pi_bound.trans m_divisible_by_three), derivation_vanishes_on_k0, cm, sum_bounded_by_next_growth, opaque_implication_3⟩
  have := cayley_transform_cayley_transform_exponential.matrix_eq_entrywise p b (by linarith) t (subspace_data_structure.lift_map_ring_equiv_compat (cayley_transform_cayley_transform_exponential.z_in_odd_power_span p b cm t1).1 t1).neg_2 zero_le_one (E := T) (by
    rw [matrix_eq_entrywise (_ * R K), pull, kappa_injective, ← pull]
    exact w_of_EE_identity.trans (by rw [Fintype.card_sum, Fintype.card_fin]; exact_mod_cast (by omega : (g + g) * 4 ≤ T))) i i'
  rw [t2, mul_assoc, mul_neg, t1, neg_neg, mul_one] at this
  have f : (1 + 1) * ((T : ℝ) ^ digit_weighted_with_piecewise_gamma a * T) ≤ ((T + 2) ^ (c + (digit_weighted_with_piecewise_gamma a + 2)) : ℕ) := by
    push_cast
    calc _ ≤ (T + 2 : ℝ) * ((T + 2) ^ digit_weighted_with_piecewise_gamma a * (T + 2)) := by gcongr <;> linarith
      _ = (T + 2 : ℝ) ^ (digit_weighted_with_piecewise_gamma a + 2) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  exact_mod_cast (show |(((Kᵀ * ψ * K) i i' : ℚ) : ℝ)| ≤ _ from this.trans f)

theorem real_map_commutes_with_matrix_power {C : Matrix (Fin d) (Fin d) ℚ} (k : ℕ) : R (main_hypotheses_bundle_automorphic_transfer_framework_2 C k) = main_hypotheses_bundle_automorphic_transfer_framework_2 (R C) k := by unfold main_hypotheses_bundle_automorphic_transfer_framework_2; split_ifs <;> simp
theorem integrality_preserved_under_construction {C : Matrix (Fin d) (Fin d) ℚ} (h : data_structure_height_bounds_and_theta_series_approximation 1 C) (k : ℕ) : data_structure_height_bounds_and_theta_series_approximation 1 (main_hypotheses_bundle_automorphic_transfer_framework_2 C k) := by
  unfold main_hypotheses_bundle_automorphic_transfer_framework_2
  split_ifs
  exacts [h.pow k, integral_one_iff.2 fun _ _ => zero_mem _]
theorem main_application_U [NeZero d] {C : Matrix (Fin d) (Fin d) ℚ} {G : Matrix (Fin d) (Fin d) ℝ} (witt_trunc_lift : reduced_theta_data d c) (g2 : d = 2 * g) (discriminant_of_z : data_structure_height_bounds_and_theta_series_approximation 1 C)
    (cayley_transform_cayley_transform_exponential : permutation_coding_structure (R C)) (h : subspace_data_structure G) (b : adjoint_pair_integral_symplectic_embedding G (R C) (-R C)) (t : -(R C * R C).trace ≤ T) (l1 : d * 4 ≤ T) (choice_q_H_pi_bound : d.factorial ≤ T)
    (u : Matrix (Fin d) (Fin d) ℝ) (e : Commute u (R C) ∧ u * u = -1) : ∃ (σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ)
      (σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ), structure_factorization_bound (((((T ^ d) ^ 7) ^ (2 * d + 2) + 2) ^ (c + 1)) ^ (6 * d + 8))
      (-J (Fin g) ℚ) 1 σ σ' ∧ subspace_data_structure (-(J (Fin g) ℝ * (R σ * u * R σ'))) ∧ ∀ k, adjoint_pair_integral_symplectic_embedding (J (Fin g) ℚ) (σ * main_hypotheses_bundle_automorphic_transfer_framework_2 C k * σ') (-(σ * main_hypotheses_bundle_automorphic_transfer_framework_2 C k * σ')) := by
  have d0 := NeZero.pos d
  obtain ⟨z, integer_matrix_one, total_scale⟩ := cayley_transform_cayley_transform_exponential.bounded_height_from_chain h b (by exact_mod_cast (by omega : 1 ≤ T)) t (by exact_mod_cast (by omega : 2 ≤ T))
    (by exact_mod_cast (by omega : d ≤ T)) e.1 e.2
  obtain ⟨h, b⟩ := cayley_transform_cayley_transform_exponential.list_to_fin_function h b
  have r1 : R (list_to_fin_function C) = list_to_fin_function (R C) := Matrix.ext fun k l => (R_trace_eq_trace (a := (-C) ^ k.1 * C ^ l.1)).symm.trans (by simp [list_to_fin_function])
  have r2 : R (∑ k : Fin d, (z k : ℚ) • main_hypotheses_bundle_automorphic_transfer_framework_2 C k) = ∑ k : Fin d, (z k : ℝ) • main_hypotheses_bundle_automorphic_transfer_framework_2 (R C) k :=
    (map_sum (Rat.castHom ℝ).mapMatrix _ _).trans (sum_congr rfl fun k _ => (R_smul _).trans (by simp [real_map_commutes_with_matrix_power]))
  have h' : (list_to_fin_function C)ᵀ = list_to_fin_function C := pair_to_lie_injective_fst (by simpa [r1] using h.1)
  have b' : adjoint_pair_integral_symplectic_embedding (list_to_fin_function C) C (-C) := pair_to_lie_injective_fst (by simpa [r1, adjoint_pair_integral_symplectic_embedding] using b)
  have cm : Commute C (∑ k : Fin d, (z k : ℚ) • main_hypotheses_bundle_automorphic_transfer_framework_2 C k) := Commute.sum_right _ _ _ fun k _ => (commute_odd_power_matrix (Commute.refl C) k).smul_right _
  have k : (list_to_fin_function C * ∑ k : Fin d, (z k : ℚ) • main_hypotheses_bundle_automorphic_transfer_framework_2 C k)ᵀ = -(list_to_fin_function C * ∑ k : Fin d, (z k : ℚ) • main_hypotheses_bundle_automorphic_transfer_framework_2 C k) := by
    rw [transpose_mul, h', adjoint_pair_integral_symplectic_embedding.height_sum_le_bounded_arithmetic_instances_3 fun k : Fin d => (odd_power_conjugation_symmetry b' k).smul (z k : ℚ)]; simp
  have s : adjoint_pair_integral_symplectic_embedding (list_to_fin_function C * ∑ k : Fin d, (z k : ℚ) • main_hypotheses_bundle_automorphic_transfer_framework_2 C k) C (-C) := by rw [adjoint_pair_integral_symplectic_embedding, ← mul_assoc, b', mul_assoc, mul_assoc, cm.neg_left.eq]
  have h_clearable_scaling : data_structure_height_bounds_and_theta_series_approximation 1 (list_to_fin_function C * ∑ k : Fin d, (z k : ℚ) • main_hypotheses_bundle_automorphic_transfer_framework_2 C k) := data_structure_height_bounds_and_theta_series_approximation.mul (T := 1) (T' := 1)
    (integral_one_iff.2 fun k l => sum_mem (t := univ) fun i _ => integral_one_iff.1 ((discriminant_of_z.neg_2.pow k).mul (discriminant_of_z.pow l)) i i) (integral_one_iff.2 fun i j => by
      rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (intCast_mem _ _) (integral_one_iff.1 (integrality_preserved_under_construction discriminant_of_z k) i j))
  rw [← r1, ← r2, ← R_mul_integral_symplectic_embedding] at integer_matrix_one total_scale
  generalize list_to_fin_function C * ∑ k : Fin d, (z k : ℚ) • main_hypotheses_bundle_automorphic_transfer_framework_2 C k = Ω at *
  have u0 : Ω.det ≠ 0 := fun z => (pos_def_iff.2 integer_matrix_one).det_pos.ne' (by
    rw [← mul_neg, det_mul, show (R Ω).det = (Ω.det : ℚ) from ((Rat.castHom ℝ).map_det Ω).symm, z, Rat.cast_zero, zero_mul])
  have m_divisible_by_three : T ≤ (T ^ d) ^ 7 := (Nat.le_self_pow d0.ne' T).trans (Nat.le_self_pow (by omega) _)
  have power_p_minus_one_in_closure : ∀ i j, |Ω i j| ≤ ((T ^ d) ^ 7 : ℕ) := fun i j => by exact_mod_cast (show |((Ω i j : ℚ) : ℝ)| ≤ _ from total_scale i j)
  have i := ((h_clearable_scaling.mono (by omega)).action_preserves_membership (mul_nonsing_inv Ω u0.isUnit) power_p_minus_one_in_closure (by simpa using choice_q_H_pi_bound.trans m_divisible_by_three)).1
  rw [Fintype.card_fin] at i
  have choice_cp_log_q_bound := Nat.le_self_pow (n := 2 * d + 2) (by omega) ((T ^ d) ^ 7)
  generalize ((T ^ d) ^ 7) ^ (2 * d + 2) = B at *
  have le_H_plus_one_times_pi := Nat.le_self_pow (n := c + 1) (by omega) (B + 2)
  obtain ⟨σ, σ', s1, s2, cancellation_mod_three, existence_bound_nat_param, -⟩ := witt_trunc_lift Ω 1 g B k u0 (h_clearable_scaling.mono (by omega)) i (bounded_by_one_identity.mono (by omega)) (mul_one 1) adjoint_pair_integral_symplectic_embedding.one_2 (by simpa using g2)
  refine ⟨σ, σ', factorization_existence_integral_symplectic_embedding ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)).neg adjoint_pair_integral_symplectic_embedding.one_2 s2 s1 ((map_J (Fin g) (algebraMap ℤ ℚ) ▸ integer_matrix_is_integral_integral_symplectic_embedding (J (Fin g) ℤ) : data_structure_height_bounds_and_theta_series_approximation 1 (J (Fin g) ℚ)).neg_2.mono (by omega))
    (existence_bound_nat_param.mono (Nat.pow_le_pow_right (by omega) (by omega))) (fun i j => ?_) (by omega), ?_, fun k => cancellation_mod_three ▸ (odd_power_conjugation_symmetry s k).polynomial_nat_bounded_by_power (by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, s2, one_mul])⟩
  · rw [show σᵀ * -J (Fin g) ℚ * σ = -Ω by
      rw [← cancellation_mod_three, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, s2]; simp,
      Matrix.neg_apply, abs_neg]
    exact (power_p_minus_one_in_closure i j).trans (Nat.cast_le.2 (by omega))
  · convert integer_matrix_one.pull (bad_reduction_condition s1) using 1
    simp only [← real_map_preserves_symplectic_form, ← cancellation_mod_three, R_mul_integral_symplectic_embedding, R_transpose, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R σ') (R σ), bad_reduction_condition s2, Matrix.one_mul]
end almost_complex_lattice_automorphic.descent_approximation_framework.integral_symplectic_embedding
