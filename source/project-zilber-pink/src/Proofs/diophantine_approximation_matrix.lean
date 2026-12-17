import Proofs.monotone_in_bound
import Proofs.ominimal_definability
import Proofs.ackermann_growth_bounds
import Proofs.lie_algebra_commutation
import Proofs.hermitian_pos_semidefinite

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.R Matrix
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds p_adic_condition)
open scoped Kronecker

theorem predicate_monotone_in_constant {κ : Type} [Fintype κ] {c c' : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (h : p_adic_condition c Q χ) (l : c' ≤ c) : p_adic_condition c' Q χ := by
  obtain ⟨s, p, b, m⟩ := h
  refine ⟨s, p, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (b i j), fun v => le_trans ?_ (m v)⟩
  exact mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (p i).le (sq_nonneg _))

theorem entry_bound_via_integer_matrix (property_B_monotone_in_R : hat_predicate) {κ : Type} [Fintype κ] [DecidableEq κ] {R : ℕ} (B : growth_param_conditions R) (c : Fintype.card κ ≤ R) (Q : Matrix κ κ ℝ)
    (Y P P' : Matrix κ κ ℤ) (χ : κ → ℝ) (ν : ℝ) (e : P * P' = 1) (w : p_adic_condition (1 / R) ((int_matrix_to_real_matrix_quadratic_form_bounds P)ᵀ * Q * int_matrix_to_real_matrix_quadratic_form_bounds P) χ)
    (d : Q.det ≠ 0) (s : (int_matrix_to_real_matrix_quadratic_form_bounds Y)ᵀ * Q = Q * int_matrix_to_real_matrix_quadratic_form_bounds Y) (h0 : 0 < ν) (t : (int_matrix_to_real_matrix_quadratic_form_bounds Y * int_matrix_to_real_matrix_quadratic_form_bounds Y).trace ≤ ν) (i j : κ) :
    |((P' * Y * P) i j : ℝ)| ≤ A 1 R * ν :=
  property_B_monotone_in_R κ R B c Q (int_matrix_to_real_matrix_quadratic_form_bounds Y) (int_matrix_to_real_matrix_quadratic_form_bounds P) (int_matrix_to_real_matrix_quadratic_form_bounds P') (P' * Y * P) χ ν
    (by rw [← map_preserves_matrix_multiplication, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one) (by rw [map_preserves_matrix_multiplication, map_preserves_matrix_multiplication]) w d s h0 t i j

theorem A_monotone_in_second_argument {k a a' : ℕ} (h : a ≤ a') : A k a ≤ A k a' := (ack_mono_right 6).iterate k h

theorem existence_of_approximation_matrix (h_diag_2 : positive_definite_diagonalization) {D : data_bundle_almost_complex_lattice_automorphic} {R b : ℕ} (s : bounded_integral_element_bounded_integrality D R) (l : A 1 R ≤ b) : ∀ y ∈ D.X, ∃ P, D.approximable_by_witness P (1 / b) y := fun y hy => by
  obtain ⟨P, χ, w⟩ := h_diag_2 D.n R s.1 s.2.1.1 (D.real_quadratic_operator y) (bounded_lattice_approximation.posDef_bounded_lattice_approximation hy)
  have a0 : (0 : ℝ) < A 1 R := by exact_mod_cast (lt_of_lt_of_le (by decide) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (j := 1) s.1))
  exact ⟨P, hy, χ, predicate_monotone_in_constant w (one_div_le_one_div_of_le a0 (by exact_mod_cast l))⟩

theorem base_point_approximation {D : data_bundle_almost_complex_lattice_automorphic} {b₁ b : ℕ} (z : positive_definite_and_nilpotent_bounds D b₁) (bound_iterated : 1 ≤ b₁) (l : D.n * (b₁ * (1 + b₁) ^ 2) ≤ b) (index_three : 0 < b) :
    D.approximable_by_witness 1 (1 / b) D.y₀ := by
  have hy : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := (z.1 _ hy)
  have yb := z.2.1
  have e : ((1 : gl_int D.n).1.map (Int.cast : ℤ → ℝ)) = 1 := by simp
  have h_block_diag_support : (0 : ℝ) < b := by exact_mod_cast index_three
  have lR : (D.n : ℝ) * (b₁ * (1 + b₁) ^ 2) ≤ b := by exact_mod_cast l
  have b_one_le : (1 : ℝ) ≤ b₁ := by exact_mod_cast bound_iterated
  have K : (b₁ : ℝ) * (1 + ‖D.y₀‖) ^ 2 ≤ b₁ * (1 + b₁) ^ 2 := by gcongr
  have K0 : (0 : ℝ) < b₁ * (1 + ‖D.y₀‖) ^ 2 := by positivity
  refine ⟨hy, fun _ => 1, ?_⟩
  rw [e, transpose_one, Matrix.one_mul, Matrix.mul_one]
  refine ⟨(bounded_lattice_approximation.posDef_bounded_lattice_approximation hy).1, fun _ => one_pos, fun i j => ?_, fun m => ?_⟩
  · have n1 : (1 : ℝ) ≤ D.n := by exact_mod_cast Fin.pos i
    rw [one_div, inv_mul_le_iff₀ h_block_diag_support, mul_one]
    have := total_scale i j
    nlinarith
  · have q0 := integer_matrix_one m
    have hs : ∑ i, (1 : ℝ) * m i ^ 2 ≤ D.n * ‖m‖ ^ 2 := by
      have : ∀ i, (1 : ℝ) * m i ^ 2 ≤ ‖m‖ ^ 2 := fun i => by
        have := norm_le_pi_norm m i
        rw [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (m i), sq_abs (m i)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => this i).trans ?_
      simp [Finset.card_univ, nsmul_eq_mul]
    have q_bracket_bound : 0 ≤ m ⬝ᵥ D.real_quadratic_operator D.y₀ *ᵥ m := by nlinarith [sq_nonneg ‖m‖]
    rw [one_div, inv_mul_le_iff₀ h_block_diag_support]
    have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left K n0, mul_le_mul_of_nonneg_left q0 n0, mul_le_mul_of_nonneg_right lR q_bracket_bound,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left K n0) q_bracket_bound]


theorem integer_matrix_det_nonzero {n : ℕ} (P : gl_int n) : ((P.1.map (Int.cast : ℤ → ℝ))).det ≠ 0 := det_ne_zero_of_right_inverse (gl_int_to_matrix_R_inv (R := ℝ) P).1

theorem approximation_close_product_bound (property_B_monotone_in_R : hat_predicate) {D : data_bundle_almost_complex_lattice_automorphic} {R b : ℕ} (s : bounded_integral_element_bounded_integrality D R) (l : A 1 (2 * R) * (2 * D.n + 1) ≤ b) :
    ∀ P P' y, D.approximable_by_witness P (1 / R) y → D.approximable_by_witness P' (1 / R) y → pure_shimura_bounds_composite_structure b (P⁻¹ * P') := fun P P' y ⟨hy, χ, w⟩ ⟨_, χ', w'⟩ => by
  have etale_lifting : growth_param_conditions (2 * R) := by have := s.1; unfold growth_param_conditions at this ⊢; omega
  have c2 : Fintype.card (Fin D.n ⊕ Fin D.n) ≤ 2 * R := by
    rw [Fintype.card_sum, Fintype.card_fin]; have := s.2.1.1; omega
  have pair_relation_def : (0 : ℝ) < R := by have := s.1; unfold growth_param_conditions at this; exact_mod_cast (show 0 < R by omega)
  have hc : (0 : ℝ) < 1 / R := by positivity
  have bound_n_H := ((matrix_quadratic_form_bounds.condition_implies_tau_property_matrix_quadratic_form_bounds (Fin D.n) (Fin D.n) _ _ _ hc w).2 _ _ w').2
  have h_w_b_pos := predicate_monotone_in_constant bound_n_H (show (1 : ℝ) / ((2 * R : ℕ) : ℝ) ≤ 1 / R from one_div_le_one_div_of_le pair_relation_def (by push_cast; linarith))
  set a := P.1.map (Int.cast : ℤ → ℝ)
  set a' := P'.1.map (Int.cast : ℤ → ℝ)
  set inverse_map_roundtrip := P⁻¹.1.map (Int.cast : ℤ → ℝ)
  set alg_indep_hyp := P'⁻¹.1.map (Int.cast : ℤ → ℝ)
  set M := D.real_quadratic_operator y
  have i_two_ge_one : a * inverse_map_roundtrip = 1 := (gl_int_to_matrix_R_inv (R := ℝ) P).1
  have inv_gamma_mul_eq_one : a' * alg_indep_hyp = 1 := (gl_int_to_matrix_R_inv (R := ℝ) P').1
  have e1 : ∀ X, alg_indep_hypᵀ * (a'ᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, ← transpose_mul, inv_gamma_mul_eq_one, transpose_one, Matrix.one_mul]
  have e2 : ∀ X, a * (inverse_map_roundtrip * X) = X := fun X => by rw [← Matrix.mul_assoc, i_two_ge_one, Matrix.one_mul]
  have g_inverse_lipschitz : ∀ X, inverse_map_roundtripᵀ * (aᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, ← transpose_mul, i_two_ge_one, transpose_one, Matrix.one_mul]
  have eventually_property_c_at_top : ∀ X, a' * (alg_indep_hyp * X) = X := fun X => by rw [← Matrix.mul_assoc, inv_gamma_mul_eq_one, Matrix.one_mul]
  have hG : (P⁻¹ * P').1.map (Int.cast : ℤ → ℝ) = inverse_map_roundtrip * a' := gl_int_to_matrix_R_mul _ _
  have hH : (P⁻¹ * P')⁻¹.1.map (Int.cast : ℤ → ℝ) = alg_indep_hyp * a := by
    rw [show (P⁻¹ * P')⁻¹ = P'⁻¹ * P by group]; exact gl_int_to_matrix_R_mul _ _
  set G := (P⁻¹ * P').1.map (Int.cast : ℤ → ℝ) with h_log_height_bound_11
  set H := (P⁻¹ * P')⁻¹.1.map (Int.cast : ℤ → ℝ) with h_diff_on_ball_4
  have derivative_height_bound_weierstrass_height_lattice : G * H = 1 := (gl_int_to_matrix_R_inv (R := ℝ) (P⁻¹ * P')).1
  have group_action_analytic_chart_data : H * G = 1 := (gl_int_to_matrix_R_inv (R := ℝ) (P⁻¹ * P')).2
  let Y : Matrix (Fin D.n ⊕ Fin D.n) (Fin D.n ⊕ Fin D.n) ℤ := fromBlocks 0 (P⁻¹ * P').1 (P⁻¹ * P')⁻¹.1 0
  have norm_via_algebra_map : int_matrix_to_real_matrix_quadratic_form_bounds Y = fromBlocks 0 G H 0 := by
    ext (i | i) (j | j) <;> simp [int_matrix_to_real_matrix_quadratic_form_bounds, Y, G, H]
  have t1 : int_matrix_to_real_matrix_quadratic_form_bounds (1 : Matrix (Fin D.n ⊕ Fin D.n) (Fin D.n ⊕ Fin D.n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have indicator_vec : (fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a')).det ≠ 0 := by
    rw [det_fromBlocks_zero₂₁, det_mul, det_mul, det_transpose, det_mul, det_mul, det_transpose]
    have m0 := (bounded_lattice_approximation.posDef_bounded_lattice_approximation hy).det_pos.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (integer_matrix_det_nonzero P) m0) (integer_matrix_det_nonzero P)) (mul_ne_zero (mul_ne_zero (integer_matrix_det_nonzero P') m0) (integer_matrix_det_nonzero P'))
  have sa' : (int_matrix_to_real_matrix_quadratic_form_bounds Y)ᵀ * fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a') = fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a') * int_matrix_to_real_matrix_quadratic_form_bounds Y := by
    rw [norm_via_algebra_map, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [hG, hH]
    simp only [transpose_mul, Matrix.mul_assoc, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top]
  have tr : (int_matrix_to_real_matrix_quadratic_form_bounds Y * int_matrix_to_real_matrix_quadratic_form_bounds Y).trace ≤ ((2 * D.n + 1 : ℕ) : ℝ) := by
    rw [norm_via_algebra_map, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, derivative_height_bound_weierstrass_height_lattice, group_action_analytic_chart_data, fromBlocks_one, trace_one, Fintype.card_sum,
      Fintype.card_fin]
    push_cast; linarith
  have key := entry_bound_via_integer_matrix property_B_monotone_in_R etale_lifting c2 _ Y 1 1 (Sum.elim χ χ') _ (mul_one 1)
    (by rw [t1, transpose_one, Matrix.one_mul, Matrix.mul_one]; exact h_w_b_pos) indicator_vec sa' (by positivity) tr
  have lR : ((A 1 (2 * R) : ℕ) : ℝ) * ((2 * D.n + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast l
  refine fun i j => ⟨?_, ?_⟩
  · have := (key (.inl i) (.inr j)).trans lR
    simp only [Matrix.one_mul, Matrix.mul_one, Y, fromBlocks_apply₁₂] at this
    exact_mod_cast this
  · have := (key (.inr i) (.inl j)).trans lR
    simp only [Matrix.one_mul, Matrix.mul_one, Y, fromBlocks_apply₂₁] at this
    exact_mod_cast this

section
variable {l m o ι : Type} [Fintype m] [Fintype ι]
theorem matrix_product_entry_bound_diophantine_approximation_and_covering {X : Matrix l m ℤ} {Y : Matrix m o ℤ} {a b c : ℕ} (hc : Fintype.card m ≤ c) (u : ∀ i j, |X i j| ≤ a)
    (v : ∀ i j, |Y i j| ≤ b) (i : l) (k : o) : |(X * Y) i k| ≤ (c * (a * b) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((a * b : ℕ) : ℤ) fun j _ => ?_).trans ?_)
  · rw [abs_mul]; push_cast; exact mul_le_mul (u i j) (v j k) (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [Finset.card_univ, nsmul_eq_mul]; push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
theorem trace_bound_diophantine_approximation_and_covering {X : Matrix ι ι ℤ} {a c : ℕ} (h : ∀ i j, |X i j| ≤ a) (hc : Fintype.card ι ≤ c) : |X.trace| ≤ (c * a : ℕ) := by
  unfold Matrix.trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a : ℤ) fun j _ => h j j).trans ?_)
  rw [Finset.card_univ, nsmul_eq_mul]; push_cast
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
variable [DecidableEq ι]
theorem determinant_bound_diophantine_approximation_and_covering {X : Matrix ι ι ℤ} {x : ℕ} (h : ∀ i j, |X i j| ≤ x) :
    |X.det| ≤ ((Fintype.card ι).factorial * x ^ Fintype.card ι : ℕ) := by
  have := Matrix.det_le (A := X) (abv := AbsoluteValue.abs) (x := (x : ℤ)) fun i j => h i j
  simpa [nsmul_eq_mul] using this
theorem adjugate_entry_bound_diophantine_approximation_and_covering {X : Matrix ι ι ℤ} {x : ℕ} (h : ∀ i j, |X i j| ≤ x) (h1 : 1 ≤ x) (i j : ι) :
    |X.adjugate i j| ≤ ((Fintype.card ι).factorial * x ^ Fintype.card ι : ℕ) := by
  rw [adjugate_apply]
  refine determinant_bound_diophantine_approximation_and_covering fun k l => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simp; exact_mod_cast h1
    · simp
  · exact h k l
end

theorem conjugation_entry_bound_diophantine_approximation_and_covering (property_B_monotone_in_R : hat_predicate) {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ} (s : bounded_integral_element_bounded_integrality D R) : ∃ N : ℕ, N ≤ A 17 R ∧
    ∀ (P : gl_int D.n) y, D.approximable_by_witness P (1 / R) y → ∀ i j, |(P⁻¹.1 * poly_bounded_at D.L ℤ * (P.1 ⊗ₖ P.1)) i j| ≤ N := by
  have B := s.1
  have nR : D.n ≤ R := s.2.1.1
  have nat_matrix_to_real := s.2.1.2
  have bad_reduction_condition : (1 : ℝ) ≤ R := by have := s.1; unfold growth_param_conditions at this; exact_mod_cast (show 1 ≤ R by omega)
  have proj_second_component : int_matrix_to_real_matrix_quadratic_form_bounds (transpose_relation D.L ℤ) = transpose_relation D.L ℝ := by ext; simp [int_matrix_to_real_matrix_quadratic_form_bounds, transpose_relation]
  have ceil_t_pow : ∀ X : sq_matrix D.n ℤ, int_matrix_to_real_matrix_quadratic_form_bounds (X ⊗ₖ X) = int_matrix_to_real_matrix_quadratic_form_bounds X ⊗ₖ int_matrix_to_real_matrix_quadratic_form_bounds X := fun X => by ext; simp [int_matrix_to_real_matrix_quadratic_form_bounds]
  have hc' : ∀ i j k, |D.L.c i j k| ≤ (R : ℤ) := nat_matrix_to_real
  have hk : ∀ i j, |transpose_relation D.L ℤ i j| ≤ (D.n * (D.n * (R * R)) : ℕ) := fun i j => by
    show |(((D.L.c i * D.L.c j).trace : ℤ) : ℤ)| ≤ _
    exact trace_bound_diophantine_approximation_and_covering (fun a b => matrix_product_entry_bound_diophantine_approximation_and_covering (c := D.n) (by rw [Fintype.card_fin]) (hc' i) (hc' j) a b) (by rw [Fintype.card_fin])
  set eval_poly_mv_at := D.n * (D.n * (R * R)) with h_div_le_2
  have k_subset_k' : ∀ i j, |(transpose_relation D.L ℤ ⊗ₖ transpose_relation D.L ℤ) i j| ≤ (eval_poly_mv_at * eval_poly_mv_at + 1 : ℕ) := fun i j => by
    rw [kroneckerMap_apply, abs_mul]; push_cast
    nlinarith [hk i.1 j.1, hk i.2 j.2, abs_nonneg (transpose_relation D.L ℤ i.1 j.1), abs_nonneg (transpose_relation D.L ℤ i.2 j.2)]
  set eK := (D.n * D.n).factorial * (eval_poly_mv_at * eval_poly_mv_at + 1) ^ (D.n * D.n) with h_all_e_in_k2
  have h_card_prod : Fintype.card (Fin D.n × Fin D.n) = D.n * D.n := by rw [Fintype.card_prod, Fintype.card_fin]
  have hd : |(transpose_relation D.L ℤ ⊗ₖ transpose_relation D.L ℤ).det| ≤ eK := by have := determinant_bound_diophantine_approximation_and_covering k_subset_k'; rwa [h_card_prod] at this
  have hK' : ∀ i j, |(transpose_relation D.L ℤ ⊗ₖ transpose_relation D.L ℤ).adjugate i j| ≤ eK := fun i j => by
    have := adjugate_entry_bound_diophantine_approximation_and_covering k_subset_k' (by omega) i j; rwa [h_card_prod] at this
  have hB : ∀ i j, |poly_bounded_at D.L ℤ i j| ≤ (R : ℤ) := fun i j => hc' _ _ _
  have hBt : ∀ i j, |(poly_bounded_at D.L ℤ)ᵀ i j| ≤ (R : ℤ) := fun i j => hc' _ _ _
  obtain ⟨d, K', d0, hK, h_log_le_linear, hKK'⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d ≠ 0 ∧ (transpose_relation D.L ℝ ⊗ₖ transpose_relation D.L ℝ) * int_matrix_to_real_matrix_quadratic_form_bounds K' = (d : ℝ) • 1 ∧
      |d| ≤ eK ∧ ∀ i j, |K' i j| ≤ eK :=
    ⟨(transpose_relation D.L ℤ ⊗ₖ transpose_relation D.L ℤ).det, adjugate (transpose_relation D.L ℤ ⊗ₖ transpose_relation D.L ℤ), by
      have : (transpose_relation D.L ℤ).det ≠ 0 := fun e => M_nonsingular (R := ℝ) D.mem (by rw [← proj_second_component, int_matrix_to_real_matrix_quadratic_form_bounds, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← proj_second_component, ← ceil_t_pow, ← map_preserves_matrix_multiplication, mul_adjugate]
      generalize (transpose_relation D.L ℤ ⊗ₖ transpose_relation D.L ℤ).det = e
      ext a b; simp only [int_matrix_to_real_matrix_quadratic_form_bounds, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp, hd, hK'⟩
  set e1 := D.n * D.n * (eK * R) with he1
  have h1 : ∀ i j, |(K' * (poly_bounded_at D.L ℤ)ᵀ) i j| ≤ e1 := matrix_product_entry_bound_diophantine_approximation_and_covering (by rw [h_card_prod]) hKK' hBt
  set e2 := D.n * (e1 * eval_poly_mv_at) with e2_intertwining
  have h2 : ∀ i j, |(K' * (poly_bounded_at D.L ℤ)ᵀ * transpose_relation D.L ℤ) i j| ≤ e2 := matrix_product_entry_bound_diophantine_approximation_and_covering (by rw [Fintype.card_fin]) h1 hk
  set e := e2 + eK * R with he
  obtain ⟨Ab, hA⟩ : ∃ Ab, Ab = fromBlocks 0 (-(K' * (poly_bounded_at D.L ℤ)ᵀ * transpose_relation D.L ℤ)) (d • poly_bounded_at D.L ℤ) 0 := ⟨_, rfl⟩
  have submatrix_from_rows : ∀ i j, |Ab i j| ≤ e := by
    rw [hA]; rintro (i | i) (j | j)
    · simp
    · rw [fromBlocks_apply₁₂, neg_apply, abs_neg]; exact (h2 i j).trans (Nat.cast_le.2 (Nat.le_add_right _ _))
    · rw [fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul, abs_mul]
      refine le_trans ?_ (Nat.cast_le.2 (Nat.le_add_left (eK * R) e2))
      push_cast; exact mul_le_mul h_log_le_linear (hB i j) (abs_nonneg _) (Nat.cast_nonneg _)
    · simp
  have obtain_pair : Fintype.card ((Fin D.n × Fin D.n) ⊕ Fin D.n) = D.n * D.n + D.n := by
    rw [Fintype.card_sum, h_card_prod, Fintype.card_fin]
  set T := (D.n * D.n + D.n) * ((D.n * D.n + D.n) * (e * e)) with hT
  have h_symplectic_invariance : |(int_matrix_to_real_matrix_quadratic_form_bounds Ab * int_matrix_to_real_matrix_quadratic_form_bounds Ab).trace| ≤ (T : ℝ) := by
    have t1 := trace_bound_diophantine_approximation_and_covering (matrix_product_entry_bound_diophantine_approximation_and_covering (c := D.n * D.n + D.n) (le_of_eq obtain_pair) submatrix_from_rows submatrix_from_rows) (le_of_eq obtain_pair)
    have t2 : (int_matrix_to_real_matrix_quadratic_form_bounds Ab * int_matrix_to_real_matrix_quadratic_form_bounds Ab).trace = (((Ab * Ab).trace : ℤ) : ℝ) := by
      rw [← map_preserves_matrix_multiplication]; simp [int_matrix_to_real_matrix_quadratic_form_bounds, Matrix.trace]
    rw [t2, ← Int.cast_abs]; exact_mod_cast t1

  have h_root_intro : A 1 (2 * R ^ 2) * (T + 1) ≤ A 17 R := by
    have n0 : D.n ≤ A 0 R := nR
    have height_zero_real : R ≤ A 0 R := le_rfl
    have q_bracket_bound : R * R ≤ A 1 R := gl_scaling_invariance.filter_mul_step B height_zero_real height_zero_real
    have pm_identity : D.n * (R * R) ≤ A 2 R := gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.up n0) q_bracket_bound
    have ev_negation_identity : eval_poly_mv_at ≤ A 3 R := gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.up n0) pm_identity
    have four_arg_typed_product : eval_poly_mv_at * eval_poly_mv_at ≤ A 4 R := gl_scaling_invariance.filter_mul_step B ev_negation_identity ev_negation_identity
    have field_extension_rational_function_closure : eval_poly_mv_at * eval_poly_mv_at + 1 ≤ A 5 R := gl_scaling_invariance.ad B four_arg_typed_product (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide))
    have prime_power_norm : D.n * D.n ≤ A 1 R := gl_scaling_invariance.filter_mul_step B n0 n0
    have pointwise_has_witness : (eval_poly_mv_at * eval_poly_mv_at + 1) ^ (D.n * D.n) ≤ A 6 R := gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B field_extension_rational_function_closure (gl_scaling_invariance.up prime_power_norm)
    have h_mono_bound_4 : (D.n * D.n).factorial ≤ A 6 R := gl_scaling_invariance.A_factorial_bound B (gl_scaling_invariance.up prime_power_norm)
    have bounded_solvability : eK ≤ A 7 R := gl_scaling_invariance.filter_mul_step B h_mono_bound_4 pointwise_has_witness
    have h_nonneg_product_2 : eK * R ≤ A 8 R := gl_scaling_invariance.filter_mul_step B bounded_solvability (gl_scaling_invariance.up height_zero_real)
    have h_recurrence_step : e1 ≤ A 9 R := gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.up prime_power_norm) h_nonneg_product_2
    have h_mul_zero : e1 * eval_poly_mv_at ≤ A 10 R := gl_scaling_invariance.filter_mul_step B h_recurrence_step (gl_scaling_invariance.up ev_negation_identity)
    have iterated_growth_bound_2 : e2 ≤ A 11 R := gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.up n0) h_mul_zero
    have iterate_bound_4 : e ≤ A 12 R := gl_scaling_invariance.ad B iterated_growth_bound_2 (gl_scaling_invariance.up h_nonneg_product_2)
    have pullback_linear_x : e * e ≤ A 13 R := gl_scaling_invariance.filter_mul_step B iterate_bound_4 iterate_bound_4
    have qc : D.n * D.n + D.n ≤ A 2 R := gl_scaling_invariance.ad B prime_power_norm (gl_scaling_invariance.up n0)
    have h_g_bound_3 : (D.n * D.n + D.n) * (e * e) ≤ A 14 R := gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.up qc) pullback_linear_x
    have h_scaling_bound_2 : T ≤ A 15 R := gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.up qc) h_g_bound_3
    have h_anon : T + 1 ≤ A 16 R := gl_scaling_invariance.ad B h_scaling_bound_2 (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide))
    have rat_matrix_to_real_matrix : 2 * R ^ 2 ≤ A 2 R := gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B height_zero_real (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)))
    have semiconj_map : A 1 (2 * R ^ 2) ≤ A 3 R := (A_monotone_in_second_argument rat_matrix_to_real_matrix).trans_eq gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence
    exact gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.up semiconj_map) h_anon

  have transfer_data_structure_weight_decomposition_proximity : growth_param_conditions (2 * R ^ 2) := by unfold growth_param_conditions at B ⊢; nlinarith
  have cc : Fintype.card ((Fin D.n × Fin D.n) ⊕ Fin D.n) ≤ 2 * R ^ 2 := by rw [obtain_pair]; nlinarith [Nat.mul_le_mul nR nR, Nat.le_mul_self R]
  refine ⟨A 1 (2 * R ^ 2) * (T + 1), h_root_intro, ?_⟩
  rintro P y ⟨hy, χ, w⟩ i j
  have height_zero_real : (0 : ℝ) < R := by linarith
  have hc : (0 : ℝ) < 1 / R := by positivity
  have m0 : 0 < min (1 / (R : ℝ)) ((1 / R) ^ 2) := by positivity
  have low : (1 : ℝ) / ((2 * R ^ 2 : ℕ) : ℝ) ≤ min (1 / (R : ℝ)) ((1 / R) ^ 2) := by
    refine le_min (one_div_le_one_div_of_le height_zero_real (by push_cast; nlinarith)) ?_
    rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (pow_pos height_zero_real 2) (by push_cast; nlinarith)
  have p := bounded_lattice_approximation.mem_limit_set_implies_in_domain hy
  have w_of_WEx_identity := ((matrix_quadratic_form_bounds.condition_implies_tau_property_matrix_quadratic_form_bounds _ _ _ _ χ hc w).2 _ χ w).1
  have W_cubed_zero := ((matrix_quadratic_form_bounds.condition_implies_tau_property_matrix_quadratic_form_bounds _ _ _ _ _ m0 ((matrix_quadratic_form_bounds.condition_implies_tau_property_matrix_quadratic_form_bounds _ Unit _ _ _ (pow_pos hc 2) w_of_WEx_identity).1 _ m0 (min_le_right _ _))).2 _ χ
    ((matrix_quadratic_form_bounds.condition_implies_tau_property_matrix_quadratic_form_bounds _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have q : D.real_quadratic_operator y = -((left_mult_conjugation D.L y)ᵀ * transpose_relation D.L ℝ) := by rw [real_commutation_property p]; rfl
  have witt_trunc_lift : (D.real_quadratic_operator y)ᵀ = D.real_quadratic_operator y := (bounded_lattice_approximation.posDef_bounded_lattice_approximation hy).1
  have a1 : ((d : ℝ) • poly_bounded_at D.L ℝ)ᵀ * D.real_quadratic_operator y = (D.real_quadratic_operator y ⊗ₖ D.real_quadratic_operator y) * -(int_matrix_to_real_matrix_quadratic_form_bounds K' * (poly_bounded_at D.L ℝ)ᵀ * transpose_relation D.L ℝ) := by
    rw [q, show ∀ X : sq_matrix D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (int_matrix_to_real_matrix_quadratic_form_bounds K'),
      hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (poly_bounded_at D.L ℝ), ← admissibility_via_column_maps.1 (left_mult_matrix_is_invertible p.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have := (entry_bound_via_integer_matrix property_B_monotone_in_R transfer_data_structure_weight_decomposition_proximity cc (fromBlocks (D.real_quadratic_operator y ⊗ₖ D.real_quadratic_operator y) 0 0 (D.real_quadratic_operator y)) Ab (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1)
    (fromBlocks (P⁻¹.1 ⊗ₖ P⁻¹.1) 0 0 P⁻¹.1) _ ((T + 1 : ℕ) : ℝ) (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, Units.mul_inv,
        one_kronecker_one, fromBlocks_one]) (by
      rw [show int_matrix_to_real_matrix_quadratic_form_bounds (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1) = fromBlocks (int_matrix_to_real_matrix_quadratic_form_bounds P.1 ⊗ₖ int_matrix_to_real_matrix_quadratic_form_bounds P.1) 0 0 (int_matrix_to_real_matrix_quadratic_form_bounds P.1) by
        ext (a | a) (b | b) <;> simp [int_matrix_to_real_matrix_quadratic_form_bounds]]
      simpa only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, mul_kronecker_mul, kroneckerMap_transpose, int_matrix_to_real_matrix_quadratic_form_bounds] using predicate_monotone_in_constant W_cubed_zero low) (by
      have := (bounded_lattice_approximation.posDef_bounded_lattice_approximation hy).det_pos
      rw [det_fromBlocks_zero₂₁, det_kronecker]; positivity) (by
      have a2 := congrArg transpose a1
      rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, witt_trunc_lift, transpose_transpose] at a2
      rw [show int_matrix_to_real_matrix_quadratic_form_bounds Ab = fromBlocks 0 (-(int_matrix_to_real_matrix_quadratic_form_bounds K' * (poly_bounded_at D.L ℝ)ᵀ * transpose_relation D.L ℝ)) ((d : ℝ) • poly_bounded_at D.L ℝ) 0 by
        rw [hA, ← proj_second_component]; ext (a | a) (b | b) <;> simp [int_matrix_to_real_matrix_quadratic_form_bounds, poly_bounded_at, mul_apply, -zsmul_eq_mul]]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (h_symplectic_invariance.trans (Nat.cast_le.2 (Nat.le_succ T)))) (.inr i) (.inl j)).trans
    (Nat.cast_mul (A 1 (2 * R ^ 2)) (T + 1)).ge
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this

theorem pi_finset_card_integer_interval {n N : ℕ} : (Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n × Fin n =>
    Finset.Icc (-(N : ℤ)) N).card = ((2 * N + 1) ^ (n * n)) ^ n := by
  rw [Fintype.card_piFinset, Finset.prod_const, Fintype.card_piFinset, Finset.prod_const]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Int.card_Icc]
  congr 2; omega
theorem pi_finset_card_zmod {n M : ℕ} [NeZero M] : (Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n =>
    (Finset.univ : Finset (ZMod M))).card = (M ^ n) ^ n := by
  rw [Fintype.card_piFinset, Finset.prod_const, Fintype.card_piFinset, Finset.prod_const]
  simp only [Finset.card_univ, ZMod.card, Fintype.card_fin]

theorem counting_bound_inequality_diophantine_approximation_and_covering {n R N M b b₁ : ℕ} (B : growth_param_conditions R) (nR : n ≤ R) (hN : N ≤ A 17 R) (right_mul_end : M ≤ R) (l : A 22 R * b₁ ≤ b) :
    ((2 * N + 1) ^ (n * n)) ^ n * (b₁ * (M ^ n) ^ n) ≤ b := by
  have n0 : n ≤ A 0 R := nR
  have q0 : 2 * N ≤ A 18 R := gl_scaling_invariance.filter_mul_step B (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide)) hN
  have q_bracket_bound : 2 * N + 1 ≤ A 19 R := gl_scaling_invariance.ad B q0 (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements B (by decide))
  have prime_power_norm : n * n ≤ A 1 R := gl_scaling_invariance.filter_mul_step B n0 n0
  have pm_identity : (2 * N + 1) ^ (n * n) ≤ A 20 R := gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B q_bracket_bound (gl_scaling_invariance.up prime_power_norm)
  have ev_negation_identity : ((2 * N + 1) ^ (n * n)) ^ n ≤ A 21 R := gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B pm_identity (gl_scaling_invariance.up n0)
  have mod_p_map : M ^ n ≤ A 1 R := gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B (right_mul_end : M ≤ A 0 R) n0
  have h_pow_bound_20 : (M ^ n) ^ n ≤ A 2 R := gl_scaling_invariance.nat_poly_bound_growth_bound_predicates B mod_p_map (gl_scaling_invariance.up n0)
  have four_arg_typed_product := gl_scaling_invariance.filter_mul_step B ev_negation_identity (gl_scaling_invariance.up h_pow_bound_20 : _ ≤ A 21 R)
  calc ((2 * N + 1) ^ (n * n)) ^ n * (b₁ * (M ^ n) ^ n) = ((2 * N + 1) ^ (n * n)) ^ n * (M ^ n) ^ n * b₁ := by ring
    _ ≤ A 22 R * b₁ := Nat.mul_le_mul_right _ four_arg_typed_product
    _ ≤ b := l

theorem collision_finding_function (property_B_monotone_in_R : hat_predicate) {D : data_bundle_almost_complex_lattice_automorphic} {R b b₁ : ℕ} (s : bounded_integral_element_bounded_integrality D R) (twist_unit : finite_minimizer_set D b₁) (l : A 22 R * b₁ ≤ b) (index_three : 0 < b) :
    ∀ M, 0 < M → M ≤ R → ∃ f : gl_int D.n → Fin b,
      ∀ P P' y y', D.approximable_by_witness P (1 / R) y → D.approximable_by_witness P' (1 / R) y' → f P = f P' → P' * P⁻¹ ∈ D.tag_of M := by
  intro M m0 right_mul_end
  haveI : NeZero M := ⟨m0.ne'⟩
  obtain ⟨N, hN, str⟩ := conjugation_entry_bound_diophantine_approximation_and_covering property_B_monotone_in_R s
  obtain ⟨β, hβ⟩ : ∃ β : gl_int D.n → Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ, β = fun P => P⁻¹.1 * poly_bounded_at D.L ℤ * (P.1 ⊗ₖ P.1) :=
    ⟨_, rfl⟩
  have hm : ∀ a c, β a = β c → parabolic_automorphism_structure D.L (a * c⁻¹).1 := fun a c e => admissibility_via_column_maps.2 (by
    have := congrArg (fun X => a.1 * X * (c⁻¹.1 ⊗ₖ c⁻¹.1)) e
    simp only [hβ, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  obtain ⟨Q, h_q_plus_one_bound, card_lower_bound_3⟩ : ∃ Q : gl_int D.n → gl_int D.n, (∀ P, β (Q P) = β P) ∧ ∀ P P', β P = β P' → Q P = Q P' :=
    ⟨fun P => Function.invFun β (β P), fun P => Function.invFun_eq ⟨P, rfl⟩, fun P P' e => by simp only [e]⟩
  have h1 : ∀ P, parabolic_automorphism_structure D.L (int_matrix_to_real_matrix_quadratic_form_bounds (Q P * P⁻¹).1) := fun P => ad_intertwining_map (hm _ _ (h_q_plus_one_bound P))
  choose Y z integer_matrix_one total_scale power_p_minus_one_in_closure using fun P => base_result_lie_algebra_commutation _ _ _ D.mem _ ((h1 P).special_mu_set (gl_int_to_matrix_R_inv _).1 D.mem)
  have four_vector_interleave := fun P => (power_p_minus_one_in_closure P).symm ▸ exp_ad_preserves_set (Y P) (mem_connectedComponentIn (integer_matrix_one P))
  have star_one_is_lipschitz : ∀ P y, D.approximable_by_witness P (1 / R) y → ∀ i j, |β P i j| ≤ N := by rw [hβ]; exact str
  let cl : gl_int D.n → Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ × (Fin D.n → ℝ) × (Fin D.n → Fin D.n → ZMod M) :=
    fun P => (β P, z P, fun i j => ((P.1 i j : ℤ) : ZMod M))
  have one_point_weighted_sum_probabilistic_independence_bounds : {z ∈ special_mu_set D.L | left_mult_conjugation D.L z = left_mult_conjugation D.L D.y₀}.Finite := card_zmod_prime D.mem
  let T1 : Finset (Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
  let irreducible_triple_structure : Finset (Fin D.n → Fin D.n → ZMod M) := Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.univ
  let T := T1 ×ˢ (one_point_weighted_sum_probabilistic_independence_bounds.toFinset ×ˢ irreducible_triple_structure)
  have mem : ∀ P y, D.approximable_by_witness P (1 / R) y → cl P ∈ T := fun P y h => by
    exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2
      (abs_le.1 (star_one_is_lipschitz P y h i j)), Finset.mem_product.2 ⟨one_point_weighted_sum_probabilistic_independence_bounds.mem_toFinset.2 ⟨integer_matrix_one P, total_scale P⟩,
        Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_univ _⟩⟩
  have c_k_in_T : T.card ≤ b := by
    have c1 : T1.card = ((2 * N + 1) ^ (D.n * D.n)) ^ D.n := pi_finset_card_integer_interval
    have c2 : one_point_weighted_sum_probabilistic_independence_bounds.toFinset.card ≤ b₁ := by rw [← Set.ncard_eq_toFinset_card _ one_point_weighted_sum_probabilistic_independence_bounds]; exact twist_unit
    have abs_le_one_cases : irreducible_triple_structure.card = (M ^ D.n) ^ D.n := pi_finset_card_zmod
    simp only [T, Finset.card_product, c1, abs_le_one_cases]
    exact (Nat.mul_le_mul le_rfl (Nat.mul_le_mul_right _ c2)).trans (counting_bound_inequality_diophantine_approximation_and_covering s.1 s.2.1.1 hN right_mul_end l)
  let f : gl_int D.n → Fin b := fun P => if h : cl P ∈ T then Fin.castLE c_k_in_T (T.equivFin ⟨cl P, h⟩) else ⟨0, index_three⟩
  refine ⟨f, fun P P' y y' hP hP' e => ?_⟩
  have e' : cl P = cl P' := by
    simp only [f, dif_pos (mem P y hP), dif_pos (mem P' y' hP'), Fin.castLE_inj] at e
    exact congrArg Subtype.val (T.equivFin.injective e)
  obtain ⟨e1, e2, g_inverse_lipschitz⟩ : β P = β P' ∧ z P = z P' ∧ (fun i j => ((P.1 i j : ℤ) : ZMod M)) = fun i j => ((P'.1 i j : ℤ) : ZMod M) := by
    simpa only [cl, Prod.mk.injEq] using e'
  have a := hm P' P e1.symm
  have i := (gl_int_to_matrix_R_inv (R := ℝ) (P' * P⁻¹)).1
  have m : gl_int_to_matrix_R ℝ (P' * P⁻¹) *ᵥ D.y₀ ∈ D.X := by
    have := group_action_preserves_orbit_backward (h1 P') (gl_int_to_matrix_R_inv _).1 D.mem (four_vector_interleave P') (e2 ▸ four_vector_interleave P)
    rw [card_lower_bound_3 P' P e1.symm] at this
    rwa [mulVec_mulVec, int_matrix_to_real_matrix_quadratic_form_bounds, ← gl_int_to_matrix_R_mul, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  have property_N : preserves_structure D.L D.y₀ (P' * P⁻¹) := ⟨a, Set.Subset.antisymm
    (Set.image_subset_iff.2 fun _ h => group_action_preserves_orbit_forward (ad_intertwining_map a) i D.mem m h) fun v h =>
      ⟨_, group_action_preserves_orbit_backward (ad_intertwining_map a) i D.mem m h, by rw [multiplicative_action_instance, mulVec_mulVec, i, one_mulVec]⟩⟩
  refine Subgroup.subset_closure ⟨property_N, fun p q => ?_⟩
  rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun (congrFun g_inverse_lipschitz p) k)) _

theorem invariance_and_det_implies_det_invariance_automorphic_forms_lie_algebra {F : ℕ → ℕ} (g : fast_growing_structure F) (h_diag_2 : positive_definite_diagonalization) (property_B_monotone_in_R : hat_predicate) (vector_x : dedekind_zeta_nonvanishing F) (scaled_tau_function : prop_holds_diophantine_approximation_and_covering_5 F) : determinant_action_invariance (iterate_99 F) := by
  intro D R b s l
  have sz : positive_definite_and_nilpotent_bounds D (F R) := scaled_tau_function D R (F R) s le_rfl
  have twist_unit : finite_minimizer_set D (F R) := vector_x D R (F R) s le_rfl
  have B := s.1
  have nR : D.n ≤ R := s.2.1.1
  have filtration_structure_valuation_eval_degree_root_set : R ≤ F R := J.infl_le_one_step g R
  have germ_valuation_axioms : growth_param_conditions (F R) := le_trans B filtration_structure_valuation_eval_degree_root_set
  have ratio_ne_zero_x : ∀ k, k ≤ 882 → A k (F R) ≤ b := fun k h => (gl_scaling_invariance.A_compose_function_bound g h).trans l
  have index_three : 0 < b := lt_of_lt_of_le (by decide) ((gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements germ_valuation_axioms (j := 0) (by decide) : 1 ≤ A 0 (F R)).trans (ratio_ne_zero_x 0 (by decide)))
  refine ⟨existence_of_approximation_matrix h_diag_2 s ?_, base_point_approximation sz (le_trans (by decide) germ_valuation_axioms) ?_ index_three, approximation_close_product_bound property_B_monotone_in_R s ?_, collision_finding_function property_B_monotone_in_R s twist_unit ?_ index_three⟩
  · exact (A_monotone_in_second_argument filtration_structure_valuation_eval_degree_root_set).trans (ratio_ne_zero_x 1 (by decide))
  · have n0 : D.n ≤ A 0 (F R) := nR.trans filtration_structure_valuation_eval_degree_root_set
    have f_i_nonzero : F R ≤ A 0 (F R) := le_rfl
    have q_bracket_bound : 1 + F R ≤ A 1 (F R) := gl_scaling_invariance.ad germ_valuation_axioms (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements germ_valuation_axioms (by decide)) f_i_nonzero
    have pm_identity : (1 + F R) ^ 2 ≤ A 2 (F R) := gl_scaling_invariance.nat_poly_bound_growth_bound_predicates germ_valuation_axioms q_bracket_bound (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements germ_valuation_axioms (by decide))
    have ev_negation_identity : F R * (1 + F R) ^ 2 ≤ A 3 (F R) := gl_scaling_invariance.filter_mul_step germ_valuation_axioms (gl_scaling_invariance.up f_i_nonzero) pm_identity
    exact (gl_scaling_invariance.filter_mul_step germ_valuation_axioms (gl_scaling_invariance.up n0) ev_negation_identity).trans (ratio_ne_zero_x 4 (by decide))
  · have q0 : 2 * R ≤ A 1 (F R) := gl_scaling_invariance.filter_mul_step germ_valuation_axioms (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements germ_valuation_axioms (by decide)) filtration_structure_valuation_eval_degree_root_set
    have semiconj_map : A 1 (2 * R) ≤ A 2 (F R) := (A_monotone_in_second_argument q0).trans_eq gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence
    have prime_power_norm : 2 * D.n + 1 ≤ A 2 (F R) := gl_scaling_invariance.ad germ_valuation_axioms (gl_scaling_invariance.filter_mul_step germ_valuation_axioms (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements germ_valuation_axioms (by decide)) (nR.trans filtration_structure_valuation_eval_degree_root_set)) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements germ_valuation_axioms (by decide))
    exact (gl_scaling_invariance.filter_mul_step germ_valuation_axioms semiconj_map prime_power_norm).trans (ratio_ne_zero_x 3 (by decide))
  · exact (gl_scaling_invariance.filter_mul_step germ_valuation_axioms (A_monotone_in_second_argument filtration_structure_valuation_eval_degree_root_set : A 22 R ≤ A 22 (F R)) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl : F R ≤ A 22 (F R))).trans (ratio_ne_zero_x 23 (by decide))

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering
