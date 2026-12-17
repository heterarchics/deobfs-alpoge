import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix
variable {g : ℕ}

private theorem unit_mul_inv_eq_one_matrix_quadratic_form_bounds (c : multiplicative_submultiplicative g) : c.1 * (c⁻¹).1 = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel c)

private theorem inverse_mul_self_eq_one_matrix_quadratic_form_bounds (c : multiplicative_submultiplicative g) : (c⁻¹).1 * c.1 = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel c)

private theorem toR_preserves_matrix_mul (x y : real_matrix g ℚ) : toR (x * y) = toR x * toR y :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private theorem int_to_rat_mul (x y : real_matrix g ℤ) : int_to_rat_matrix (x * y) = int_to_rat_matrix x * int_to_rat_matrix y :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private theorem toR_preserves_integer_multiplication (x y : real_matrix g ℤ) : toR (int_to_rat_matrix (x * y)) = toR (int_to_rat_matrix x) * toR (int_to_rat_matrix y) := by
  rw [int_to_rat_mul, toR_preserves_matrix_mul]

private theorem rational_clear_denominator (z : real_matrix g ℚ) : ∃ (D : ℕ) (w : real_matrix g ℤ), 0 < D ∧ int_to_rat_matrix w = (D : ℚ) • z := by
  set D := ∏ i, ∏ j, (z i j).den
  have hD : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (z i j).den_pos
  have h : ∀ i j, ∃ m : ℤ, (m : ℚ) = D * z i j := by
    intro i j
    obtain ⟨k, hk⟩ : (z i j).den ∣ D :=
      (Finset.dvd_prod_of_mem (fun j => (z i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (z i j).den) (Finset.mem_univ i))
    refine ⟨k * (z i j).num, ?_⟩
    rw [hk]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose w hw using h
  exact ⟨D, Matrix.of w, hD, by ext i j; simp [int_to_rat_matrix, hw]⟩

private theorem sublevel_set_finite_for_posdef_matrix_quadratic_form_bounds {P : real_matrix g ℝ} (hP : P.PosDef) (c : ℝ) :
    {w : real_matrix g ℤ | (toR (int_to_rat_matrix w) * (P⁻¹ * (toR (int_to_rat_matrix w))ᵀ * P)).trace ≤ c}.Finite := by
  have hH := hP.isHermitian
  set U : real_matrix g ℝ := ↑hH.eigenvectorUnitary with hU
  set s : fin_g_coproduct g → ℝ := fun i => Real.sqrt (hH.eigenvalues i) with hs
  have hd : ∀ i, 0 < hH.eigenvalues i := hP.eigenvalues_pos
  have hs0 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hd i)
  have hss : ∀ i, s i * s i = hH.eigenvalues i := fun i => Real.mul_self_sqrt (hd i).le
  have u_le_u_sq : Uᵀ * U = 1 := by
    have := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hUU' : U * Uᵀ = 1 := by
    have := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have hPs : P = U * diagonal hH.eigenvalues * Uᵀ := by
    have := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    simpa using this
  set R : real_matrix g ℝ := diagonal s * Uᵀ with hR
  set matrix_bundle_def : real_matrix g ℝ := U * diagonal (fun i => (s i)⁻¹) with h_ev_eq_2
  have h_mul_eq_one_3 : R * matrix_bundle_def = 1 := by
    rw [hR, h_ev_eq_2, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, u_le_u_sq, Matrix.one_mul, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hs0 i).ne'
  have h_inverse_eq_one : matrix_bundle_def * R = 1 := by
    rw [hR, h_ev_eq_2, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    have : (fun i => (s i)⁻¹ * s i) = fun _ => (1 : ℝ) := by
      funext i; exact inv_mul_cancel₀ (hs0 i).ne'
    rw [this, diagonal_one, Matrix.one_mul, hUU']
  have h_rt_mul_r_eq_p : Rᵀ * R = P := by
    rw [hR, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (diagonal s), diagonal_mul_diagonal, hPs, Matrix.mul_assoc]
    congr 3; funext i; exact hss i
  have h_inv_eq_product : P⁻¹ = matrix_bundle_def * matrix_bundle_defᵀ := by
    apply inv_eq_right_inv
    rw [← h_rt_mul_r_eq_p, Matrix.mul_assoc, ← Matrix.mul_assoc R, h_mul_eq_one_3, Matrix.one_mul, ← transpose_mul,
      h_inverse_eq_one, transpose_one]
  clear_value R matrix_bundle_def
  have hQ : ∀ W : real_matrix g ℝ, (W * (P⁻¹ * Wᵀ * P)).trace =
      ((R * W * matrix_bundle_def) * (R * W * matrix_bundle_def)ᵀ).trace := by
    intro W
    rw [h_inv_eq_product, ← h_rt_mul_r_eq_p, transpose_mul, transpose_mul]
    have e1 : W * (matrix_bundle_def * matrix_bundle_defᵀ * Wᵀ * (Rᵀ * R)) = (W * (matrix_bundle_def * matrix_bundle_defᵀ * Wᵀ * Rᵀ)) * R := by
      simp only [Matrix.mul_assoc]
    have e2 : R * W * matrix_bundle_def * (matrix_bundle_defᵀ * (Wᵀ * Rᵀ)) = R * (W * (matrix_bundle_def * matrix_bundle_defᵀ * Wᵀ * Rᵀ)) := by
      simp only [Matrix.mul_assoc]
    rw [e1, e2, trace_mul_comm]
  have hsq : ∀ X : real_matrix g ℝ, ∀ a b, |X a b| ≤ 1 + (X * Xᵀ).trace := by
    intro X a b
    have pred_trace : (X * Xᵀ).trace = ∑ i, ∑ j, X i j * X i j := by
      simp [trace, mul_apply]
    have hle : X a b * X a b ≤ ∑ i, ∑ j, X i j * X i j := by
      have h1 : X a b * X a b ≤ ∑ j, X a j * X a j :=
        Finset.single_le_sum (f := fun j => X a j * X a j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ b)
      have h2 : ∑ j, X a j * X a j ≤ ∑ i, ∑ j, X i j * X i j :=
        Finset.single_le_sum (f := fun i => ∑ j, X i j * X i j)
          (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Finset.mem_univ a)
      linarith
    rw [pred_trace]
    nlinarith [sq_abs (X a b), sq_nonneg (|X a b| - 1)]
  set mollified_bound : fin_g_coproduct g → fin_g_coproduct g → ℝ := fun i j => (1 + c) * ∑ a, ∑ b, |matrix_bundle_def i a| * |R b j| with homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  refine (Set.finite_Icc (fun i j => -⌈mollified_bound i j⌉) (fun i j => ⌈mollified_bound i j⌉) :
    (Set.Icc _ _ : Set (fin_g_coproduct g → fin_g_coproduct g → ℤ)).Finite).subset ?_
  intro w hw
  set W := toR (int_to_rat_matrix w) with hW
  set X := R * W * matrix_bundle_def with hX
  have w_subset_x : W = matrix_bundle_def * X * R := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_inverse_eq_one, Matrix.one_mul, Matrix.mul_assoc,
      h_inverse_eq_one, Matrix.mul_one]
  have h_analytic_at_4 : (X * Xᵀ).trace ≤ c := by rw [hX, ← hQ]; exact hw
  have h_p_divides : ∀ i j, |(w i j : ℝ)| ≤ mollified_bound i j := by
    intro i j
    have h_w_eq_w : (w i j : ℝ) = W i j := by rw [hW]; exact (Rat.cast_intCast _).symm
    rw [h_w_eq_w, w_subset_x]
    simp only [mul_apply]
    calc |∑ b, (∑ a, matrix_bundle_def i a * X a b) * R b j|
        ≤ ∑ b, |(∑ a, matrix_bundle_def i a * X a b) * R b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, (∑ a, |matrix_bundle_def i a| * (1 + c)) * |R b j| := by
          gcongr with b _
          rw [abs_mul]
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul]
          gcongr
          exact (hsq X a b).trans (by linarith)
      _ = mollified_bound i j := by
          rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · have h := (abs_le.1 (h_p_divides i j)).1
    have : -(⌈mollified_bound i j⌉ : ℝ) ≤ w i j := le_trans (neg_le_neg (Int.le_ceil _)) h
    exact_mod_cast this
  · have h := (abs_le.1 (h_p_divides i j)).2
    exact Int.cast_le.1 (h.trans (Int.le_ceil _))

private theorem conjugation_minus_identity_div_four (β : multiplicative_submultiplicative g) (h : approx_mod_integer 4 β.1 1 ∨ approx_mod_integer 4 β.1 (-1)) (p q : fin_g_coproduct g × fin_g_coproduct g) :
    (4 : ℤ) ∣ ((Matrix.of fun p q : fin_g_coproduct g × fin_g_coproduct g => β.1 p.1 q.1 * (β⁻¹ : multiplicative_submultiplicative g).1 q.2 p.2) - 1) p q := by
  have infimum_related_value : ∀ A B : real_matrix g ℤ, approx_mod_integer 4 A B →
      A.map (Int.castRingHom (ZMod 4)) = B.map (Int.castRingHom (ZMod 4)) := by
    intro A B hAB
    ext i j
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((A - B) i j) 4).2 (by exact_mod_cast hAB i j)
    simpa [sub_eq_zero] using this
  obtain ⟨s, hs, hss⟩ : ∃ s : ZMod 4, β.1.map (Int.castRingHom (ZMod 4)) = s • 1 ∧ s * s = 1 := by
    rcases h with h | h
    · exact ⟨1, by simpa using infimum_related_value _ _ h, by decide⟩
    · refine ⟨-1, ?_, by decide⟩
      rw [infimum_related_value _ _ h]
      ext i j
      by_cases hij : i = j <;> simp [hij]
  have hinv : (β⁻¹ : multiplicative_submultiplicative g).1.map (Int.castRingHom (ZMod 4)) = s • 1 := by
    have h1 := congrArg (Matrix.map · (Int.castRingHom (ZMod 4))) (inverse_mul_self_eq_one_matrix_quadratic_form_bounds β)
    simp only [Matrix.map_mul, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.map_one,
      map_zero, map_one] at h1
    calc (β⁻¹ : multiplicative_submultiplicative g).1.map (Int.castRingHom (ZMod 4))
        = (s * s) • (β⁻¹ : multiplicative_submultiplicative g).1.map (Int.castRingHom (ZMod 4)) := by rw [hss, one_smul]
      _ = s • 1 := by rw [mul_smul, h1]
  have he : ∀ (A : real_matrix g ℤ), A.map (Int.castRingHom (ZMod 4)) = s • 1 → ∀ i j,
      (A i j : ZMod 4) = s * (1 : real_matrix g (ZMod 4)) i j := by
    intro A hA i j
    simpa using congrFun (congrFun hA i) j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1
  obtain ⟨p1, p2⟩ := p
  obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi⟩ := q
  simp only [Matrix.sub_apply, Matrix.of_apply, Int.cast_sub, Int.cast_mul, he _ hs, he _ hinv,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : p1 = field_extension_valuation_closure <;> by_cases h2 : p2 = existence_of_t_and_pi
  · simp [h1, h2, hss]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]

private theorem conjugation_matrix_vector_action (β : multiplicative_submultiplicative g) (m : real_matrix g ℤ) :
    (Matrix.of fun p q : fin_g_coproduct g × fin_g_coproduct g => β.1 p.1 q.1 * (β⁻¹ : multiplicative_submultiplicative g).1 q.2 p.2) *ᵥ
      (fun p => m p.1 p.2) = fun p => (β.1 * m * (β⁻¹).1) p.1 p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem conjugation_matrix_power_vector_action (β : multiplicative_submultiplicative g) (w : real_matrix g ℤ) (n : ℕ) :
    (Matrix.of fun p q : fin_g_coproduct g × fin_g_coproduct g => β.1 p.1 q.1 * (β⁻¹ : multiplicative_submultiplicative g).1 q.2 p.2) ^ n *ᵥ
      (fun p => w p.1 p.2) = fun p => ((β ^ n).1 * w * ((β ^ n)⁻¹).1) p.1 p.2 := by
  induction n with
  | zero => funext p; simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, conjugation_matrix_vector_action, pow_succ', _root_.mul_inv_rev]
    simp only [Submonoid.coe_mul, Matrix.mul_assoc]

private theorem representation_conjugation_transform (hL2 : inductive_hypothesis) (β : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    neg_j_times_tau (H_det_one β.1 τ) = (toR (int_to_rat_matrix (β⁻¹).1))ᵀ * neg_j_times_tau τ * toR (int_to_rat_matrix (β⁻¹).1) := by
  have hα := ((hL2 g).2.1 β).1
  have hcx := (((hL2 g).2.2.2 _ hα).2 τ hτ).2.1
  have h_inv_mul : toR (int_to_rat_matrix β.1) * toR (int_to_rat_matrix (β⁻¹).1) = 1 := by
    rw [← toR_preserves_integer_multiplication, unit_mul_inv_eq_one_matrix_quadratic_form_bounds]; simp [toR, int_to_rat_matrix]
  have hinv : (toR (int_to_rat_matrix β.1))⁻¹ = toR (int_to_rat_matrix (β⁻¹).1) := Matrix.inv_eq_right_inv h_inv_mul
  have homogeneous_submodule_as_span : (toR (int_to_rat_matrix β.1))ᵀ * J (Fin g) ℝ * toR (int_to_rat_matrix β.1) = J (Fin g) ℝ := by
    have h' := congrArg (fun m => toR (int_to_rat_matrix m)) (SymplecticGroup.mem_iff'.1 β.2)
    have left_kernel_of_one_minus_eps : toR (int_to_rat_matrix (J (Fin g) ℤ)) = J (Fin g) ℝ := by
      exact (congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) (Matrix.map_J (Fin g) (Int.castRingHom ℚ))).trans
        (Matrix.map_J (Fin g) (Rat.castHom ℝ))
    have hT : toR (int_to_rat_matrix β.1ᵀ) = (toR (int_to_rat_matrix β.1))ᵀ := by simp [toR, int_to_rat_matrix, Matrix.transpose_map]
    simpa only [toR_preserves_integer_multiplication, left_kernel_of_one_minus_eps, hT] using h'
  have left_kernel_of_one_minus_eps : J (Fin g) ℝ * toR (int_to_rat_matrix β.1) = (toR (int_to_rat_matrix (β⁻¹).1))ᵀ * J (Fin g) ℝ := by
    calc J (Fin g) ℝ * toR (int_to_rat_matrix β.1)
        = (toR (int_to_rat_matrix β.1) * toR (int_to_rat_matrix (β⁻¹).1))ᵀ * J (Fin g) ℝ * toR (int_to_rat_matrix β.1) := by
          rw [h_inv_mul, Matrix.transpose_one, Matrix.one_mul]
      _ = (toR (int_to_rat_matrix (β⁻¹).1))ᵀ * ((toR (int_to_rat_matrix β.1))ᵀ * J (Fin g) ℝ * toR (int_to_rat_matrix β.1)) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (toR (int_to_rat_matrix (β⁻¹).1))ᵀ * J (Fin g) ℝ := by rw [homogeneous_submodule_as_span]
  rw [neg_j_times_tau, neg_j_times_tau, (hL2 g).1, hcx, hinv]
  calc -(J (Fin g) ℝ * (toR (int_to_rat_matrix β.1) * cast_to_complex τ * toR (int_to_rat_matrix (β⁻¹).1)))
      = -(J (Fin g) ℝ * toR (int_to_rat_matrix β.1) * cast_to_complex τ * toR (int_to_rat_matrix (β⁻¹).1)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [left_kernel_of_one_minus_eps]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

private theorem commutant_conjugation_preserves_commutation {𝔩 : Lie g} {β : multiplicative_submultiplicative g} (h : galois_descent_data_galois_descent_framework (int_to_rat_matrix β.1) 𝔩 𝔩) {W : real_matrix g ℝ}
    (hW : ∀ A ∈ 𝔩, W * toR A = toR A * W) (A : real_matrix g ℚ) (hA : A ∈ 𝔩) :
    toR (int_to_rat_matrix β.1) * W * toR (int_to_rat_matrix (β⁻¹).1) * toR A = toR A * (toR (int_to_rat_matrix β.1) * W * toR (int_to_rat_matrix (β⁻¹).1)) := by
  have h_q_plus_one_bound : int_to_rat_matrix β.1 * int_to_rat_matrix (β⁻¹).1 = 1 := by rw [← int_to_rat_mul, unit_mul_inv_eq_one_matrix_quadratic_form_bounds]; simp [int_to_rat_matrix]
  have hA' : int_to_rat_matrix (β⁻¹).1 * A * int_to_rat_matrix β.1 ∈ 𝔩 := by
    apply (h _).2
    rw [Matrix.inv_eq_right_inv h_q_plus_one_bound]
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, h_q_plus_one_bound, Matrix.one_mul, Matrix.mul_assoc, h_q_plus_one_bound, Matrix.mul_one]
  have hc := hW _ hA'
  simp only [toR_preserves_matrix_mul] at hc
  have hR1 : toR (int_to_rat_matrix β.1) * toR (int_to_rat_matrix (β⁻¹).1) = 1 := by rw [← toR_preserves_matrix_mul, h_q_plus_one_bound]; simp [toR]
  calc toR (int_to_rat_matrix β.1) * W * toR (int_to_rat_matrix (β⁻¹).1) * toR A
      = toR (int_to_rat_matrix β.1) * (W * (toR (int_to_rat_matrix (β⁻¹).1) * toR A * toR (int_to_rat_matrix β.1))) * toR (int_to_rat_matrix (β⁻¹).1) := by
        simp only [Matrix.mul_assoc, hR1, Matrix.mul_one]
    _ = toR (int_to_rat_matrix β.1) * (toR (int_to_rat_matrix (β⁻¹).1) * toR A * toR (int_to_rat_matrix β.1) * W) * toR (int_to_rat_matrix (β⁻¹).1) := by
        rw [hc]
    _ = toR A * (toR (int_to_rat_matrix β.1) * W * toR (int_to_rat_matrix (β⁻¹).1)) := by
        simp only [← Matrix.mul_assoc, hR1, Matrix.one_mul]

private theorem trace_invariant_under_conjugation_matrix_quadratic_form_bounds (complexification_tensor_lift_2 : inverse_sq_list) (hL2 : inductive_hypothesis) (valuation_subring_integrality_7 : valuation_subring_integrality_5) {𝔩 : Lie g} {τ : valuation_ring_structure g} {β : multiplicative_submultiplicative g}
    (hN : compatible_tau_lie 𝔩 τ) (term_rwjavr : H_det_one β.1 τ ∈ shifted_set 𝔩 τ) {W : real_matrix g ℝ}
    (hW : ∀ A ∈ 𝔩, toR (int_to_rat_matrix β.1) * W * toR (int_to_rat_matrix (β⁻¹).1) * toR A =
      toR A * (toR (int_to_rat_matrix β.1) * W * toR (int_to_rat_matrix (β⁻¹).1))) :
    (toR (int_to_rat_matrix β.1) * W * toR (int_to_rat_matrix (β⁻¹).1) * ((neg_j_times_tau τ)⁻¹ *
      (toR (int_to_rat_matrix β.1) * W * toR (int_to_rat_matrix (β⁻¹).1))ᵀ * neg_j_times_tau τ)).trace = (W * ((neg_j_times_tau τ)⁻¹ * Wᵀ * neg_j_times_tau τ)).trace := by
  have z_sub_x_ne_zero := (valuation_subring_integrality_7 g 𝔩 τ _ hN hW).2 _ term_rwjavr
  rw [representation_conjugation_transform hL2 β hN.1] at z_sub_x_ne_zero
  set B := toR (int_to_rat_matrix β.1) with hB
  set extended_pair_structure := toR (int_to_rat_matrix (β⁻¹).1) with hBi
  set P := neg_j_times_tau τ with hP
  have hR1 : B * extended_pair_structure = 1 := by rw [hB, hBi, ← toR_preserves_integer_multiplication, unit_mul_inv_eq_one_matrix_quadratic_form_bounds]; simp [toR, int_to_rat_matrix]
  have valuation_compat : extended_pair_structure * B = 1 := by rw [hB, hBi, ← toR_preserves_integer_multiplication, inverse_mul_self_eq_one_matrix_quadratic_form_bounds]; simp [toR, int_to_rat_matrix]
  have iterated_tower_bounds_3 : Bᵀ * extended_pair_structureᵀ = 1 := by rw [← Matrix.transpose_mul, valuation_compat, Matrix.transpose_one]
  have det_bound_divisibility : IsUnit P.det := by rw [((complexification_tensor_lift_2 g).1 τ hN.1).2.2.2.1]; exact isUnit_one
  have h_closed_ball_prop : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P det_bound_divisibility
  have hinv : (extended_pair_structureᵀ * P * extended_pair_structure)⁻¹ = B * P⁻¹ * Bᵀ := by
    apply Matrix.inv_eq_left_inv
    calc B * P⁻¹ * Bᵀ * (extended_pair_structureᵀ * P * extended_pair_structure) = B * (P⁻¹ * (Bᵀ * extended_pair_structureᵀ) * P) * extended_pair_structure := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [iterated_tower_bounds_3, Matrix.mul_one, h_closed_ball_prop, Matrix.mul_one, hR1]
  rw [hinv] at z_sub_x_ne_zero
  rw [← z_sub_x_ne_zero]
  have h_valuation_compat_2 : ∀ M : real_matrix g ℝ, extended_pair_structure * (B * M) = M := fun M => by
    rw [← Matrix.mul_assoc, valuation_compat, Matrix.one_mul]
  have not_in_iterated_tower : ∀ M : real_matrix g ℝ, Bᵀ * (extended_pair_structureᵀ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, iterated_tower_bounds_3, Matrix.one_mul]
  have key : B * W * extended_pair_structure * (B * P⁻¹ * Bᵀ * (B * W * extended_pair_structure)ᵀ * (extended_pair_structureᵀ * P * extended_pair_structure)) =
      B * (W * (P⁻¹ * Wᵀ * P)) * extended_pair_structure := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc, h_valuation_compat_2, not_in_iterated_tower]
  rw [key, Matrix.trace_mul_comm, ← Matrix.mul_assoc, valuation_compat, Matrix.one_mul]

theorem group_action_height_bounds.period_domain_main_implication_chain : inverse_sq_list → inductive_hypothesis → pade_approximation_main → galois_gl_finite_fiber → field_descent_valuation → axiom_equivariance → valuation_subring_integrality_5 → connected_component_subgroup → main_rank_bound := by
  intro complexification_tensor_lift_2 hL2 _ _ field_descent_valuation_4 axiom_equivariance_3 valuation_subring_integrality_7 edge_to_component g 𝔩 τ β hT hws
  have hα : int_to_rat_matrix β.1 ∈ symplecticGroup (Fin g) ℚ := ((hL2 g).2.1 β).1
  have hτ : τ ∈ symm_implies g := hT.1.1
  have hact : H_det_one β.1 = mobius_transform_matrix_quadratic_form_bounds (int_to_rat_matrix β.1) := funext ((hL2 g).1 β.1)
  obtain ⟨coset_elem, h_exists_12⟩ := (axiom_equivariance_3 g _ hα).1 𝔩
  obtain ⟨-, -, h_prod_bound⟩ := (axiom_equivariance_3 g _ hα).2.2 𝔩 coset_elem h_exists_12
  obtain ⟨-, hT', -, h_zero_locus_prop, -⟩ := h_prod_bound τ hτ
  have hT'' := hT' hT
  have h_coset_eq : shifted_set coset_elem (mobius_transform_matrix_quadratic_form_bounds (int_to_rat_matrix β.1) τ) = shifted_set 𝔩 τ := by rw [← h_zero_locus_prop, ← hact, hws]
  have h1 : 𝔩 ≤ coset_elem := ((field_descent_valuation_4 g 𝔩 τ).2 hT).2.2 coset_elem _ hT''.1 h_coset_eq.ge
  have h2 : coset_elem ≤ 𝔩 := ((field_descent_valuation_4 g coset_elem _).2 hT'').2.2 𝔩 τ hT.1 h_coset_eq.le
  have galois_descent_framework_2 : galois_descent_data_galois_descent_framework (int_to_rat_matrix β.1) 𝔩 𝔩 := by rwa [le_antisymm h2 h1] at h_exists_12
  refine ⟨galois_descent_framework_2, fun hβ z hz => ?_⟩
  have tau_in_coset : τ ∈ shifted_set 𝔩 τ := ⟨hτ, by simp⟩
  have term_rwjavr : H_det_one β.1 τ ∈ shifted_set 𝔩 τ := hws ▸ ⟨τ, tau_in_coset, rfl⟩
  obtain ⟨D, w, hD, hw⟩ := rational_clear_denominator z
  have hwc : ∀ A ∈ 𝔩, toR (int_to_rat_matrix w) * toR A = toR A * toR (int_to_rat_matrix w) := by
    intro A hA
    rw [← toR_preserves_matrix_mul, ← toR_preserves_matrix_mul, hw, Matrix.smul_mul, Matrix.mul_smul, hz A hA]
  set Q : real_matrix g ℝ → ℝ := fun W => (W * ((neg_j_times_tau τ)⁻¹ * Wᵀ * neg_j_times_tau τ)).trace with hQ
  set f : ℕ → real_matrix g ℤ := fun n => (β ^ n).1 * w * ((β ^ n)⁻¹).1 with hf
  have h_stability : ∀ n, (∀ A ∈ 𝔩, toR (int_to_rat_matrix (f n)) * toR A = toR A * toR (int_to_rat_matrix (f n))) ∧
      Q (toR (int_to_rat_matrix (f n))) = Q (toR (int_to_rat_matrix w)) := by
    intro n
    induction n with
    | zero => simpa [hf] using hwc
    | succ n ih =>
      have bilinear_form_sub_left : f (n + 1) = β.1 * f n * (β⁻¹).1 := by
        simp only [hf, pow_succ', _root_.mul_inv_rev, Submonoid.coe_mul, Matrix.mul_assoc]
      have hc := commutant_conjugation_preserves_commutation galois_descent_framework_2 ih.1
      rw [bilinear_form_sub_left, toR_preserves_integer_multiplication, toR_preserves_integer_multiplication]
      exact ⟨hc, (trace_invariant_under_conjugation_matrix_quadratic_form_bounds complexification_tensor_lift_2 hL2 valuation_subring_integrality_7 hT.1 term_rwjavr hc).trans ih.2⟩
  obtain ⟨a, b, hab, hfab⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := f)
    (t := {w' : real_matrix g ℤ | Q (toR (int_to_rat_matrix w')) ≤ Q (toR (int_to_rat_matrix w))}) (fun n => (h_stability n).2.le)
    (sublevel_set_finite_for_posdef_matrix_quadratic_form_bounds ((complexification_tensor_lift_2 g).1 τ hτ).2.2.1 _)
  have left_cancellation_x : ∀ (c : multiplicative_submultiplicative g) (x y : real_matrix g ℤ), c.1 * x * (c⁻¹).1 = c.1 * y * (c⁻¹).1 → x = y := by
    intro c x y h
    have := congrArg (fun m => (c⁻¹).1 * m * c.1) h
    simpa only [Matrix.mul_assoc, inverse_mul_self_eq_one_matrix_quadratic_form_bounds, Matrix.mul_one, ← Matrix.mul_assoc (c⁻¹).1,
      Matrix.one_mul] using this
  have hfix : (β ^ (b - a)).1 * w * ((β ^ (b - a))⁻¹).1 = w := by
    apply left_cancellation_x (β ^ a)
    have hb : β ^ b = β ^ a * β ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab.le]
    have := hfab.symm
    simp only [hf, hb, _root_.mul_inv_rev, Submonoid.coe_mul] at this
    simpa only [Matrix.mul_assoc] using this
  have ratio_le_sum_cross := conjugation_matrix_power_vector_action β w (b - a)
  rw [hfix] at ratio_le_sum_cross
  have h_common_max_2 := edge_to_component (fin_g_coproduct g × fin_g_coproduct g) _ (fun p => w p.1 p.2) (b - a) (conjugation_minus_identity_div_four β hβ)
    (Nat.sub_pos_of_lt hab) ratio_le_sum_cross
  rw [← pow_one (Matrix.of _), conjugation_matrix_power_vector_action, pow_one] at h_common_max_2
  have h_beta_w_in_lattice : β.1 * w * (β⁻¹).1 = w := by
    ext i j
    exact congrFun h_common_max_2 (i, j)
  have h_commute_6 : β.1 * w = w * β.1 := by
    calc β.1 * w = β.1 * w * ((β⁻¹).1 * β.1) := by rw [inverse_mul_self_eq_one_matrix_quadratic_form_bounds, Matrix.mul_one]
      _ = w * β.1 := by rw [← Matrix.mul_assoc, h_beta_w_in_lattice]
  have hq := congrArg int_to_rat_matrix h_commute_6
  rw [int_to_rat_mul, int_to_rat_mul, hw, Matrix.smul_mul, Matrix.mul_smul] at hq
  exact smul_right_injective _ (by exact_mod_cast hD.ne') hq

end matrix_quadratic_form_bounds
