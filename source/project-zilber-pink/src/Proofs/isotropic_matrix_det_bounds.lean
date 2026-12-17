import Proofs.matrix_determinant_quadratic_form
import Proofs.galois_span_weight_bounds
import Proofs.psd_matrix_determinant
import Proofs.homogeneous_norm_relation
import Proofs.symplectic_quadratic_bounds

set_option autoImplicit false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6
set_option pp.maxSteps 400
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open Matrix Complex
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR anti_commutes_with_J period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma neg_j_times_tau rational_theta_series hermite_reduction_conditions)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
variable {g M : ℕ} {τ : triplet_structure g} {S : Matrix (fin_g_coproduct g) (Fin g) ℝ} {β : ℝ}

def auxiliary_structure_hypotheses_transcendence_flatness_framework (S : Matrix (fin_g_coproduct g) (Fin g) ℝ) : Prop := Sᵀ * J (Fin g) ℝ * S = 0 ∧ Function.Injective S.mulVec ∧
  ∃ Z : Matrix (fin_g_coproduct g) (Fin g) ℤ, S = Z.map (Int.castRingHom ℝ)
def exists_renaming_subgroup (τ : triplet_structure g) (S : Matrix (fin_g_coproduct g) (Fin g) ℝ) : ℝ := (Sᵀ * neg_j_times_tau τ * S).det
def smul_zero_is_zero (τ : triplet_structure g) (S : Matrix (fin_g_coproduct g) (Fin g) ℝ) : ℂ := (tau_matrix τ * S.map ofReal).det
def nonunit_iff_valuation_lt_one (M : ℕ) (τ : triplet_structure g) : ℝ := (‖rational_theta_series M τ‖ ^ 2) ^ 2 * (τ.map im).det

theorem complex_decomposition_graded_complex_eigenspace (τ : triplet_structure g) : τ = real_cast_bound_at_level (τ.map re) + I • real_cast_bound_at_level (τ.map im) :=
  Matrix.ext fun i j => (re_add_im (τ i j)).symm.trans (congrArg _ (mul_comm _ _))
theorem log2_color_count (h : τ ∈ symm_implies g) (l : Sᵀ * J (Fin g) ℝ * S = 0) : exists_renaming_subgroup τ S * (τ.map im).det = ‖smul_zero_is_zero τ S‖ ^ 2 := by
  have u := h.2.det_pos.ne'.isUnit
  have one_le_y_x := mul_nonsing_inv _ u
  have y2 := nonsing_inv_mul _ u
  have sum_x_coords : (τ.map re)ᵀ = τ.map re := h.1.map _
  have witt_trunc_lift : (τ.map im)ᵀ = τ.map im := h.1.map _
  have e := complex_decomposition_graded_complex_eigenspace τ
  rw [exists_renaming_subgroup, smul_zero_is_zero, neg_j_times_tau, cast_to_complex, ← fromRows_toRows S, tau_matrix, fromRows_map, fromCols_mul_fromRows]
  rw [← fromRows_toRows S] at l
  generalize τ.map re = X, τ.map im = Y, S.toRows₁ = A, S.toRows₂ = B at *
  generalize Y⁻¹ = Z at *
  simp only [transpose_fromRows, J, fromBlocks_multiply, fromBlocks_neg, fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, zero_add, add_zero, neg_neg] at l ⊢
  have e1 : A.map ofReal + -(τ * B.map ofReal) = real_cast_bound_at_level (A - X * B) - I • real_cast_bound_at_level (Y * B) := by
    rw [e, map_sub, map_mul, map_mul, add_mul, smul_mul_assoc]
    exact (sub_eq_add_neg _ _).symm.trans (sub_sub _ _ _).symm
  have e2 : ∀ a b : Matrix (Fin g) (Fin g) ℝ, (real_cast_bound_at_level a - I • real_cast_bound_at_level b)ᴴ = real_cast_bound_at_level aᵀ + I • real_cast_bound_at_level bᵀ := fun a b =>
    Matrix.ext fun i j => by simp [matrix_quadratic_form_bounds.torus_fourier_theta_series.real_matrix_to_complex_entry]
  have g_inverse_lipschitz : ∀ a b d e : Matrix (Fin g) (Fin g) ℝ, (real_cast_bound_at_level a + I • real_cast_bound_at_level b) * real_cast_bound_at_level Z * (real_cast_bound_at_level d - I • real_cast_bound_at_level e) =
      real_cast_bound_at_level (a * Z * d + b * Z * e) + I • real_cast_bound_at_level (b * Z * d - a * Z * e) := fun a b d e => by
    simp only [map_add, map_sub, map_mul, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, I_mul_I,
      neg_smul, one_smul]
    abel
  have eventually_property_c_at_top := congrArg det (g_inverse_lipschitz (A - X * B)ᵀ (Y * B)ᵀ (A - X * B) (Y * B))
  have d : ∀ a : Matrix (Fin g) (Fin g) ℝ, (real_cast_bound_at_level a).det = (a.det : ℝ) := fun a => (ofRealHom.map_det a).symm
  rw [← e2, det_mul, det_mul, det_conjTranspose, mul_right_comm, ← e1, transpose_sub, transpose_mul, transpose_mul, sum_x_coords, witt_trunc_lift,
    mul_assoc Bᵀ Y, one_le_y_x, mul_assoc _ Z (Y * B), ← mul_assoc Z, y2, show Bᵀ * 1 * (A - X * B) - (Aᵀ - Bᵀ * X) * (1 * B) = 0 by
      rw [← l]; simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]; abel, map_zero, smul_zero, add_zero, d, d, show star _ * _ = _ from conj_mul' _] at eventually_property_c_at_top
  rw [← mul_one (_ ^ 2), ← det_one (n := Fin g), ← y2, det_mul Z, ← mul_assoc (_ ^ 2), show _ * Z.det = _ by exact_mod_cast eventually_property_c_at_top]
  congr 2
  clear * -
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.zero_mul, Matrix.mul_zero, neg_zero, zero_mul, mul_zero]
  abel

theorem quadratic_form_det_positive (h : τ ∈ symm_implies g) (l : auxiliary_structure_hypotheses_transcendence_flatness_framework S) : 0 < exists_renaming_subgroup τ S :=
  (((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ h).2.2.1.conjTranspose_mul_mul_same l.2.1).det_pos

theorem low (h : τ ∈ symm_implies g) (l : auxiliary_structure_hypotheses_transcendence_flatness_framework S) (index_three : 0 < β) (b : ∀ i j, |(cast_to_complex τ * J (Fin g) ℝ) i j| ≤ β) :
    1 ≤ ((Fintype.card (fin_g_coproduct g) ^ 2 + 1) * β) ^ g * exists_renaming_subgroup τ S := by
  obtain ⟨a1, -, a2, -⟩ := (period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ h
  obtain ⟨t, ht⟩ : ∃ t, t = (Fintype.card (fin_g_coproduct g) ^ 2 + 1) * β := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have e : neg_j_times_tau τ * (cast_to_complex τ * J (Fin g) ℝ) = -1 := by rw [neg_j_times_tau, neg_mul, mul_assoc, ← mul_assoc (cast_to_complex τ), a1, neg_one_mul, mul_neg, neg_neg, J_squared]
  generalize cast_to_complex τ * J (Fin g) ℝ = N at b e
  have embed_to_r_vector : (t • neg_j_times_tau τ - 1).PosSemidef := .of_dotProduct_mulVec_nonneg ((a2.smul t0).1.sub isHermitian_one) fun v => by
    have kappa_injective : ∀ i, v i * v i ≤ v ⬝ᵥ v := fun i => Finset.single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
    have matrix_right_inverse : -((N *ᵥ v) ⬝ᵥ v) ≤ Fintype.card (fin_g_coproduct g) • Fintype.card (fin_g_coproduct g) • (β * v ⬝ᵥ v) := by
      simp only [dotProduct, mulVec, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ _ fun j _ => (neg_le_abs _).trans ?_
      rw [mul_assoc, abs_mul]
      exact mul_le_mul (b i j) (abs_le.2 ⟨by nlinarith [kappa_injective i, kappa_injective j, sq_nonneg (v i + v j)], by
        nlinarith [kappa_injective i, kappa_injective j, sq_nonneg (v i - v j)]⟩ : _ ≤ v ⬝ᵥ v) (abs_nonneg _) index_three.le
    have matrix_left_inverse := a2.posSemidef.dotProduct_mulVec_nonneg (t • v + N *ᵥ v)
    have unit_shift_lemma : (N *ᵥ v) ⬝ᵥ neg_j_times_tau τ *ᵥ v = -(v ⬝ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, show (neg_j_times_tau τ)ᵀ = neg_j_times_tau τ from a2.1, mulVec_mulVec, e, neg_mulVec, one_mulVec, neg_dotProduct]
    have pair_four_eq_neg_2 : 0 ≤ β * v ⬝ᵥ v := mul_nonneg index_three.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    simp only [star_trivial, mulVec_add, mulVec_smul, mulVec_mulVec, e, neg_mulVec, one_mulVec, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, dotProduct_neg, unit_shift_lemma, smul_eq_mul, sub_mulVec, smul_mulVec, dotProduct_sub, nsmul_eq_mul] at matrix_right_inverse matrix_left_inverse ⊢
    refine le_of_mul_le_mul_left ?_ t0
    have : t * v ⬝ᵥ v = _ := congrArg (· * v ⬝ᵥ v) ht
    linarith
  obtain ⟨-, i, Z, rfl⟩ := l
  have p := PosDef.one.conjTranspose_mul_mul_same i
  have k := (det_monotone_posDef_plus_posSemidef _ _ p (embed_to_r_vector.conjTranspose_mul_mul_same (Z.map (Int.castRingHom ℝ)))).1
  rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_smul, Matrix.smul_mul, det_smul, Fintype.card_fin, ht] at k
  refine le_trans ?_ k
  replace p := p.det_pos
  rw [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial, ← transpose_map, ← Matrix.map_mul, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, eq_intCast] at p ⊢
  exact_mod_cast p

theorem uniform_det_lower_bound {c : ℝ} (c0 : 0 < c) : ∃ ε > 0, ∀ (τ : triplet_structure g) S, hermite_reduction_conditions c τ → auxiliary_structure_hypotheses_transcendence_flatness_framework S → ε ≤ exists_renaming_subgroup τ S * (τ.map im).det := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (c * c) • (1 : Matrix (Fin g) (Fin g) ℝ) := ⟨_, rfl⟩
  have p : Y.PosDef := hY ▸ PosDef.one.smul (mul_pos c0 c0)
  obtain ⟨β, hβ⟩ := (isCompact_closedBall (0 : Fin g → Fin g → ℝ) (1 / 2)).exists_bound_of_continuousOn
    (f := fun X => of.symm (fromBlocks (of X * Y⁻¹) (-(Y + of X * Y⁻¹ * of X)) Y⁻¹ (-(Y⁻¹ * of X)) * J (Fin g) ℝ))
    (Continuous.continuousOn (show Continuous fun X : Matrix (Fin g) (Fin g) ℝ =>
      fromBlocks (X * Y⁻¹) (-(Y + X * Y⁻¹ * X)) Y⁻¹ (-(Y⁻¹ * X)) * J (Fin g) ℝ by fun_prop))
  refine ⟨Y.det / ((Fintype.card (fin_g_coproduct g) ^ 2 + 1) * (|β| + 1)) ^ g, div_pos p.det_pos (by positivity), fun τ S r l => ?_⟩
  have embed_to_r_vector : (τ.map im - Y).PosSemidef := .of_dotProduct_mulVec_nonneg (r.1.2.1.sub p.1) fun v => by
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, hY, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc,
      dotProduct, Finset.mul_sum]
    exact le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul (r.2.1 i) (pow_two _).ge (mul_self_nonneg _)
      (c0.le.trans (r.2.1 i))) c0.le) (r.2.2.2.1 v)
  let σ : ℂ → triplet_structure g := fun ζ => real_cast_bound_at_level (τ.map re) + I • real_cast_bound_at_level Y + ζ • real_cast_bound_at_level (τ.map im - Y)
  have s1 : ∀ ζ, (σ ζ).map im = Y + ζ.im • (τ.map im - Y) := fun ζ => Matrix.ext fun i j => by simp [σ, matrix_quadratic_form_bounds.torus_fourier_theta_series.real_matrix_to_complex_entry, -map_sub]
  have s2 : ∀ ζ : ℂ, 0 ≤ ζ.im → σ ζ ∈ symm_implies g := fun ζ z => ⟨(((r.1.1.map _).map _).add ((IsSymm.map p.1 _).smul _)).add
    ((IsSymm.map embed_to_r_vector.1 _).smul _), s1 ζ ▸ p.add_posSemidef (embed_to_r_vector.smul z)⟩
  obtain ⟨q, -, hq⟩ := H.det_is_polynomial (tau_matrix (σ 0) * S.map ofReal) (fromCols 0 (-real_cast_bound_at_level (τ.map im - Y)) * S.map ofReal) 0
  replace hq : ∀ ζ, q.eval ζ = smul_zero_is_zero (σ ζ) S := fun ζ => by
    have : tau_matrix (σ ζ) = tau_matrix (σ 0) + ζ • fromCols 0 (-real_cast_bound_at_level (τ.map im - Y)) := by
      ext i (j | j) <;> simp [tau_matrix, σ, -map_sub, add_comm]
    rw [hq, smul_zero_is_zero, this, Matrix.add_mul, Matrix.smul_mul, smul_zero, add_zero]
    rfl
  have k := matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.mono q fun ζ z o => (mul_pos (quadratic_form_det_positive (s2 ζ z) l) (s2 ζ z).2.det_pos).ne' (by rw [log2_color_count (s2 ζ z) l.1, ← hq, o]; simp)
  have cancellation_mod_three := s1 0
  rw [zero_im, zero_smul, add_zero] at cancellation_mod_three
  rw [hq, hq, show σ I = τ by simp only [σ, map_sub, smul_sub, add_add_sub_cancel]; exact (complex_decomposition_graded_complex_eigenspace τ).symm] at k
  rw [log2_color_count r.1 l.1, div_le_iff₀' (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 2) (by positivity))
  rw [← log2_color_count (s2 0 le_rfl) l.1, cancellation_mod_three, ← mul_assoc]
  refine le_mul_of_one_le_left p.det_pos.le (low (s2 0 le_rfl) l (by positivity) fun i j => ?_)
  rw [cast_to_complex, cancellation_mod_three, show (σ 0).map re = τ.map re from Matrix.ext fun i j => by simp [σ, matrix_quadratic_form_bounds.torus_fourier_theta_series.real_matrix_to_complex_entry]]
  exact ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (hβ (τ.map re) (mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => (pi_norm_le_iff_of_nonneg (by norm_num)).2 (r.2.2.2.2 i)))))).trans
      (by linarith [le_abs_self β])

theorem element_in_adjoin_from_subring_condition (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g) (h : τ ∈ symm_implies g) : matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 τ ∈ symm_implies g := by
  obtain ⟨l1, choice_q_H_pi_bound, -, choice_cp_log_q_bound⟩ := helper_lemma g
  exact l1 _ τ ▸ ((choice_cp_log_q_bound _ (choice_q_H_pi_bound γ).1).2 τ h).1
theorem neighborhood_of_lifted_point (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g) : (γ.1.map (Int.castRingHom ℝ))ᵀ * J (Fin g) ℝ * γ.1.map (Int.castRingHom ℝ) = J (Fin g) ℝ := by
  have e : J (Fin g) ℝ = (J (Fin g) ℤ).map (Int.castRingHom ℝ) := by ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [e, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 γ.2]
theorem symplectic_inverse_bound (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g) : γ.1.map (Int.castRingHom ℝ) * (γ⁻¹.1.map (Int.castRingHom ℝ) * S) = S := by
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem auxiliary_structure_hypotheses_transcendence_flatness_framework.multiplicative_action_instance (l : auxiliary_structure_hypotheses_transcendence_flatness_framework S) (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g) : auxiliary_structure_hypotheses_transcendence_flatness_framework (γ.1.map (Int.castRingHom ℝ) * S) := by
  refine ⟨?_, fun u v e => l.2.1 ?_, l.2.2.elim fun Z e => ⟨γ.1 * Z, by rw [e, Matrix.map_mul]⟩⟩
  · rw [← l.1]
    nth_rw 2 [← neighborhood_of_lifted_point γ]
    simp only [transpose_mul, Matrix.mul_assoc]
  · rw [← symplectic_inverse_bound (S := S) γ⁻¹, inv_inv, ← mulVec_mulVec, e, mulVec_mulVec]
theorem discriminant_invariant_under_galois (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g) (h : τ ∈ symm_implies g) : exists_renaming_subgroup (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 τ) (γ.1.map (Int.castRingHom ℝ) * S) = exists_renaming_subgroup τ S := by
  have e : γ.1.map (Int.castRingHom ℝ) * cast_to_complex τ = cast_to_complex (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 τ) * γ.1.map (Int.castRingHom ℝ) := (matrix_quadratic_form_bounds.torus_fourier_theta_series.integral_conj_preserves_set_and_commutation helper_lemma γ h).2
  rw [exists_renaming_subgroup, exists_renaming_subgroup, neg_j_times_tau, neg_j_times_tau]
  nth_rw 2 [← neighborhood_of_lifted_point γ]
  simp only [transpose_mul, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, e]

variable {𝒯 : _} (L : matrix_quadratic_form_bounds.filtration_pair g M 𝒯)
include L
theorem norm_power_invariance (γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g) (h : τ ∈ symm_implies g) : nonunit_iff_valuation_lt_one M (matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 τ) = nonunit_iff_valuation_lt_one M τ := by
  have d := (((helper_lemma g).2.1 γ).2 τ h).1
  have v := R.atom_2 (M := γ.1.map (Int.castRingHom ℝ)) (τ := τ) (σ := matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 τ) (W := matrix_quadratic_form_bounds.den γ.1 τ) (by
    rw [show real_cast_bound_at_level (γ.1.map (Int.castRingHom ℝ)) = γ.1.map (Int.cast : ℤ → ℂ) from Matrix.ext fun i j => ofReal_intCast _, extract_row_from_torus, extract_row_from_torus, fromRows_mul, matrix_quadratic_form_bounds.multiplicative_action_instance,
      nonsing_inv_mul_cancel_right _ _ d.isUnit, Matrix.one_mul, matrix_quadratic_form_bounds.den]
    nth_rw 1 [← fromBlocks_toBlocks (γ.1.map _)]
    rw [fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one])
  have k := congrArg det (neighborhood_of_lifted_point γ)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (isUnit_det_J _ _).ne_zero, mul_self_eq_one_iff] at k
  rw [k.resolve_right fun z => by
    nlinarith [h.2.det_pos, mul_pos (element_in_adjoin_from_subring_condition γ h).2.det_pos (pow_pos (norm_pos_iff.2 d) 2)], one_mul] at v
  rw [nonunit_iff_valuation_lt_one, nonunit_iff_valuation_lt_one, (matrix_quadratic_form_bounds.index_type_option_holds g M 𝒯 L).2.2.2.2.2.2.1 γ τ h, v]
  ring

theorem unit_and_element_exist_for_X : ∃ ε > 0, ∃ C ≥ 0, ∀ τ ∈ symm_implies g, (∀ S, auxiliary_structure_hypotheses_transcendence_flatness_framework S → ε ≤ nonunit_iff_valuation_lt_one M τ * exists_renaming_subgroup τ S) ∧
    ∀ β > 0, (∀ i j, |(cast_to_complex τ * J (Fin g) ℝ) i j| ≤ β) → nonunit_iff_valuation_lt_one M τ ≤ C * β ^ g := by
  obtain ⟨-, -, c, c', -, c0, l, -, gamma_existence_2, -, b⟩ := id L
  obtain ⟨C, δ, δ0, d⟩ := b.decay
  obtain ⟨ε, e0, h⟩ := uniform_det_lower_bound (g := g) (c0.trans_le l)
  refine ⟨(δ ^ 2) ^ 2 * ε, by positivity, (|C| ^ 2) ^ 2 * (Fintype.card (fin_g_coproduct g) ^ 2 + 1) ^ g, by positivity, fun τ m => ?_⟩
  obtain ⟨γ, r⟩ := gamma_existence_2 τ m
  obtain ⟨⟨i, d1⟩, d2, -⟩ := d _ ((matrix_quadratic_form_bounds.main_finiteness_implies_coordinate_dependence_bound g).2.1 _ _ _ c0 l r)
  rw [← norm_power_invariance L γ m, nonunit_iff_valuation_lt_one]
  refine ⟨fun S s => ?_, fun β index_three k => ?_⟩
  · rw [← discriminant_invariant_under_galois γ m, mul_assoc, mul_comm (det _)]
    exact mul_le_mul (by have := d1.trans (norm_le_pi_norm _ i); gcongr) (h _ _ r (s.multiplicative_action_instance γ)) e0.le (by positivity)
  have s : auxiliary_structure_hypotheses_transcendence_flatness_framework (fromRows 1 0 : Matrix (fin_g_coproduct g) (Fin g) ℝ) := ⟨by simp [J, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows],
    fun u v e => funext fun i => by simpa using congrFun e (.inl i), fromRows 1 0, by simp [fromRows_map]⟩
  have matrix_right_inverse := low m (s.multiplicative_action_instance γ⁻¹) index_three k
  have matrix_left_inverse := log2_color_count r.1 s.1
  rw [← discriminant_invariant_under_galois γ m, symplectic_inverse_bound] at matrix_right_inverse
  rw [show smul_zero_is_zero _ _ = 1 by simp [smul_zero_is_zero, tau_matrix, fromRows_map, fromCols_mul_fromRows], norm_one, one_pow] at matrix_left_inverse
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (by have := (pi_norm_le_iff_of_nonneg (abs_nonneg C)).2 fun i => (d2 i).trans (le_abs_self C); gcongr)
    ((le_mul_of_one_le_left r.1.2.det_pos.le matrix_right_inverse).trans_eq (by rw [mul_assoc, matrix_left_inverse, mul_one])) r.1.2.det_pos.le (by positivity)

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
