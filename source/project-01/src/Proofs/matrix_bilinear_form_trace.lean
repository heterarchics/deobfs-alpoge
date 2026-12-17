import Mathlib
import Proofs.block_matrix_quadratic_form
import Proofs.kronecker_vec_trace_bound

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma map_additive_matrix_quadratic_form_bounds (v : indexed_function g ℝ) (X Y : real_matrix g ℝ) : primrec_fst_of_tuple v (X + Y) = primrec_fst_of_tuple v X + primrec_fst_of_tuple v Y := by
  ext i j
  simp [primrec_fst_of_tuple, mul_add, Finset.sum_add_distrib]

private lemma map_homogeneous_matrix_quadratic_form_bounds (v : indexed_function g ℝ) (a : ℝ) (X : real_matrix g ℝ) : primrec_fst_of_tuple v (a • X) = a • primrec_fst_of_tuple v X := by
  ext i j
  simp [primrec_fst_of_tuple, Finset.mul_sum, mul_left_comm]

private lemma matrix_mul_vec_eq_map (v : indexed_function g ℝ) (w : fin_g_coproduct g × fin_g_coproduct g → ℝ) :
    v *ᵥ w = fun q => primrec_fst_of_tuple v (Matrix.of fun i j => w (i, j)) q.1 q.2 :=
  rfl

private lemma matrix_of_mul_vec_eq_map (v : indexed_function g ℝ) (w : fin_g_coproduct g × fin_g_coproduct g → ℝ) :
    (Matrix.of fun i j => (v *ᵥ w) (i, j)) = primrec_fst_of_tuple v (Matrix.of fun i j => w (i, j)) :=
  rfl

private lemma bilinear_form_trace_identity_matrix_quadratic_form_bounds (M M' : real_matrix g ℝ) (x y : fin_g_coproduct g × fin_g_coproduct g → ℝ) :
    x ⬝ᵥ kroneckerMap (· * ·) M M' *ᵥ y =
      ((Matrix.of fun i j => x (i, j))ᵀ * M * (Matrix.of fun i j => y (i, j)) * M'ᵀ).trace := by
  simp only [dotProduct, mulVec, trace, diag, mul_apply, transpose_apply, of_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, b]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma idempotent_trace_bound_matrix_quadratic_form_bounds {κ : Type} [Fintype κ] [DecidableEq κ] (P : Matrix κ κ ℝ)
    (h : P * P = P) : P.trace ≤ Fintype.card κ := by
  have hf : IsIdempotentElem (Matrix.toLin' P) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hf).trace]
  have := Submodule.finrank_le (LinearMap.range (Matrix.toLin' P))
  rw [Module.finrank_fintype_fun_eq_card] at this
  exact_mod_cast this

private lemma matrix_eq_of_bilinear_form {κ : Type} [Fintype κ] [DecidableEq κ] (M M' : Matrix κ κ ℝ)
    (h : ∀ x y : κ → ℝ, x ⬝ᵥ M *ᵥ y = x ⬝ᵥ M' *ᵥ y) : M = M' := by
  ext a b
  simpa [mulVec_single, single_dotProduct] using h (Pi.single a 1) (Pi.single b 1)

private lemma conjugation_by_J_on_lie_element {𝔩 : Lie g} (h : anti_commuting_with_J 𝔩) {Z : real_matrix g ℝ} (morphism_evaluation_at_points : Z ∈ real_span_lie 𝔩) :
    J (Fin g) ℝ * Zᵀ * J (Fin g) ℝ = Z := by
  have left_kernel_of_one_minus_eps : (Rat.castHom ℝ).mapMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.J, Matrix.one_apply, apply_ite]
  have key : Zᵀ * J (Fin g) ℝ + J (Fin g) ℝ * Z = 0 := by
    change Z ∈ Submodule.span ℝ _ at morphism_evaluation_at_points
    induction morphism_evaluation_at_points using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have h₀ := congrArg (Rat.castHom ℝ).mapMatrix (h A hA)
      rw [map_add, map_mul, map_mul, map_zero, left_kernel_of_one_minus_eps] at h₀
      simpa [RingHom.mapMatrix_apply, Matrix.transpose_map] using h₀
    | zero => simp
    | add x y _ _ hx hy =>
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
    | smul a x _ hx =>
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
  have h₁ : Zᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Z) := eq_neg_of_add_eq_zero_left key
  rw [Matrix.mul_assoc, h₁, Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, Matrix.neg_mul,
    Matrix.one_mul, neg_neg]

private lemma commutes_with_C_triple_product (e : real_matrix g ℝ → real_matrix g ℝ) (C : real_matrix g ℝ) (hC : C * C = -1)
    (height_sum_bound_root_of_unity_height : ∀ X Y, e (X + Y) = e X + e Y) (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (a : ℝ) X, e (a • X) = a • e X)
    (hcomm : ∀ Y, e (C * Y - Y * C) = C * e Y - e Y * C) (Y : real_matrix g ℝ) :
    e (C * Y * C) = C * e Y * C := by
  have hneg : ∀ X, e (-X) = -e X := fun X => by simpa using aeval_scaling_homogeneous_norm_and_integral_dependence (-1) X
  have key : ∀ M : real_matrix g ℝ,
      C * M * C = -M - (1 / 2 : ℝ) • (C * (C * M - M * C) - (C * M - M * C) * C) := by
    intro M
    have h2 : C * (C * M - M * C) - (C * M - M * C) * C =
        C * C * M - C * M * C - C * M * C + M * (C * C) := by noncomm_ring
    rw [h2, hC]
    simp only [neg_mul, one_mul, mul_neg, mul_one]
    module
  rw [key Y, key (e Y), sub_eq_add_neg, height_sum_bound_root_of_unity_height, hneg, hneg, aeval_scaling_homogeneous_norm_and_integral_dependence, hcomm, hcomm, ← sub_eq_add_neg]

private lemma e_preserves_J_conjugation {𝔩 : Lie g} (h : anti_commuting_with_J 𝔩) (e : real_matrix g ℝ → real_matrix g ℝ) (N : ℝ)
    (hnd : ∀ Y ∈ real_span_lie 𝔩, (∀ Z ∈ real_span_lie 𝔩, (Y * Z).trace = 0) → Y = 0)
    (he1 : ∀ Y, e Y ∈ real_span_lie 𝔩) (e2_intertwining : ∀ Y ∈ real_span_lie 𝔩, e Y = N • Y)
    (h_ratio_bound_3 : ∀ Y Z, (e Y * Z).trace = (Y * e Z).trace) (X : real_matrix g ℝ) :
    e (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ) = J (Fin g) ℝ * (e X)ᵀ * J (Fin g) ℝ := by
  rw [conjugation_by_J_on_lie_element h (he1 X)]
  refine sub_eq_zero.1 (hnd _ (sub_mem (he1 _) (he1 _)) fun Z morphism_evaluation_at_points => ?_)
  have hX : (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z).trace = (X * Z).trace := by
    calc (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z).trace
        = ((J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * Z)ᵀ).trace := (trace_transpose _).symm
      _ = (Zᵀ * (J (Fin g) ℝ)ᵀ * X * (J (Fin g) ℝ)ᵀ).trace := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = ((J (Fin g) ℝ)ᵀ * Zᵀ * (J (Fin g) ℝ)ᵀ * X).trace := by
        rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (Z * X).trace := by
        simp only [J_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          conjugation_by_J_on_lie_element h morphism_evaluation_at_points]
      _ = (X * Z).trace := trace_mul_comm _ _
  rw [Matrix.sub_mul, trace_sub, h_ratio_bound_3, h_ratio_bound_3, e2_intertwining Z morphism_evaluation_at_points, Matrix.mul_smul, Matrix.mul_smul, trace_smul,
    trace_smul, hX, sub_self]

private lemma trace_equality_with_tau_symplectic (τ : valuation_ring_structure g) (hC : cast_to_complex τ * cast_to_complex τ = -1) (X Y : real_matrix g ℝ) :
    (Xᵀ * neg_j_times_tau τ * Y * (neg_j_times_tau τ)⁻¹).trace =
      (J (Fin g) ℝ * Xᵀ * J (Fin g) ℝ * (cast_to_complex τ * Y * cast_to_complex τ)).trace := by
  have hinv : (neg_j_times_tau τ)⁻¹ = -(cast_to_complex τ * J (Fin g) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [neg_j_times_tau, neg_mul_neg, show J (Fin g) ℝ * cast_to_complex τ * (cast_to_complex τ * J (Fin g) ℝ) =
      J (Fin g) ℝ * (cast_to_complex τ * cast_to_complex τ) * J (Fin g) ℝ by simp only [Matrix.mul_assoc], hC,
      mul_neg_one, neg_mul, J_squared, neg_neg]
  rw [hinv, neg_j_times_tau]
  simp only [mul_neg, neg_mul, neg_neg]
  rw [show Xᵀ * (J (Fin g) ℝ * cast_to_complex τ) * Y * (cast_to_complex τ * J (Fin g) ℝ) =
      Xᵀ * J (Fin g) ℝ * (cast_to_complex τ * Y * cast_to_complex τ) * J (Fin g) ℝ by simp only [Matrix.mul_assoc],
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem exists_bound_for_error (complexification_tensor_lift_2 : inverse_sq_list) (gram_det : gram_matrix_determinant) (g : ℕ) (c : ℝ) (R₀ : ℕ) (hR : approximation_growth_bounds.growth_param_conditions R₀) (hκ : g ≤ R₀) (hc : 0 < c)
    (hcR : c⁻¹ ≤ R₀) : ∃ C : ℝ, C ≤ approximation_growth_bounds.E 10 R₀ ∧ approximation_growth_bounds.lie_lattice_approximation_property g c C := by
  have det_diophantine := condition_implies_tau_property_matrix_quadratic_form_bounds
  obtain ⟨c₁, box_power, hc₁, h₄⟩ := transform_inverse_bound_unconditional g c hc R₀ hR hκ hcR
  obtain ⟨c₂, box_scalar_multiple, hc₂, h₁⟩ := posdef_inverse_bound_matrix_quadratic_form_bounds_2 (fin_g_coproduct g) c₁ hc₁ _ (hR.E 2) (approximation_growth_bounds.up (approximation_growth_bounds.card_sigma_le_bound hR hκ)) box_power
  rw [approximation_growth_bounds.E_add_cancel] at box_scalar_multiple
  have hc₃ : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have card_le_two_pow_threshold : (min c₁ c₂ ^ 2)⁻¹ ≤ approximation_growth_bounds.E 4 R₀ := approximation_growth_bounds.ninety_nine_le_E_succ (k := 3) hR (by
    have := approximation_growth_bounds.min_inv_leq_R (approximation_growth_bounds.le_E_up_real (k := 3) box_power) (approximation_growth_bounds.le_E_up_real box_scalar_multiple); repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.map_div_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.sub_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.abs_approximability | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_log | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_mul_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_pow_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_div_inv) | exact approximation_growth_bounds.Le.le_of_le_default | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_default)
  obtain ⟨_, -, -, h₁'⟩ := posdef_inverse_bound_matrix_quadratic_form_bounds_2 (fin_g_coproduct g × fin_g_coproduct g) (min c₁ c₂ ^ 2) (by positivity) _ (hR.E 4) (approximation_growth_bounds.up (approximation_growth_bounds.card_sigma_product_le_bound hR hκ)) card_le_two_pow_threshold
  obtain ⟨C₅, bound_le_two_pow_threshold, h₅⟩ := matrix_entry_bound_instance_matrix_quadratic_form_bounds (fin_g_coproduct g × fin_g_coproduct g) (min c₁ c₂ ^ 2) (by positivity) _ (hR.E 4) (approximation_growth_bounds.up (approximation_growth_bounds.card_sigma_product_le_bound hR hκ)) card_le_two_pow_threshold
  rw [approximation_growth_bounds.E_add_cancel] at bound_le_two_pow_threshold
  refine ⟨C₅ * (4 * g ^ 2 + 1), approximation_growth_bounds.approx_mul_leq_E_succ (k := 9) hR (approximation_growth_bounds.le_E_up_real bound_le_two_pow_threshold) (by positivity) (by have := approximation_growth_bounds.T_lower_bound_via_x 9 hκ; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.map_div_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.sub_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.abs_approximability | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_log | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_mul_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_pow_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_div_inv) | exact approximation_growth_bounds.Le.le_of_le_default | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_default),
    fun 𝔩 τ N hτ hN hD => ?_⟩
  clear box_power box_scalar_multiple card_le_two_pow_threshold bound_le_two_pow_threshold hcR hκ hR
  set Q := neg_j_times_tau τ
  obtain ⟨hW, -⟩ := h₄ τ hτ
  obtain ⟨-, hW'⟩ := h₁ _ _ hW
  have hW₃ := (det_diophantine (fin_g_coproduct g) (fin_g_coproduct g) c₁ Q _ hc₁ hW).1 _ hc₃ (min_le_left _ _)
  have h_coprime_apply := (det_diophantine (fin_g_coproduct g) (fin_g_coproduct g) c₂ Q⁻¹ _ hc₂ hW').1 _ hc₃ (min_le_right _ _)
  have hK := ((det_diophantine (fin_g_coproduct g) (fin_g_coproduct g) _ Q _ hc₃ hW₃).2 Q⁻¹ _ h_coprime_apply).1
  set K := kroneckerMap (· * ·) Q Q⁻¹
  have hKu : IsUnit K.det := (isUnit_iff_isUnit_det K).1 (PosDef.isUnit (h₁' K _ hK).1)
  have hC : cast_to_complex τ * cast_to_complex τ = -1 := ((complexification_tensor_lift_2 g).1 τ hτ.1).1
  obtain ⟨-, hnd, -, h_aeval_nonzero, -, obtained_witness⟩ := gram_det g 𝔩 τ hN
  obtain ⟨v, ratio_le_sum_cross⟩ := (h_aeval_nonzero N).1 hD
  have valuation_bound_submodule : (0 : ℝ) < N := by exact_mod_cast ratio_le_sum_cross.1
  obtain ⟨he1, e2_intertwining, h_ratio_bound_3, h_component_weight_4⟩ := obtained_witness N v ratio_le_sum_cross
  set V : indexed_function g ℝ := v.map (Int.cast : ℤ → ℝ)
  have h_exp_v_ge_one : V * V = (N : ℝ) • V := by
    refine ext_of_mulVec_single fun b => ?_
    rw [← mulVec_mulVec, smul_mulVec, matrix_mul_vec_eq_map V (V *ᵥ _), matrix_of_mul_vec_eq_map, e2_intertwining _ (he1 _)]
    rfl
  have hsym : K * V = Vᵀ * K := by
    refine matrix_eq_of_bilinear_form _ _ fun x y => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Vᵀ, vecMul_transpose,
      bilinear_form_trace_identity_matrix_quadratic_form_bounds, bilinear_form_trace_identity_matrix_quadratic_form_bounds, hW'.1.eq, trace_equality_with_tau_symplectic τ hC,
      trace_equality_with_tau_symplectic τ hC, matrix_mul_vec_eq_map V x, matrix_mul_vec_eq_map V y]
    change (J (Fin g) ℝ * (Matrix.of fun i j => x (i, j))ᵀ * J (Fin g) ℝ *
        (cast_to_complex τ * primrec_fst_of_tuple V (Matrix.of fun i j => y (i, j)) * cast_to_complex τ)).trace =
      (J (Fin g) ℝ * (primrec_fst_of_tuple V (Matrix.of fun i j => x (i, j)))ᵀ * J (Fin g) ℝ *
        (cast_to_complex τ * (Matrix.of fun i j => y (i, j)) * cast_to_complex τ)).trace
    rw [← e_preserves_J_conjugation hN.2.1 (primrec_fst_of_tuple V) N hnd he1 e2_intertwining h_ratio_bound_3, h_ratio_bound_3,
      commutes_with_C_triple_product (primrec_fst_of_tuple V) (cast_to_complex τ) hC (map_additive_matrix_quadratic_form_bounds V) (map_homogeneous_matrix_quadratic_form_bounds V) h_component_weight_4]
  have hadj : K⁻¹ * Vᵀ * K = V := by
    rw [Matrix.mul_assoc, ← hsym, ← Matrix.mul_assoc, nonsing_inv_mul K hKu, Matrix.one_mul]
  have pred_trace : (Vᵀ * K * V * K⁻¹).trace ≤ (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by
    have hP : ((N : ℝ)⁻¹ • V) * ((N : ℝ)⁻¹ • V) = (N : ℝ)⁻¹ • V := by
      rw [smul_mul_smul_comm, h_exp_v_ge_one, smul_smul]
      congr 1
      field_simp
    have h1 := idempotent_trace_bound_matrix_quadratic_form_bounds _ hP
    rw [trace_smul, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : V.trace ≤ N * ((g + g) * (g + g) : ℕ) := by
      rw [inv_mul_le_iff₀ valuation_bound_submodule] at h1
      exact h1
    rw [← hsym, Matrix.mul_assoc K, Matrix.mul_assoc K, trace_mul_comm K, Matrix.mul_assoc,
      nonsing_inv_mul K hKu, Matrix.mul_one, h_exp_v_ge_one, trace_smul, smul_eq_mul]
    push_cast at h2
    nlinarith
  have hν : (0 : ℝ) < (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by positivity
  have hb := h₅ K _ _ {v} hK hν (by rintro A rfl; exact pred_trace) v rfl
    (by change K⁻¹ * Vᵀ * K ∈ _; rw [hadj]; exact Submodule.subset_span ⟨v, rfl, rfl⟩)
  refine ⟨v, fun a b => ?_, ratio_le_sum_cross.2⟩
  calc |(v a b : ℝ)| ≤ C₅ * ((4 * g ^ 2 + 1) * (N : ℝ) ^ 2) := hb a b
    _ = C₅ * (4 * g ^ 2 + 1) * (N : ℝ) ^ 2 := by ring

theorem analytic_bound_hypothesis_convergence (complexification_tensor_lift_2 : inverse_sq_list) (gram_det : gram_matrix_determinant) : approximation_growth_bounds.analytic_bound_hypothesis := fun g c R₀ hR hκ hc hcR 𝔩 τ N h1 h2 h3 =>
  let ⟨_, b, H⟩ := exists_bound_for_error complexification_tensor_lift_2 gram_det g c R₀ hR hκ hc hcR
  (H 𝔩 τ N h1 h2 h3).imp fun _ h => ⟨fun i j => (h.1 i j).trans
    (mul_le_mul_of_nonneg_right (approximation_growth_bounds.le_E_up_real b) (by positivity)), h.2⟩

end matrix_quadratic_form_bounds


