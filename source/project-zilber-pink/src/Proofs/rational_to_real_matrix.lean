import Proofs.diophantine_lie_ideal_bounds
import Proofs.trace_projection_bounds

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace rational_to_real_matrix_lie_algebra
variable {g : ℕ}

open scoped MatrixOrder in
theorem posdef_matrix_cholesky {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (hQ : Q.PosDef) :
    ∃ P : Matrix n n ℝ, Pᵀ * P = Q := by
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  exact ⟨P, by rw [hP, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]⟩

theorem toR_preserves_matrix_mul (A B : matrix_over g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toR_preserves_matrix_sub (A B : matrix_over g ℚ) : toR (A - B) = toR A - toR B := by ext i j; simp [toR]
theorem toR_map_add (A B : matrix_over g ℚ) : toR (A + B) = toR A + toR B := by ext i j; simp [toR]
theorem toR_map_smul (a : ℚ) (A : matrix_over g ℚ) : toR (a • A) = (a : ℝ) • toR A := by ext i j; simp [toR]
theorem toR_preserves_zero : toR (0 : matrix_over g ℚ) = 0 := by ext i j; simp [toR]
theorem toR_map_int_cast (A : matrix_over g ℤ) : toR (omega_is_good A) = A.map (Int.castRingHom ℝ) := by ext i j; simp [toR, omega_is_good]
theorem toR_preserves_trace (A : matrix_over g ℚ) : (toR A).trace = (A.trace : ℚ) :=
  (AddMonoidHom.map_trace (Rat.castHom ℝ) A).symm
theorem toR_maps_lie_into_integral_form {𝔩 : Lie g} {A : matrix_over g ℚ} (h : A ∈ 𝔩) : toR A ∈ real_span_lie 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩

theorem lie_span_minimal {𝔩 : Lie g} (W : Submodule ℝ (matrix_over g ℝ)) (h : ∀ A ∈ 𝔩, toR A ∈ W) : real_span_lie 𝔩 ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)

theorem element_is_positive {𝔩 : Lie g} (h : anti_commuting_with_J 𝔩) : ∀ Y ∈ real_span_lie 𝔩, anti_commutes_with_J Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have h1 := congrArg toR (h A hA)
    have left_kernel_of_one_minus_eps : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [toR, J, Matrix.one_apply, apply_ite]
    rw [toR_map_add, toR_preserves_matrix_mul, toR_preserves_matrix_mul, left_kernel_of_one_minus_eps, toR_preserves_zero] at h1
    exact h1
  | zero => simp [anti_commutes_with_J]
  | add x y _ _ hx hy =>
    unfold anti_commutes_with_J at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold anti_commutes_with_J at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

theorem ad_L_bracket_in_submodule {𝔥 𝔫 : Lie g} (h : 𝔥 ≤ 𝔫.normalizer) : ∀ a ∈ real_span_lie 𝔥, ∀ z ∈ real_span_lie 𝔫, a * z - z * a ∈ real_span_lie 𝔫 := by
  intro a ha z hz
  refine lie_span_minimal ((real_span_lie 𝔫).comap (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z)) (fun A hA => ?_) ha
  refine lie_span_minimal ((real_span_lie 𝔫).comap (LinearMap.mulLeft ℝ (toR A) - LinearMap.mulRight ℝ (toR A)))
    (fun B hB => ?_) hz
  change toR A * toR B - toR B * toR A ∈ real_span_lie 𝔫
  rw [← toR_preserves_matrix_mul, ← toR_preserves_matrix_mul, ← toR_preserves_matrix_sub]
  exact toR_maps_lie_into_integral_form ((LieSubalgebra.mem_normalizer_iff _ A).1 (h hA) B hB)

theorem trace_vanishing_on_generated_span {𝔫 : Lie g}
    (h : ∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) (y : matrix_over g ℝ)
    (hy : ∀ z ∈ real_span_lie 𝔫, ∀ z' ∈ real_span_lie 𝔫, (y * (z * z' - z' * z)).trace = 0) : ∀ w ∈ real_span_lie 𝔫, (y * w).trace = 0 := by
  intro w hw
  refine lie_span_minimal (LinearMap.ker (Matrix.traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ y)) (fun A hA => ?_) hw
  change (y * toR A).trace = 0
  have hA' := h A hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hx
    rw [toR_preserves_matrix_sub, toR_preserves_matrix_mul, toR_preserves_matrix_mul]
    exact hy _ (toR_maps_lie_into_integral_form hA) _ (toR_maps_lie_into_integral_form hB)
  | zero => rw [toR_preserves_zero, Matrix.mul_zero, Matrix.trace_zero]
  | add x z _ _ hx hz => rw [toR_map_add, Matrix.mul_add, Matrix.trace_add, hx, hz, add_zero]
  | smul a x _ hx => rw [toR_map_smul, Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

theorem bound (m N : ℕ) : (2 * ((4 * m + 1) * N ^ 2)) ^ m ≤ (N + 2) ^ ((8 * m + 4) * m) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ m
  have h1 : 8 * m + 2 ≤ (N + 2) ^ (8 * m + 2) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 N) _)
  have h2 : N ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right N 2) _
  calc 2 * ((4 * m + 1) * N ^ 2) = (8 * m + 2) * N ^ 2 := by ring
    _ ≤ (N + 2) ^ (8 * m + 2) * (N + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (N + 2) ^ (8 * m + 4) := by rw [← pow_add]

end rational_to_real_matrix_lie_algebra

open rational_to_real_matrix_lie_algebra in
theorem opaque_composition_theorem_matrix_quadratic_form_bounds (h1 : inverse_sq_list) (h3 : pade_approximation_main) (h5 : gram_matrix_determinant) : lie_ideal_nerette_bound := by
  intro g
  refine ⟨(8 * Fintype.card (fin_g_coproduct g × fin_g_coproduct g) + 4) * Fintype.card (fin_g_coproduct g × fin_g_coproduct g), ?_⟩
  intro 𝔥 𝔫 τ N h_intro_96 eval_le hle fiber_product_construction h_trace_hyp hN
  obtain ⟨hcc, -, hQ, differentiability_of_matrix_determinant, -⟩ := (h1 g).1 τ h_intro_96.1
  obtain ⟨P, hP⟩ := posdef_matrix_cholesky _ hQ
  have h_divides_2 : IsUnit P.det := by
    rw [← hP, Matrix.det_mul] at differentiability_of_matrix_determinant
    exact IsUnit.of_mul_eq_one_right _ differentiability_of_matrix_determinant
  obtain ⟨st, b, I, hst⟩ := orthogonal_matrix_property P P⁻¹ (Matrix.mul_nonsing_inv P h_divides_2) (Matrix.nonsing_inv_mul P h_divides_2)
  rw [hP] at hst
  have hstab : ∀ 𝔩 : Lie g, compatible_tau_lie 𝔩 τ → ∀ x ∈ real_span_lie 𝔩, st x ∈ real_span_lie 𝔩 := by
    intro 𝔩 slice_witness x hx
    have exists_integer_valued_element_sharing_kernel : xᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * x) := eq_neg_of_add_eq_zero_left (element_is_positive slice_witness.2.1 x hx)
    have e : neg_j_times_tau τ * st x = neg_j_times_tau τ * (cast_to_complex τ * x * cast_to_complex τ) := by
      rw [hst, neg_j_times_tau, Matrix.mul_neg, ← Matrix.mul_assoc, exists_integer_valued_element_sharing_kernel, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc (cast_to_complex τ) x, Matrix.mul_assoc _ (cast_to_complex τ), ← Matrix.mul_assoc (cast_to_complex τ) (cast_to_complex τ), hcc,
        Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hQ.isUnit.mul_left_cancel e]
    exact (h5 g 𝔩 τ slice_witness).1 x hx
  obtain ⟨-, -, -, boolean_component_weight, -, hpr⟩ := h5 g 𝔥 τ h_intro_96
  obtain ⟨-, -, ⟨N₀, hN₀⟩, hv₀, -, h_v_bound_2⟩ := h5 g 𝔫 τ eval_le
  obtain ⟨v, boolean_component_weight⟩ := (boolean_component_weight N).1 hN
  obtain ⟨v₀, hv₀⟩ := (hv₀ N₀).1 hN₀
  obtain ⟨e1, e2, g_inverse_lipschitz, -⟩ := hpr N v boolean_component_weight
  obtain ⟨p1, p2, two_pow_le_ack_three, -⟩ := h_v_bound_2 N₀ v₀ hv₀
  have he : e7_structure (real_span_lie 𝔥) N (v.map (Int.castRingHom ℝ)) := ⟨e1, e2, g_inverse_lipschitz⟩
  have hp₀ : e7_structure (real_span_lie 𝔫) N₀ (v₀.map (Int.castRingHom ℝ)) := ⟨p1, p2, two_pow_le_ack_three⟩
  have valuation_bound_submodule_2 : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN₀.1.ne'
  have hp : e7_structure (real_span_lie 𝔫) 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)) := by
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
    · rw [subst_scaling]; exact Submodule.smul_mem _ _ (hp₀.mem x)
    · rw [subst_scaling, hp₀.id x hx, smul_smul, inv_mul_cancel₀ valuation_bound_submodule_2]
    · rw [subst_scaling, subst_scaling, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hp₀.sym]
  obtain ⟨D, hD, h_obtain_mid, hB⟩ := I.den hN.1 he hp (hstab 𝔥 h_intro_96) (hstab 𝔫 eval_le)
    (lie_span_minimal _ fun A hA => toR_maps_lie_into_integral_form (hle hA)) (ad_L_bracket_in_submodule fiber_product_construction) (trace_vanishing_on_generated_span h_trace_hyp)
  refine ⟨D, h_obtain_mid.trans (bound _ N), hD, fun A => ?_⟩
  obtain ⟨B, hB1, etale_lifting_3⟩ := hB A
  refine ⟨B, (((h3 g).2.2 𝔫).2.1 _).1 (by rwa [toR_map_int_cast]), fun Y hY => ?_⟩
  have h := etale_lifting_3 _ (toR_maps_lie_into_integral_form hY)
  rw [← toR_map_int_cast, ← toR_map_int_cast, ← Rat.cast_natCast, ← toR_map_smul, ← toR_preserves_matrix_sub, ← toR_preserves_matrix_mul, toR_preserves_trace] at h
  exact_mod_cast h

end matrix_quadratic_form_bounds
