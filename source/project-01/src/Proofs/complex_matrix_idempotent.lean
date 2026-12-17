import Mathlib
import Proofs.period_matrix_transforms
import Proofs.tau_matrix_decomposition
import Proofs.lie_algebra_pos_def
import Proofs.compact_lie_projection
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex

variable {g : ℕ}

private lemma toC_mul_real_matrices (A B : real_matrix g ℝ) : toC (A * B) = toC A * toC B := by
  ext i j; simp [toC, Matrix.mul_apply]

private abbrev conj_ring_equiv_matrix_quadratic_form_bounds (g : ℕ) : real_matrix g ℂ →+* real_matrix g ℂ := (starRingEnd ℂ).mapMatrix

private lemma double_eq_implies_eq {A B : real_matrix g ℂ} (h : A + A = B + B) : A = B := by
  have h2 : (2 : ℂ) • A = (2 : ℂ) • B := by rw [two_smul, two_smul, h]
  exact smul_right_injective _ two_ne_zero h2

private lemma quadruple_eq_implies_eq {A B : real_matrix g ℂ} (h : A + A + A + A = B + B + B + B) : A = B :=
  double_eq_implies_eq (double_eq_implies_eq (by rw [show A + A + (A + A) = A + A + A + A by abel, h]; abel))

private lemma idempotent_like_complement (L : real_matrix g ℂ) (hL : L * L = L + L) :
    L + (1 + 1 - L) = 1 + 1 ∧ (1 + 1 - L) * (1 + 1 - L) = (1 + 1 - L) + (1 + 1 - L) ∧
      L * (1 + 1 - L) = 0 ∧ (1 + 1 - L) * L = 0 := by
  refine ⟨by abel, ?_, by rw [mul_sub, mul_add, mul_one, hL, sub_self],
    by rw [sub_mul, add_mul, one_mul, hL, sub_self]⟩
  simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hL]
  abel

private lemma commutator_vanishing_conditions (L : real_matrix g ℂ) (E : real_matrix g ℂ →ₗ[ℂ] real_matrix g ℂ) (hL : L * L = L + L)
    (hE : ∀ X, E (L * X - X * L) = L * E X - E X * L) :
    (∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0) ∧
    (∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) := by
  obtain ⟨-, -, factorization_eq, -⟩ := idempotent_like_complement L hL
  have hL' : ∀ Z : real_matrix g ℂ, L * (L * Z) = L * Z + L * Z := fun Z => by rw [← mul_assoc, hL, add_mul]
  set R : real_matrix g ℂ := 1 + 1 - L with r_def
  have hA : ∀ Y : real_matrix g ℂ, L * Y * R + L * Y * R =
      (L * (L * Y - Y * L) - (L * Y - Y * L) * L) + (L * Y - Y * L) + (L * Y - Y * L) := by
    intro Y; rw [r_def]
    simp only [mul_sub, sub_mul, mul_add, mul_one, mul_assoc, hL, hL']
    abel
  have hB : ∀ Y : real_matrix g ℂ, R * Y * L + R * Y * L =
      (L * (L * Y - Y * L) - (L * Y - Y * L) * L) - (L * Y - Y * L) - (L * Y - Y * L) := by
    intro Y; rw [r_def]
    simp only [mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_assoc, hL, hL']
    abel
  have subalgebra_le_e : ∀ X, E (L * X * R) = L * E X * R := by
    intro X; apply double_eq_implies_eq
    rw [← map_add, hA]
    simp only [map_add, hE]
    rw [hA]
  have hb_applied : ∀ X, E (R * X * L) = R * E X * L := by
    intro X; apply double_eq_implies_eq
    rw [← map_add, hB]
    simp only [map_sub, hE]
    rw [hB]
  refine ⟨fun X hX => by rw [← subalgebra_le_e, hX, map_zero], fun X hX1 hX2 => ?_⟩
  have deriv_integrable_2 : X * L = X + X := by
    have h := hX2
    rw [r_def, mul_sub, mul_add, mul_one] at h
    exact (sub_eq_zero.1 h).symm
  have h4 : R * X * L = X + X + X + X := by
    rw [r_def, mul_assoc, deriv_integrable_2]
    simp only [sub_mul, add_mul, one_mul, mul_add, hX1]
    abel
  have weight_decomp_proximity : E X + E X + E X + E X = R * E X * L := by
    rw [← hb_applied, h4, map_add, map_add, map_add]
  constructor
  · apply quadruple_eq_implies_eq
    rw [add_zero, add_zero, add_zero, ← mul_add, ← mul_add, ← mul_add, weight_decomp_proximity, ← mul_assoc,
      ← mul_assoc, factorization_eq, zero_mul, zero_mul]
  · apply quadruple_eq_implies_eq
    rw [add_zero, add_zero, add_zero, ← add_mul, ← add_mul, ← add_mul, weight_decomp_proximity, mul_assoc, factorization_eq, mul_zero]

private lemma commutator_identity_from_conditions (L : real_matrix g ℂ) (E : real_matrix g ℂ →ₗ[ℂ] real_matrix g ℂ) (hL : L * L = L + L)
    (h_sigma_f_alg_map : conj_ring_equiv_matrix_quadratic_form_bounds g L = 1 + 1 - L) (d_sigma_property : ∀ X, conj_ring_equiv_matrix_quadratic_form_bounds g (E X) = E (conj_ring_equiv_matrix_quadratic_form_bounds g X))
    (h0 : ∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0)
    (h1 : ∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) :
    ∀ X, E (L * X - X * L) = L * E X - E X * L := by
  obtain ⟨hsum, h_matrix_eq, factorization_eq, hr_applied⟩ := idempotent_like_complement L hL
  have hL' : ∀ Z : real_matrix g ℂ, L * (L * Z) = L * Z + L * Z := fun Z => by rw [← mul_assoc, hL, add_mul]
  set R : real_matrix g ℂ := 1 + 1 - L with r_def
  have hR' : ∀ Z : real_matrix g ℂ, R * (R * Z) = R * Z + R * Z := fun Z => by rw [← mul_assoc, h_matrix_eq, add_mul]
  have l_mul_r_zero : ∀ Z : real_matrix g ℂ, L * (R * Z) = 0 := fun Z => by rw [← mul_assoc, factorization_eq, zero_mul]
  have h_sum_inverse : ∀ Z : real_matrix g ℂ, R * (L * Z) = 0 := fun Z => by rw [← mul_assoc, hr_applied, zero_mul]
  have h_involution : ∀ X, conj_ring_equiv_matrix_quadratic_form_bounds g (conj_ring_equiv_matrix_quadratic_form_bounds g X) = X := fun X => by ext i j; simp [conj_ring_equiv_matrix_quadratic_form_bounds]
  have h_sigma_prop : conj_ring_equiv_matrix_quadratic_form_bounds g R = L := by rw [r_def, map_sub, map_add, map_one, h_sigma_f_alg_map, r_def]; abel
  intro X
  have hp := h1 (R * X * L) (by rw [← mul_assoc, ← mul_assoc, factorization_eq, zero_mul, zero_mul])
    (by rw [mul_assoc, factorization_eq, mul_zero])
  have hS := h1 (R * conj_ring_equiv_matrix_quadratic_form_bounds g X * L) (by rw [← mul_assoc, ← mul_assoc, factorization_eq, zero_mul, zero_mul])
    (by rw [mul_assoc, factorization_eq, mul_zero])
  have hT : E (L * X * R) = conj_ring_equiv_matrix_quadratic_form_bounds g (E (R * conj_ring_equiv_matrix_quadratic_form_bounds g X * L)) := by
    rw [d_sigma_property, map_mul (conj_ring_equiv_matrix_quadratic_form_bounds g), map_mul (conj_ring_equiv_matrix_quadratic_form_bounds g), h_sigma_prop, h_sigma_f_alg_map, h_involution]
  have hn1 : R * E (L * X * R) = 0 := by
    have h := congrArg (conj_ring_equiv_matrix_quadratic_form_bounds g) hS.1
    rw [map_mul, map_zero, h_sigma_f_alg_map] at h
    rw [hT, h]
  have hn2 : E (L * X * R) * L = 0 := by
    have h := congrArg (conj_ring_equiv_matrix_quadratic_form_bounds g) hS.2
    rw [map_mul, map_zero, h_sigma_prop] at h
    rw [hT, h]
  obtain ⟨X₀, h_x_nonneg⟩ : ∃ X₀ : real_matrix g ℂ, X₀ = X + X + X + X - R * X * L - L * X * R := ⟨_, rfl⟩
  have main_existence : L * X₀ * R = 0 := by
    rw [h_x_nonneg]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, h_matrix_eq, l_mul_r_zero, hL', zero_mul]
    abel
  have h_valuation_sum : R * X₀ * L = 0 := by
    rw [h_x_nonneg]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hL, h_sum_inverse, hR', zero_mul]
    abel
  have coordinate_satisfies_H : L * E X₀ * R = 0 := h0 X₀ main_existence
  have hz2 : R * E X₀ * L = 0 := by
    have hc : conj_ring_equiv_matrix_quadratic_form_bounds g (R * X₀ * L) = L * conj_ring_equiv_matrix_quadratic_form_bounds g X₀ * R := by rw [map_mul, map_mul, h_sigma_prop, h_sigma_f_alg_map]
    have h := h0 (conj_ring_equiv_matrix_quadratic_form_bounds g X₀) (by rw [← hc, h_valuation_sum, map_zero])
    rw [← d_sigma_property] at h
    have h' := congrArg (conj_ring_equiv_matrix_quadratic_form_bounds g) h
    rwa [map_mul, map_mul, h_sigma_f_alg_map, h_sigma_prop, h_involution, map_zero] at h'
  have hz : L * E X₀ = E X₀ * L := by
    apply double_eq_implies_eq
    calc L * E X₀ + L * E X₀ = L * E X₀ * (L + R) := by rw [hsum, mul_add, mul_one]
      _ = (L + R) * E X₀ * L := by rw [mul_add, coordinate_satisfies_H, add_zero, add_mul, add_mul, hz2, add_zero]
      _ = E X₀ * L + E X₀ * L := by rw [hsum, add_mul, add_mul, one_mul]
  have hpL : E (R * X * L) * L = E (R * X * L) + E (R * X * L) := by
    calc E (R * X * L) * L = E (R * X * L) * (L + R) - E (R * X * L) * R := by rw [mul_add]; abel
      _ = _ := by rw [hsum, hp.2, mul_add, mul_one, sub_zero]
  have scaled_bound_lower : L * E (L * X * R) = E (L * X * R) + E (L * X * R) := by
    calc L * E (L * X * R) = (L + R) * E (L * X * R) - R * E (L * X * R) := by rw [add_mul]; abel
      _ = _ := by rw [hsum, hn1, add_mul, one_mul, sub_zero]
  have hsplit : R * X * L + L * X * R + X₀ = X + X + X + X := by rw [h_x_nonneg]; abel
  have h4 : E X + E X + E X + E X = E (R * X * L) + E (L * X * R) + E X₀ := by
    have weight_decomp_proximity : E (X + X + X + X) = E X + E X + E X + E X := by simp only [map_add]
    rw [← weight_decomp_proximity, ← hsplit, map_add, map_add]
  have hI : E (L * X - X * L) + E (L * X - X * L) = E (L * X * R) - E (R * X * L) := by
    rw [← map_add, ← map_sub]
    congr 1
    rw [r_def]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_assoc]
    abel
  have step : L * (E X + E X + E X + E X) - (E X + E X + E X + E X) * L =
      (L * E X - E X * L) + (L * E X - E X * L) + (L * E X - E X * L) + (L * E X - E X * L) := by
    simp only [mul_add, add_mul]; abel
  apply quadruple_eq_implies_eq
  rw [← step, h4, show E (L * X - X * L) + E (L * X - X * L) + E (L * X - X * L) +
      E (L * X - X * L) = (E (L * X - X * L) + E (L * X - X * L)) +
      (E (L * X - X * L) + E (L * X - X * L)) by abel, hI]
  simp only [mul_add, add_mul, hp.1, hpL, scaled_bound_lower, hn2, hz]
  abel

private lemma smul_fromCols (c : ℂ) (A B : Matrix (Fin g) (Fin g) ℂ) :
    c • fromCols A B = fromCols (c • A) (c • B) := by
  ext i (j | j) <;> simp

private lemma smul_fromRows_matrix_quadratic_form_bounds (c : ℂ) (A B : Matrix (Fin g) (Fin g) ℂ) :
    c • fromRows A B = fromRows (c • A) (c • B) := by
  ext (i | i) j <;> simp

private lemma block_col_product_identity (X Y y_matrix : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : Y * y_matrix = 1) :
    fromCols 1 (-(X + s • Y)) * fromBlocks (X * y_matrix) (-(Y + X * y_matrix * X)) y_matrix (-(y_matrix * X)) =
      -s • fromCols 1 (-(X + s • Y)) := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, Y * (y_matrix * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  refine (fromCols_mul_fromBlocks _ _ _ _ _ _).trans ?_
  rw [smul_fromCols]
  refine (fromCols_ext_iff _ _ _ _).2 ⟨?_, ?_⟩ <;>
    simp only [one_mul, add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_assoc, h, h',
      neg_add_rev, smul_neg, neg_smul, neg_neg, smul_add, smul_smul, hs] <;>
    module

private lemma block_row_product_identity (X Y y_matrix : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : y_matrix * Y = 1) :
    fromBlocks (X * y_matrix) (-(Y + X * y_matrix * X)) y_matrix (-(y_matrix * X)) * fromRows (X + s • Y) 1 =
      s • fromRows (X + s • Y) 1 := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, y_matrix * (Y * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  refine (fromBlocks_mul_fromRows _ _ _ _ _ _).trans ?_
  rw [smul_fromRows_matrix_quadratic_form_bounds]
  refine (fromRows_ext_iff _ _ _ _).2 ⟨?_, ?_⟩ <;>
    simp only [mul_one, mul_add, mul_smul_comm, mul_assoc, h, neg_add_rev, smul_add,
      smul_smul, hs] <;>
    module

private lemma block_decomposition_identity_matrix_quadratic_form_bounds (X Y y_matrix : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : Y * y_matrix = 1) (h₂ : y_matrix * Y = 1) :
    1 + s • fromBlocks (X * y_matrix) (-(Y + X * y_matrix * X)) y_matrix (-(y_matrix * X)) =
      fromRows (X - s • Y) 1 * (fromCols (s • y_matrix) (-(s • (y_matrix * (X + s • Y))))) := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, Y * (y_matrix * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
  congr 1 <;>
    simp only [one_mul, mul_one, mul_add, sub_mul, mul_neg, smul_mul_assoc,
      mul_smul_comm, mul_assoc, h, h', h₂, neg_add_rev, smul_neg, neg_smul, neg_neg, smul_add,
      smul_sub, smul_smul, hs] <;>
    module

private lemma tau_decomposition_properties (τ : valuation_ring_structure g) (hτ : τ ∈ symm_implies g) :
    tau_matrix τ * toC (cast_to_complex τ) = -I • tau_matrix τ ∧ toC (cast_to_complex τ) * extract_row_from_torus τ = I • extract_row_from_torus τ ∧
    (∃ M : Matrix (fin_g_coproduct g) (Fin g) ℂ, 1 + I • toC (cast_to_complex τ) = M * tau_matrix τ) ∧
    (∃ K : Matrix (Fin g) (fin_g_coproduct g) ℂ, 1 - I • toC (cast_to_complex τ) = extract_row_from_torus τ * K) := by
  set x := τ.map re
  set y := τ.map im
  have det_bound_divisibility : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det _).1 hτ.2.isUnit
  have hC : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal :=
    fun A B => Matrix.map_mul (f := ofRealHom)
  have h₁ : y.map ofReal * y⁻¹.map ofReal = 1 := by
    rw [← hC, mul_nonsing_inv _ det_bound_divisibility, Matrix.map_one _ ofReal_zero ofReal_one]
  have h₂ : y⁻¹.map ofReal * y.map ofReal = 1 := by
    rw [← hC, nonsing_inv_mul _ det_bound_divisibility, Matrix.map_one _ ofReal_zero ofReal_one]
  have h_tau_decomp : τ = x.map ofReal + I • y.map ofReal := by
    ext i j; apply Complex.ext <;> simp [x, y]
  have left_kernel_of_one_minus_eps : toC (cast_to_complex τ) = fromBlocks (x.map ofReal * y⁻¹.map ofReal)
      (-(y.map ofReal + x.map ofReal * y⁻¹.map ofReal * x.map ofReal)) (y⁻¹.map ofReal)
      (-(y⁻¹.map ofReal * x.map ofReal)) := by
    have hN : ∀ A : Matrix (Fin g) (Fin g) ℝ, (-A).map ofReal = -(A.map ofReal) := fun A => by
      ext; simp
    have hA : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A + B).map ofReal = A.map ofReal + B.map ofReal :=
      fun A B => by ext; simp
    simp only [toC, cast_to_complex, Matrix.fromBlocks_map, hN, hA, hC]
    rfl
  have hQ : tau_matrix τ = fromCols 1 (-(x.map ofReal + I • y.map ofReal)) := by rw [tau_matrix, ← h_tau_decomp]
  have hP : extract_row_from_torus τ = fromRows (x.map ofReal + I • y.map ofReal) 1 := by rw [extract_row_from_torus, ← h_tau_decomp]
  have complex_structure_sq : I * I = -1 := I_mul_I
  have neg_i_sq_eq_neg_one : -I * -I = -1 := by rw [neg_mul_neg, I_mul_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [left_kernel_of_one_minus_eps, hQ]; exact block_col_product_identity _ _ _ I complex_structure_sq h₁
  · rw [left_kernel_of_one_minus_eps, hP]; exact block_row_product_identity _ _ _ I complex_structure_sq h₂
  · refine ⟨fromRows (x.map ofReal - I • y.map ofReal) 1 * (I • y⁻¹.map ofReal), ?_⟩
    rw [left_kernel_of_one_minus_eps, block_decomposition_identity_matrix_quadratic_form_bounds _ _ _ I complex_structure_sq h₁ h₂, hQ, Matrix.mul_assoc]
    congr 1
    rw [mul_fromCols, mul_one, mul_neg, smul_mul_assoc]
  · refine ⟨fromCols (-I • y⁻¹.map ofReal)
      (-(-I • (y⁻¹.map ofReal * (x.map ofReal + -I • y.map ofReal)))), ?_⟩
    have := block_decomposition_identity_matrix_quadratic_form_bounds (x.map ofReal) (y.map ofReal) (y⁻¹.map ofReal) (-I) neg_i_sq_eq_neg_one h₁ h₂
    rw [neg_smul, ← sub_eq_add_neg, neg_smul, sub_neg_eq_add] at this
    rw [left_kernel_of_one_minus_eps, this, hP]
    simp only [neg_smul]

private lemma kernel_equivalence_via_projections (Q : Matrix (Fin g) (fin_g_coproduct g) ℂ) (P : Matrix (fin_g_coproduct g) (Fin g) ℂ) (is_special_element_def : real_matrix g ℂ)
    (qj_le_mu : Q * is_special_element_def = -I • Q) (hJP : is_special_element_def * P = I • P)
    (hL : ∃ M : Matrix (fin_g_coproduct g) (Fin g) ℂ, 1 + I • is_special_element_def = M * Q)
    (hR : ∃ K : Matrix (Fin g) (fin_g_coproduct g) ℂ, 1 - I • is_special_element_def = P * K) (W : real_matrix g ℂ) :
    (Q * W * P = 0 ↔ (1 + I • is_special_element_def) * W * (1 - I • is_special_element_def) = 0) ∧
    (Q * W = 0 ↔ (1 + I • is_special_element_def) * W = 0) ∧ (W * P = 0 ↔ W * (1 - I • is_special_element_def) = 0) := by
  obtain ⟨M, hM⟩ := hL
  obtain ⟨K, hK⟩ := hR
  have lattice_eq_2 : Q * (1 + I • is_special_element_def) = (2 : ℂ) • Q := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, qj_le_mu, smul_smul, mul_neg, I_mul_I, neg_neg,
      one_smul, two_smul]
  have algebra_map_injective_2 : (1 - I • is_special_element_def) * P = (2 : ℂ) • P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJP, smul_smul, I_mul_I, neg_smul, one_smul,
      sub_neg_eq_add, two_smul]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hM, hK, show M * Q * W * (P * K) = M * (Q * W * P) * K by simp only [Matrix.mul_assoc], h,
      Matrix.mul_zero, Matrix.zero_mul]
  · have e : Q * ((1 + I • is_special_element_def) * W * (1 - I • is_special_element_def)) * P = (2 : ℂ) • (2 : ℂ) • (Q * W * P) := by
      rw [show Q * ((1 + I • is_special_element_def) * W * (1 - I • is_special_element_def)) * P = Q * (1 + I • is_special_element_def) * W * ((1 - I • is_special_element_def) * P) by
        simp only [Matrix.mul_assoc], lattice_eq_2, algebra_map_injective_2]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [h, Matrix.mul_zero, Matrix.zero_mul] at e
    simpa [h2] using e.symm
  · rw [hM, Matrix.mul_assoc, h, Matrix.mul_zero]
  · have e : Q * ((1 + I • is_special_element_def) * W) = (2 : ℂ) • (Q * W) := by
      rw [← Matrix.mul_assoc, lattice_eq_2, Matrix.smul_mul]
    rw [h, Matrix.mul_zero] at e
    simpa [h2] using e.symm
  · rw [hK, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  · have e : W * (1 - I • is_special_element_def) * P = (2 : ℂ) • (W * P) := by
      rw [Matrix.mul_assoc, algebra_map_injective_2, Matrix.mul_smul]
    rw [h, Matrix.zero_mul] at e
    simpa [h2] using e.symm

private def linear_map_from_vector (v : indexed_function g ℂ) : real_matrix g ℂ →ₗ[ℂ] real_matrix g ℂ where
  toFun := primrec_fst_of_tuple v
  map_add' A B := by ext i j; simp [primrec_fst_of_tuple, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by ext i j; simp [primrec_fst_of_tuple, Finset.mul_sum, mul_left_comm]

private lemma toC_sub_real_matrices (A B : real_matrix g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

private lemma toC_injective : Function.Injective (toC : real_matrix g ℝ → real_matrix g ℂ) :=
  Matrix.map_injective ofReal_injective

private lemma decompose_complex_via_re_im (X : real_matrix g ℂ) : X = toC (X.map re) + I • toC (X.map im) := by
  ext i j; apply Complex.ext <;> simp [toC]

private lemma eval_int_to_complex_commute (v : indexed_function g ℤ) (U : real_matrix g ℝ) :
    linear_map_from_vector (v.map (Int.cast : ℤ → ℂ)) (toC U) = toC (primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) U) := by
  ext i j; simp [linear_map_from_vector, primrec_fst_of_tuple, toC]

private lemma commutator_derivation_equiv (v : indexed_function g ℤ) (J : real_matrix g ℝ) :
    (∀ X, linear_map_from_vector (v.map (Int.cast : ℤ → ℂ)) ((1 + I • toC J) * X - X * (1 + I • toC J)) =
      (1 + I • toC J) * linear_map_from_vector (v.map (Int.cast : ℤ → ℂ)) X -
        linear_map_from_vector (v.map (Int.cast : ℤ → ℂ)) X * (1 + I • toC J)) ↔
    ∀ Y, primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) (J * Y - Y * J) =
      J * primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) Y - primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) Y * J := by
  have log_l_bound : ∀ X : real_matrix g ℂ,
      (1 + I • toC J) * X - X * (1 + I • toC J) = I • (toC J * X - X * toC J) := by
    intro X
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have hD : ∀ U : real_matrix g ℝ, toC J * toC U - toC U * toC J = toC (J * U - U * J) := by
    intro U; rw [toC_sub_real_matrices, toC_mul_real_matrices, toC_mul_real_matrices]
  have hsplit : ∀ A B : real_matrix g ℂ,
      toC J * (A + I • B) - (A + I • B) * toC J = (toC J * A - A * toC J) + I • (toC J * B - B * toC J) := by
    intro A B
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  simp only [log_l_bound, map_smul]
  constructor
  · intro h Y
    have h' := smul_right_injective (real_matrix g ℂ) I_ne_zero (h (toC Y))
    simp only [hD, eval_int_to_complex_commute] at h'
    exact toC_injective h'
  · intro h X
    congr 1
    rw [decompose_complex_via_re_im X, hsplit, map_add, map_smul, map_add, map_smul, hD, hD, eval_int_to_complex_commute, eval_int_to_complex_commute,
      eval_int_to_complex_commute, eval_int_to_complex_commute, hsplit, hD, hD, h, h]

theorem integrality_implies_lie_condition_matrix_quadratic_form_bounds_3 : integrality_implies_lie_condition_matrix_quadratic_form_bounds_2 := by
  intro g 𝔩 N v τ₀ h₀ hP τ hτ
  set J := cast_to_complex τ with def_j_eq
  set E := linear_map_from_vector (v.map (Int.cast : ℤ → ℂ)) with h_e_def_2
  set L : real_matrix g ℂ := 1 + I • toC J with hessian_def
  have h_period_domain_exists : J * J = -1 := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ hτ).1
  have height_sum_bound_4 : toC J * toC J = -1 := by
    rw [← toC_mul_real_matrices, h_period_domain_exists]; ext i j; simp [toC, Matrix.one_apply]; split_ifs <;> simp
  have hL2 : L * L = L + L := by
    simp only [hessian_def, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, height_sum_bound_4,
      smul_add, smul_smul, I_mul_I]
    module
  have hR : (1 + 1 - L : real_matrix g ℂ) = 1 - I • toC J := by rw [hessian_def]; abel
  have h_sigma_f_alg_map : conj_ring_equiv_matrix_quadratic_form_bounds g L = 1 + 1 - L := by
    rw [hR]; ext i j; simp [hessian_def, toC, conj_ring_equiv_matrix_quadratic_form_bounds, Matrix.one_apply]; ring
  have d_sigma_property : ∀ X, conj_ring_equiv_matrix_quadratic_form_bounds g (E X) = E (conj_ring_equiv_matrix_quadratic_form_bounds g X) := by
    intro X; ext i j; simp [h_e_def_2, linear_map_from_vector, primrec_fst_of_tuple, conj_ring_equiv_matrix_quadratic_form_bounds]
  obtain ⟨qj_le_mu, hJP, hM, hK⟩ := tau_decomposition_properties τ hτ
  have hf1 : ∀ W, (tau_matrix τ * W * extract_row_from_torus τ = 0 ↔ L * W * (1 - I • toC J) = 0) :=
    fun W => (kernel_equivalence_via_projections _ _ _ qj_le_mu hJP hM hK W).1
  have hf2 : ∀ W, (tau_matrix τ * W = 0 ↔ L * W = 0) := fun W => (kernel_equivalence_via_projections _ _ _ qj_le_mu hJP hM hK W).2.1
  have degree_bound_result : ∀ W, (W * extract_row_from_torus τ = 0 ↔ W * (1 - I • toC J) = 0) :=
    fun W => (kernel_equivalence_via_projections _ _ _ qj_le_mu hJP hM hK W).2.2
  have hK0 : good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) τ ↔
      (∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0) ∧
      (∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) := by
    rw [hR]
    simp only [good_matrix_predicate, hf1, hf2, degree_bound_result]
    exact ⟨fun h => ⟨fun X hX => (h X).1 hX, fun X h1 h2 => (h X).2 ⟨h1, h2⟩⟩,
      fun h X => ⟨h.1 X, fun hX => h.2 X hX.1 hX.2⟩⟩
  have h5 := (lie_algebra_invariant_properties_main g 𝔩 τ₀ h₀).2.2.2.2.2 N v hP
  rw [hK0]
  constructor
  · rintro ⟨h0, h1⟩
    have hc := (commutator_derivation_equiv v J).1 (commutator_identity_from_conditions L E hL2 h_sigma_f_alg_map d_sigma_property h0 h1)
    refine ⟨hτ, h₀.2.1, fun A hA => ?_⟩
    have hY : toR A ∈ real_span_lie 𝔩 := Submodule.subset_span ⟨A, hA, rfl⟩
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hP.1.ne'
    have h_winding_integral := h5.2.1 _ hY
    have key : J * toR A - toR A * J =
        (N : ℝ)⁻¹ • primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) (J * toR A - toR A * J) := by
      rw [hc, h_winding_integral, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul]
    rw [key]
    exact Submodule.smul_mem _ _ (h5.1 _)
  · intro hN
    exact commutator_vanishing_conditions L E hL2 ((commutator_derivation_equiv v J).2 ((lie_algebra_invariant_properties_main g 𝔩 τ hN).2.2.2.2.2 N v hP).2.2.2)

end matrix_quadratic_form_bounds
