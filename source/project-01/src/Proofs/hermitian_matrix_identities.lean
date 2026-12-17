import Mathlib
import Proofs.analytic_matrix_cocycle

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

variable {g : ℕ}

private lemma real_part_of_complex_quadratic_form {n : Type} [Fintype n] (Y : Matrix n n ℝ) (w : n → ℂ) :
    (star w ⬝ᵥ (Y.map ofReal *ᵥ w)).re =
      (fun i => (w i).re) ⬝ᵥ (Y *ᵥ fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ (Y *ᵥ fun i => (w i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, map_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

private lemma posdef_implies_positive_complex_form {n : Type} [Fintype n] {Y : Matrix n n ℝ} (hY : Y.PosDef) {w : n → ℂ}
    (hw : w ≠ 0) : 0 < (star w ⬝ᵥ (Y.map ofReal *ᵥ w)).re := by
  rw [real_part_of_complex_quadratic_form]
  have key : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (Y *ᵥ x) ∧ (x ≠ 0 → 0 < x ⬝ᵥ (Y *ᵥ x)) := fun x => by
    have h := hY.dotProduct_mulVec_pos (x := x)
    simp only [star_trivial] at h
    refine ⟨?_, h⟩
    by_cases hx : x = 0
    · simp [hx]
    · exact (h hx).le
  by_cases ha : (fun i => (w i).re) = 0
  · have hb : (fun i => (w i).im) ≠ 0 := by
      intro hb
      apply hw
      funext i
      exact Complex.ext (congrFun ha i) (congrFun hb i)
    exact add_pos_of_nonneg_of_pos (key _).1 ((key _).2 hb)
  · exact add_pos_of_pos_of_nonneg ((key _).2 ha) (key _).1

private lemma positive_form_implies_posdef {n : Type} [Fintype n] {Z : Matrix n n ℝ} (morphism_evaluation_at_points : Zᵀ = Z)
    (h : ∀ w : n → ℂ, w ≠ 0 → 0 < (star w ⬝ᵥ (Z.map ofReal *ᵥ w)).re) : Z.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, morphism_evaluation_at_points]
  · have hw : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0
      apply hx
      funext i
      simpa using congrFun h0 i
    have := h _ hw
    rw [real_part_of_complex_quadratic_form] at this
    simpa using this

private lemma scalar_mul_fromRows_identity (γ : real_matrix g ℤ) (τ : valuation_ring_structure g) :
    γ.map (Int.cast : ℤ → ℂ) * fromRows τ (1 : valuation_ring_structure g) =
      fromRows ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂)
        (den γ τ) := by
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map (Int.cast : ℤ → ℂ))]
  rw [fromBlocks_mul_fromRows, mul_one, mul_one, den]

private lemma block_symmetry_relations (γ : multiplicative_submultiplicative g) :
    (gamma_matrix_over_ring ℂ γ).toBlocks₂₁ᵀ * (gamma_matrix_over_ring ℂ γ).toBlocks₁₁ = (gamma_matrix_over_ring ℂ γ).toBlocks₁₁ᵀ * (gamma_matrix_over_ring ℂ γ).toBlocks₂₁ ∧
    (gamma_matrix_over_ring ℂ γ).toBlocks₁₁ᵀ * (gamma_matrix_over_ring ℂ γ).toBlocks₂₂ - (gamma_matrix_over_ring ℂ γ).toBlocks₂₁ᵀ * (gamma_matrix_over_ring ℂ γ).toBlocks₁₂ = 1 ∧
    (gamma_matrix_over_ring ℂ γ).toBlocks₂₂ᵀ * (gamma_matrix_over_ring ℂ γ).toBlocks₁₂ = (gamma_matrix_over_ring ℂ γ).toBlocks₁₂ᵀ * (gamma_matrix_over_ring ℂ γ).toBlocks₂₂ := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, transpose_map] at h
  have left_kernel_of_one_minus_eps : (J (Fin g) ℤ).map (Int.castRingHom ℂ) = fromBlocks 0 (-1) 1 0 := by
    simp only [J, fromBlocks_map]
    congr 1 <;> ext i j <;> simp [one_apply, apply_ite]
  have hM : γ.1.map (Int.castRingHom ℂ) = fromBlocks (gamma_matrix_over_ring ℂ γ).toBlocks₁₁ (gamma_matrix_over_ring ℂ γ).toBlocks₁₂
      (gamma_matrix_over_ring ℂ γ).toBlocks₂₁ (gamma_matrix_over_ring ℂ γ).toBlocks₂₂ := (fromBlocks_toBlocks _).symm
  rw [left_kernel_of_one_minus_eps, hM, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj] at h
  obtain ⟨h1, h2, -, h4⟩ := h
  simp only [mul_zero, mul_one, zero_add, add_zero, mul_neg, neg_mul, ← sub_eq_add_neg] at h1 h2 h4
  exact ⟨sub_eq_zero.mp h1, by rw [← neg_sub, h2, neg_neg], sub_eq_zero.mp h4⟩

private lemma hermitian_eq_transpose_for_real {m n : Type} (N : Matrix m n ℂ) (h : ∀ i k, star (N i k) = N i k) :
    Nᴴ = Nᵀ := by
  ext i k
  simp [conjTranspose_apply, h]

private lemma symmetric_minus_conj_transpose_imag {σ : valuation_ring_structure g} (hσ : σᵀ = σ) :
    σ - σᴴ = (2 * I) • (σ.map im).map ofReal := by
  ext i k
  have hik : σ k i = σ i k := by simpa using congrFun (congrFun hσ i) k
  apply Complex.ext
  · simp [conjTranspose_apply, hik]
  · simp [conjTranspose_apply, hik]
    ring

private lemma denominator_nonsingularity_and_factorization (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    (den γ.1 τ).det ≠ 0 ∧ H_det_one γ.1 τ ∈ symm_implies g ∧
      gamma_matrix_over_ring ℂ γ * fromRows τ (1 : valuation_ring_structure g) = fromRows (H_det_one γ.1 τ) (1 : valuation_ring_structure g) * den γ.1 τ := by
  obtain ⟨hCA, hAD, h_intro_var2⟩ := block_symmetry_relations γ
  have hDA : (gamma_matrix_over_ring ℂ γ).toBlocks₂₂ᵀ * (gamma_matrix_over_ring ℂ γ).toBlocks₁₁ -
      (gamma_matrix_over_ring ℂ γ).toBlocks₁₂ᵀ * (gamma_matrix_over_ring ℂ γ).toBlocks₂₁ = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have finrank_eq_3 : ∀ i k, star (gamma_matrix_over_ring ℂ γ i k) = gamma_matrix_over_ring ℂ γ i k := fun i k => by simp [gamma_matrix_over_ring]
  have ha := hermitian_eq_transpose_for_real (gamma_matrix_over_ring ℂ γ).toBlocks₁₁ fun i k => finrank_eq_3 _ _
  have hb := hermitian_eq_transpose_for_real (gamma_matrix_over_ring ℂ γ).toBlocks₁₂ fun i k => finrank_eq_3 _ _
  have hc := hermitian_eq_transpose_for_real (gamma_matrix_over_ring ℂ γ).toBlocks₂₁ fun i k => finrank_eq_3 _ _
  have hd := hermitian_eq_transpose_for_real (gamma_matrix_over_ring ℂ γ).toBlocks₂₂ fun i k => finrank_eq_3 _ _
  set a := (gamma_matrix_over_ring ℂ γ).toBlocks₁₁
  set b := (gamma_matrix_over_ring ℂ γ).toBlocks₁₂
  set c := (gamma_matrix_over_ring ℂ γ).toBlocks₂₁
  set d := (gamma_matrix_over_ring ℂ γ).toBlocks₂₂
  have hj : den γ.1 τ = c * τ + d := rfl
  have hact : H_det_one γ.1 τ = (a * τ + b) * (den γ.1 τ)⁻¹ := rfl
  set X := a * τ + b with hX
  set j := den γ.1 τ
  have reindexed_eq_t : τᵀ = τ := hτ.1
  have hY : (τ.map im).PosDef := hτ.2
  have weighted_finsupp_sum_def : jᵀ * X = Xᵀ * j := by
    have e : jᵀ * X - Xᵀ * j = τ * (cᵀ * a - aᵀ * c) * τ + τ * (cᵀ * b - aᵀ * d) +
        (dᵀ * a - bᵀ * c) * τ + (dᵀ * b - bᵀ * d) := by
      rw [hj, hX]
      simp only [transpose_add, transpose_mul, reindexed_eq_t]
      noncomm_ring
    rw [hCA, sub_self, ← neg_sub (aᵀ * d), hAD, hDA, h_intro_var2, sub_self] at e
    simpa [sub_eq_zero] using e
  have E2 : jᴴ * X - Xᴴ * j = (2 * I) • (τ.map im).map ofReal := by
    have e : jᴴ * X - Xᴴ * j = τᴴ * (cᵀ * a - aᵀ * c) * τ + τᴴ * (cᵀ * b - aᵀ * d) +
        (dᵀ * a - bᵀ * c) * τ + (dᵀ * b - bᵀ * d) := by
      rw [hj, hX]
      simp only [conjTranspose_add, conjTranspose_mul, ha, hb, hc, hd]
      noncomm_ring
    rw [hCA, sub_self, ← neg_sub (aᵀ * d), hAD, hDA, h_intro_var2, sub_self] at e
    rw [e, ← symmetric_minus_conj_transpose_imag reindexed_eq_t]
    noncomm_ring
  have hinj : ∀ w, j *ᵥ w = 0 → w = 0 := by
    intro w hw
    by_contra kernel_nonzero
    have hpos := posdef_implies_positive_complex_form hY kernel_nonzero
    have h0 : star w ⬝ᵥ ((jᴴ * X - Xᴴ * j) *ᵥ w) = 0 := by
      rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, hw, mulVec_zero,
        dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, hw, star_zero, zero_dotProduct]
    rw [E2, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · simp at h
    · rw [h] at hpos
      simp at hpos
  have det_bound_divisibility : j.det ≠ 0 := by
    intro h
    obtain ⟨v, ratio_le_sum_cross, cons_le_sum_pairs⟩ := exists_mulVec_eq_zero_iff.mpr h
    exact ratio_le_sum_cross (hinj v cons_le_sum_pairs)
  have hu : IsUnit j.det := isUnit_iff_ne_zero.mpr det_bound_divisibility
  have j_not_in_k : j * j⁻¹ = 1 := mul_nonsing_inv j hu
  have hKj : j⁻¹ * j = 1 := nonsing_inv_mul j hu
  have hsym : (X * j⁻¹)ᵀ = X * j⁻¹ := by
    calc (X * j⁻¹)ᵀ = (j⁻¹)ᵀ * (Xᵀ * j) * j⁻¹ := by
          rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, j_not_in_k, mul_one]
      _ = (j * j⁻¹)ᵀ * X * j⁻¹ := by
          rw [← weighted_finsupp_sum_def, transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = X * j⁻¹ := by rw [j_not_in_k, transpose_one, one_mul]
  have e1 : (j⁻¹)ᴴ * (jᴴ * X) * j⁻¹ = X * j⁻¹ := by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, j_not_in_k, conjTranspose_one, one_mul]
  have e2 : (j⁻¹)ᴴ * (Xᴴ * j) * j⁻¹ = (X * j⁻¹)ᴴ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, j_not_in_k, mul_one, conjTranspose_mul]
  have morphism_evaluation_at_points : ((X * j⁻¹).map im).map ofReal = (j⁻¹)ᴴ * (τ.map im).map ofReal * j⁻¹ := by
    have h2 : (2 * I : ℂ) ≠ 0 := by simp
    apply smul_right_injective _ h2
    simp only
    rw [← symmetric_minus_conj_transpose_imag hsym, ← e2, ← e1, ← Matrix.sub_mul, ← Matrix.mul_sub, E2,
      Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨det_bound_divisibility, ⟨?_, ?_⟩, ?_⟩
  · rw [hact]
    exact hsym
  · rw [hact]
    refine positive_form_implies_posdef (by rw [← transpose_map, hsym]) fun w hw => ?_
    have h_kw_nonneg : j⁻¹ *ᵥ w ≠ 0 := by
      intro h0
      apply hw
      rw [← one_mulVec w, ← j_not_in_k, ← mulVec_mulVec, h0, mulVec_zero]
    rw [morphism_evaluation_at_points, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    exact posdef_implies_positive_complex_form hY h_kw_nonneg
  · rw [hact, fromRows_mul, Matrix.mul_assoc, hKj, mul_one, one_mul]
    exact scalar_mul_fromRows_identity γ.1 τ

private lemma action_mul (γ γ' : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    H_det_one (γ' * γ).1 τ = H_det_one γ'.1 (H_det_one γ.1 τ) := by
  obtain ⟨moller_column_decomposition, hs1, he1⟩ := denominator_nonsingularity_and_factorization γ hτ
  obtain ⟨modular_difference_expression_derivative, -, e2_intertwining⟩ := denominator_nonsingularity_and_factorization γ' hs1
  have hmul : gamma_matrix_over_ring ℂ (γ' * γ) = gamma_matrix_over_ring ℂ γ' * gamma_matrix_over_ring ℂ γ :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  have key : gamma_matrix_over_ring ℂ (γ' * γ) * fromRows τ (1 : valuation_ring_structure g) =
      fromRows (H_det_one γ'.1 (H_det_one γ.1 τ) * (den γ'.1 (H_det_one γ.1 τ) * den γ.1 τ))
        (den γ'.1 (H_det_one γ.1 τ) * den γ.1 τ) := by
    rw [hmul, Matrix.mul_assoc, he1, ← Matrix.mul_assoc, e2_intertwining, Matrix.mul_assoc, fromRows_mul,
      one_mul]
  obtain ⟨hN, hD⟩ := fromRows_inj ((scalar_mul_fromRows_identity (γ' * γ).1 τ).symm.trans key)
  have hu : IsUnit (den γ'.1 (H_det_one γ.1 τ) * den γ.1 τ).det := by
    rw [det_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero modular_difference_expression_derivative moller_column_decomposition)
  rw [H_det_one, hN, hD, Matrix.mul_assoc, mul_nonsing_inv _ hu, mul_one]

theorem j_hecke_relation_j_invariant_3 : s_unit_equation_bound := by
  intro g
  have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : ∀ τ ∈ symm_implies g, sym (main_result_3_2 τ) = τ := fun τ hτ => by
    ext i k
    simp only [sym, main_result_3_2, of_apply]
    split_ifs with h
    · rfl
    · exact hτ.1.apply i k
  have hcs : ∀ v : upper_triangle_function g, main_result_3_2 (sym v) = v ∧ (sym v).IsSymm := fun v => by
    refine ⟨funext fun p => by simp [main_result_3_2, sym, p.2], IsSymm.ext fun i k => ?_⟩
    simp only [sym, of_apply]
    split_ifs with h1 h2 h2
    · obtain rfl := le_antisymm h2 h1
      rfl
    · rfl
    · rfl
    · exact absurd (le_total i k) (by tauto)
  refine ⟨aeval_homogeneous_scalar_mul_polynomial_kernel_quotient, hcs, fun v _ => ?_, fun γ v ratio_le_sum_cross => ?_⟩
  · have h1 : H_det_one (1 : multiplicative_submultiplicative g).1 (sym v) = sym v := by
      have h1 : (1 : real_matrix g ℂ) = fromBlocks 1 0 0 1 := fromBlocks_one.symm
      simp only [H_det_one, den, OneMemClass.coe_one, Matrix.map_one Int.cast Int.cast_zero Int.cast_one]
      rw [h1]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂, one_mul, add_zero, zero_mul, zero_add, inv_one, mul_one]
    rw [extend_action, h1, (hcs v).1]
  · have hτ : sym v ∈ symm_implies g := ratio_le_sum_cross
    obtain ⟨hd, hs, he⟩ := denominator_nonsingularity_and_factorization γ hτ
    have hsa : sym (extend_action γ v) = H_det_one γ.1 (sym v) := aeval_homogeneous_scalar_mul_polynomial_kernel_quotient _ hs
    refine ⟨hd, ?_, ?_, fun γ' => ?_⟩
    · show sym (extend_action γ v) ∈ symm_implies g
      rw [hsa]
      exact hs
    · rw [hsa]
      exact he
    · show main_result_3_2 (H_det_one (γ' * γ).1 (sym v)) = main_result_3_2 (H_det_one γ'.1 (sym (extend_action γ v)))
      rw [hsa, action_mul γ γ' hτ]

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
