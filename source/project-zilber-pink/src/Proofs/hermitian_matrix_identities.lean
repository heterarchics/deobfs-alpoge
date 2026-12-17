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

private lemma positive_form_implies_posdef {n : Type} [Fintype n] {Z : Matrix n n ℝ} (one_point_weighted_sum_probabilistic_independence_bounds : Zᵀ = Z)
    (h : ∀ w : n → ℂ, w ≠ 0 → 0 < (star w ⬝ᵥ (Z.map ofReal *ᵥ w)).re) : Z.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, one_point_weighted_sum_probabilistic_independence_bounds]
  · have hw : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0
      apply hx
      funext i
      simpa using congrFun h0 i
    have := h _ hw
    rw [real_part_of_complex_quadratic_form] at this
    simpa using this

private lemma scalar_mul_fromRows_identity (γ : matrix_over g ℤ) (τ : triplet_structure g) :
    γ.map (Int.cast : ℤ → ℂ) * fromRows τ (1 : triplet_structure g) =
      fromRows ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂)
        (den γ τ) := by
  conv_lhs => rw [← fromBlocks_toBlocks (γ.map (Int.cast : ℤ → ℂ))]
  rw [fromBlocks_mul_fromRows, mul_one, mul_one, den]

private lemma block_symmetry_relations (γ : multiplicative_submultiplicative g) :
    (coord_is_special ℂ γ).toBlocks₂₁ᵀ * (coord_is_special ℂ γ).toBlocks₁₁ = (coord_is_special ℂ γ).toBlocks₁₁ᵀ * (coord_is_special ℂ γ).toBlocks₂₁ ∧
    (coord_is_special ℂ γ).toBlocks₁₁ᵀ * (coord_is_special ℂ γ).toBlocks₂₂ - (coord_is_special ℂ γ).toBlocks₂₁ᵀ * (coord_is_special ℂ γ).toBlocks₁₂ = 1 ∧
    (coord_is_special ℂ γ).toBlocks₂₂ᵀ * (coord_is_special ℂ γ).toBlocks₁₂ = (coord_is_special ℂ γ).toBlocks₁₂ᵀ * (coord_is_special ℂ γ).toBlocks₂₂ := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.mp γ.2)
  simp only [Matrix.map_mul, transpose_map] at h
  have left_kernel_of_one_minus_eps : (J (Fin g) ℤ).map (Int.castRingHom ℂ) = fromBlocks 0 (-1) 1 0 := by
    simp only [J, fromBlocks_map]
    congr 1 <;> ext i j <;> simp [one_apply, apply_ite]
  have hM : γ.1.map (Int.castRingHom ℂ) = fromBlocks (coord_is_special ℂ γ).toBlocks₁₁ (coord_is_special ℂ γ).toBlocks₁₂
      (coord_is_special ℂ γ).toBlocks₂₁ (coord_is_special ℂ γ).toBlocks₂₂ := (fromBlocks_toBlocks _).symm
  rw [left_kernel_of_one_minus_eps, hM, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj] at h
  obtain ⟨h1, h2, -, h4⟩ := h
  simp only [mul_zero, mul_one, zero_add, add_zero, mul_neg, neg_mul, ← sub_eq_add_neg] at h1 h2 h4
  exact ⟨sub_eq_zero.mp h1, by rw [← neg_sub, h2, neg_neg], sub_eq_zero.mp h4⟩

private lemma hermitian_eq_transpose_for_real {m n : Type} (N : Matrix m n ℂ) (h : ∀ i k, star (N i k) = N i k) :
    Nᴴ = Nᵀ := by
  ext i k
  simp [conjTranspose_apply, h]

private lemma skew_hermitian_decomposition {σ : triplet_structure g} (hσ : σᵀ = σ) :
    σ - σᴴ = (2 * I) • (σ.map im).map ofReal := by
  ext i k
  have hik : σ k i = σ i k := by simpa using congrFun (congrFun hσ i) k
  apply Complex.ext
  · simp [conjTranspose_apply, hik]
  · simp [conjTranspose_apply, hik]
    ring

private lemma denominator_nonsingularity_and_factorization (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    (den γ.1 τ).det ≠ 0 ∧ multiplicative_action_instance γ.1 τ ∈ symm_implies g ∧
      coord_is_special ℂ γ * fromRows τ (1 : triplet_structure g) = fromRows (multiplicative_action_instance γ.1 τ) (1 : triplet_structure g) * den γ.1 τ := by
  obtain ⟨hCA, hAD, h_intro_var2⟩ := block_symmetry_relations γ
  have hDA : (coord_is_special ℂ γ).toBlocks₂₂ᵀ * (coord_is_special ℂ γ).toBlocks₁₁ -
      (coord_is_special ℂ γ).toBlocks₁₂ᵀ * (coord_is_special ℂ γ).toBlocks₂₁ = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have finrank_eq_3 : ∀ i k, star (coord_is_special ℂ γ i k) = coord_is_special ℂ γ i k := fun i k => by simp [coord_is_special]
  have ha := hermitian_eq_transpose_for_real (coord_is_special ℂ γ).toBlocks₁₁ fun i k => finrank_eq_3 _ _
  have hb := hermitian_eq_transpose_for_real (coord_is_special ℂ γ).toBlocks₁₂ fun i k => finrank_eq_3 _ _
  have hc := hermitian_eq_transpose_for_real (coord_is_special ℂ γ).toBlocks₂₁ fun i k => finrank_eq_3 _ _
  have hd := hermitian_eq_transpose_for_real (coord_is_special ℂ γ).toBlocks₂₂ fun i k => finrank_eq_3 _ _
  set a := (coord_is_special ℂ γ).toBlocks₁₁
  set b := (coord_is_special ℂ γ).toBlocks₁₂
  set c := (coord_is_special ℂ γ).toBlocks₂₁
  set d := (coord_is_special ℂ γ).toBlocks₂₂
  have hj : den γ.1 τ = c * τ + d := rfl
  have hact : multiplicative_action_instance γ.1 τ = (a * τ + b) * (den γ.1 τ)⁻¹ := rfl
  set X := a * τ + b with hX
  set j := den γ.1 τ
  have reindexed_eq_t : τᵀ = τ := hτ.1
  have hY : (τ.map im).PosDef := hτ.2
  have A_succ2_E1 : jᵀ * X = Xᵀ * j := by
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
    rw [e, ← skew_hermitian_decomposition reindexed_eq_t]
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
  have differentiability_of_matrix_determinant : j.det ≠ 0 := by
    intro h
    obtain ⟨v, boolean_component_weight, cons_le_sum_pairs⟩ := exists_mulVec_eq_zero_iff.mpr h
    exact boolean_component_weight (hinj v cons_le_sum_pairs)
  have hu : IsUnit j.det := isUnit_iff_ne_zero.mpr differentiability_of_matrix_determinant
  have j_not_in_k : j * j⁻¹ = 1 := mul_nonsing_inv j hu
  have hKj : j⁻¹ * j = 1 := nonsing_inv_mul j hu
  have hsym : (X * j⁻¹)ᵀ = X * j⁻¹ := by
    calc (X * j⁻¹)ᵀ = (j⁻¹)ᵀ * (Xᵀ * j) * j⁻¹ := by
          rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, j_not_in_k, mul_one]
      _ = (j * j⁻¹)ᵀ * X * j⁻¹ := by
          rw [← A_succ2_E1, transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = X * j⁻¹ := by rw [j_not_in_k, transpose_one, one_mul]
  have e1 : (j⁻¹)ᴴ * (jᴴ * X) * j⁻¹ = X * j⁻¹ := by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, j_not_in_k, conjTranspose_one, one_mul]
  have e2 : (j⁻¹)ᴴ * (Xᴴ * j) * j⁻¹ = (X * j⁻¹)ᴴ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, j_not_in_k, mul_one, conjTranspose_mul]
  have one_point_weighted_sum_probabilistic_independence_bounds : ((X * j⁻¹).map im).map ofReal = (j⁻¹)ᴴ * (τ.map im).map ofReal * j⁻¹ := by
    have h2 : (2 * I : ℂ) ≠ 0 := by simp
    apply smul_right_injective _ h2
    simp only
    rw [← skew_hermitian_decomposition hsym, ← e2, ← e1, ← Matrix.sub_mul, ← Matrix.mul_sub, E2,
      Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨differentiability_of_matrix_determinant, ⟨?_, ?_⟩, ?_⟩
  · rw [hact]
    exact hsym
  · rw [hact]
    refine positive_form_implies_posdef (by rw [← transpose_map, hsym]) fun w hw => ?_
    have h_kw_nonneg : j⁻¹ *ᵥ w ≠ 0 := by
      intro h0
      apply hw
      rw [← one_mulVec w, ← j_not_in_k, ← mulVec_mulVec, h0, mulVec_zero]
    rw [one_point_weighted_sum_probabilistic_independence_bounds, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    exact posdef_implies_positive_complex_form hY h_kw_nonneg
  · rw [hact, fromRows_mul, Matrix.mul_assoc, hKj, mul_one, one_mul]
    exact scalar_mul_fromRows_identity γ.1 τ

private lemma action_composition_group_action_height_bounds_2 (γ γ' : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance (γ' * γ).1 τ = multiplicative_action_instance γ'.1 (multiplicative_action_instance γ.1 τ) := by
  obtain ⟨moller_column_decomposition, hs1, he1⟩ := denominator_nonsingularity_and_factorization γ hτ
  obtain ⟨modular_difference_expression_derivative, -, e2_intertwining⟩ := denominator_nonsingularity_and_factorization γ' hs1
  have hmul : coord_is_special ℂ (γ' * γ) = coord_is_special ℂ γ' * coord_is_special ℂ γ :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  have key : coord_is_special ℂ (γ' * γ) * fromRows τ (1 : triplet_structure g) =
      fromRows (multiplicative_action_instance γ'.1 (multiplicative_action_instance γ.1 τ) * (den γ'.1 (multiplicative_action_instance γ.1 τ) * den γ.1 τ))
        (den γ'.1 (multiplicative_action_instance γ.1 τ) * den γ.1 τ) := by
    rw [hmul, Matrix.mul_assoc, he1, ← Matrix.mul_assoc, e2_intertwining, Matrix.mul_assoc, fromRows_mul,
      one_mul]
  obtain ⟨hN, hD⟩ := fromRows_inj ((scalar_mul_fromRows_identity (γ' * γ).1 τ).symm.trans key)
  have hu : IsUnit (den γ'.1 (multiplicative_action_instance γ.1 τ) * den γ.1 τ).det := by
    rw [det_mul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero modular_difference_expression_derivative moller_column_decomposition)
  rw [multiplicative_action_instance, hN, hD, Matrix.mul_assoc, mul_nonsing_inv _ hu, mul_one]

theorem j_hecke_relation_j_invariant_3 : s_unit_equation_bound := by
  intro g
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ τ ∈ symm_implies g, sym (restrict_upper τ) = τ := fun τ hτ => by
    ext i k
    simp only [sym, restrict_upper, of_apply]
    split_ifs with h
    · rfl
    · exact hτ.1.apply i k
  have hcs : ∀ v : upper_triangle_function g, restrict_upper (sym v) = v ∧ (sym v).IsSymm := fun v => by
    refine ⟨funext fun p => by simp [restrict_upper, sym, p.2], IsSymm.ext fun i k => ?_⟩
    simp only [sym, of_apply]
    split_ifs with h1 h2 h2
    · obtain rfl := le_antisymm h2 h1
      rfl
    · rfl
    · rfl
    · exact absurd (le_total i k) (by tauto)
  refine ⟨eval2_homogeneous_scaling_compatible_embedding_lifting, hcs, fun v _ => ?_, fun γ v boolean_component_weight => ?_⟩
  · have h1 : multiplicative_action_instance (1 : multiplicative_submultiplicative g).1 (sym v) = sym v := by
      have h1 : (1 : matrix_over g ℂ) = fromBlocks 1 0 0 1 := fromBlocks_one.symm
      simp only [multiplicative_action_instance, den, OneMemClass.coe_one, Matrix.map_one Int.cast Int.cast_zero Int.cast_one]
      rw [h1]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂, one_mul, add_zero, zero_mul, zero_add, inv_one, mul_one]
    rw [extend_action, h1, (hcs v).1]
  · have hτ : sym v ∈ symm_implies g := boolean_component_weight
    obtain ⟨hd, hs, he⟩ := denominator_nonsingularity_and_factorization γ hτ
    have hsa : sym (extend_action γ v) = multiplicative_action_instance γ.1 (sym v) := eval2_homogeneous_scaling_compatible_embedding_lifting _ hs
    refine ⟨hd, ?_, ?_, fun γ' => ?_⟩
    · show sym (extend_action γ v) ∈ symm_implies g
      rw [hsa]
      exact hs
    · rw [hsa]
      exact he
    · show restrict_upper (multiplicative_action_instance (γ' * γ).1 (sym v)) = restrict_upper (multiplicative_action_instance γ'.1 (sym (extend_action γ v)))
      rw [hsa, action_composition_group_action_height_bounds_2 γ γ' hτ]

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
