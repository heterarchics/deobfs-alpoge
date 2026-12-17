import Mathlib
import Proofs.period_matrix_transforms
import Proofs.tau_matrix_decomposition
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex
open scoped ComplexOrder

variable {g : ℕ}

private def index_zero_index_type_constructors_3 (a : real_matrix g ℂ) (τ : valuation_ring_structure g) : valuation_ring_structure g := a.toBlocks₁₁ * τ + a.toBlocks₁₂

private def index_one_index_type_constructors_3 (a : real_matrix g ℂ) (τ : valuation_ring_structure g) : valuation_ring_structure g := a.toBlocks₂₁ * τ + a.toBlocks₂₂

private def is_real_symplectic (a : real_matrix g ℂ) : Prop :=
  a ∈ symplecticGroup (Fin g) ℂ ∧ a.map (starRingEnd ℂ) = a

private theorem symplectic_form_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

private theorem symplectic_group_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {a : real_matrix g R} (h : a ∈ symplecticGroup (Fin g) R) : a.map f ∈ symplecticGroup (Fin g) S := by
  rw [SymplecticGroup.mem_iff] at h ⊢
  have := congrArg (fun M => M.map f) h
  simpa [Matrix.map_mul, transpose_map, symplectic_form_map] using this

private theorem rational_symplectic_maps_to_real_symplectic {α : real_matrix g ℚ} (h : α ∈ symplecticGroup (Fin g) ℚ) :
    is_real_symplectic (α.map (Rat.cast : ℚ → ℂ)) := by
  refine ⟨symplectic_group_map (Rat.castHom ℂ) h, ?_⟩
  ext i j
  simp

private theorem integral_symplectic_maps_to_real_symplectic (γ : multiplicative_submultiplicative g) : is_real_symplectic (γ.1.map (Int.cast : ℤ → ℂ)) := by
  refine ⟨symplectic_group_map (Int.castRingHom ℂ) γ.2, ?_⟩
  ext i j
  simp

private theorem symplectic_block_relations_matrix_quadratic_form_bounds {R : Type} [CommRing R] {a : real_matrix g R}
    (h : a ∈ symplecticGroup (Fin g) R) :
    a.toBlocks₂₁ᵀ * a.toBlocks₁₁ - a.toBlocks₁₁ᵀ * a.toBlocks₂₁ = 0 ∧
    a.toBlocks₂₁ᵀ * a.toBlocks₁₂ - a.toBlocks₁₁ᵀ * a.toBlocks₂₂ = -1 ∧
    a.toBlocks₂₂ᵀ * a.toBlocks₁₁ - a.toBlocks₁₂ᵀ * a.toBlocks₂₁ = 1 ∧
    a.toBlocks₂₂ᵀ * a.toBlocks₁₂ - a.toBlocks₁₂ᵀ * a.toBlocks₂₂ = 0 := by
  rw [SymplecticGroup.mem_iff'] at h
  rw [← fromBlocks_toBlocks a] at h
  simp only [fromBlocks_transpose, J, fromBlocks_multiply, fromBlocks_inj] at h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero, neg_mul,
    ← sub_eq_add_neg] at h
  exact h

private theorem mobius_cross_product_identity {A B C D τ X : valuation_ring_structure g} (h₁ : Cᵀ * A - Aᵀ * C = 0)
    (h₂ : Cᵀ * B - Aᵀ * D = -1) (h₃ : Dᵀ * A - Bᵀ * C = 1) (h₄ : Dᵀ * B - Bᵀ * D = 0) :
    (X * Cᵀ + Dᵀ) * (A * τ + B) - (X * Aᵀ + Bᵀ) * (C * τ + D) = τ - X := by
  have e : (X * Cᵀ + Dᵀ) * (A * τ + B) - (X * Aᵀ + Bᵀ) * (C * τ + D) =
      X * (Cᵀ * A - Aᵀ * C) * τ + X * (Cᵀ * B - Aᵀ * D) + (Dᵀ * A - Bᵀ * C) * τ +
        (Dᵀ * B - Bᵀ * D) := by noncomm_ring
  rw [e, h₁, h₂, h₃, h₄]
  noncomm_ring

private theorem mobius_blocks_commute {a : real_matrix g ℂ} (ha : a ∈ symplecticGroup (Fin g) ℂ) {τ : valuation_ring_structure g}
    (hτ : τ.IsSymm) : (index_one_index_type_constructors_3 a τ)ᵀ * index_zero_index_type_constructors_3 a τ = (index_zero_index_type_constructors_3 a τ)ᵀ * index_one_index_type_constructors_3 a τ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := symplectic_block_relations_matrix_quadratic_form_bounds ha
  have e := mobius_cross_product_identity (X := τ) (τ := τ) h₁ h₂ h₃ h₄
  rw [sub_self, sub_eq_zero] at e
  have hT : τᵀ = τ := hτ
  simp only [index_one_index_type_constructors_3, index_zero_index_type_constructors_3, transpose_add, transpose_mul, hT]
  exact e

private theorem conjugate_matrix_equals_transpose {m n : Type} {M : Matrix m n ℂ}
    (h : M.map (starRingEnd ℂ) = M) : Mᴴ = Mᵀ := by
  ext i j
  simpa using congrFun (congrFun h j) i

private theorem hermitian_mobius_commutator {a : real_matrix g ℂ} (ha : is_real_symplectic a) (τ : valuation_ring_structure g) :
    (index_one_index_type_constructors_3 a τ)ᴴ * index_zero_index_type_constructors_3 a τ - (index_zero_index_type_constructors_3 a τ)ᴴ * index_one_index_type_constructors_3 a τ = τ - τᴴ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := symplectic_block_relations_matrix_quadratic_form_bounds ha.1
  have hb : ∀ M : valuation_ring_structure g, (M = a.toBlocks₁₁ ∨ M = a.toBlocks₁₂ ∨ M = a.toBlocks₂₁ ∨
      M = a.toBlocks₂₂) → Mᴴ = Mᵀ := by
    intro M hM
    apply conjugate_matrix_equals_transpose
    rcases hM with rfl | rfl | rfl | rfl <;> (conv_rhs => rw [← ha.2]) <;> rfl
  simp only [index_one_index_type_constructors_3, index_zero_index_type_constructors_3, conjTranspose_add, conjTranspose_mul, hb _ (Or.inl rfl),
    hb _ (Or.inr (Or.inl rfl)), hb _ (Or.inr (Or.inr (Or.inl rfl))),
    hb _ (Or.inr (Or.inr (Or.inr rfl)))]
  exact mobius_cross_product_identity h₁ h₂ h₃ h₄

private theorem symmetric_minus_conj_transpose_imag {τ : valuation_ring_structure g} (hτ : τ.IsSymm) :
    τ - τᴴ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  have e : τ j i = τ i j := by simpa using congrFun (congrFun hτ i) j
  simp [conjTranspose_apply, e, Complex.ext_iff]
  ring

private theorem real_quadratic_form_embedding (Y : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) :
    star (fun i => (x i : ℂ)) ⬝ᵥ (Y.map ofReal *ᵥ fun i => (x i : ℂ)) =
      ((x ⬝ᵥ (Y *ᵥ x) : ℝ) : ℂ) := by
  simp [dotProduct, mulVec]

private theorem hermitian_real_matrix_quadratic_decomposition (Y : Matrix (Fin g) (Fin g) ℝ) (hY : Y.IsHermitian)
    (v : Fin g → ℂ) : star v ⬝ᵥ (Y.map ofReal *ᵥ v) =
      (((fun i => (v i).re) ⬝ᵥ (Y *ᵥ fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ (Y *ᵥ fun i => (v i).im) : ℝ) : ℂ) := by
  have hs : ∀ i j, Y i j = Y j i := fun i j => by simpa using congrFun (congrFun hY j) i
  apply Complex.ext
  · simp [dotProduct, mulVec, Finset.mul_sum, Finset.sum_add_distrib]
  · simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, map_apply, mul_im, mul_re,
      conj_re, conj_im, ofReal_re, ofReal_im, RCLike.star_def, Complex.im_sum]
    simp only [Finset.sum_add_distrib, zero_mul, sub_zero, add_zero, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm (f := fun x y => (v x).im * (Y x y * (v y).re)), add_neg_eq_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs]
    ring

private theorem posdef_complex_to_real {Y : Matrix (Fin g) (Fin g) ℝ} (h : (Y.map ofReal).PosDef) :
    Y.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    have := congrFun (congrFun h.1 i) j
    simpa [conjTranspose_apply] using this
  · have hx' : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0; apply hx; ext i; simpa using congrFun h0 i
    have := h.dotProduct_mulVec_pos hx'
    rw [real_quadratic_form_embedding] at this
    simpa using (Complex.zero_lt_real.mp this)

private theorem posdef_real_to_complex {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y.PosDef) :
    (Y.map ofReal).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (h.1.map _ fun r => by simp) fun v ratio_le_sum_cross => ?_
  rw [hermitian_real_matrix_quadratic_decomposition Y h.1 v]
  have nonneg : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ (Y *ᵥ x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · simpa using (h.dotProduct_mulVec_pos hx).le
  apply Complex.zero_lt_real.mpr
  by_cases ha : (fun i => (v i).re) = 0
  · have hb : (fun i => (v i).im) ≠ 0 := by
      intro hb; apply ratio_le_sum_cross; funext i
      exact Complex.ext (by simpa using congrFun ha i) (by simpa using congrFun hb i)
    have := h.dotProduct_mulVec_pos hb
    simp only [star_trivial] at this
    linarith [nonneg fun i => (v i).re]
  · have := h.dotProduct_mulVec_pos ha
    simp only [star_trivial] at this
    linarith [nonneg fun i => (v i).im]

private theorem det_nonzero_for_valid_tau {a : real_matrix g ℂ} (ha : is_real_symplectic a) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    (index_one_index_type_constructors_3 a τ).det ≠ 0 := by
  intro h0
  obtain ⟨v, ratio_le_sum_cross, h_eval_property⟩ := exists_mulVec_eq_zero_iff.mpr h0
  have hpos := (posdef_real_to_complex hτ.2).dotProduct_mulVec_pos ratio_le_sum_cross
  have e := hermitian_mobius_commutator ha τ
  rw [symmetric_minus_conj_transpose_imag hτ.1] at e
  have h : star v ⬝ᵥ (((index_one_index_type_constructors_3 a τ)ᴴ * index_zero_index_type_constructors_3 a τ - (index_zero_index_type_constructors_3 a τ)ᴴ * index_one_index_type_constructors_3 a τ) *ᵥ v) = 0 := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h_eval_property, mulVec_zero, sub_zero,
      dotProduct_mulVec, ← star_mulVec, h_eval_property, star_zero, zero_dotProduct]
  rw [e, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h
  rcases h with h | h
  · simp [Complex.ext_iff] at h
  · exact hpos.ne' h

private theorem ratio_in_matrix_quadratic_form_bounds {a : real_matrix g ℂ} (ha : is_real_symplectic a) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) :
    index_zero_index_type_constructors_3 a τ * (index_one_index_type_constructors_3 a τ)⁻¹ ∈ symm_implies g := by
  set P := index_zero_index_type_constructors_3 a τ with hP
  set M := index_one_index_type_constructors_3 a τ with hM
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_nonzero_for_valid_tau ha hτ)
  have m_le_m_sq : M * M⁻¹ = 1 := mul_nonsing_inv M hu
  have hsym : (P * M⁻¹).IsSymm := by
    have e := mobius_blocks_commute ha.1 hτ.1
    show (P * M⁻¹)ᵀ = P * M⁻¹
    calc (P * M⁻¹)ᵀ = (M⁻¹)ᵀ * (Pᵀ * M) * M⁻¹ := by
          rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, m_le_m_sq, mul_one]
      _ = (M⁻¹)ᵀ * (Mᵀ * P) * M⁻¹ := by rw [e]
      _ = (M * M⁻¹)ᵀ * P * M⁻¹ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = P * M⁻¹ := by rw [m_le_m_sq, transpose_one, Matrix.one_mul]
  refine ⟨hsym, posdef_complex_to_real ?_⟩
  have hIm : ((P * M⁻¹).map im).map ofReal = (M⁻¹)ᴴ * (τ.map im).map ofReal * M⁻¹ := by
    have h2 : (2 * I : ℂ) ≠ 0 := by simp
    apply smul_right_injective _ h2
    simp only
    have hMM' : (M⁻¹)ᴴ * Mᴴ = 1 := by rw [← conjTranspose_mul, m_le_m_sq, conjTranspose_one]
    rw [← symmetric_minus_conj_transpose_imag hsym, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← symmetric_minus_conj_transpose_imag hτ.1, ← hermitian_mobius_commutator ha τ, conjTranspose_mul,
      Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hMM', Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [← hP, ← hM, m_le_m_sq, Matrix.mul_one]
  rw [hIm]
  exact (posdef_real_to_complex hτ.2).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_nonsing_inv_det _ hu)))

private theorem block_matrix_multiplication (b a : real_matrix g ℂ) :
    (b * a).toBlocks₁₁ = b.toBlocks₁₁ * a.toBlocks₁₁ + b.toBlocks₁₂ * a.toBlocks₂₁ ∧
    (b * a).toBlocks₁₂ = b.toBlocks₁₁ * a.toBlocks₁₂ + b.toBlocks₁₂ * a.toBlocks₂₂ ∧
    (b * a).toBlocks₂₁ = b.toBlocks₂₁ * a.toBlocks₁₁ + b.toBlocks₂₂ * a.toBlocks₂₁ ∧
    (b * a).toBlocks₂₂ = b.toBlocks₂₁ * a.toBlocks₁₂ + b.toBlocks₂₂ * a.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, mul_apply, Fintype.sum_sum_type]

private theorem cocycle_composition_rule (b a : real_matrix g ℂ) (τ : valuation_ring_structure g) (hu : IsUnit (index_one_index_type_constructors_3 a τ).det) :
    index_zero_index_type_constructors_3 (b * a) τ = index_zero_index_type_constructors_3 b (index_zero_index_type_constructors_3 a τ * (index_one_index_type_constructors_3 a τ)⁻¹) * index_one_index_type_constructors_3 a τ ∧
    index_one_index_type_constructors_3 (b * a) τ = index_one_index_type_constructors_3 b (index_zero_index_type_constructors_3 a τ * (index_one_index_type_constructors_3 a τ)⁻¹) * index_one_index_type_constructors_3 a τ := by
  have h := nonsing_inv_mul (index_one_index_type_constructors_3 a τ) hu
  obtain ⟨h_block_result, e₁₂, h_block_matrix, h_block_result_2⟩ := block_matrix_multiplication b a
  simp only [index_zero_index_type_constructors_3, index_one_index_type_constructors_3] at h ⊢
  rw [h_block_result, e₁₂, h_block_matrix, h_block_result_2]
  constructor <;>
  · simp only [add_mul, Matrix.mul_assoc, h, Matrix.mul_one]
    noncomm_ring

private theorem ratio_cocycle_composition (b a : real_matrix g ℂ) (τ : valuation_ring_structure g) (hu : IsUnit (index_one_index_type_constructors_3 a τ).det) :
    index_zero_index_type_constructors_3 (b * a) τ * (index_one_index_type_constructors_3 (b * a) τ)⁻¹ =
      index_zero_index_type_constructors_3 b (index_zero_index_type_constructors_3 a τ * (index_one_index_type_constructors_3 a τ)⁻¹) * (index_one_index_type_constructors_3 b (index_zero_index_type_constructors_3 a τ * (index_one_index_type_constructors_3 a τ)⁻¹))⁻¹ := by
  obtain ⟨h₁, h₂⟩ := cocycle_composition_rule b a τ hu
  rw [h₁, h₂, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (index_one_index_type_constructors_3 a τ),
    mul_nonsing_inv _ hu, Matrix.one_mul]

private theorem fromRows_ratio_identity (a : real_matrix g ℂ) (τ : valuation_ring_structure g) (hu : IsUnit (index_one_index_type_constructors_3 a τ).det) :
    fromRows (index_zero_index_type_constructors_3 a τ * (index_one_index_type_constructors_3 a τ)⁻¹) (1 : valuation_ring_structure g) = a * fromRows τ (1 : valuation_ring_structure g) * (index_one_index_type_constructors_3 a τ)⁻¹ := by
  have e : a * fromRows τ (1 : valuation_ring_structure g) = fromRows (index_zero_index_type_constructors_3 a τ) (index_one_index_type_constructors_3 a τ) := by
    conv_lhs => rw [← fromBlocks_toBlocks a]
    rw [fromBlocks_mul_fromRows]
    simp [index_zero_index_type_constructors_3, index_one_index_type_constructors_3]
  rw [e, fromRows_mul, mul_nonsing_inv _ hu]

private theorem symplectic_conjugation_invariance (complexification_tensor_lift_2 : inverse_sq_list) {α : real_matrix g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) {τ : valuation_ring_structure g}
    (hτ : τ ∈ symm_implies g) : cast_to_complex (mobius_transform_matrix_quadratic_form_bounds α τ) = toR α * cast_to_complex τ * (toR α)⁻¹ := by
  set a := α.map (Rat.cast : ℚ → ℂ)
  have ha := rational_symplectic_maps_to_real_symplectic hα
  have hu : IsUnit (index_one_index_type_constructors_3 a τ).det := isUnit_iff_ne_zero.mpr (det_nonzero_for_valid_tau ha hτ)
  have hτ' : mobius_transform_matrix_quadratic_form_bounds α τ ∈ symm_implies g := ratio_in_matrix_quadratic_form_bounds ha hτ
  have hR : toR α ∈ symplecticGroup (Fin g) ℝ := symplectic_group_map (Rat.castHom ℝ) hα
  have h_alg_map : (toR α).map ofReal = a := by ext i j; simp [toR, a]
  have hmul : ∀ M N : real_matrix g ℝ, (M * N).map ofReal = M.map ofReal * N.map ofReal :=
    fun M N => Matrix.map_mul (f := ofRealHom)
  have h_inv_map : ((toR α)⁻¹).map ofReal = a⁻¹ := by
    refine (inv_eq_left_inv ?_).symm
    rw [← h_alg_map, ← hmul, nonsing_inv_mul _ (SymplecticGroup.symplectic_det hR)]
    simp
  have h_idempotent_8 : a⁻¹ * a = 1 := nonsing_inv_mul _ (SymplecticGroup.symplectic_det ha.1)
  have hcx : is_eigenvalue_condition τ (cast_to_complex τ) := (((complexification_tensor_lift_2 g).1 τ hτ).2.2.2.2 (cast_to_complex τ)).mpr rfl
  refine ((((complexification_tensor_lift_2 g).1 _ hτ').2.2.2.2 _).mp ?_).symm
  show (toR α * cast_to_complex τ * (toR α)⁻¹).map ofReal * fromRows (mobius_transform_matrix_quadratic_form_bounds α τ) (1 : valuation_ring_structure g) =
    I • fromRows (mobius_transform_matrix_quadratic_form_bounds α τ) (1 : valuation_ring_structure g)
  have height_bound_bilinear : fromRows (mobius_transform_matrix_quadratic_form_bounds α τ) (1 : valuation_ring_structure g) = a * fromRows τ (1 : valuation_ring_structure g) * (index_one_index_type_constructors_3 a τ)⁻¹ :=
    fromRows_ratio_identity a τ hu
  rw [hmul, hmul, h_alg_map, h_inv_map, height_bound_bilinear]
  calc a * (cast_to_complex τ).map ofReal * a⁻¹ * (a * fromRows τ (1 : valuation_ring_structure g) * (index_one_index_type_constructors_3 a τ)⁻¹)
      = a * ((cast_to_complex τ).map ofReal * fromRows τ (1 : valuation_ring_structure g)) * (index_one_index_type_constructors_3 a τ)⁻¹ := by
        rw [show ∀ (X : real_matrix g ℂ) (Ω : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ) (N : valuation_ring_structure g),
            a * X * a⁻¹ * (a * Ω * N) = a * X * (a⁻¹ * a) * Ω * N from
            fun X Ω N => by simp only [Matrix.mul_assoc], h_idempotent_8, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = I • (a * fromRows τ (1 : valuation_ring_structure g) * (index_one_index_type_constructors_3 a τ)⁻¹) := by
        rw [hcx, Matrix.mul_smul, Matrix.smul_mul]

private theorem ratio_continuous_on {a : real_matrix g ℂ} (ha : is_real_symplectic a) :
    ContinuousOn (fun τ => index_zero_index_type_constructors_3 a τ * (index_one_index_type_constructors_3 a τ)⁻¹) (symm_implies g) := by
  intro τ hτ
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ?_)
  · exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt
  · refine ContinuousAt.comp (continuousAt_matrix_inv _ ?_)
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt
    simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (det_nonzero_for_valid_tau ha hτ)

theorem helper_lemma : inductive_hypothesis := by
  intro g
  have matrix_bundle_valuation : ∀ (α : real_matrix g ℚ) (τ : valuation_ring_structure g),
      mobius_transform_matrix_quadratic_form_bounds α τ = index_zero_index_type_constructors_3 (α.map (Rat.cast : ℚ → ℂ)) τ * (index_one_index_type_constructors_3 (α.map (Rat.cast : ℚ → ℂ)) τ)⁻¹ :=
    fun _ _ => rfl
  refine ⟨fun γ τ => ?_, fun γ => ?_, fun τ => ?_, fun α hα => ?_⟩
  · have e : (int_to_rat_matrix γ).map (Rat.cast : ℚ → ℂ) = γ.map (Int.cast : ℤ → ℂ) := by
      ext i j
      simp [int_to_rat_matrix]
    rw [matrix_bundle_valuation, e]
    rfl
  · refine ⟨symplectic_group_map (Int.castRingHom ℚ) γ.2, fun τ hτ => ?_⟩
    have kernel_nonzero : (den γ.1 τ).det ≠ 0 := det_nonzero_for_valid_tau (integral_symplectic_maps_to_real_symplectic γ) hτ
    refine ⟨kernel_nonzero, fun δ => ?_⟩
    have e : ((δ * γ).1).map (Int.cast : ℤ → ℂ) =
        δ.1.map (Int.cast : ℤ → ℂ) * γ.1.map (Int.cast : ℤ → ℂ) :=
      Matrix.map_mul (f := Int.castRingHom ℂ)
    exact (e ▸ (cocycle_composition_rule (δ.1.map (Int.cast : ℤ → ℂ)) (γ.1.map (Int.cast : ℤ → ℂ)) τ
      (isUnit_iff_ne_zero.mpr kernel_nonzero)).2 :)
  · have e₁ : (1 : real_matrix g ℚ).map (Rat.cast : ℚ → ℂ) = fromBlocks 1 0 0 1 := by
      rw [fromBlocks_one]
      simp
    have e₂ : (-1 : real_matrix g ℚ).map (Rat.cast : ℚ → ℂ) = fromBlocks (-1) 0 0 (-1) := by
      ext (i | i) (j | j) <;> simp [one_apply, apply_ite]
    have hneg : (-1 : valuation_ring_structure g)⁻¹ = -1 := inv_eq_left_inv (by simp)
    refine ⟨?_, ?_⟩
    · rw [matrix_bundle_valuation, e₁]
      simp only [index_zero_index_type_constructors_3, index_one_index_type_constructors_3, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
        toBlocks_fromBlocks₂₂, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, inv_one,
        Matrix.mul_one]
    · simp [matrix_bundle_valuation, e₂, index_zero_index_type_constructors_3, index_one_index_type_constructors_3, hneg]
  · have ha := rational_symplectic_maps_to_real_symplectic hα
    refine ⟨ratio_continuous_on ha, fun τ hτ => ⟨ratio_in_matrix_quadratic_form_bounds ha hτ, symplectic_conjugation_invariance period_domain_axiom_holds_matrix_quadratic_form_bounds hα hτ,
      fun β _ => ?_⟩⟩
    have e : (β * α).map (Rat.cast : ℚ → ℂ) = β.map (Rat.cast : ℚ → ℂ) * α.map (Rat.cast : ℚ → ℂ) :=
      Matrix.map_mul (f := Rat.castHom ℂ)
    rw [matrix_bundle_valuation, matrix_bundle_valuation β, matrix_bundle_valuation α, e]
    exact ratio_cocycle_composition _ _ τ (isUnit_iff_ne_zero.mpr (det_nonzero_for_valid_tau ha hτ))

end matrix_quadratic_form_bounds
