import Mathlib
import Proofs.period_matrix_transforms

set_option autoImplicit false
namespace matrix_quadratic_form_bounds

open Matrix Complex
open scoped ComplexOrder

section good_hypothesis

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped MatrixOrder in
private theorem real_matrix_posdef_iff_map {A : Matrix n n ℝ} :
    (A.map ofReal).PosDef ↔ A.PosDef := by
  have h_semiconj_of_real : Function.Semiconj (ofReal : ℝ → ℂ) star star := fun r => by simp
  constructor
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · have h1 := h.isHermitian
      unfold IsHermitian at h1 ⊢
      rw [← conjTranspose_map _ h_semiconj_of_real] at h1
      exact Matrix.map_injective ofReal_injective h1
    · intro x hx
      have hx' : (fun i => (x i : ℂ)) ≠ 0 := fun h0 => hx (funext fun i => by
        simpa using congrFun h0 i)
      have := h.dotProduct_mulVec_pos hx'
      have e : star (fun i => (x i : ℂ)) ⬝ᵥ (A.map ofReal *ᵥ fun i => (x i : ℂ)) =
          ((star x ⬝ᵥ (A *ᵥ x) : ℝ) : ℂ) := by
        simp [dotProduct, mulVec]
      rw [e] at this
      simpa using this
  · intro h
    have hA : 0 ≤ A := by
      rw [Matrix.nonneg_iff_posSemidef]; exact h.posSemidef
    have main_implication_13 : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA
    have h_pair_7 : (CFC.sqrt A)ᴴ = CFC.sqrt A := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
    have is_unit_preserved_under_ring_map : A.map ofReal = ((CFC.sqrt A).map ofReal)ᴴ * (CFC.sqrt A).map ofReal := by
      rw [← conjTranspose_map _ h_semiconj_of_real, h_pair_7]
      conv_lhs => rw [← main_implication_13]
      exact Matrix.map_mul (f := Complex.ofRealHom)
    have quadratic_form_nonneg : (A.map ofReal).PosSemidef := by
      rw [is_unit_preserved_under_ring_map]; exact posSemidef_conjTranspose_mul_self _
    rw [quadratic_form_nonneg.posDef_iff_det_ne_zero]
    have : (A.map ofReal).det = ((A.det : ℝ) : ℂ) := by
      exact (RingHom.map_det Complex.ofRealHom A).symm
    rw [this, ofReal_ne_zero]
    exact h.det_pos.ne'

omit [DecidableEq n] in
private theorem posdef_set_is_open_symmetric_matrix_foundation {X : Type*} [TopologicalSpace X] {f : X → Matrix n n ℂ}
    (hf : Continuous f) (hH : ∀ x, (f x).IsHermitian) : IsOpen {x | (f x).PosDef} := by
  have hc : Continuous fun p : X × (n → ℂ) => (star p.2 ⬝ᵥ (f p.1 *ᵥ p.2)).re := by
    fun_prop
  rw [isOpen_iff_eventually]
  intro x₀ hx₀
  have hK : IsCompact (Metric.sphere (0 : n → ℂ) 1) := isCompact_sphere 0 1
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ x in nhds x₀, ∀ v ∈ Metric.sphere (0 : n → ℂ) 1,
      0 < (star v ⬝ᵥ (f x *ᵥ v)).re := by
    refine hK.eventually_forall_of_forall_eventually fun v boolean_component_weight => ?_
    have cons_le_sum_pairs : v ≠ 0 := by
      rintro rfl
      simp at boolean_component_weight
    have hpos : 0 < (star v ⬝ᵥ (f x₀ *ᵥ v)).re :=
      (Complex.pos_iff.mp (hx₀.dotProduct_mulVec_pos cons_le_sum_pairs)).1
    exact continuousAt_const.eventually_lt hc.continuousAt hpos
  refine homogeneous_form_eval_diophantine_approximation_main_2.mono fun x hx => posDef_iff_dotProduct_mulVec.mpr ⟨hH x, fun v boolean_component_weight => ?_⟩
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr boolean_component_weight
  have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : n → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hr.ne']
  have h1 := hx _ hw
  rw [star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    Complex.real_smul, Complex.re_ofReal_mul] at h1
  have hasFDeriv_re_of_hasDerivAt : 0 < (star v ⬝ᵥ (f x *ᵥ v)).re := pos_of_mul_pos_right h1 (by positivity)
  refine Complex.pos_iff.mpr ⟨hasFDeriv_re_of_hasDerivAt, ?_⟩
  have hasFDeriv_im_of_hasDerivAt := (hH x).im_star_dotProduct_mulVec_self v
  simpa using hasFDeriv_im_of_hasDerivAt.symm

omit [DecidableEq n] in
private theorem hermitian_dot_product_adjunction (z : Matrix n n ℂ) (v w : n → ℂ) :
    star v ⬝ᵥ (zᴴ *ᵥ w) = star (z *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec]

private theorem invertibility_from_posdef_pairing {z P : Matrix n n ℂ} (hP : P.PosDef)
    (h : ∀ v, z *ᵥ v = 0 → star v ⬝ᵥ (P *ᵥ v) = 0) : IsUnit z := by
  refine mulVec_injective_iff_isUnit.mp fun v w hvw => ?_
  by_contra kernel_nonzero
  have hz : z *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  have hpos := hP.dotProduct_mulVec_pos (sub_ne_zero.mpr kernel_nonzero)
  rw [h _ hz] at hpos
  exact lt_irrefl _ hpos

omit [Fintype n] [DecidableEq n] in
private theorem symmetric_real_matrix_is_hermitian {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A.map ofReal).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, hA.apply i j]

private theorem inverse_map_mul_real_matrix {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    (A⁻¹).map ofReal * A.map ofReal = 1 ∧ A.map ofReal * (A⁻¹).map ofReal = 1 := by
  constructor
  · have e : (A⁻¹ * A).map ofReal = (A⁻¹).map ofReal * A.map ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, nonsing_inv_mul A hA]
    simp
  · have e : (A * A⁻¹).map ofReal = A.map ofReal * (A⁻¹).map ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, mul_nonsing_inv A hA]
    simp

end good_hypothesis

variable {g : ℕ}

private theorem det_tau_minus_conjugate_formula (τ : triplet_structure g) : τ - conjugate_tau τ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  simp only [conjugate_tau, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.sub_conj]
  push_cast
  ring

private theorem hermitian_conjugate_of_symmetric_tau {τ : triplet_structure g} (hτ : τ.IsSymm) : τᴴ = conjugate_tau τ := by
  ext i j
  simp [conjugate_tau, conjTranspose_apply, hτ.apply i j]

private theorem conjugate_of_symmetric_is_symmetric {τ : triplet_structure g} (hτ : τ.IsSymm) : (conjugate_tau τ).IsSymm := by
  ext i j
  simp [conjugate_tau, hτ.apply i j]

private theorem double_conjugate_of_symmetric_tau {τ : triplet_structure g} (hτ : τ.IsSymm) : (conjugate_tau τ)ᴴ = τ := by
  ext i j
  simp [conjugate_tau, conjTranspose_apply, hτ.apply i j]

private theorem imaginary_part_of_symmetric_is_symmetric {τ : triplet_structure g} (hτ : τ.IsSymm) : (τ.map im).IsSymm := by
  ext i j
  simp [hτ.apply i j]

private theorem inverse_difference_formula {τ₀ : triplet_structure g} (h₀ : τ₀ ∈ symm_implies g) :
    (τ₀ - conjugate_tau τ₀)⁻¹ = (-(I / 2)) • ((τ₀.map im)⁻¹).map ofReal := by
  have differentiability_of_matrix_determinant : IsUnit (τ₀.map im).det := (isUnit_iff_isUnit_det _).mp h₀.2.isUnit
  rw [det_tau_minus_conjugate_formula]
  refine inv_eq_left_inv ?_
  rw [smul_mul_smul_comm, (inverse_map_mul_real_matrix differentiability_of_matrix_determinant).1]
  have hI : -(I / 2) * (2 * I) = 1 := by
    rw [show -(I / 2) * (2 * I) = -(I * I) by ring, I_mul_I, neg_neg]
  rw [hI, one_smul]

private theorem completing_the_square_identity {τ₀ : triplet_structure g} (h₀ : τ₀ ∈ symm_implies g) (s : triplet_structure g) :
    (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s =
      (I / 2) • (((τ₀ - conjugate_tau τ₀)⁻¹ + s) - ((τ₀ - conjugate_tau τ₀)⁻¹ + s)ᴴ) -
        ((τ₀ - conjugate_tau τ₀)⁻¹ + s)ᴴ * (τ₀.map im).map ofReal * ((τ₀ - conjugate_tau τ₀)⁻¹ + s) := by
  have differentiability_of_matrix_determinant : IsUnit (τ₀.map im).det := (isUnit_iff_isUnit_det _).mp h₀.2.isUnit
  have hinv := inverse_map_mul_real_matrix differentiability_of_matrix_determinant
  have h_hermitian_conj_mul : (((τ₀.map im)⁻¹).map ofReal)ᴴ = ((τ₀.map im)⁻¹).map ofReal :=
    symmetric_real_matrix_is_hermitian (imaginary_part_of_symmetric_is_symmetric h₀.1).inv
  have hleft : ∀ M : triplet_structure g, ((τ₀.map im)⁻¹).map ofReal * ((τ₀.map im).map ofReal * M) = M := by
    intro M
    rw [← Matrix.mul_assoc, hinv.1, Matrix.one_mul]
  rw [inverse_difference_formula h₀]
  simp only [conjTranspose_add, conjTranspose_smul, h_hermitian_conj_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hinv.2, Matrix.mul_one, hleft]
  simp only [star_neg, star_div₀, star_def, conj_I, map_ofNat]
  match_scalars <;> first
    | ring1
    | (ring_nf; simp [I_sq]; ring1)

private theorem imaginary_part_sum_identity {τ₀ τ : triplet_structure g} (h₀ : τ₀.IsSymm) (hτ : τ.IsSymm) :
    (τ.map im).map ofReal + (τ₀.map im).map ofReal =
      (I / 2) • ((τ - conjugate_tau τ₀)ᴴ - (τ - conjugate_tau τ₀)) := by
  rw [conjTranspose_sub, hermitian_conjugate_of_symmetric_tau hτ, double_conjugate_of_symmetric_tau h₀]
  have e : conjugate_tau τ - τ₀ - (τ - conjugate_tau τ₀) = -((τ - conjugate_tau τ) + (τ₀ - conjugate_tau τ₀)) := by abel
  rw [e, det_tau_minus_conjugate_formula, det_tau_minus_conjugate_formula, ← smul_add, smul_neg, smul_smul]
  have hI : I / 2 * (2 * I) = -1 := by
    rw [show I / 2 * (2 * I) = I * I by ring, I_mul_I]
  rw [hI, neg_one_smul, neg_neg]

private theorem inverse_conjugate_matrix_identity {τ₀ τ : triplet_structure g} (h₀ : τ₀.IsSymm) (hτ : τ.IsSymm)
    (hu : IsUnit (τ - conjugate_tau τ₀).det) :
    (I / 2) • ((τ - conjugate_tau τ₀)⁻¹ - ((τ - conjugate_tau τ₀)⁻¹)ᴴ) -
        ((τ - conjugate_tau τ₀)⁻¹)ᴴ * (τ₀.map im).map ofReal * (τ - conjugate_tau τ₀)⁻¹ =
      ((τ - conjugate_tau τ₀)⁻¹)ᴴ * (τ.map im).map ofReal * (τ - conjugate_tau τ₀)⁻¹ := by
  have u_ne_zero_3 : (τ - conjugate_tau τ₀) * (τ - conjugate_tau τ₀)⁻¹ = 1 := mul_nonsing_inv _ hu
  have hzu : ((τ - conjugate_tau τ₀)⁻¹)ᴴ * (τ - conjugate_tau τ₀)ᴴ = 1 := by
    rw [← conjTranspose_mul, u_ne_zero_3, conjTranspose_one]
  have hsum : ((τ - conjugate_tau τ₀)⁻¹)ᴴ * (τ.map im).map ofReal * (τ - conjugate_tau τ₀)⁻¹ +
      ((τ - conjugate_tau τ₀)⁻¹)ᴴ * (τ₀.map im).map ofReal * (τ - conjugate_tau τ₀)⁻¹ =
      (I / 2) • ((τ - conjugate_tau τ₀)⁻¹ - ((τ - conjugate_tau τ₀)⁻¹)ᴴ) := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, imaginary_part_sum_identity h₀ hτ, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, hzu, Matrix.one_mul, Matrix.mul_assoc, u_ne_zero_3, Matrix.mul_one]
  rw [← hsum]
  abel

private theorem mapped_tau_posdef {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) : ((τ.map im).map ofReal).PosDef :=
  real_matrix_posdef_iff_map.mpr hτ.2

private theorem det_tau_minus_tau0_is_unit {τ₀ τ : triplet_structure g} (h₀ : τ₀ ∈ symm_implies g) (hτ : τ ∈ symm_implies g) :
    IsUnit (τ - conjugate_tau τ₀).det := by
  rw [← isUnit_iff_isUnit_det]
  refine invertibility_from_posdef_pairing ((mapped_tau_posdef hτ).add (mapped_tau_posdef h₀)) fun v boolean_component_weight => ?_
  rw [imaginary_part_sum_identity h₀.1 hτ.1, smul_mulVec, sub_mulVec, boolean_component_weight, sub_zero, dotProduct_smul,
    hermitian_dot_product_adjunction, boolean_component_weight, star_zero, zero_dotProduct, smul_zero]

private theorem det_shifted_by_s_is_unit {τ₀ s : triplet_structure g} (h₀ : τ₀ ∈ symm_implies g) (hs : s ∈ p_adic_norm_bound τ₀) :
    IsUnit ((τ₀ - conjugate_tau τ₀)⁻¹ + s).det := by
  rw [← isUnit_iff_isUnit_det]
  have hP := hs.2
  rw [completing_the_square_identity h₀] at hP
  refine invertibility_from_posdef_pairing hP fun v boolean_component_weight => ?_
  rw [sub_mulVec, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, boolean_component_weight,
    mulVec_zero, mulVec_zero, dotProduct_sub, dotProduct_smul, dotProduct_sub,
    hermitian_dot_product_adjunction, boolean_component_weight]
  simp

private theorem co_maps_to_tangent_and_inverts {τ₀ τ : triplet_structure g} (h₀ : τ₀ ∈ symm_implies g) (hτ : τ ∈ symm_implies g) :
    co τ₀ τ ∈ p_adic_norm_bound τ₀ ∧ inverse_cayley_shift τ₀ (co τ₀ τ) = τ := by
  have hu := det_tau_minus_tau0_is_unit h₀ hτ
  have hsymm : (co τ₀ τ).IsSymm :=
    (hτ.1.sub (conjugate_of_symmetric_is_symmetric h₀.1)).inv.sub (h₀.1.sub (conjugate_of_symmetric_is_symmetric h₀.1)).inv
  have hz : (τ₀ - conjugate_tau τ₀)⁻¹ + co τ₀ τ = (τ - conjugate_tau τ₀)⁻¹ := by
    simp [co]
  refine ⟨⟨hsymm, ?_⟩, ?_⟩
  · rw [completing_the_square_identity h₀, hz, inverse_conjugate_matrix_identity h₀.1 hτ.1 hu]
    have hzu : IsUnit (τ - conjugate_tau τ₀)⁻¹ :=
      isUnit_nonsing_inv_iff.mpr ((isUnit_iff_isUnit_det _).mpr hu)
    exact (IsUnit.posDef_star_left_conjugate_iff hzu).mpr (mapped_tau_posdef hτ)
  · rw [inverse_cayley_shift, hz, nonsing_inv_nonsing_inv _ hu]
    abel

private theorem inverse_cayley_maps_to_domain {τ₀ s : triplet_structure g} (h₀ : τ₀ ∈ symm_implies g) (hs : s ∈ p_adic_norm_bound τ₀) :
    inverse_cayley_shift τ₀ s ∈ symm_implies g ∧ co τ₀ (inverse_cayley_shift τ₀ s) = s := by
  have hz := det_shifted_by_s_is_unit h₀ hs
  have hsub : inverse_cayley_shift τ₀ s - conjugate_tau τ₀ = ((τ₀ - conjugate_tau τ₀)⁻¹ + s)⁻¹ := by
    rw [inverse_cayley_shift]
    abel
  have is_symm_inv_add : ((τ₀ - conjugate_tau τ₀)⁻¹ + s).IsSymm := (h₀.1.sub (conjugate_of_symmetric_is_symmetric h₀.1)).inv.add hs.1
  have inverse_cayley_symm : (inverse_cayley_shift τ₀ s).IsSymm := (conjugate_of_symmetric_is_symmetric h₀.1).add is_symm_inv_add.inv
  have hu : IsUnit (inverse_cayley_shift τ₀ s - conjugate_tau τ₀).det := by
    rw [hsub]
    exact isUnit_nonsing_inv_det _ hz
  have key := inverse_conjugate_matrix_identity h₀.1 inverse_cayley_symm hu
  rw [hsub, nonsing_inv_nonsing_inv _ hz] at key
  have hM := hs.2
  rw [completing_the_square_identity h₀, key] at hM
  refine ⟨⟨inverse_cayley_symm, real_matrix_posdef_iff_map.mp
    ((IsUnit.posDef_star_left_conjugate_iff ((isUnit_iff_isUnit_det _).mpr hz)).mp hM)⟩, ?_⟩
  rw [co, hsub, nonsing_inv_nonsing_inv _ hz]
  abel

private theorem tangent_space_convex {τ₀ : triplet_structure g} (h₀ : τ₀ ∈ symm_implies g) : Convex ℝ (p_adic_norm_bound τ₀) := by
  rw [convex_iff_forall_pos]
  intro s hs t ht a b ha hb hab
  refine ⟨(hs.1.smul a).add (ht.1.smul b), ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have fiber_product_construction : (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal -
        (a • s + (1 - a) • t)ᴴ * (τ₀.map im).map ofReal * (a • s + (1 - a) • t) =
      (a : ℂ) • ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s) +
        ((1 - a : ℝ) : ℂ) • ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - tᴴ * (τ₀.map im).map ofReal * t) +
        ((a * (1 - a) : ℝ) : ℂ) • ((s - t)ᴴ * (τ₀.map im).map ofReal * (s - t)) := by
    rw [← Complex.coe_smul a s, ← Complex.coe_smul (1 - a) t]
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, star_def, conj_ofReal,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul]
    push_cast
    match_scalars <;> ring
  rw [fiber_product_construction]
  have hY : ((τ₀.map im).map ofReal).PosSemidef := (mapped_tau_posdef h₀).posSemidef
  refine ((hs.2.smul (a := (a : ℂ)) ?_).add (ht.2.smul (a := ((1 - a : ℝ) : ℂ)) ?_)).add_posSemidef
    ((hY.conjTranspose_mul_mul_same (s - t)).smul (a := ((a * (1 - a) : ℝ) : ℂ)) ?_)
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast (mul_pos ha hb).le

private theorem tangent_space_is_open_intersection_symm {τ₀ : triplet_structure g} (h₀ : τ₀ ∈ symm_implies g) :
    ∃ O, IsOpen O ∧ p_adic_norm_bound τ₀ = O ∩ {s | s.IsSymm} := by
  have h_hermitian_conj_mul : (((τ₀.map im)⁻¹).map ofReal)ᴴ = ((τ₀.map im)⁻¹).map ofReal :=
    symmetric_real_matrix_is_hermitian (imaginary_part_of_symmetric_is_symmetric h₀.1).inv
  refine ⟨{s | ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal -
      sᴴ * (τ₀.map im).map ofReal * s).PosDef}, posdef_set_is_open_symmetric_matrix_foundation ?_ fun s => ?_, ?_⟩
  · exact continuous_const.sub
      ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id)
  · refine IsHermitian.sub ?_ (isHermitian_conjTranspose_mul_mul s (mapped_tau_posdef h₀).isHermitian)
    rw [IsHermitian, conjTranspose_smul, h_hermitian_conj_mul]
    norm_num
  · ext s
    simp only [p_adic_norm_bound, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact and_comm

private theorem cayley_transform_continuous_on_matrix_quadratic_form_bounds {τ₀ : triplet_structure g} (h₀ : τ₀ ∈ symm_implies g) :
    ContinuousOn (co τ₀) (symm_implies g) := by
  intro τ hτ
  have differentiability_of_matrix_determinant := det_tau_minus_tau0_is_unit h₀ hτ
  have hinv : ContinuousAt Inv.inv (τ - conjugate_tau τ₀) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ differentiability_of_matrix_determinant.ne_zero
  have hsub : ContinuousAt (fun x : triplet_structure g => x - conjugate_tau τ₀) τ :=
    (continuous_id.sub continuous_const).continuousAt
  exact ((ContinuousAt.comp (f := fun x : triplet_structure g => x - conjugate_tau τ₀) hinv hsub).sub
    continuousAt_const).continuousWithinAt

private theorem inverse_cayley_continuous_on {τ₀ : triplet_structure g} (h₀ : τ₀ ∈ symm_implies g) :
    ContinuousOn (inverse_cayley_shift τ₀) (p_adic_norm_bound τ₀) := by
  intro s hs
  have differentiability_of_matrix_determinant := det_shifted_by_s_is_unit h₀ hs
  have hinv : ContinuousAt Inv.inv ((τ₀ - conjugate_tau τ₀)⁻¹ + s) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ differentiability_of_matrix_determinant.ne_zero
  have bound_add_diophantine_approximation_bounds_7 : ContinuousAt (fun x : triplet_structure g => (τ₀ - conjugate_tau τ₀)⁻¹ + x) s :=
    (continuous_const.add continuous_id).continuousAt
  exact (continuousAt_const.add
    (ContinuousAt.comp (f := fun x : triplet_structure g => (τ₀ - conjugate_tau τ₀)⁻¹ + x) hinv bound_add_diophantine_approximation_bounds_7)).continuousWithinAt

theorem cayley_transform_continuity_main : block_matrix_decomposition_2 := by
  intro g τ₀ h₀
  exact ⟨fun τ hτ => co_maps_to_tangent_and_inverts h₀ hτ,
    fun s hs => ⟨(inverse_cayley_maps_to_domain h₀ hs).1, (inverse_cayley_maps_to_domain h₀ hs).2,
      (isUnit_iff_ne_zero.mp (det_shifted_by_s_is_unit h₀ hs))⟩,
    sub_self _, tangent_space_convex h₀, tangent_space_is_open_intersection_symm h₀, cayley_transform_continuous_on_matrix_quadratic_form_bounds h₀, inverse_cayley_continuous_on h₀⟩

end matrix_quadratic_form_bounds
