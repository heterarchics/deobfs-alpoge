module

public import Proofs.adjugate_submodule_zmod

@[expose] public section

namespace modular_forms_core.E
open valuation_height_bounds_3 hiding cocycle_type good_coefficient_system cocycle_eval triple_product_valuation_height_bounds_5 log_series_term single_log_series weighted_cocycle_sum main_expression_two_var eisenstein_series_factor
  quadratic_exponent_sum main_formula exponent_a exponent_b eisenstein_product_def p_trace_formula modified_coefficient determinant_sum structure_pseudo_modular_data

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ} {ψ : subgroup_type p}

private lemma std_add_char_nonzero (x : ZMod p) : (ZMod.stdAddChar x : ℂ) ≠ 0 := by
  intro h
  have h1 := AddChar.map_add_eq_mul (ZMod.stdAddChar (N := p)) x (-x)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at h1
  exact one_ne_zero h1

private lemma std_add_char_sum_orthogonality (b : ZMod p) :
    ∑ x : ZMod p, (ZMod.stdAddChar (x * b) : ℂ) = if b = 0 then (p : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p)]
  simp [ZMod.card]

private lemma std_add_char_sum_2d_orthogonality (a b : ZMod p) :
    ∑ v : Fin 2 → ZMod p, (ZMod.stdAddChar (v 0 * a + v 1 * b) : ℂ) =
      if a = 0 ∧ b = 0 then (p : ℂ) ^ 2 else 0 := by
  rw [← (finTwoArrowEquiv (ZMod p)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    AddChar.map_add_eq_mul]
  rw [← Finset.sum_mul_sum, std_add_char_sum_orthogonality, std_add_char_sum_orthogonality]
  split_ifs <;> simp_all [sq]

private def pair_to_matrix_equiv_valuation_height_bounds_5_3 : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) ≃ mat2_zmod_p p where
  toFun x := !![x.1 0, x.2 0; x.1 1, x.2 1]
  invFun Z := (fun i => Z i 0, fun i => Z i 1)
  left_inv x := by
    rcases x with ⟨u, w⟩
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> rfl
  right_inv Z := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

private lemma sl2_reduction_preserves_mul (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  have := Matrix.map_mul (f := Int.castRingHom (ZMod p)) (L := g.1) (M := h.1)
  simpa using this

private lemma q_param_shift_by_neg_one (τ : ℍ) (n : ℕ) :
    qParam p (((-1 : ℝ) +ᵥ τ : ℍ) : ℂ) ^ n = qParam p τ ^ n * ZMod.stdAddChar (-(n : ZMod p)) := by
  have h : (-(n : ZMod p)) = ((-(n : ℤ) : ℤ) : ZMod p) := by push_cast; ring
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [h, ZMod.stdAddChar_coe, UpperHalfPlane.coe_vadd, qParam, qParam, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private lemma good_coefficient_system.F_transform_under_shift (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    (X : mat2_zmod_p p) (τ : ℍ) :
    F ψ X ((-1 : ℝ) +ᵥ τ) = ZMod.stdAddChar X.det * F ψ X τ := by
  obtain ⟨exp_nilpotent_intertiner, -, -, -, hcong, -⟩ := H.2.2 ψ hψ
  have key : ∀ k : ℕ, (c ψ ((k : ℤ) - m₀) X : ℂ) * qParam p (((-1 : ℝ) +ᵥ τ : ℍ) : ℂ) ^ k =
      ZMod.stdAddChar (X.det - (m₀ : ZMod p)) * ((c ψ ((k : ℤ) - m₀) X : ℂ) * qParam p τ ^ k) := by
    intro k
    rw [q_param_shift_by_neg_one]
    by_cases hc : c ψ ((k : ℤ) - m₀) X = 0
    · simp [hc]
    · have hk : (((k : ℤ) - m₀ : ℤ) : ZMod p) = -X.det := by
        by_contra h
        exact hc (hcong _ _ h)
      have e : -(k : ZMod p) = X.det - (m₀ : ZMod p) := by
        push_cast at hk
        linear_combination -hk
      rw [e]
      ring
  have h3 : qParam p (((-1 : ℝ) +ᵥ τ : ℍ) : ℂ) ^ m₀ * F ψ X ((-1 : ℝ) +ᵥ τ) =
      ZMod.stdAddChar (X.det - (m₀ : ZMod p)) * (qParam p τ ^ m₀ * F ψ X τ) := by
    refine ((exp_nilpotent_intertiner X).2 ((-1 : ℝ) +ᵥ τ)).unique ?_
    convert ((exp_nilpotent_intertiner X).2 τ).mul_left (ZMod.stdAddChar (X.det - (m₀ : ZMod p))) using 1
    funext k
    exact key k
  rw [q_param_shift_by_neg_one, sub_eq_add_neg, AddChar.map_add_eq_mul] at h3
  have hq : qParam p τ ^ m₀ ≠ 0 := pow_ne_zero _ (qParam_ne_zero _)
  apply mul_left_cancel₀ (mul_ne_zero hq (std_add_char_nonzero (-(m₀ : ZMod p))))
  linear_combination h3

private lemma good_coefficient_system.equivariant_under_T (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    (Y : mat2_zmod_p p) (τ : ℍ) :
    p_trace_formula F ψ (Y * ModularGroup.T.1.map ((↑) : ℤ → ZMod p)) (ModularGroup.T⁻¹ • τ) =
      p_trace_formula F ψ Y τ := by
  have hτ : ModularGroup.T⁻¹ • τ = ((-1 : ℝ) +ᵥ τ) := by
    rw [← _root_.zpow_neg_one, UpperHalfPlane.modular_T_zpow_smul]
    norm_num
  have hT : Y * ModularGroup.T.1.map ((↑) : ℤ → ZMod p) =
      !![Y 0 0, Y 0 0 + Y 0 1; Y 1 0, Y 1 0 + Y 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hτ, hT]
  unfold p_trace_formula
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [H.F_transform_under_shift hψ, mul_comm (ZMod.stdAddChar _ : ℂ), mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  rw [Matrix.det_fin_two_of]
  ring

private lemma good_coefficient_system.equivariant_under_S_inverse (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    (Y : mat2_zmod_p p) (τ : ℍ) :
    p_trace_formula F ψ (Y * (ModularGroup.S⁻¹).1.map ((↑) : ℤ → ZMod p)) (ModularGroup.S⁻¹⁻¹ • τ) =
      p_trace_formula F ψ Y τ := by
  obtain ⟨-, hinv, -⟩ := H.2.2 ψ hψ
  have hS : Y * (ModularGroup.S⁻¹).1.map ((↑) : ℤ → ZMod p) =
      !![-Y 0 1, Y 0 0; -Y 1 1, Y 1 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_inv, ModularGroup.coe_S, Matrix.adjugate_fin_two,
        Matrix.mul_apply, Fin.sum_univ_two]
  rw [inv_inv, hS]
  unfold p_trace_formula
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, hinv]
  congr 1
  simp_rw [mul_assoc ((p : ℂ) ^ 2)⁻¹, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm, ← (pair_to_matrix_equiv_valuation_height_bounds_5_3 (p := p)).sum_comp, Fintype.sum_prod_type]
  have key : ∀ (a b a' b' : ZMod p) (z : ℂ), a + b = a' + b' →
      (ZMod.stdAddChar a : ℂ) * z * ZMod.stdAddChar b =
        ZMod.stdAddChar a' * z * ZMod.stdAddChar b' := by
    intro a b a' b' z h
    rw [mul_right_comm, ← AddChar.map_add_eq_mul, h, AddChar.map_add_eq_mul]
    ring
  have e : ∀ u w v : Fin 2 → ZMod p,
      (ZMod.stdAddChar (matrix_trace_product_adjugate !![-Y 0 1, v 0; -Y 1 1, v 1] (pair_to_matrix_equiv_valuation_height_bounds_5_3 (u, w))) : ℂ) *
          F ψ (pair_to_matrix_equiv_valuation_height_bounds_5_3 (u, w)) τ * ZMod.stdAddChar (v 0 * Y 1 0 - v 1 * Y 0 0) =
        ZMod.stdAddChar (w 0 * Y 1 1 - w 1 * Y 0 1) * F ψ (pair_to_matrix_equiv_valuation_height_bounds_5_3 (u, w)) τ *
          ZMod.stdAddChar (v 0 * (Y 1 0 - u 1) + v 1 * (u 0 - Y 0 0)) := by
    intro u w v
    refine key _ _ _ _ _ ?_
    simp [matrix_trace_product_adjugate, pair_to_matrix_equiv_valuation_height_bounds_5_3, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
    ring
  have hc : ∀ u : Fin 2 → ZMod p, (Y 1 0 - u 1 = 0 ∧ u 0 - Y 0 0 = 0) ↔ u = ![Y 0 0, Y 1 0] := by
    intro u
    constructor
    · rintro ⟨h1, h2⟩
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        linear_combination h2
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination -h1
    · rintro rfl
      simp
  simp_rw [e, ← Finset.mul_sum, std_add_char_sum_2d_orthogonality, hc]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hcol : pair_to_matrix_equiv_valuation_height_bounds_5_3 (![Y 0 0, Y 1 0], w) = !![Y 0 0, w 0; Y 1 0, w 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hcol]
  field_simp

private lemma equivariant_under_inverse (g : SL(2, ℤ))
    (h : ∀ Y τ,
      p_trace_formula F ψ (Y * g.1.map ((↑) : ℤ → ZMod p)) (g⁻¹ • τ) = p_trace_formula F ψ Y τ)
    (Y : mat2_zmod_p p) (τ : ℍ) :
    p_trace_formula F ψ (Y * (g⁻¹).1.map ((↑) : ℤ → ZMod p)) (g⁻¹⁻¹ • τ) = p_trace_formula F ψ Y τ := by
  rw [inv_inv, ← h (Y * (g⁻¹).1.map ((↑) : ℤ → ZMod p)) (g • τ), mul_assoc, ← sl2_reduction_preserves_mul,
    inv_mul_cancel, inv_smul_smul]
  simp


theorem good_coefficient_system.equivariant_under_all_SL2Z (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    (g : SL(2, ℤ)) (Y : mat2_zmod_p p) (τ : ℍ) :
    p_trace_formula F ψ (Y * g.1.map ((↑) : ℤ → ZMod p)) (g⁻¹ • τ) = p_trace_formula F ψ Y τ := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [_root_.SpecialLinearGroup.SL2Z_generators]
  revert Y τ
  induction hg using Subgroup.closure_induction with
  | one => intro Y τ; simp
  | mem g hg =>
    rcases hg with rfl | rfl
    · simpa using equivariant_under_inverse _ (H.equivariant_under_S_inverse hψ)
    · exact H.equivariant_under_T hψ
  | mul g h _ _ image_preserves_family ih =>
    intro Y τ
    rw [sl2_reduction_preserves_mul, ← mul_assoc, _root_.mul_inv_rev, mul_smul, ih, image_preserves_family]
  | inv g _ image_preserves_family => exact equivariant_under_inverse g image_preserves_family

end modular_forms_core.E
