module
public import Proofs.weierstrass_torsion_det

@[expose] public section

namespace valuation_height_bounds_4

open Matrix
open scoped MatrixGroups

open Classical in
private theorem curve_map_injective {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Function.Injective (galois_action_on_weierstrass_points W σ) :=
  WeierstrassCurve.Affine.Point.map_injective (W' := W)
    (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

open Classical in
private theorem zmod_p_scalar_mult_is_zero {p : ℕ} (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp

open Classical in
private theorem eigenmaps_related_by_matrix {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {e e₀ : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W}
    (he : full_p_torsion_embedding W p e) (he₀ : full_p_torsion_embedding W p e₀) :
    ∃ Q : Matrix (Fin 2) (Fin 2) (ZMod p), Q.det ≠ 0 ∧ ∀ v, e v = e₀ (Q *ᵥ v) := by
  have hmem : ∀ v, ∃ w, e₀ w = e v := fun v =>
    AddMonoidHom.mem_range.mp (he₀.2 _ (by rw [← map_nsmul, zmod_p_scalar_mult_is_zero, map_zero]))
  choose B hB using hmem
  let B' : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := B
      map_zero' := he₀.1 (by rw [hB, map_zero, map_zero])
      map_add' := fun v w => he₀.1 (by rw [hB, map_add, map_add, hB, hB]) }
  set Q := LinearMap.toMatrix' (B'.toZModLinearMap p) with q_zero_eq
  have hQ : ∀ v, e v = e₀ (Q *ᵥ v) := fun v => by
    rw [q_zero_eq, LinearMap.toMatrix'_mulVec]
    exact (hB v).symm
  refine ⟨Q, ?_, hQ⟩
  have hinj : Function.Injective Q.mulVec := fun v w hvw => he.1 (by rw [hQ v, hQ w, hvw])
  exact ((Matrix.isUnit_iff_isUnit_det Q).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

open Classical in
theorem weierstrass_curve_torsion_action
    (h : ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime],
      W.Δ ≠ 0 → 3 ≤ p → ∃ (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (ζ : AlgebraicClosure F),
        full_p_torsion_embedding W p e ∧ IsPrimitiveRoot ζ p ∧ ∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ ∀ a, galois_action_on_weierstrass_points W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) :
    weierstrass_torsion_det_relation := by
  intro F _ _ W p _ hΔ e he ζ hζ σ M hM
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have m_injective : Function.Injective M.mulVec := fun v w hvw =>
    he.1 (curve_map_injective W σ (by rw [hM, hM, hvw]))
  rcases lt_or_ge p 3 with hp3 | hp3
  · obtain rfl : p = 2 := by have := hp.two_le; omega
    have det_bound_divisibility : IsUnit M.det :=
      (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp m_injective)
    have h1 : M.det.val = 1 := by
      have hlt := ZMod.val_lt M.det
      have h0 : M.det.val ≠ 0 := by
        rw [Ne, ZMod.val_eq_zero]
        exact det_bound_divisibility.ne_zero
      omega
    rw [h1, pow_one, hζ.eq_neg_one_of_two_right, map_neg, map_one]
  · obtain ⟨e₀, h_q, he₀, h_20, hact⟩ := h F W p hΔ hp3
    obtain ⟨t, g, h_sigma_fixes_zeta, hσ⟩ := hact σ
    obtain ⟨Q, hQ, h_deriv_eq_sum⟩ := eigenmaps_related_by_matrix he he₀
    have h_matrix_def_2 : Q * M = g.1ᵀ * diagonal ![1, t] * Q := by
      refine Matrix.ext_iff_mulVec.mpr fun v => he₀.1 ?_
      rw [← Matrix.mulVec_mulVec, ← h_deriv_eq_sum, ← hM, h_deriv_eq_sum, hσ, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose]
      congr 2
      ext i
      fin_cases i <;> simp [Matrix.mulVec_diagonal]
    have det_bound_divisibility : M.det = t := by
      have hd := congrArg Matrix.det h_matrix_def_2
      simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.SpecialLinearGroup.det_coe,
        Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul] at hd
      exact mul_left_cancel₀ hQ (hd.trans (mul_comm _ _))
    obtain ⟨k, -, rfl⟩ := h_20.eq_pow_of_pow_eq_one hζ.pow_eq_one
    rw [det_bound_divisibility, map_pow, h_sigma_fixes_zeta, ← pow_mul, ← pow_mul, mul_comm]

end valuation_height_bounds_4
