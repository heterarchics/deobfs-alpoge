import Mathlib
import Proofs.period_matrix_transforms
import Proofs.tau_matrix_decomposition
import Proofs.matrix_linear_map_lift
import Proofs.hermitian_matrix_properties
import Proofs.anticommuting_matrix_identities
import Proofs.lie_cone_orbit_closure
set_option autoImplicit false

namespace matrix_quadratic_form_bounds

open Matrix Complex Polynomial

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma commutator_preserves_subalgebra {𝔩 : Lie g} {τ : triplet_structure g} (h : compatible_tau_lie 𝔩 τ) {Y : matrix_over g ℝ}
    (hY : Y ∈ real_span_lie 𝔩) : cast_to_complex τ * Y - Y * cast_to_complex τ ∈ real_span_lie 𝔩 := by
  unfold real_span_lie real_span_of_rational_set at hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    noncomm_ring
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1
    rw [smul_sub, mul_smul_comm, smul_mul_assoc]

private lemma lie_element_in_subalgebra_satisfies_property {𝔩 : Lie g} (h : anti_commuting_with_J 𝔩) {Y : matrix_over g ℝ} (hY : Y ∈ real_span_lie 𝔩) : anti_commutes_with_J Y := by
  unfold real_span_lie real_span_of_rational_set at hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' := congrArg (Rat.castHom ℝ).mapMatrix (h A hA)
    rw [map_add, map_mul, map_mul, map_zero] at hA'
    have left_kernel_of_one_minus_eps : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply, apply_ite]
    unfold anti_commutes_with_J
    simpa [RingHom.mapMatrix_apply, Matrix.transpose_map, left_kernel_of_one_minus_eps] using hA'
  | zero => simp [anti_commutes_with_J]
  | add x y _ _ hx hy =>
    unfold anti_commutes_with_J at *
    rw [transpose_add, add_mul, mul_add]
    calc _ = (xᵀ * J (Fin g) ℝ + J (Fin g) ℝ * x) + (yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * y) := by abel
      _ = 0 := by rw [hx, hy, add_zero]
  | smul c x _ hx =>
    unfold anti_commutes_with_J at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

private lemma matrix_symmetry_from_property {S : Matrix (Fin g) (Fin g) ℝ} (h : anti_commutes_with_J (multiplicative_map_preserves_nilpotent S)) : S.IsSymm := by
  unfold anti_commutes_with_J multiplicative_map_preserves_nilpotent at h
  simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add] at h
  have h' := congrArg Matrix.toBlocks₂₂ h
  have h0 : toBlocks₂₂ (0 : matrix_over g ℝ) = 0 := by ext; simp [toBlocks₂₂]
  simp [h0] at h'
  exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg, add_comm] using h')).symm

private lemma embedded_matrix_nilpotent (S : Matrix (Fin g) (Fin g) ℝ) : multiplicative_map_preserves_nilpotent S * multiplicative_map_preserves_nilpotent S = 0 := by
  simp [multiplicative_map_preserves_nilpotent, fromBlocks_multiply]

private lemma exponential_expansion_formula (τ : triplet_structure g) (S : Matrix (Fin g) (Fin g) ℝ) (a : ℝ) :
    cast_to_complex (τ + (a : ℂ) • S.map ofReal) =
      cast_to_complex τ + a • (multiplicative_map_preserves_nilpotent S * cast_to_complex τ - cast_to_complex τ * multiplicative_map_preserves_nilpotent S) - a ^ 2 • (multiplicative_map_preserves_nilpotent S * cast_to_complex τ * multiplicative_map_preserves_nilpotent S) := by
  have hasFDeriv_re_of_hasDerivAt : (τ + (a : ℂ) • S.map ofReal).map re = τ.map re + a • S := by ext i j; simp
  have hasFDeriv_im_of_hasDerivAt : (τ + (a : ℂ) • S.map ofReal).map im = τ.map im := by ext i j; simp
  simp only [cast_to_complex, multiplicative_map_preserves_nilpotent, hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt, fromBlocks_multiply, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  generalize τ.map re = x
  generalize (τ.map im)⁻¹ = w
  generalize τ.map im = y
  rw [fromBlocks_inj]
  simp only [zero_mul, mul_zero, zero_add, add_zero, neg_zero, smul_zero, neg_add_rev,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_neg, smul_add, smul_neg, smul_smul, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | module

private lemma adjugate_det_membership_extension {W : Submodule ℂ (triplet_structure g)} (w S c : triplet_structure g)
    (h : ∀ a : ℝ, (w + (a : ℂ) • S).adjugate - (w + (a : ℂ) • S).det • c ∈ W) (z : ℂ) :
    (w + z • S).adjugate - (w + z • S).det • c ∈ W := by
  let M : Matrix (Fin g) (Fin g) ℂ[X] := w.map C + (X : ℂ[X]) • S.map C
  let F : Matrix (Fin g) (Fin g) ℂ[X] := M.adjugate - M.det • c.map C
  have hF : ∀ t : ℂ, F.map (eval t) = (w + t • S).adjugate - (w + t • S).det • c := by
    intro t
    have hM : (evalRingHom t).mapMatrix M = w + t • S := by ext i j; simp [M]; ring
    have h1 := (evalRingHom t).map_adjugate M
    have h2 := (evalRingHom t).map_det M
    rw [hM] at h1 h2
    ext i j
    have h3 := congrFun (congrFun h1 i) j
    simp only [RingHom.mapMatrix_apply, map_apply, coe_evalRingHom] at h3 h2
    simp [F, h3, h2]
  rw [← hF, ← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  let ψ : triplet_structure g →ₗ[ℂ] ℂ := φ ∘ₗ W.mkQ
  have hψ : ∀ N : triplet_structure g, ψ N = ∑ i, ∑ j, N i j * ψ (single i j 1) := by
    intro N
    conv_lhs => rw [matrix_eq_sum_single N]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  let p : ℂ[X] := ∑ i, ∑ j, F i j * C (ψ (single i j 1))
  have hp : ∀ t, eval t p = ψ (F.map (eval t)) := by
    intro t
    rw [hψ]
    simp only [p, eval_finsetSum, eval_mul, eval_C, map_apply]
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective ofReal_injective)
    rintro _ ⟨a, rfl⟩
    change eval (a : ℂ) p = 0
    rw [hp, hF]
    simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).mpr (h a), map_zero]
  have hz := hp z
  rw [hp0, eval_zero] at hz
  exact hz.symm

theorem main_result_complex_direction_in_slice : complex_direction_in_slice := by
  intro g 𝔩 τ S hN hn z hz
  have hτ : τ ∈ symm_implies g := hN.1
  have hS : S.IsSymm := matrix_symmetry_from_property (lie_element_in_subalgebra_satisfies_property hN.2.1 hn)
  have h1 : multiplicative_map_preserves_nilpotent S * cast_to_complex τ - cast_to_complex τ * multiplicative_map_preserves_nilpotent S ∈ real_span_lie 𝔩 := by
    have h := neg_mem (commutator_preserves_subalgebra hN hn)
    rwa [neg_sub] at h
  have h2 : multiplicative_map_preserves_nilpotent S * cast_to_complex τ * multiplicative_map_preserves_nilpotent S ∈ real_span_lie 𝔩 := by
    have h3 := ((real_lie_algebra_axiom_main g).2.2 𝔩).2.2.1 _ hn _ h1
    have hnn := embedded_matrix_nilpotent S
    have e : cast_to_complex τ * multiplicative_map_preserves_nilpotent S * multiplicative_map_preserves_nilpotent S = 0 := by rw [mul_assoc, hnn, mul_zero]
    have h4 : multiplicative_map_preserves_nilpotent S * cast_to_complex τ * multiplicative_map_preserves_nilpotent S = (-(1 / 2 : ℝ)) • (multiplicative_map_preserves_nilpotent S * (multiplicative_map_preserves_nilpotent S * cast_to_complex τ - cast_to_complex τ * multiplicative_map_preserves_nilpotent S) -
        (multiplicative_map_preserves_nilpotent S * cast_to_complex τ - cast_to_complex τ * multiplicative_map_preserves_nilpotent S) * multiplicative_map_preserves_nilpotent S) := by
      simp only [mul_sub, sub_mul, ← mul_assoc, hnn, zero_mul, e]
      module
    rw [h4]
    exact Submodule.smul_mem _ _ h3
  have finrank_eq_3 : ∀ a : ℝ, τ + (a : ℂ) • S.map ofReal ∈ shifted_set 𝔩 τ := by
    intro a
    have hasFDeriv_im_of_hasDerivAt : (τ + (a : ℂ) • S.map ofReal).map im = τ.map im := by ext i j; simp
    refine ⟨⟨hτ.1.add ((hS.map _).smul _), hasFDeriv_im_of_hasDerivAt ▸ hτ.2⟩, ?_⟩
    rw [exponential_expansion_formula]
    have e : cast_to_complex τ + a • (multiplicative_map_preserves_nilpotent S * cast_to_complex τ - cast_to_complex τ * multiplicative_map_preserves_nilpotent S) - a ^ 2 • (multiplicative_map_preserves_nilpotent S * cast_to_complex τ * multiplicative_map_preserves_nilpotent S) - cast_to_complex τ =
        a • (multiplicative_map_preserves_nilpotent S * cast_to_complex τ - cast_to_complex τ * multiplicative_map_preserves_nilpotent S) - a ^ 2 • (multiplicative_map_preserves_nilpotent S * cast_to_complex τ * multiplicative_map_preserves_nilpotent S) := by abel
    rw [e]
    exact sub_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  set w := τ - conjugate_tau τ with hw
  have co_intertwining : ∀ u : ℂ, co τ (τ + u • S.map ofReal) = (w + u • S.map ofReal)⁻¹ - w⁻¹ := by
    intro u
    rw [co, hw]
    congr 2
    abel
  have differentiability_of_matrix_determinant : ∀ u : ℂ, τ + u • S.map ofReal ∈ symm_implies g → (w + u • S.map ofReal).det ≠ 0 := by
    intro u hu h0
    have h := ((cayley_transform_continuity_main g τ hτ).2.1 _ ((cayley_transform_continuity_main g τ hτ).1 _ hu).1).2.2
    rw [co_intertwining, ← hw, show w⁻¹ + ((w + u • S.map ofReal)⁻¹ - w⁻¹) = (w + u • S.map ofReal)⁻¹ by abel,
      det_nonsing_inv, h0, Ring.inverse_zero] at h
    exact h rfl
  have v_le_bound_expr : ∀ a : ℝ, (w + (a : ℂ) • S.map ofReal).adjugate -
      (w + (a : ℂ) • S.map ofReal).det • w⁻¹ ∈ slice 𝔩 τ := by
    intro a
    have hs := (slice_membership_via_cayley_transform g 𝔩 τ hN _ (finrank_eq_3 a).1).1 (finrank_eq_3 a)
    have hd := differentiability_of_matrix_determinant a (finrank_eq_3 a).1
    rw [co_intertwining] at hs
    convert Submodule.smul_mem _ (w + (a : ℂ) • S.map ofReal).det hs using 1
    rw [Matrix.inv_def (w + (a : ℂ) • S.map ofReal), smul_sub, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hd,
      one_smul]
  have hd := differentiability_of_matrix_determinant z hz
  rw [slice_membership_via_cayley_transform g 𝔩 τ hN _ hz, co_intertwining]
  convert Submodule.smul_mem (slice 𝔩 τ) ((w + z • S.map ofReal).det)⁻¹
    (adjugate_det_membership_extension w (S.map ofReal) w⁻¹ v_le_bound_expr z) using 1
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hd, one_smul, Matrix.inv_def (w + z • S.map ofReal),
    Ring.inverse_eq_inv']

end matrix_quadratic_form_bounds
