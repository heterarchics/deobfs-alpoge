import Proofs.hahn_series_algebra

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ : A} {b : Fin k → A}

theorem eval_aeval_sum_identity {T : ℂ} {x : A →ₐ[ℂ] ℂ} (hx : x ∈ adjoin_element_of_sequence φ T) (q : Fin k → ℂ[X]) (h : Fin k → A) :
    x (∑ a, aeval φ (q a) * h a) = ∑ a, (q a).eval T * x (h a) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, alg_hom_aeval_eval_discriminant_fiber_algebra, show x φ = T from hx]

theorem dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.entropy_shift_constant (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) {q q' : Fin k → ℂ[X]}
    (h : ∑ a, aeval φ (q a) * b a = ∑ a, aeval φ (q' a) * b a) : q = q' := by
  exact (hb _).unique rfl h

theorem dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.equiv_between_generators (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) (h : Fin k → A) :
    ∃ M : Matrix (Fin k) (Fin k) ℂ[X], ∀ a, h a = ∑ a', aeval φ (M a a') * b a' := by
  choose M hM using fun a => (hb (h a)).exists
  exact ⟨Matrix.of M, hM⟩

theorem embeddings_existence {T : ℂ} (hk : 0 < k) (hT : (adjoin_element_of_sequence φ T).ncard = k) :
    ∃ w : Fin k → A →ₐ[ℂ] ℂ, Function.Injective w ∧ range w = adjoin_element_of_sequence φ T := by
  have hfin : (adjoin_element_of_sequence φ T).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have : Finite (adjoin_element_of_sequence φ T) := hfin
  let e : adjoin_element_of_sequence φ T ≃ Fin k := Finite.equivFinOfCardEq hT
  refine ⟨fun i => e.symm i, Subtype.val_injective.comp e.symm.injective, ?_⟩
  rw [show (fun i => (e.symm i).1) = Subtype.val ∘ e.symm from rfl, e.symm.surjective.range_comp, Subtype.range_coe]

theorem dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.complement_det_nonzero (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) {T : ℂ} {w : Fin k → A →ₐ[ℂ] ℂ} (hw : Function.Injective w)
    (hT : ∀ i, w i ∈ adjoin_element_of_sequence φ T) : (Matrix.of fun i a => w i (b a)).det ≠ 0 := by
  intro h0
  obtain ⟨l, hl, hV⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have hli := (linearIndependent_algHom_toLinearMap ℂ A ℂ).comp w hw
  refine hl (funext (Fintype.linearIndependent_iff.1 hli l (LinearMap.ext fun y => ?_)))
  obtain ⟨q, hq⟩ := (hb y).exists
  have h1 : ∀ a, ∑ i, l i * w i (b a) = 0 := fun a => congrFun hV a
  have h2 : ∀ i, w i y = ∑ a, (q a).eval T * w i (b a) := fun i => by rw [hq, eval_aeval_sum_identity (hT i)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply, AlgHom.toLinearMap_apply, smul_eq_mul,
    LinearMap.zero_apply, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [mul_left_comm _ ((q a).eval T)]
  rw [← Finset.mul_sum, h1, mul_zero]

theorem dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.basis_vandermonde_independence (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) {T : ℂ} (hk : 0 < k) (hT : (adjoin_element_of_sequence φ T).ncard = k) {c : Fin k → ℂ}
    (h : ∀ x ∈ adjoin_element_of_sequence φ T, ∑ a, c a * x (b a) = 0) : c = 0 := by
  obtain ⟨w, hw, hr⟩ := embeddings_existence hk hT
  have hm : ∀ i, w i ∈ adjoin_element_of_sequence φ T := fun i => hr ▸ mem_range_self i
  refine Matrix.eq_zero_of_mulVec_eq_zero (hb.complement_det_nonzero hw hm) (funext fun i => ?_)
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm, Pi.zero_apply] using h _ (hm i)

theorem determinant_factorization_discriminant_fiber_algebra {T : ℂ} {w : Fin k → A →ₐ[ℂ] ℂ} (hT : ∀ i, w i ∈ adjoin_element_of_sequence φ T) {h : Fin k → A}
    {N : Matrix (Fin k) (Fin k) ℂ[X]} (hN : ∀ a, h a = ∑ a', aeval φ (N a a') * b a') :
    (Matrix.of fun i a => w i (h a)).det = N.det.eval T * (Matrix.of fun i a => w i (b a)).det := by
  have h1 : (Matrix.of fun i a => w i (h a)) =
      (Matrix.of fun i a => w i (b a)) * ((evalRingHom T).mapMatrix N).transpose := by
    ext i a
    rw [Matrix.of_apply, hN, eval_aeval_sum_identity (hT i), Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det, mul_comm, coe_evalRingHom]

theorem discriminant_as_det_squared {T : ℂ} {w : Fin k → A →ₐ[ℂ] ℂ} (hw : Function.Injective w) (hT : range w = adjoin_element_of_sequence φ T)
    (h : Fin k → A) : vandermonde_moment_matrix φ h T = (Matrix.of fun i a => w i (h a)).det ^ 2 := by
  have h1 : (Matrix.of fun a a' => ∑ᶠ x ∈ adjoin_element_of_sequence φ T, x (h a) * x (h a')) =
      (Matrix.of fun i a => w i (h a)).transpose * Matrix.of fun i a => w i (h a) := by
    ext a a'
    rw [Matrix.of_apply, ← hT, finsum_mem_range hw, finsum_eq_sum_of_fintype, Matrix.mul_apply]
    rfl
  rw [vandermonde_moment_matrix, h1, Matrix.det_mul, Matrix.det_transpose, pow_two]

theorem dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.discriminant_nonzero_for_basis (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) {T : ℂ} (hk : 0 < k) (hT : (adjoin_element_of_sequence φ T).ncard = k) :
    vandermonde_moment_matrix φ b T ≠ 0 := by
  obtain ⟨w, hw, hr⟩ := embeddings_existence hk hT
  rw [discriminant_as_det_squared hw hr]
  exact pow_ne_zero _ (hb.complement_det_nonzero hw fun i => hr ▸ mem_range_self i)

theorem aeval_det_row_expansion {v : Fin k → A} {y : A} {N : Matrix (Fin k) (Fin k) ℂ[X]} {q : Fin k → ℂ[X]}
    (frame_derivative_formula : ∀ a, v a = ∑ a', aeval φ (N a a') * b a') (hy : y = ∑ a', aeval φ (q a') * b a') :
    aeval φ N.det * y = ∑ i, aeval φ (N.updateRow i q).det * v i := by
  have h1 : ∀ a', N.det * q a' = ∑ i, (N.updateRow i q).det * N i a' := fun a' => by
    have h := congrFun (Matrix.mulVec_cramer N.transpose q) a'
    rw [Matrix.det_transpose, Pi.smul_apply, smul_eq_mul] at h
    rw [← h]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_transpose_apply, mul_comm]
  simp only [frame_derivative_formula, hy, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [h1, map_sum, Finset.sum_mul]

theorem separating_element_for_finite_set_discriminant_fiber_algebra {s : Set (A →ₐ[ℂ] ℂ)} (hs : s.Finite) {x : A →ₐ[ℂ] ℂ} (hx : x ∉ s) :
    ∃ y, x y = 1 ∧ ∀ x' ∈ s, x' y = 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, map_one x, fun _ h => h.elim⟩
  | @insert x₁ s _ _ ih =>
    obtain ⟨y, hy, hy'⟩ := ih fun h => hx (mem_insert_of_mem _ h)
    obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 fun h : x = x₁ => hx (h ▸ mem_insert _ _)
    refine ⟨y * (algebraMap ℂ A (x z - x₁ z)⁻¹ * (z - algebraMap ℂ A (x₁ z))), ?_, ?_⟩
    · simp [hy, inv_mul_cancel₀ (sub_ne_zero.2 hz)]
    · rintro x' (rfl | h)
      · simp
      · simp [hy' x' h]

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
