import Proofs.hahn_series_algebra
import Proofs.discriminant_fiber_algebra_3

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} {φ f : A} {b : Fin k → A}

theorem eventually_fiber_cardinality_eq_k (hF : discriminant_and_separability) (hA : order_gap_property A γ) (hk : 0 < k) (hφ : leading_term_at_k k φ.1)
    (hf : leading_term_at_k (k + 1) f.1) : ∀ᶠ T in cofinite, (adjoin_element_of_sequence φ T).ncard = k := by
  obtain ⟨-, ⟨c, hc, -⟩, -, h⟩ := hF A γ k φ f hA hk hφ hf
  obtain ⟨h₁, h₂⟩ := h 0 (c, 0) hc
  filter_upwards [h₁] with T hT
  obtain ⟨-, hd, hb⟩ := h₂ T
  rw [(hb hT).ncard_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hT (IsAlgClosed.splits _), hd]

theorem polynomial_equality_from_eventually_agreeing {P Q : ℂ[X]} (h : ∀ᶠ T in cofinite, P.eval T = Q.eval T) : P = Q :=
  eq_of_infinite_eval_eq P Q (infinite_of_finite_compl h)

theorem trace_eval_sum_eq_matrix_trace (hk : 0 < k) {T : ℂ} (hT : (adjoin_element_of_sequence φ T).ncard = k) {h : Fin k → A} (hg : vandermonde_moment_matrix φ h T ≠ 0) {y : A}
    {N : Matrix (Fin k) (Fin k) ℂ[X]} (hN : ∀ l, y * h l = ∑ l', aeval φ (N l l') * h l') :
    ∑ᶠ x ∈ adjoin_element_of_sequence φ T, x y = N.trace.eval T := by
  obtain ⟨w, hw, hr⟩ := embeddings_existence hk hT
  rw [discriminant_as_det_squared hw hr] at hg
  set H : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i a => w i (h a) with hH
  have hu : IsUnit H.det := ((pow_ne_zero_iff two_ne_zero).1 hg).isUnit
  have hmul : Matrix.diagonal (fun i => w i y) * H = H * (N.map (eval T)).transpose := by
    ext i l
    have e := congrArg (w i) (hN l)
    rw [map_mul, eval_aeval_sum_identity (hr ▸ mem_range_self i)] at e
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    exact e.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  rw [← hr, finsum_mem_range hw, finsum_eq_sum_of_fintype, ← Matrix.trace_diagonal,
    ← Matrix.mul_nonsing_inv_cancel_right H (Matrix.diagonal _) hu, hmul, Matrix.trace_mul_comm,
    Matrix.nonsing_inv_mul_cancel_left _ _ hu, Matrix.trace_transpose, Matrix.trace, Matrix.trace, eval_finsetSum]
  rfl

theorem discriminant_det_squared {T : ℂ} (hT : (adjoin_element_of_sequence φ T).Finite) {h : Fin k → A} {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') : vandermonde_moment_matrix φ h T = M.det.eval T ^ 2 * vandermonde_moment_matrix φ b T := by
  have := hT.fintype
  let V : (Fin k → A) → Matrix (Fin k) (adjoin_element_of_sequence φ T) ℂ := fun v => Matrix.of fun a x => x.1 (v a)
  have hV : ∀ v, vandermonde_moment_matrix φ v T = (V v * (V v).transpose).det := fun v => by
    refine congrArg Matrix.det (Matrix.ext fun a a' => ?_)
    rw [Matrix.of_apply, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, Matrix.mul_apply]
    rfl
  have hh : V h = (evalRingHom T).mapMatrix M * V b := Matrix.ext fun a x => by
    rw [Matrix.mul_apply]
    exact (congrArg x.1 (hM a)).trans (eval_aeval_sum_identity x.2 _ _)
  rw [hV, hV, hh, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.det_mul, ← Matrix.mul_assoc, Matrix.det_mul,
    Matrix.det_transpose, ← RingHom.map_det, coe_evalRingHom]
  ring

theorem dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.discriminant_is_polynomial (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b) (hk : 0 < k) :
    ∃ G : ℂ[X], ∀ T, (adjoin_element_of_sequence φ T).ncard = k → vandermonde_moment_matrix φ b T = G.eval T := by
  choose N hN using fun a a' => hb.equiv_between_generators fun l => b a * b a' * b l
  refine ⟨(Matrix.of fun a a' => (N a a').trace).det, fun T hT => ?_⟩
  rw [← coe_evalRingHom, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun a a' => ?_)
  simpa using trace_eval_sum_eq_matrix_trace hk hT (hb.discriminant_nonzero_for_basis hk hT) (hN a a')

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
