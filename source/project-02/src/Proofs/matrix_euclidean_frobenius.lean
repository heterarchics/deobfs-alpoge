import Proofs.polarization_integrality
import Proofs.bounded_embedding_density

namespace matrix_quadratic_forms

open Matrix lattice_embedding_norm_bounds

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ}

open RealInnerProductSpace MatrixOrder

private noncomputable def matrix_to_euclidean_equiv : Matrix κ κ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (κ × κ) :=
  (LinearEquiv.curry ℝ ℝ κ κ).symm.trans (WithLp.linearEquiv 2 ℝ _).symm

omit [DecidableEq κ] in
private theorem inner_product_equals_trace_product (A B : Matrix κ κ ℝ) : ⟪matrix_to_euclidean_equiv A, matrix_to_euclidean_equiv B⟫ = (A * Bᵀ).trace := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, trace, diag, mul_apply, transpose_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm (B i k) (A i k)

omit [DecidableEq κ] in
private theorem norm_submultiplicative_on_matrix_product (A B : Matrix κ κ ℝ) :
    ‖matrix_to_euclidean_equiv (A * B)‖ ≤ ‖matrix_to_euclidean_equiv A‖ * ‖matrix_to_euclidean_equiv B‖ := by
  have h : ∀ C : Matrix κ κ ℝ, ‖matrix_to_euclidean_equiv C‖ ^ 2 = ∑ i, ∑ k, C i k ^ 2 := fun C => by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    rfl
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, h, h, h, Finset.sum_comm (f := fun i k => B i k ^ 2), Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem exists_frobenius_with_adjoint_and_norm_sq {R : Type} [Ring R] (φ : R →+* Matrix κ κ ℝ)
    (hφ : Function.Injective φ)
    (adj : R → R) (hadj : ∀ a, φ (adj a) = (φ a)ᵀ) (hint : ∀ a, ∃ z : ℤ, (φ a).trace = z) :
    ∃ F : ring_module_structure R (EuclideanSpace ℝ (κ × κ)), F.adjoint = adj ∧ ∀ a,
      ‖F.embed a‖ ^ 2 = (φ (a * adj a)).trace := by
  let ι : R →+ EuclideanSpace ℝ (κ × κ) := matrix_to_euclidean_equiv.toAddEquiv.toAddMonoidHom.comp φ.toAddMonoidHom
  let α : R →+ EuclideanSpace ℝ (κ × κ) →ₗ[ℝ] EuclideanSpace ℝ (κ × κ) :=
    (matrix_to_euclidean_equiv.conj.toLinearMap.comp (LinearMap.mul ℝ _)).toAddMonoidHom.comp φ.toAddMonoidHom
  have hι : ∀ a, ι a = matrix_to_euclidean_equiv (φ a) := fun _ => rfl
  have hα : ∀ a B, α a (matrix_to_euclidean_equiv B) = matrix_to_euclidean_equiv (φ a * B) :=
    fun a B => by simp [α, LinearEquiv.conj_apply]
  refine ⟨⟨ι, α, adj, fun a b => by
    rw [hι, hι, hα, map_mul], fun a u v => ?_, fun a b x => ?_, fun a v => ?_,
    fun a b => ?_, matrix_to_euclidean_equiv.injective.comp hφ⟩, rfl, fun a => ?_⟩
  · obtain ⟨u, rfl⟩ := matrix_to_euclidean_equiv.surjective u
    obtain ⟨v, rfl⟩ := matrix_to_euclidean_equiv.surjective v
    rw [hα, hα, inner_product_equals_trace_product, inner_product_equals_trace_product, hadj, transpose_mul, transpose_transpose,
      Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc]
  · rw [hι, hι, hι, hι, inner_product_equals_trace_product, inner_product_equals_trace_product, map_mul, map_mul, hadj, transpose_mul,
      transpose_transpose,
      Matrix.mul_assoc]
  · obtain ⟨v, rfl⟩ := matrix_to_euclidean_equiv.surjective v
    rw [hα, hι]
    exact norm_submultiplicative_on_matrix_product _ _
  · rw [hι, hι, inner_product_equals_trace_product, ← hadj, ← map_mul]
    exact hint _
  · rw [← real_inner_self_eq_norm_sq]
    change ⟪ι a, ι a⟫ = _
    rw [hι, inner_product_equals_trace_product, map_mul, hadj]

theorem valid_polarization_structure.positive_definite_adjoint_embedding (h : valid_polarization_structure j E) :
    ∃ F : ring_module_structure (integer_centralizer_subring j) (EuclideanSpace ℝ (κ × κ)),
      (∀ a, (F.adjoint a : Matrix κ κ ℤ) = E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E) ∧ ∀ a,
        ‖F.embed a‖ ^ 2 = twisted_trace_form E a := by
  let c : Matrix κ κ ℤ →+* Matrix κ κ ℝ := (Int.castRingHom ℝ).mapMatrix
  have hct : ∀ A, c Aᵀ = (c A)ᵀ := fun _ => rfl
  have hmem : ∀ A, A ∈ integer_centralizer_subring j ↔ j * c A = c A * j := fun A => by
    simp only [integer_centralizer_subring, Subring.mem_comap, Subring.mem_centralizer_iff, Set.mem_singleton_iff,
      forall_eq, c]
  have hpos : (jᵀ * c E).PosDef := h.positive
  obtain ⟨U, hU, hS⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hpos.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hS
  have hsym : jᵀ * c E = -(c E * j) := by
    have e := hpos.isHermitian.eq
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose, ← hct,
      h.alternating, map_neg,
      neg_mul] at e
    exact e.symm
  have hE : ∀ A, c E * c (E⁻¹ * Aᵀ * E) = (c A)ᵀ * c E := fun A => by
    rw [← map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ h.det_is_unit,
      Matrix.one_mul, map_mul, hct]
  have hT : ∀ a : integer_centralizer_subring j, jᵀ * (c a)ᵀ = (c a)ᵀ * jᵀ := fun a => by
    rw [← transpose_mul, ← transpose_mul, (hmem _).1 a.2]
  have hadj : ∀ a : integer_centralizer_subring j, E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E ∈ integer_centralizer_subring j := fun a => by
    refine (hmem _).2 ((((isUnit_iff_isUnit_det E).2 h.det_is_unit).map c).mul_left_cancel
      (neg_injective ?_))
    rw [← Matrix.mul_assoc, ← neg_mul, ← hsym, Matrix.mul_assoc, hE, ← Matrix.mul_assoc (c E), hE,
      Matrix.mul_assoc,
      ← mul_neg, ← hsym, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT]
  obtain ⟨U, rfl⟩ := hU
  let φ : integer_centralizer_subring j →+* Matrix κ κ ℝ :=
    (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct U)).comp (c.comp (integer_centralizer_subring j).subtype)
  have hφ : ∀ a, φ a = U * c a * (U⁻¹ :) := fun _ => rfl
  have pred_trace : ∀ a, (φ a).trace = (a : Matrix κ κ ℤ).trace := fun a => by
    rw [hφ, trace_mul_cycle, Units.inv_mul, Matrix.one_mul]
    simp [c, trace]
  refine (exists_frobenius_with_adjoint_and_norm_sq φ (fun a b hab => ?_) (fun a => ⟨_, hadj a⟩) (fun a => ?_)
    fun a => ⟨_, pred_trace a⟩).imp fun F ⟨hF, hn⟩ => ⟨fun a => by rw [hF], fun a => by rw [hn, pred_trace]; rfl⟩
  · rw [hφ, hφ, Units.mul_left_inj, Units.mul_right_inj] at hab
    exact Subtype.ext (map_injective Int.cast_injective hab)
  · refine ((isUnit_transpose _).2 U.isUnit).mul_left_cancel ?_
    have e : U.valᵀ * U.val * c (E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E) = (c a)ᵀ * (U.valᵀ * U.val) := by
      rw [← hS, Matrix.mul_assoc, hE, ← Matrix.mul_assoc, hT, Matrix.mul_assoc]
    rw [← transpose_mul, hφ, hφ, Units.inv_mul_cancel_right, transpose_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, e,
      ← Matrix.mul_assoc, Units.mul_inv_cancel_right]

end matrix_quadratic_forms

section

open multivariate_polynomial_homogeneous.computable_height_bounds
namespace matrix_quadratic_forms

open Matrix lattice_embedding_norm_bounds

theorem aux_t_expression_a_is_computable : Computable aux_t_expression := by
  have hρ : Computable fun t : ℕ => (t + 2) ^ t :=
    computable_function_closure_alt.computable_pow_computable_function_closure_alt (computable_function_closure_alt.computable_add_computable_function_closure_alt .id (.const 2)) .id
  have hd : Computable factorial_t_times_t2_pow_t :=
    computable_function_closure_alt.computable_factorial_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt
      (computable_function_closure_alt.computable_factorial_computable_function_closure_alt .id) (computable_function_closure_alt.computable_pow_computable_function_closure_alt
      (computable_function_closure_alt.computable_add_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt .id .id) (.const 1)) .id))
  have hi : Computable two_t_t2_pow_t :=
    computable_function_closure_alt.computable_pow_computable_function_closure_alt (computable_function_closure_alt.computable_add_computable_function_closure_alt
    (computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt (.const 2) .id) hρ)
    (.const 1)) .id
  have hc : Computable two_m_times_m_factorial :=
    computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt (.const 2) hi)
    (computable_function_closure_alt.computable_factorial_computable_function_closure_alt hi)
  exact computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_factorial_computable_function_closure_alt .id)
    (computable_function_closure_alt.computable_pow_computable_function_closure_alt (computable_function_closure_alt.computable_add_computable_function_closure_alt
      (computable_function_closure_alt.computable_mul_computable_function_closure_alt hc (computable_function_closure_alt.computable_mul_computable_function_closure_alt .id
      (computable_function_closure_alt.computable_mul_computable_function_closure_alt (computable_function_closure_alt.computable_mul_computable_function_closure_alt hd
      (computable_function_closure_alt.computable_mul_computable_function_closure_alt hc hρ)) hρ))) (.const 1)) .id)

theorem matrix_idempotent_bound : constant_on_equiv_classes := by
  refine ⟨fun t => aux_t_expression (t * t),
    aux_t_expression_a_is_computable.comp (computable_function_closure_alt.computable_mul_computable_function_closure_alt .id .id),
    fun κ _ _ j E t hκ hE hS e he partial_diag_product => ?_⟩
  obtain ⟨F, adjoint, norm⟩ := hE.positive_definite_adjoint_embedding
  have modular_form_existence_from_growth : F.modular_form_existence_property (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀,
      (AddSubgroup.mem_map_iff_mem (f := (integer_centralizer_subring j).subtype.toAddMonoidHom)
      Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_),
      rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans
      (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hx, hw⟩ := modular_form_existence_from_growth.idempotent_factorial_bound
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext partial_diag_product)
  have key : (w : Matrix κ κ ℤ) * E⁻¹ * ∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k =
      (aux_t_expression (t * t)).factorial • e := by
    rw [mul_assoc, Finset.mul_sum]
    simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul,
      adjoint, mul_assoc]
      using congrArg Subtype.val hw
  refine ⟨∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k, ?_, ?_, ?_, fun v y hy =>
    ⟨((w : Matrix κ κ ℤ) * E⁻¹) *ᵥ y, ?_⟩⟩
  · simp [transpose_sum, hE.alternating, mul_assoc]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      rw [mul_assoc, show _ * e = _ from congrArg Subtype.val (hx k)]
  · change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
    rw [map_sum, Finset.mul_sum]
    refine posSemidef_sum _ fun k _ => ?_
    have c : j * _ = _ * j := (x k).2 j rfl
    convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix
      (x k : Matrix κ κ ℤ))
      using 1
    rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc,
      ← mul_assoc,
      ← transpose_mul, c, transpose_mul]
    rfl
  · have c := congrArg (fun A => (Int.castRingHom ℝ).mapMatrix A *ᵥ v) key
    simp only [map_mul _ (_ * _), map_nsmul, ← mulVec_mulVec, smul_mulVec] at c
    refine c.symm.trans (funext fun i => ?_)
    rw [show (Int.castRingHom ℝ).mapMatrix _ *ᵥ v = _ from hy]
    exact ((Int.castRingHom ℝ).map_mulVec _ y i).symm

end matrix_quadratic_forms

end
