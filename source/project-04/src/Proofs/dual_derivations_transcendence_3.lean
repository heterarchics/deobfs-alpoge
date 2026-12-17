import Proofs.derivation_valuation_extension_2
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

noncomputable section
namespace derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
open IntermediateField transcendence_bounded_freeness.dual_pair_separation.J Set
open scoped IntermediateField.algebraAdjoinAdjoin
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem adjoin_separable {z : σ → K} (h : IsTranscendenceBasis k z) : Algebra.IsSeparable (adjoin k (range z)) K := by
  have := h.isAlgebraic_field
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  infer_instance

open MvPolynomial in
theorem existence_of_dual_derivations_valuation_bound_transcendence_basis_replacement [DecidableEq σ] {z : σ → K} (h : IsTranscendenceBasis k z) :
    ∃ D : σ → Derivation k K K, ∀ a b, D a (z b) = if a = b then 1 else 0 := by
  let R := Algebra.adjoin k (range z)
  have := adjoin_separable h
  have : Algebra.FormallyEtale R (adjoin k (range z)) := .of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyEtale (adjoin k (range z)) K := .of_isSeparable _ _
  have : Algebra.FormallyEtale R K := .comp R (adjoin k (range z)) K
  have b := KaehlerDifferential.isBaseChange_of_formallyEtale k R K
  have e : ∀ r : R, aeval z (h.1.aevalEquiv.symm r) = algebraMap R K r := fun r => by
    rw [← h.1.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
  let d : σ → Derivation k R K := fun a => .mk' ((aeval z : MvPolynomial σ k →ₐ[k] K).toLinearMap ∘ₗ
    (pderiv a : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)).toLinearMap ∘ₗ h.1.aevalEquiv.symm.toLinearMap) fun r s => by
      show aeval z (pderiv a (h.1.aevalEquiv.symm (r * s))) =
        r • aeval z (pderiv a (h.1.aevalEquiv.symm s)) + s • aeval z (pderiv a (h.1.aevalEquiv.symm r))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, e, e, Algebra.smul_def,
        Algebra.smul_def]
  refine ⟨fun a => (b.lift (d a).liftKaehlerDifferential).compDer (KaehlerDifferential.D k K), fun a c => ?_⟩
  have u : z c = algebraMap R K (h.1.aevalEquiv (X c)) := by rw [h.1.algebraMap_aevalEquiv, aeval_X]
  show b.lift (d a).liftKaehlerDifferential (KaehlerDifferential.D k K (z c)) = _
  rw [u, ← KaehlerDifferential.map_D k k R K, b.lift_eq, Derivation.liftKaehlerDifferential_comp_D]
  show aeval z (pderiv a (h.1.aevalEquiv.symm (h.1.aevalEquiv (X c)))) = _
  rw [AlgEquiv.symm_apply_apply, pderiv_X, Pi.single_apply]
  by_cases q : a = c
  · simp [q]
  · simp [q, Ne.symm q]

theorem derivation_determined_on_basis {z : σ → K} (h : IsTranscendenceBasis k z) {δ δ' : Derivation k K K} (e : ∀ b, δ (z b) = δ' (z b)) :
    δ = δ' := by
  have := adjoin_separable h
  refine Derivation.ext fun a => sub_eq_zero.1 (derivation_vanishes_on_separable_extension (δ - δ') (range z) ?_ a)
  rintro _ ⟨b, rfl⟩
  exact sub_eq_zero.2 (e b)

variable [Fintype σ] [DecidableEq σ]

theorem jacobian_multiplication_rule {z : σ → K} (h : IsTranscendenceBasis k z) {D' : σ → Derivation k K K}
    (du : ∀ a b, D' a (z b) = if a = b then 1 else 0) (D : σ → Derivation k K K) (u : σ → K) :
    wronskian_det_derivation_valuation_bounds_6 D u = wronskian_det_derivation_valuation_bounds_6 D z * wronskian_det_derivation_valuation_bounds_6 D' u := by
  have := adjoin_separable h
  exact wronskian_jacobian_factorization du (AlgHom.id k K) D u

omit [CharZero k] in
theorem jacobian_of_dual_is_one {z : σ → K} {D : σ → Derivation k K K} (du : ∀ a b, D a (z b) = if a = b then 1 else 0) : wronskian_det_derivation_valuation_bounds_6 D z = 1 := by
  rw [wronskian_det_derivation_valuation_bounds_6, ← Matrix.det_one (n := σ)]
  exact congrArg _ (Matrix.ext fun a b => (du a b).trans Matrix.one_apply.symm)

theorem nonsingular_implies_nonzero_entry {z z' : σ → K} (h : IsTranscendenceBasis k z) {D : σ → Derivation k K K}
    (du : ∀ a b, D a (z' b) = if a = b then 1 else 0) : wronskian_det_derivation_valuation_bounds_6 D z ≠ 0 := by
  obtain ⟨D', dual_deriv_bound⟩ := existence_of_dual_derivations_valuation_bound_transcendence_basis_replacement h
  exact left_ne_zero_of_mul_eq_one ((jacobian_multiplication_rule h dual_deriv_bound D z').symm.trans (jacobian_of_dual_is_one du))

section rel
variable {F L τ : Type} [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Fintype τ]
  [DecidableEq τ] {z : σ → L} {D : σ → Derivation k L L} {D' : τ → Derivation F L L} {e : τ ↪ σ}

def sqrt_expression_nr (e : τ ↪ σ) : τ ⊕ {i // i ∉ range e} ≃ σ :=
  ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans (@Equiv.sumCompl _ (· ∈ range e) (Classical.decPred _))

def to_module_map (e : τ ↪ σ) (z : σ → L) (u : τ → L) : σ → L := Sum.elim u (fun b : {i // i ∉ range e} => z b.1) ∘ (sqrt_expression_nr e).symm

omit [Field L] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] in
theorem extend_family_eval (u : τ → L) (x : τ ⊕ {i // i ∉ range e}) : to_module_map e z u (sqrt_expression_nr e x) = Sum.elim u (fun b : {i // i ∉ range e} => z b.1) x :=
  congrArg _ ((sqrt_expression_nr e).symm_apply_apply x)

omit [Fintype σ] [Fintype τ] in
theorem norm_product_eq_combined (tb : IsTranscendenceBasis k z) (du : ∀ a b, D a (z b) = if a = b then 1 else 0)
    (dual_deriv_bound : ∀ a b, D' a ((z ∘ e) b) = if a = b then 1 else 0) (hF : ∀ i ∉ range e, z i ∈ range (algebraMap F L)) (i : τ)
    (a : L) : D (e i) a = D' i a := by
  have : D (e i) = (D' i).restrictScalars k := derivation_determined_on_basis tb fun b => by
    rw [du, Derivation.restrictScalars_apply]
    by_cases hb : b ∈ range e
    · obtain ⟨j, rfl⟩ := hb
      rw [show z (e j) = (z ∘ e) j from rfl, dual_deriv_bound]
      simp
    · obtain ⟨f, hf⟩ := hF b hb
      rw [← hf, Derivation.map_algebraMap, if_neg fun q => hb ⟨i, q⟩]
  rw [this]
  rfl

omit [CharZero k] [Algebra k F] [IsScalarTower k F L] in
theorem jacobian_invariance_under_embedding (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (component_2 : ∀ i a, D (e i) a = D' i a) (u : τ → L) :
    wronskian_det_derivation_valuation_bounds_6 D (to_module_map e z u) = wronskian_det_derivation_valuation_bounds_6 D' u := by
  classical
  rw [wronskian_det_derivation_valuation_bounds_6, ← Matrix.det_submatrix_equiv_self (sqrt_expression_nr e)]
  have : (Matrix.of fun a b => D a (to_module_map e z u b)).submatrix (sqrt_expression_nr e) (sqrt_expression_nr e) =
      Matrix.fromBlocks (Matrix.of fun a b => D' a (u b)) 0 (Matrix.of fun a b => D a.1 (u b)) 1 := by
    ext x y
    rw [Matrix.submatrix_apply, Matrix.of_apply, extend_family_eval]
    rcases x with i | a <;> rcases y with j | b
    · exact component_2 i _
    · exact (du (e i) b.1).trans (if_neg fun q => b.2 ⟨i, q⟩)
    · rfl
    · refine (du a.1 b.1).trans ?_
      simp [Matrix.one_apply, Subtype.ext_iff]
  rw [this, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, wronskian_det_derivation_valuation_bounds_6]

omit [CharZero k] [DecidableEq σ] [DecidableEq τ] in
theorem transcendence_basis_restriction (tb : IsTranscendenceBasis k z) (h_teichmuller_rep : IsTranscendenceBasis F (z ∘ e)) (y : {i // i ∉ range e} → F)
    (hy : ∀ b, algebraMap F L (y b) = z b.1) : IsTranscendenceBasis k y := by
  have independent_2 : AlgebraicIndependent k y := .of_comp (IsScalarTower.toAlgHom k F L) (by
    rw [show (IsScalarTower.toAlgHom k F L) ∘ y = z ∘ Subtype.val from funext hy]
    exact tb.1.comp _ Subtype.val_injective)
  refine independent_2.isTranscendenceBasis_of_trdeg_le_of_finite ?_
  have t := trdeg_add_eq k F (A := L)
  rw [← tb.cardinalMk_eq_trdeg, ← h_teichmuller_rep.cardinalMk_eq_trdeg, ← Cardinal.mk_congr (sqrt_expression_nr e), Cardinal.mk_sum, Cardinal.lift_id,
    Cardinal.lift_id, add_comm (Cardinal.mk τ)] at t
  exact (Cardinal.eq_of_add_eq_add_right t (Cardinal.lt_aleph0_of_finite τ)).le

theorem rel_zero_explicit_form (tb : IsTranscendenceBasis k z) (h_teichmuller_rep : IsTranscendenceBasis F (z ∘ e))
    (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (component_2 : ∀ i a, D (e i) a = D' i a)
    (hF : ∀ i ∉ range e, z i ∈ range (algebraMap F L)) (O : ValuationSubring L) (o : ∀ c, algebraMap F L c ∈ O)
    (w : τ → L) (predicate_closed_under_iterate : IsTranscendenceBasis F w)
    (shift_deriv : ∀ δ : Derivation k L L, (∀ c, δ (algebraMap F L c) ∈ O) → (∀ j, δ (w j) ∈ O) → ∀ a ∈ O, δ a ∈ O)
    (u : σ → L) (hu : ∀ i, u i ∈ O) : O.valuation (wronskian_det_derivation_valuation_bounds_6 D u) ≤ O.valuation (wronskian_det_derivation_valuation_bounds_6 D' w) := by
  classical
  choose y hy using fun b : {i // i ∉ range e} => hF b.1 b.2
  have ty := transcendence_basis_restriction tb h_teichmuller_rep y hy
  have V_property_from_conditions : IsTranscendenceBasis k (to_module_map e z w) := by
    have := (ty.sumElim_comp predicate_closed_under_iterate).comp_equiv (sqrt_expression_nr e).symm
    rwa [show algebraMap F L ∘ y = fun b => z b.1 from funext hy] at this
  obtain ⟨E, lifted_point_value⟩ := existence_of_dual_derivations_valuation_bound_transcendence_basis_replacement V_property_from_conditions
  obtain ⟨Y, imaginary_part_det⟩ := existence_of_dual_derivations_valuation_bound_transcendence_basis_replacement ty
  have m : ∀ a x, E a (Sum.elim w (fun b : {i // i ∉ range e} => z b.1) x) ∈ O := fun a x => by
    rw [← extend_family_eval, lifted_point_value]
    split_ifs
    · exact one_mem O
    · exact zero_mem O
  have derivation_value_valuation_bound : ∀ a, ∀ c ∈ O, E a c ∈ O := fun a => shift_deriv _ (fun c => by
    have := adjoin_separable ty
    have q := chain_property imaginary_part_det (IsScalarTower.toAlgHom k F L) (E a) c
    simp only [IsScalarTower.coe_toAlgHom', hy] at q
    rw [q]
    exact sum_mem fun b _ => mul_mem (m a (.inr b)) (o _)) fun j => m a (.inl j)
  rw [jacobian_multiplication_rule V_property_from_conditions lifted_point_value D u, jacobian_invariance_under_embedding du component_2, map_mul]
  exact mul_le_of_le_one_right' (wronskian_valuation_bound_derivation_valuation_bounds_6 u fun s => Finset.prod_le_one' fun b _ =>
    (O.valuation_le_one_iff _).2 (derivation_value_valuation_bound _ _ (hu b)))
end rel

end derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
