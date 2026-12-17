import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

open IntermediateField

private theorem adjoin_simple_is_top {k F : Type} [Field k] [Field F] [Algebra k F] (x : F) :
    adjoin k {AdjoinSimple.gen k x} = (⊤ : IntermediateField k (adjoin k {x})) :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

private noncomputable def derivation_k_linear {k F : Type} [Field k] [Field F] [Algebra k F]
    (A : Derivation ℤ F F) (hA : ∀ c : k, A (algebraMap k F c) = 0) : Derivation k F F where
  toFun := A
  map_add' := A.map_add
  map_smul' c f := by
    rw [Algebra.smul_def, A.leibniz, hA, smul_zero, add_zero, smul_eq_mul, RingHom.id_apply,
      Algebra.smul_def]
  map_one_eq_zero' := A.map_one_eq_zero
  leibniz' := A.leibniz

theorem opaque_prop_implication_chain : implication_chain_four_props := by
  intro h_n_ne_zero_2 hAlg h_symplectic_invariance k F _ _ _ hC x hx
  obtain ⟨pred_trace, hfin⟩ := h_n_ne_zero_2 k F x hx
  have := hC.char_zero_k
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : Algebra.IsAlgebraic (adjoin k {x}) F := Algebra.IsAlgebraic.of_finite _ _
  have h_trace_eq_rank : Transcendental k (AdjoinSimple.gen k x) :=
    (transcendental_algebraMap_iff (A := F) (adjoin k {x}).val.injective).mp pred_trace
  obtain ⟨A₀, h_adjoin_gen, h_adjoin⟩ := h_symplectic_invariance k (adjoin k {x}) (AdjoinSimple.gen k x) h_trace_eq_rank
    (adjoin_simple_is_top x) 0 1
  obtain ⟨A, hA, -⟩ := hAlg (adjoin k {x}) F A₀
  have integral_sq_bound : ∀ c : k, A (algebraMap k F c) = 0 := by
    intro c
    have h := hA (algebraMap k (adjoin k {x}) c)
    rw [h_adjoin_gen, Derivation.zero_apply, map_zero, map_zero] at h
    rw [← h, ← IsScalarTower.algebraMap_apply]
  refine ⟨derivation_k_linear A integral_sq_bound, ?_⟩
  change A x = 1
  have h := hA (AdjoinSimple.gen k x)
  rw [h_adjoin, map_one] at h
  exact h

end bounded_height_framework.reduced_basis_valuation
