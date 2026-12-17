import Proofs.wronskian_transcendence

noncomputable section

namespace bounded_height_framework.algebraic_independence_derivations

open IntermediateField Module

section conditional_aeval_evaluation

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def restrict_to_k_derivation (L : IntermediateField F K) (δ : Derivation F K K) (h : ∀ a ∈ L, δ a = 0) :
    Derivation L K K where
  toFun := δ
  map_add' := δ.map_add
  map_smul' c x := by
    change δ ((c : K) * x) = (c : K) * δ x
    rw [δ.leibniz, h _ c.2]
    simp
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

@[simp]
theorem restrict_to_k_derivation_apply (L : IntermediateField F K) (δ : Derivation F K K) (h : ∀ a ∈ L, δ a = 0)
    (a : K) : restrict_to_k_derivation L δ h a = δ a := rfl

theorem derivation_vanishes_on_algebraic_algebraic_independence_derivations_3 [CharZero F] (δ : Derivation F K K) {a : K}
    (ha : IsAlgebraic F a) : δ a = 0 := by
  have hs : (minpoly F a).Separable := (minpoly.irreducible ha.isIntegral).separable
  have h0 := δ.map_aeval (minpoly F a) a
  rw [minpoly.aeval, δ.map_zero] at h0
  exact (smul_eq_zero.1 h0.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval F a))

def affine_open_ring_hom (δ : Derivation F K K) : IntermediateField F K where
  carrier := {a | δ a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    simp [δ.leibniz, ha, hb]
  one_mem' := δ.map_one_eq_zero
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    simp [ha, hb]
  zero_mem' := δ.map_zero
  algebraMap_mem' c := δ.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    simp [δ.leibniz_inv, ha]

theorem derivation_vanishing_on_basis [CharZero F] {ι : Type} {z : ι → K}
    (hz : IsTranscendenceBasis F z) (δ : Derivation F K K) (h : ∀ i, δ (z i) = 0) : δ = 0 := by
  have hL : ∀ a ∈ adjoin F (Set.range z), δ a = 0 := fun a ha =>
    (adjoin_le_iff (T := affine_open_ring_hom δ)).2 (by rintro _ ⟨i, rfl⟩; exact h i) ha
  have := hz.isAlgebraic_field
  ext a
  simpa using derivation_vanishes_on_algebraic_algebraic_independence_derivations_3 (restrict_to_k_derivation _ δ hL) (Algebra.IsAlgebraic.isAlgebraic a)

end conditional_aeval_evaluation

section Dual

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def jacobian_matrix_algebraic_independence_derivations_3 (b : Fin n → Derivation ℚ K K) (z : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun l j => b l (z j)

theorem jacobian_determinant_nonzero_algebraic_independence_derivations_3 (b : Basis (Fin n) K (Derivation ℚ K K)) {z : Fin n → K}
    (hz : IsTranscendenceBasis ℚ z) : (jacobian_matrix_algebraic_independence_derivations_3 b z).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, fatou_component⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  apply hc
  have hδ : (∑ l, c l • b l) = 0 := by
    apply derivation_vanishing_on_basis hz
    intro j
    have := congrFun fatou_component j
    simpa [jacobian_matrix_algebraic_independence_derivations_3, Matrix.vecMul, dotProduct] using this
  exact funext fun l => Fintype.linearIndependent_iff.1 b.linearIndependent c hδ l

def global_map (b : Fin n → Derivation ℚ K K) (z : Fin n → K) : Fin n → Derivation ℚ K K :=
  fun i => ∑ l, (jacobian_matrix_algebraic_independence_derivations_3 b z)⁻¹ i l • b l

theorem dual_jacobian_identity (b : Fin n → Derivation ℚ K K) (z u : Fin n → K) :
    jacobian_matrix_algebraic_independence_derivations_3 (global_map b z) u = (jacobian_matrix_algebraic_independence_derivations_3 b z)⁻¹ * jacobian_matrix_algebraic_independence_derivations_3 b u := by
  ext i j
  simp [jacobian_matrix_algebraic_independence_derivations_3, global_map, Matrix.mul_apply]

theorem dual_jacobian_at_basis_is_identity (b : Basis (Fin n) K (Derivation ℚ K K)) {z : Fin n → K}
    (hz : IsTranscendenceBasis ℚ z) : jacobian_matrix_algebraic_independence_derivations_3 (global_map b z) z = 1 := by
  rw [dual_jacobian_identity]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (jacobian_determinant_nonzero_algebraic_independence_derivations_3 b hz))

theorem dual_jacobian_determinant_formula (b : Fin n → Derivation ℚ K K) (z u : Fin n → K) :
    (jacobian_matrix_algebraic_independence_derivations_3 (global_map b z) u).det = ((jacobian_matrix_algebraic_independence_derivations_3 b z).det)⁻¹ * (jacobian_matrix_algebraic_independence_derivations_3 b u).det := by
  rw [dual_jacobian_identity, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

end Dual

end bounded_height_framework.algebraic_independence_derivations
