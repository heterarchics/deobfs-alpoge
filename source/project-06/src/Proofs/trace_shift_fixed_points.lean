module

public import Proofs.gl2_zmod_perm_galois

@[expose] public section

namespace valuation_height_bounds_3

open scoped LinearAlgebra.Projectivization
open Matrix

section Field

variable {K : Type*} [Field K]

private lemma matrix_eq_on_linear_independent_pair {M N : Matrix (Fin 2) (Fin 2) K} {u w : Fin 2 → K}
    (hli : LinearIndependent K ![u, w]) (hu : M *ᵥ u = N *ᵥ u) (hw : M *ᵥ w = N *ᵥ w) :
    M = N := by
  let bas := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  refine Matrix.toLin'.injective (bas.ext fun i => ?_)
  fin_cases i
  · simpa [bas, coe_basisOfLinearIndependentOfCardEqFinrank] using hu
  · simpa [bas, coe_basisOfLinearIndependentOfCardEqFinrank] using hw

private lemma eigenvalue_satisfies_characteristic_polynomial {A : Matrix (Fin 2) (Fin 2) K} {v : Fin 2 → K} {e : K} (boolean_component_weight : v ≠ 0)
    (h : A *ᵥ v = e • v) : e ^ 2 - A.trace * e + A.det = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [mulVec, dotProduct, Fin.isValue, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  by_contra kernel_nonzero
  apply boolean_component_weight
  ext i
  fin_cases i
  · have : (e ^ 2 - (A 0 0 + A 1 1) * e + (A 0 0 * A 1 1 - A 0 1 * A 1 0)) * v 0 = 0 := by
      linear_combination (A 1 1 - e) * h0 - A 0 1 * h1
    simpa using (mul_eq_zero.mp this).resolve_left kernel_nonzero
  · have : (e ^ 2 - (A 0 0 + A 1 1) * e + (A 0 0 * A 1 1 - A 0 1 * A 1 0)) * v 1 = 0 := by
      linear_combination (A 0 0 - e) * h1 - A 1 0 * h0
    simpa using (mul_eq_zero.mp this).resolve_left kernel_nonzero

private lemma shifted_eigenvalue_identity {A : Matrix (Fin 2) (Fin 2) K} {v : Fin 2 → K} {e : K}
    (h : A *ᵥ v = e • v) : (2 • A - A.trace • 1) *ᵥ v = (2 * e - A.trace) • v := by
  rw [Matrix.sub_mulVec, two_nsmul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h,
    sub_smul, two_mul, add_smul]

private lemma commuting_or_anti_commuting_with_trace_shift {A B : Matrix (Fin 2) (Fin 2) K} {u w : Fin 2 → K}
    (hli : LinearIndependent K ![u, w]) {a b : K} (hu : A *ᵥ u = a • u) (hw : A *ᵥ w = b • w)
    (hB : (∃ α β : K, B *ᵥ u = α • u ∧ B *ᵥ w = β • w) ∨
      (∃ α β : K, B *ᵥ u = α • w ∧ B *ᵥ w = β • u)) :
    B * (2 • A - A.trace • 1) = (2 • A - A.trace • 1) * B ∨
      B * (2 • A - A.trace • 1) = -((2 • A - A.trace • 1) * B) := by
  have hu0 : u ≠ 0 := by simpa using hli.ne_zero 0
  have hw0 : w ≠ 0 := by simpa using hli.ne_zero 1
  have h_support_ne_univ := shifted_eigenvalue_identity hu
  have j_eq_formula := shifted_eigenvalue_identity hw
  rcases hB with ⟨α, β, h_bounded_3, bdd_above_witness⟩ | ⟨α, β, h_bounded_3, bdd_above_witness⟩
  · left
    refine matrix_eq_on_linear_independent_pair hli ?_ ?_ <;>
      simp only [← Matrix.mulVec_mulVec, h_support_ne_univ, j_eq_formula, h_bounded_3, bdd_above_witness, Matrix.mulVec_smul, smul_smul,
        mul_comm]
  have key : (a - b) * (a + b - A.trace) = 0 := by
    linear_combination eigenvalue_satisfies_characteristic_polynomial hu0 hu - eigenvalue_satisfies_characteristic_polynomial hw0 hw
  rcases mul_eq_zero.mp key with hab | hab
  · left
    obtain rfl : a = b := sub_eq_zero.mp hab
    refine matrix_eq_on_linear_independent_pair hli ?_ ?_ <;>
      simp only [← Matrix.mulVec_mulVec, h_support_ne_univ, j_eq_formula, h_bounded_3, bdd_above_witness, Matrix.mulVec_smul, smul_smul,
        mul_comm]
  · right
    refine matrix_eq_on_linear_independent_pair hli ?_ ?_ <;>
      simp only [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, h_support_ne_univ, j_eq_formula, h_bounded_3, bdd_above_witness, Matrix.mulVec_smul,
        smul_smul, ← neg_smul] <;>
      congr 1
    · linear_combination 2 * α * hab
    · linear_combination 2 * β * hab

end Field

private lemma trace_shift_commutes_with_ring_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (2 • M - M.trace • 1).map φ = 2 • M.map φ - (M.map φ).trace • 1 := by
  rw [two_nsmul, two_nsmul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two]

variable {p : ℕ} [Fact p.Prime]

private lemma projective_fixed_point_lifts_to_scalar {g : GL (Fin 2) (ZMod p)}
    {x y : ℙ (GaloisField p 2) (Fin 2 → GaloisField p 2)} (h : gl2_zmod_to_perm_galois p g x = y) :
    ∃ a : GaloisField p 2,
      (g : Matrix (Fin 2) (Fin 2) (ZMod p)).map (algebraMap (ZMod p) (GaloisField p 2)) *ᵥ x.rep =
        a • y.rep := by
  have e : gl2_zmod_to_perm_galois p g (Projectivization.mk _ x.rep x.rep_nonzero) =
      Projectivization.mk _ y.rep y.rep_nonzero := by
    rw [Projectivization.mk_rep, Projectivization.mk_rep, h]
  simp only [gl2_zmod_to_perm_galois, MonoidHom.comp_apply, MulAction.toPermHom_apply, MulAction.toPerm_apply,
    Projectivization.smul_mk] at e
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp e
  refine ⟨a, ?_⟩
  rw [ha]
  rfl

theorem two_fixed_points_commutation {g g' : GL (Fin 2) (ZMod p)}
    {x y : ℙ (GaloisField p 2) (Fin 2 → GaloisField p 2)}
    (hxy : x ≠ y) (hgx : gl2_zmod_to_perm_galois p g x = x) (hgy : gl2_zmod_to_perm_galois p g y = y)
    (hg' : gl2_zmod_to_perm_galois p g' x = x ∧ gl2_zmod_to_perm_galois p g' y = y ∨
      gl2_zmod_to_perm_galois p g' x = y ∧ gl2_zmod_to_perm_galois p g' y = x) :
    (g' : Matrix (Fin 2) (Fin 2) (ZMod p)) *
        (2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) • 1) =
      (2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) • 1) * g' ∨
    (g' : Matrix (Fin 2) (Fin 2) (ZMod p)) *
        (2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) • 1) =
      -((2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
          Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) • 1) * g') := by
  have hli := Projectivization.linearIndependent_pair_iff_ne.mpr hxy
  obtain ⟨a, ha⟩ := projective_fixed_point_lifts_to_scalar hgx
  obtain ⟨b, hb⟩ := projective_fixed_point_lifts_to_scalar hgy
  have key := commuting_or_anti_commuting_with_trace_shift hli ha hb (by
    rcases hg' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨_, _, (projective_fixed_point_lifts_to_scalar h1).choose_spec,
        (projective_fixed_point_lifts_to_scalar h2).choose_spec⟩
    · exact Or.inr ⟨_, _, (projective_fixed_point_lifts_to_scalar h1).choose_spec,
        (projective_fixed_point_lifts_to_scalar h2).choose_spec⟩)
  have hinj := Matrix.map_injective (algebraMap (ZMod p) (GaloisField p 2)).injective
    (m := Fin 2) (n := Fin 2)
  refine key.imp (fun h => hinj ?_) (fun h => hinj ?_)
  · dsimp only
    rw [Matrix.map_mul, Matrix.map_mul, trace_shift_commutes_with_ring_map]
    exact h
  · dsimp only
    rw [Matrix.map_mul, Matrix.map_neg _ (map_neg _), Matrix.map_mul, trace_shift_commutes_with_ring_map]
    exact h

end valuation_height_bounds_3
