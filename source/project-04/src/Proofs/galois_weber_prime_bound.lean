module
public import Proofs.lattice_scaling_weierstrass
public import Proofs.alg_closed_point_lifting
public import Proofs.lattice_torsion_points

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem galois_automorphism_lift_2 (hL : IsGalois ℚ L) (ι : L →+* ℂ) (τ : ℂ ≃+* ℂ) :
    ∃ s : L ≃ₐ[ℚ] L, ∀ x, τ (ι x) = ι (s x) := by
  let : Algebra L ℂ := ι.toAlgebra
  have : IsScalarTower ℚ L ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra]
  let τ' : ℂ ≃ₐ[ℚ] ℂ := AlgEquiv.ofRingEquiv (f := τ) fun x => by simp
  exact ⟨τ'.restrictNormal L, fun x => (τ'.restrictNormal_commutes L x).symm⟩

omit [NumberField F] in
private theorem weber_function_galois_equivariance (f : Frame W p L) (hj : j_invariant_variant W ≠ 0) (hj' : j_invariant_variant W ≠ 1728)
    (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a : F →+* L) (hsa : (s : L →+* L).comp a = a) (τ : ℂ ≃+* ℂ)
    (hτ : ∀ x, τ (f.ι x) = f.ι (s x)) {Λ : PeriodPair} {c : ℂ}
    (hΛ : period_pair_matches_invariants (W.map (f.ι.comp a)) Λ) (hc : c ≠ 0)
    (h_reduce_poly_id : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (period_pair_from_tau (f.τ a)).lattice, z = c * ω)
    (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp a)) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
      point_map_of_curve_eq (τ : ℂ →+* ℂ) h (shift_vector (W.map (f.ι.comp a)) Λ (c * combined_index_map p v (f.τ a))) =
        shift_vector (W.map (f.ι.comp a)) Λ (c * combined_index_map p ((ε • f.S s a) *ᵥ v) (f.τ a)) := by
  have key : ∀ b, (s : L →+* L).comp a = b → ∀ (def_x : period_pair_matches_invariants (W.map (f.ι.comp b)) Λ)
      (lattice_char : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (period_pair_from_tau (f.τ b)).lattice, z = c * ω)
      (h₂ : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp b)),
      ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
        point_map_of_curve_eq (τ : ℂ →+* ℂ) h₂
            (shift_vector (W.map (f.ι.comp a)) Λ (c * combined_index_map p v (f.τ a))) =
          shift_vector (W.map (f.ι.comp b)) Λ (c * combined_index_map p ((ε • f.S s a) *ᵥ v) (f.τ b)) := by
    rintro b rfl def_x lattice_char h₂
    exact tau_twist_weierstrass_coord f hj hj' hp s a τ hτ hΛ hc h_reduce_poly_id def_x hc lattice_char h₂
  exact key a hsa hΛ h_reduce_poly_id h

theorem prime_lower_bound_from_fixed_field {B : ℕ → ℕ} (hB : add_order_bound_j_invariant_torsion B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : j_invariant_variant W ≠ 0) (hj' : j_invariant_variant W ≠ 1728) (preservation : cm_by_integer_multiplication W) (hp : 1000 ≤ p) (a : F →+* L)
    (H : Subgroup (L ≃ₐ[ℚ] L)) (hH : ∀ s ∈ H, (s : L →+* L).comp a = a ∧ is_scalar_matrix (f.S s a)) {m : ℕ}
    (hm : finrank ℚ (IntermediateField.fixedField H) ≤ m) : p ≤ B m := by
  have := f.exists_galois_extension_containing_all_shift_preimages
  set K := IntermediateField.fixedField H
  have haK : ∀ x, a x ∈ K := fun x => (IntermediateField.mem_fixedField_iff H _).2 fun s hs =>
    RingHom.congr_fun (hH s hs).1 x
  let a' : F →+* K := a.codRestrict K.toSubfield haK
  let κ : K →+* ℂ := f.ι.comp (algebraMap K L)
  have hκ : κ.comp a' = f.ι.comp a := rfl
  obtain ⟨Λ, c, hΛ, hc, h_reduce_poly_id⟩ := period_pair_lattice_scaling f hΔ a
  obtain ⟨e, ⟨he, -⟩, aeval_height_bound_height_valuation_bounds⟩ := torsion_points_via_scaled_lattice (f.τ a) p hΛ hc h_reduce_poly_id
  have hP : addOrderOf (e (Pi.single 0 1)) = p := by
    refine addOrderOf_eq_prime ?_ ?_
    · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, map_zero]
    · rw [Ne, ← map_zero e, he.eq_iff]
      exact fun h0 => (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congr_fun h0 0)
  rw [← hP]
  refine addOrder_bounded_by_function hB hΔ preservation (f.ι.comp a) a' κ hκ hm _ (by rw [hP]; exact
    (Fact.out : p.Prime).pos) ?_
  intro τ h h_quaternion_member
  obtain ⟨s, hs⟩ := galois_automorphism_lift_2 f.exists_galois_extension_containing_all_shift_preimages f.ι τ
  have h_exp_bound_10 : s ∈ H := by
    rw [← IntermediateField.fixingSubgroup_fixedField H]
    rintro ⟨x, hx⟩
    exact f.ι.injective ((hs x).symm.trans (h_quaternion_member ⟨x, hx⟩))
  obtain ⟨hsa, d, hd⟩ := hH s h_exp_bound_10
  obtain ⟨ε, -, hε⟩ := weber_function_galois_equivariance f hj hj' hp s a hsa τ hs hΛ hc h_reduce_poly_id h
  have h1 := hε (Pi.single 0 1)
  rw [← aeval_height_bound_height_valuation_bounds, ← aeval_height_bound_height_valuation_bounds] at h1
  rw [h1, hd, smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← ZMod.natCast_zmod_val (ε * d), Nat.cast_smul_eq_nsmul, map_nsmul]
  exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _

end valuation_height_bounds_4.entropy_structure
