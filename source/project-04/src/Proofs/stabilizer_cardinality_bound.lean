module
public import Proofs.minimal_weierstrass_equation

@[expose] public section

namespace valuation_height_bounds_4

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

omit [NumberField F] in
theorem card_bound_stabilizer_intersection (P : HeightOneSpectrum (𝓞 L)) (u : L) {n : ℕ} (hn : 0 < n)
    (hu : ∃ a : F, u ^ n = algebraMap F L a) :
    Nat.card (decomposition_group_at_height_one F P) ≤
      n * Nat.card ↥(decomposition_group_at_height_one F P ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u) := by
  classical
  obtain ⟨a, ha⟩ := hu
  set H := decomposition_group_at_height_one F P
  have h_stability : MulAction.orbit H u ⊆ ((Polynomial.nthRoots n (u ^ n)).toFinset : Set L) := by
    rintro _ ⟨σ, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
    change ((σ : L ≃ₐ[F] L) u) ^ n = u ^ n
    rw [← map_pow, ha, AlgEquiv.commutes]
  have h_orbit_card : Nat.card (MulAction.orbit H u) ≤ n := by
    rw [Nat.card_coe_set_eq]
    calc (MulAction.orbit H u).ncard
        ≤ ((Polynomial.nthRoots n (u ^ n)).toFinset : Set L).ncard :=
          Set.ncard_le_ncard h_stability (Finset.finite_toSet _)
      _ = (Polynomial.nthRoots n (u ^ n)).toFinset.card := Set.ncard_coe_finset _
      _ ≤ Multiset.card (Polynomial.nthRoots n (u ^ n)) := Multiset.toFinset_card_le _
      _ ≤ n := Polynomial.card_nthRoots n _
  have hstab : Nat.card (MulAction.stabilizer H u) =
      Nat.card ↥(H ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u) :=
    Nat.card_congr
      { toFun := fun σ => ⟨σ.1.1, σ.1.2, σ.2⟩
        invFun := fun σ => ⟨⟨σ.1, σ.2.1⟩, σ.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← hstab, ← Subgroup.card_mul_index (MulAction.stabilizer H u),
    MulAction.index_stabilizer, mul_comm]
  exact Nat.mul_le_mul_right _ h_orbit_card

end valuation_height_bounds_4
