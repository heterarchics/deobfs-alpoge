module
public import Proofs.bounded_poly_mobius_data

@[expose] public section

namespace bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3

theorem nat_pow_monotone_algebraic_height_bounds_5 {X X' b b' : ℕ} (hX : 1 ≤ X) (h_idempotent_eq : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left h_idempotent_eq b')

theorem choice_admissibility.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : choice_admissibility X b P) (hX : 1 ≤ X)
    (h_idempotent_eq : X ≤ X') (hb : b ≤ b') : choice_admissibility X' b' P :=
  ⟨h.1.trans hb, h.2.trans (nat_pow_monotone_algebraic_height_bounds_5 hX h_idempotent_eq hb)⟩

theorem poly_of_mv_poly_bounded_algebraic_height_bounds_5.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : poly_of_mv_poly_bounded_algebraic_height_bounds_5 X b q) (hX : 1 ≤ X) (h_idempotent_eq : X ≤ X') (hb : b ≤ b') : poly_of_mv_poly_bounded_algebraic_height_bounds_5 X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX h_idempotent_eq hb⟩

def galois_descent_data_galois_descent_heights.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : galois_descent_data_galois_descent_heights X b s r a) (hX : 1 ≤ X) (h_idempotent_eq : X ≤ X')
    (hb : b ≤ b') : galois_descent_data_galois_descent_heights X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (nat_pow_monotone_algebraic_height_bounds_5 hX h_idempotent_eq hb),
    fun i j => (S.inv.2.2.2 i j).trans (nat_pow_monotone_algebraic_height_bounds_5 hX h_idempotent_eq hb)⟩
  scale := S.scale
  scale_nonzero_bound := ⟨S.scale_nonzero_bound.1, S.scale_nonzero_bound.2.trans (nat_pow_monotone_algebraic_height_bounds_5 hX h_idempotent_eq hb)⟩
  eqn := S.eqn
  monic_height_bound := fun i => ⟨(S.monic_height_bound i).1, (S.monic_height_bound i).2.1.mono hX h_idempotent_eq hb, (S.monic_height_bound i).2.2⟩

theorem monotonicity_property_holds : monotonicity_property_algebraic_height_bounds_5 :=
  ⟨fun _ _ _ _ _ _ _ _ S hX h_idempotent_eq hb => ⟨S.mono (by omega) h_idempotent_eq hb, rfl⟩,
    fun _ _ _ _ _ _ hX h_idempotent_eq hκ ⟨H, h0, hs, he⟩ => ⟨H, h0, hs.mono (by omega) h_idempotent_eq hκ, he⟩⟩

end bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3
