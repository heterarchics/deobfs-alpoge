module
public import Mathlib

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.transitive_chain_implication

theorem automorphism_fixed_point_order_bound {E : Type} [Field E] (τ : E ≃+* E) (R : Polynomial E) (hR : R ≠ 0)
    (hfix : ∀ k, τ (R.coeff k) = R.coeff k) {z : E} (hz : R.IsRoot z) : (τ ^ R.natDegree.factorial) z = z := by
  classical
  have is_unit_preserved_under_ring_map : R.map (τ : E →+* E) = R := Polynomial.ext fun k => by rw [Polynomial.coeff_map]; exact hfix k
  have bounded_integral_power_and_root : ∀ y, R.IsRoot y → R.IsRoot (τ y) := fun y hy => by
    change R.eval (τ y) = 0
    rw [← is_unit_preserved_under_ring_map, Polynomial.eval_map]
    change Polynomial.eval₂ (τ : E →+* E) ((τ : E →+* E) y) R = 0
    rw [Polynomial.eval₂_at_apply, hy.eq_zero, map_zero]
  let S := R.roots.toFinset
  have hS : ∀ y, y ∈ S ↔ R.IsRoot y := fun y => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR]
  let f : S → S := fun y => ⟨τ y, (hS _).2 (bounded_integral_power_and_root y ((hS y).1 y.2))⟩
  have hf : Function.Bijective f := Finite.injective_iff_bijective.1 fun a b h =>
    Subtype.ext (τ.injective (congrArg Subtype.val h))
  let π : Equiv.Perm S := Equiv.ofBijective f hf
  have hcard : Fintype.card S ≤ R.natDegree := by
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' R)
  have hπ : π ^ R.natDegree.factorial = 1 := by
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hcard
    rw [hc, pow_mul, ← Fintype.card_perm, pow_card_eq_one, one_pow]
  have tower_growth_result : ∀ j (y : S), ((π ^ j) y : E) = (τ ^ j) y := by
    intro j
    induction j with
    | zero => intro y; rfl
    | succ j ih =>
      intro y
      rw [pow_succ', Equiv.Perm.mul_apply]
      change τ _ = _
      rw [ih, pow_succ']
      rfl
  have := tower_growth_result R.natDegree.factorial ⟨z, (hS z).2 hz⟩
  rw [hπ] at this
  exact this.symm

end valuation_height_bounds_3.derivation_height_main.transitive_chain_implication
