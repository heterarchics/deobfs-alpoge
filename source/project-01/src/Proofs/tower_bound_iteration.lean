import Mathlib

set_option autoImplicit false
namespace transcendence_main_conjectures.main_existence_and_tower_bounds
def weighted_root_sum (c : ℕ → ℕ) (δ : ℕ) : ℕ := c (δ + (c (δ + 1) + 1) * 2 + 1) + (δ + (c (δ + 1) + 1) * 2)
def mollified_bound (T n : ℕ) : ℕ := 2 ^ ((T + 1) * n) * (T + 1)
theorem construct_submodule_family {a e T : ℕ} (h : a ≤ T) (h' : e ≤ T) (n : ℕ) : 2 ^ a * (mollified_bound T n + e + 1) ≤ mollified_bound T (n + 1) := by
  have l : T + 1 ≤ mollified_bound T n := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have : mollified_bound T (n + 1) = 2 ^ T * (mollified_bound T n + mollified_bound T n) := by unfold mollified_bound; ring
  rw [this]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos h) (by omega)
theorem combine_x (c : ℕ → ℕ) (n δ : ℕ) : δ ≤ (weighted_root_sum c)^[n] δ := Function.id_le_iterate_of_id_le (f := weighted_root_sum c) (fun x => show x ≤ weighted_root_sum c x by unfold weighted_root_sum; omega) n δ
theorem computable_tower_composition {c : ℕ → ℕ} (h : Computable c) : Computable fun σ => mollified_bound ((weighted_root_sum c)^[2 ^ σ + 1] (7 * σ + 2)) (2 ^ σ + 1) := by
  have ad := Primrec.nat_add.to_comp
  have mu := Primrec.nat_mul.to_comp
  have power_sum_product_bound := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have coeff_map_sum := Computable.succ
  have m : Computable fun δ => δ + (c (δ + 1) + 1) * 2 := ad.comp .id (mu.comp (coeff_map_sum.comp (h.comp coeff_map_sum)) (.const 2))
  have p : Computable (weighted_root_sum c) := ad.comp (h.comp (coeff_map_sum.comp m)) m
  have n : Computable fun σ : ℕ => 2 ^ σ + 1 := coeff_map_sum.comp (power_sum_product_bound.comp (.const 2) .id)
  have e : ∀ k x, Nat.rec (motive := fun _ => ℕ) x (fun _ y => weighted_root_sum c y) k = (weighted_root_sum c)^[k] x := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  have t : Computable fun σ => (weighted_root_sum c)^[2 ^ σ + 1] (7 * σ + 2) + 1 := coeff_map_sum.comp ((Computable.nat_rec n (ad.comp (mu.comp (.const 7) .id) (.const 2)) (h := fun _ q => weighted_root_sum c q.2)
    (p.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun σ => e (2 ^ σ + 1) (7 * σ + 2))
  exact mu.comp (power_sum_product_bound.comp (.const 2) (mu.comp t n)) t
end transcendence_main_conjectures.main_existence_and_tower_bounds
