import Proofs.valuation_eighth_root_bounds

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ)

theorem cross_product_identity_valuation_derivation_core (c : Fin 4 → F) (k l m : Fin 4) :
    c m * pairwise_wronskian D c k l = c k * pairwise_wronskian D c m l + c l * pairwise_wronskian D c k m := by
  simp only [pairwise_wronskian]; ring

theorem valuation_symmetry_valuation_derivation_core (c : Fin 4 → F) (k l : Fin 4) : v (pairwise_wronskian D c k l) = v (pairwise_wronskian D c l k) := by
  have : pairwise_wronskian D c k l = -pairwise_wronskian D c l k := by simp only [pairwise_wronskian]; ring
  rw [this, Valuation.map_neg]

theorem valuation_power_identity_valuation_derivation_core [CharZero F] (c : Fin 4 → F) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 7 * pairwise_wronskian D c 2 3 = c 0 ^ 7 * pairwise_wronskian D c 0 3 - c 1 ^ 7 * pairwise_wronskian D c 1 3 := by
  have hD : D (c 0 ^ 8 + c 3 ^ 8) = D (c 1 ^ 8 + c 2 ^ 8) := by rw [e]
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  push_cast at hD
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by exact_mod_cast (by norm_num : (8 : ℕ) ≠ 0)
  have h' : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    apply mul_left_cancel₀ z_sub_x_ne_zero
    linear_combination hD
  simp only [pairwise_wronskian]
  linear_combination -(D (c 3)) * e + c 3 * h'

def max_valuation_of_d (c : Fin 4 → F) : Γ := Finset.univ.sup fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D c q.1 q.2)

theorem d_valuation_bounded_by_max (c : Fin 4 → F) (k l : Fin 4) : v (pairwise_wronskian D c k l) ≤ max_valuation_of_d D v c :=
  Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (k, l))

theorem max_valuation_attained_valuation_derivation_core_2 (c : Fin 4 → F) : ∃ k l, v (pairwise_wronskian D c k l) = max_valuation_of_d D v c := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D c q.1 q.2))
  exact ⟨q.1, q.2, hq.symm⟩

theorem f_equals_max_valuation_div_square (c : Fin 4 → F) : pair_sup D v c = max_valuation_of_d D v c / norm_sup v c ^ 2 := rfl

end
end bounded_height_framework.valuation_derivation_core
