module
public import Auxiliary.adjusted_weight_filtration
public import Auxiliary.rank_bounded_filtration_witt
public import Auxiliary.finsupp_weight_embedding
public import Auxiliary.auxiliary_degree_bound
public import Auxiliary.witt_vector_shift

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

namespace mv_poly_rename_fin

theorem N_eq_zero {p n D : ℕ} (hp : D < p) {k : Type*} [Field k] {H : MvPolynomial (V n) k}
    (hH : mv_polynomial_weight_bounded (weight_value p) D H) : ∃ H₀ : MvPolynomial (Fin n) k,
      rename (fun i => ((i, 0) : V n)) H₀ = H ∧ H₀.totalDegree ≤ D := by
  have hp0 : 0 < p := by omega
  obtain ⟨H₀, h_mem_ideal⟩ := exists_rename_eq_of_vars_subset_range H _ (Prod.mk_left_injective 0)
    fun v boolean_component_weight => by
      obtain ⟨d, hd, h_val_lt_one_6⟩ := (mem_vars_iff_mem_support v).1 boolean_component_weight
      have h1 := Finsupp.le_weight_of_ne_zero' (weight_value p) (Finsupp.mem_support_iff.1 h_val_lt_one_6)
      refine ⟨v.1, Prod.ext rfl (by_contra fun h => ?_)⟩
      have := Nat.le_self_pow (Ne.symm h) p
      have := hH d hd
      simp only [weight_value] at h1
      omega
  refine ⟨H₀, h_mem_ideal, le_trans (b := H.totalDegree) ?_
    (Finset.sup_le fun a ha => (Finset.sum_le_sum fun v _ => ?_).trans (hH a ha))⟩
  · simpa [← h_mem_ideal, rename_rename, Function.comp_def, ← Function.id_def] using
      totalDegree_rename_le Prod.fst H
  · simpa [weight_value] using Nat.le_mul_of_pos_right (a v) (pow_pos hp0 v.2)

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

end mv_poly_rename_fin
open mv_poly_rename_fin

end valuation_weight_filtration
