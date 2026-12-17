module
public import Proofs.height_lattice_inequality_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {K : Type} [Field K] [NumberField K]

open Classical in
theorem log_conductor_insert_bound (T : Finset (FinitePlace K)) (v : FinitePlace K) :
    Real.log (product_abs_norms_finite_places (insert v T)) ≤
      Real.log (product_abs_norms_finite_places T) + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  have hN : ∀ v' : FinitePlace K, (1 : ℝ) ≤ (Ideal.absNorm v'.maximalIdeal.asIdeal : ℝ) := fun v' =>
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v'.maximalIdeal.ne_bot))
  have hpos : 0 < product_abs_norms_finite_places T := Finset.prod_pos fun v' _ => one_pos.trans_le (hN v')
  by_cases boolean_component_weight : v ∈ T
  · rw [Finset.insert_eq_of_mem boolean_component_weight]
    linarith [Real.log_nonneg (hN v)]
  · unfold product_abs_norms_finite_places at hpos ⊢
    rw [Finset.prod_insert boolean_component_weight, Real.log_mul (one_pos.trans_le (hN v)).ne' hpos.ne']
    linarith

open Classical in
theorem finite_place_height_inequality_holds : finite_place_height_inequality := by
  intro K _ _ m hm y hy hu T hT v
  have hm0 : 0 < m := by omega
  haveI : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l, v (y l) = finite_place_sup_norm v y := exists_eq_ciSup_of_finite
  have hT' : ∀ v' : FinitePlace K, (∃ l l', v' (y l) ≠ v' (y l')) → v' ∈ insert v T :=
    fun v' h => Finset.mem_insert_of_mem (hT v' h)
  refine ⟨fun _ => (0 : Fin (m + 1)).succAbove,
    fun v' => (if v' = v then l₀.succ else 0 : Fin (m + 1)).succAbove,
    ⟨fun _ => linear_independent_succ_above_height_and_lattice_definitions_3 m 0,
      fun _ _ => linear_independent_succ_above_height_and_lattice_definitions_3 m _⟩, ?_, log_conductor_insert_bound T v⟩
  have hinf : ∀ w : InfinitePlace K, ∑ i : Fin m,
      (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w y / w (unit_vector_matrix m ((0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w y / w (y j)) := by
    intro w
    simp only [Fin.succAbove_zero_apply, dot_product_succ_above_j]
  have hfin : ∀ v' : FinitePlace K, ∑ i : Fin m, Real.log (finite_place_sup_norm v' y /
      v' (unit_vector_matrix m ((if v' = v then l₀.succ else 0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, Real.log (finite_place_sup_norm v' y / v' (y j)) +
        if v' = v then Real.log (finite_place_sup_norm v y / v (∑ l, y l)) else 0 := by
    intro v'
    have h := succ_above_sum_reindex
      (fun r => Real.log (finite_place_sup_norm v' y / v' (unit_vector_matrix m r ⬝ᵥ y))) (if v' = v then l₀.succ else 0)
    rw [h]
    simp only [dot_product_succ_above_j, dot_product_succ_above_zero]
    by_cases boolean_component_weight : v' = v
    · rw [if_pos boolean_component_weight, if_pos boolean_component_weight, boolean_component_weight, dot_product_succ_above_j, ← hl₀,
        div_self ((FinitePlace.pos_iff (w := v)).mpr (hy l₀)).ne', Real.log_one, sub_zero]
    · rw [if_neg boolean_component_weight, if_neg boolean_component_weight, dot_product_succ_above_zero, sub_self]
  have key := product_formula_weighted_log_sum y hy (insert v T) hT' hm0
  unfold normalized_log_sum_height_and_lattice_definitions degree_weight_finsupp
  simp only [hinf, hfin]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_insert_self v T), ← add_assoc, key]
  apply le_of_eq
  ring

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
