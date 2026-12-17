import Proofs.hahn_series_algebra

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ : ℕ}

theorem order_gap_property.exists_element_with_property_j (h : order_gap_property A γ) {j : ℕ} (hj : 2 * γ ≤ j) : ∃ y ∈ A, leading_term_at_k j y := by
  by_contra kernel_nonzero
  set G := {i : ℕ | ∀ y ∈ A, y.order ≠ -i}
  have hsub : (Finset.range (j + 1) : Set ℕ) ⊆ G ∪ (fun i => j - i) '' G := fun i hi => by
    have hi' : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
    by_contra hmem
    rw [mem_union, not_or] at hmem
    obtain ⟨y, hy, hy'⟩ := not_not.1 (mt order_neq_neg_iff.2 hmem.1)
    obtain ⟨z, hz, hz'⟩ := not_not.1 (mt (order_neq_neg_iff (j := j - i)).2 fun e => hmem.2 ⟨j - i, e, Nat.sub_sub_self hi'⟩)
    exact kernel_nonzero ⟨y * z, mul_mem hy hz, Nat.add_sub_cancel' hi' ▸ hy'.mul hz'⟩
  have hle := (encard_le_encard hsub).trans ((encard_union_le _ _).trans (add_le_add le_rfl (encard_image_le _ _)))
  rw [encard_coe_eq_coe_finsetCard, Finset.card_range, h.2, ← Nat.cast_add, Nat.cast_le] at hle
  omega

private theorem exists_element_close_to_target {m : ℕ} (h : ∀ j ≥ m, ∃ y ∈ A, leading_term_at_k j y) (y : ℂ⸨X⸩) :
    ∃ y' ∈ A, pole_bound_property (m - 1) (y - y') := by
  obtain ⟨n, hn⟩ := valuation_exists_nat y
  replace hn : pole_bound_property ((m + (n + 1) : ℕ) - 1) y := hn.mono (by omega)
  generalize n + 1 = l at hn
  induction l generalizing y with
  | zero => exact ⟨0, zero_mem _, by simpa using hn⟩
  | succ l ih =>
    obtain ⟨z, hz, hz'⟩ := h (m + l) (by omega)
    obtain ⟨w, hw, hw'⟩ := ih _ (hz'.has_finite_support_reduce (hn.mono (by omega)))
    exact ⟨_, add_mem (scalar_closure_of_R _ hz) hw, sub_sub y _ w ▸ hw'⟩

theorem order_gap_property.order_gap_yields_pole_bound (h : order_gap_property A γ) (y : ℂ⸨X⸩) : ∃ y' ∈ A, pole_bound_property (2 * γ - 1) (y - y') := by
  exact_mod_cast exists_element_close_to_target (fun _ => h.exists_element_with_property_j) y

theorem order_gap_property.gamma_zero_implies_monogenic (h : order_gap_property A 0) : ∃ T, leading_term_at_k 1 T ∧ A = Algebra.adjoin ℂ {T} := by
  obtain ⟨T, hT, hT'⟩ := h.exists_element_with_property_j (j := 1) (by omega)
  have hle : Algebra.adjoin ℂ {T} ≤ A := Algebra.adjoin_le (singleton_subset_iff.2 hT)
  refine ⟨T, hT', le_antisymm (fun y hy => ?_) hle⟩
  obtain ⟨z, hz, hz'⟩ := exists_element_close_to_target (A := Algebra.adjoin ℂ {T}) (m := 0)
    (fun j _ => ⟨T ^ j, pow_mem (Algebra.self_mem_adjoin_singleton ℂ T) j, by simpa using hT'.pow j⟩) y
  rwa [sub_eq_zero.1 (h.maps_to_zero (sub_mem hy (hle hz)) (by simpa using hz'))]

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
