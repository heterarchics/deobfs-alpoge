import Proofs.quotient_rank_degree

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem order_gap_property.subalgebra_rank_bound {A A' : Subalgebra ℂ ℂ⸨X⸩} {γ δ : ℕ} (h : order_gap_property A γ) (hle : A' ≤ A)
    (hδ : Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (A'.comap A.val)) = δ) : order_gap_property A' (γ + δ) := by
  refine ⟨fun y hy => h.1 y (hle hy), ?_⟩
  have hr := quotient_rank_formula_discriminant_fiber_algebra (subalgebra_to_linear_map A) (Subalgebra.toSubmodule (A'.comap A.val)) fun y hy => by
    rw [show y = 0 from Subtype.ext (h.maps_to_zero y.2 hy)]
    exact Submodule.zero_mem _
  have hA : {j : ℕ | ∃ y, leading_term_at_k j (subalgebra_to_linear_map A y)} = {j : ℕ | ∀ y ∈ A, y.order ≠ -j}ᶜ := by
    ext j
    rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, order_neq_neg_iff, not_not]
    exact ⟨fun ⟨y, hy⟩ => ⟨y.1, y.2, hy⟩, fun ⟨y, hy, hm⟩ => ⟨⟨y, hy⟩, hm⟩⟩
  have hA' : {j : ℕ | ∃ y ∈ Subalgebra.toSubmodule (A'.comap A.val), leading_term_at_k j (subalgebra_to_linear_map A y)} =
      {j : ℕ | ∀ y ∈ A', y.order ≠ -j}ᶜ := by
    ext j
    rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, order_neq_neg_iff, not_not]
    exact ⟨fun ⟨y, hy, hm⟩ => ⟨y.1, hy, hm⟩, fun ⟨y, hy, hm⟩ => ⟨⟨y, hle hy⟩, hy, hm⟩⟩
  rw [hδ, hA, hA', compl_sdiff_compl] at hr
  have hsub : {j : ℕ | ∀ y ∈ A, y.order ≠ -j} ⊆ {j : ℕ | ∀ y ∈ A', y.order ≠ -j} := fun j hj y hy => hj y (hle hy)
  rw [← encard_sdiff_add_encard_of_subset hsub, h.2, ← toENat_cardinalMk, ← hr, map_natCast,
    Nat.cast_add, add_comm]

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
