import Mathlib
import Proofs.place_valuation_weight
import Proofs.root_derivative_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

open Polynomial

namespace C

theorem generic_fiber_splits_instance : height_comparison_framework.valuation_compatible_data.mv_poly_subst_adjoin := by
  intro L _ _ m product_finite_type h_transcendental_cond
  classical
  obtain ⟨⟨hfin, hcard⟩, last_component_3⟩ := height_comparison_framework.mv_poly_subst_adjoin h_transcendental_cond
  have kernel_nonzero : product_finite_type ≠ 0 := h_transcendental_cond.1.ne_zero
  have hlc : product_finite_type.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 kernel_nonzero
  refine ⟨product_finite_type.leadingCoeff.roots.toFinset ∪ hfin.toFinset.image Prod.fst, ?_, ?_⟩
  · have h1 : product_finite_type.leadingCoeff.roots.toFinset.card ≤ m :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        ((C.total_degree_le_iff_coeff_degree_le.mp le_rfl product_finite_type.natDegree).trans h_transcendental_cond.2.2.1))
    have h2 : (hfin.toFinset.image Prod.fst).card ≤ 2 * m ^ 3 :=
      Finset.card_image_le.trans (by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard)
    have := Finset.card_union_le product_finite_type.leadingCoeff.roots.toFinset (hfin.toFinset.image Prod.fst)
    omega
  · intro x hx homogeneous_submodule_as_span
    rw [Finset.mem_union, not_or] at hx
    have rank_subset_le : product_finite_type.leadingCoeff.eval x ≠ 0 := fun h0 =>
      hx.1 (Multiset.mem_toFinset.2 ((mem_roots hlc).2 h0))
    have hno : ∀ y, (x, y) ∈ bivariate_zero_set product_finite_type → (x, y) ∉ bivariate_zero_set (derivative product_finite_type) := fun y h1 h2 =>
      hx.2 (Finset.mem_image.2 ⟨(x, y), (Set.Finite.mem_toFinset hfin).2 ⟨h1, h2⟩, rfl⟩)
    have hfne : ef product_finite_type x ≠ 0 := C.primitive_map_nonzero h_transcendental_cond x
    have h_set_eq_singleton : (↑(matrix_factorization_consequence product_finite_type x) : Set L) = {y : L | (x, y) ∈ bivariate_zero_set product_finite_type} := by
      ext y
      rw [Finset.mem_coe]
      unfold matrix_factorization_consequence
      rw [Multiset.mem_toFinset, mem_roots hfne, IsRoot.def]
      unfold ef
      rw [map_evalRingHom_eval]
      exact Iff.rfl
    rw [← Set.ncard_coe_finset, h_set_eq_singleton]
    exact last_component_3 x rank_subset_le homogeneous_submodule_as_span hno

end C

end height_comparison_framework
