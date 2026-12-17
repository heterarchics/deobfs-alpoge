import Mathlib
import Proofs.bivariate_poly_degree
import Proofs.bivariate_swap_degree
import Proofs.twisted_linear_map_dim

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

open Polynomial

variable {L : Type} [Field L]

theorem mv_poly_subst_adjoin [CharZero L] {m : ℕ} {product_finite_type : L[X][X]} (h_transcendental_cond : transcendental_extension_class_derivation_conductor_valuation m product_finite_type) :
    ((bivariate_zero_set product_finite_type ∩ bivariate_zero_set (derivative product_finite_type)).Finite ∧
        (bivariate_zero_set product_finite_type ∩ bivariate_zero_set (derivative product_finite_type)).ncard ≤ 2 * m ^ 3) ∧
      ∀ x : L, product_finite_type.leadingCoeff.eval x ≠ 0 → (product_finite_type.map (evalRingHom x)).Splits →
        (∀ y : L, (x, y) ∈ bivariate_zero_set product_finite_type → (x, y) ∉ bivariate_zero_set (derivative product_finite_type)) →
        {y : L | (x, y) ∈ bivariate_zero_set product_finite_type}.ncard = bivariate_nat_degree product_finite_type := by
  classical
  refine ⟨?_, ?_⟩
  · have height_product_bound_height_invariance_and_dependence : derivative product_finite_type ∈ box m m := by
      show bivariate_swap_nat_degree (derivative product_finite_type) ≤ m ∧ bivariate_nat_degree (derivative product_finite_type) ≤ m
      refine ⟨C.total_degree_le_iff_coeff_degree_le.mpr (fun j => ?_), ?_⟩
      · rw [coeff_derivative, ← Nat.cast_succ]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_natCast, add_zero]
        exact (C.total_degree_le_iff_coeff_degree_le.mp le_rfl (j + 1)).trans h_transcendental_cond.2.2.1
      · exact (natDegree_derivative_le product_finite_type).trans ((Nat.sub_le _ _).trans h_transcendental_cond.2.2.2.2)
    have hdvd : ¬ product_finite_type ∣ derivative product_finite_type := by
      intro h
      have hb : 1 ≤ bivariate_nat_degree product_finite_type := h_transcendental_cond.2.2.2.1
      have total_coeff_degree : product_finite_type.natDegree ≠ 0 := by
        intro h0
        have : bivariate_nat_degree product_finite_type = 0 := h0
        omega
      have moller_character_formula : derivative product_finite_type ≠ 0 := fun h0 => total_coeff_degree (natDegree_eq_zero_of_derivative_eq_zero h0)
      have e1 := natDegree_le_of_dvd h moller_character_formula
      have e2 := natDegree_derivative_lt total_coeff_degree
      omega
    have hfin : (bivariate_zero_set product_finite_type ∩ bivariate_zero_set (derivative product_finite_type)).Finite := by
      by_contra hinf
      obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m ^ 2 * (m + m) + 1)
      have := main_rank_bound h_transcendental_cond height_product_bound_height_invariance_and_dependence hdvd t (fun z hz => ht hz)
      omega
    refine ⟨hfin, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have := main_rank_bound h_transcendental_cond height_product_bound_height_invariance_and_dependence hdvd hfin.toFinset (fun z hz => (Set.Finite.mem_toFinset hfin).1 hz)
    calc _ ≤ m ^ 2 * (m + m) := this
      _ = 2 * m ^ 3 := by ring
  · intro x hlc homogeneous_submodule_as_span hno
    obtain ⟨f, hf⟩ : ∃ f : L[X], f = product_finite_type.map (evalRingHom x) := ⟨_, rfl⟩
    rw [← hf] at homogeneous_submodule_as_span
    have total_coeff_degree : f.natDegree = bivariate_nat_degree product_finite_type := by
      rw [hf]
      exact natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [coe_evalRingHom])
    have hfne : f ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at total_coeff_degree
      have := h_transcendental_cond.2.2.2.1
      omega
    have aeval_homogeneous_scaling_independence_valuation : ∀ y, f.eval y = evalEval x y product_finite_type := fun y => by rw [hf, map_evalRingHom_eval]
    have tendsto_eventually : ∀ y, (derivative f).eval y = evalEval x y (derivative product_finite_type) := fun y => by
      rw [hf, derivative_map, map_evalRingHom_eval]
    have roots_nodup : f.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro y
      rw [count_roots]
      by_contra hlt
      push_neg at hlt
      obtain ⟨hr, hdr⟩ := (one_lt_rootMultiplicity_iff_isRoot hfne).1 hlt
      rw [IsRoot.def, aeval_homogeneous_scaling_independence_valuation] at hr
      rw [IsRoot.def, tendsto_eventually] at hdr
      exact hno y hr hdr
    have h_set_eq_singleton : {y : L | (x, y) ∈ bivariate_zero_set product_finite_type} = ↑f.roots.toFinset := by
      ext y
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hfne, IsRoot.def, aeval_homogeneous_scaling_independence_valuation]
      exact Iff.rfl
    rw [h_set_eq_singleton, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup roots_nodup,
      ← homogeneous_submodule_as_span.natDegree_eq_card_roots, total_coeff_degree]

end height_comparison_framework
