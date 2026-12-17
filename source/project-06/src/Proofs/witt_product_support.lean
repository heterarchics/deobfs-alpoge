import Proofs.witt_vector_frobenius_product

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_vector_frobenius_product
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction

theorem support_concentration_of_coefficient_result : support_concentration_of_coefficient := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ
  have hR : additive_relation fun (m : ℕ) (w : tree_node_tree_pullback_submodule dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (geometric_sum_bound_witt_vector_filtration_construction_2 D β.1.2), hw.2⟩) (F.mem_filtration_prod hR _ fun i _ => ?_)
  obtain ⟨g, -, hg⟩ := ghost_is_polynomial_aeval hc.zero (β.1.2 + 1) (-frobenius_iterate p i ξ) (n β i)
  rw [hg]
  refine aeval_in_valuation_subring_mv_poly_coefficient_bounds (fun s => ?_) g
  by_cases hs : p ^ (β.1.2 + 1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.graded_algebra_pow β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le,
      fun β' hβ => Pi.single_eq_of_ne hβ _⟩

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_vector_frobenius_product
