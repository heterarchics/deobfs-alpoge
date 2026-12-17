import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val

open Module reduced_basis_valuation IntermediateField Polynomial
open scoped NNReal Classical

theorem valuation_condition_g : val_condition_g := by
  intro hRS h_mem_t_4 hH h_nm hP k K _ _ _ _ X s b hb β η hη
  obtain ⟨p, hp, -⟩ := hP k β s b hb.inj
  have hsum : ∑ i, int_to_zmod_reduction X (b i) η = 0 := (hRS k K X s b hb η hη).1
  have alternative_bound_from_bundle_holds : 0 ≤ pairwise_sup_bound (weight_function_sieve_bilinear_intersection_axioms β) X b 2 η :=
    (hH k K X s b hb (weight_function_sieve_bilinear_intersection_axioms β) (fun a => (β a).2) (by simp [weight_function_sieve_bilinear_intersection_axioms]) (fun a a' => by simp [weight_function_sieve_bilinear_intersection_axioms]) 2 η hη 1).2.1
  refine ⟨fun π => if π.2 = p π.1 then
    (b π.1 - b π.2) * (∑ l with β (b l - b π.1) < β (b π.1 - b π.2), int_to_zmod_reduction X (b l) η) else 0, ?_, ?_⟩
  · intro π
    dsimp only
    split_ifs with h
    · by_cases kernel_nonzero : π.1 = π.2
      · simpa [kernel_nonzero] using alternative_bound_from_bundle_holds
      have hpos : (0 : ℝ) < β (b π.1 - b π.2) := by
        have : b π.1 - b π.2 ≠ 0 := sub_ne_zero.2 (fun e => kernel_nonzero (hb.inj e))
        exact_mod_cast (Valuation.pos_iff β).2 this
      have hd := (h_nm k K X s b hb β η hη (b π.1) _ hpos).1
      have hle : g_image_finset (weight_function_sieve_bilinear_intersection_axioms β) X b 2 η (b π.1) (β (b π.1 - b π.2)) ≤ pairwise_sup_bound (weight_function_sieve_bilinear_intersection_axioms β) X b 2 η :=
        le_ciSup (f := fun π : Fin s × Fin s => g_image_finset (weight_function_sieve_bilinear_intersection_axioms β) X b 2 η (b π.1) (weight_function_sieve_bilinear_intersection_axioms β (b π.1 - b π.2)))
          (Set.finite_range _).bddAbove π
      simp only [NNReal.coe_lt_coe] at hd
      rw [map_mul, NNReal.coe_mul, mul_comm]
      exact hd.trans hle
    · simpa using alternative_bound_from_bundle_holds
  · intro u
    rw [(h_mem_t_4 k K X s b hb η hη).2.2.2 u, hp u _ hsum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hi : b i - b (p i) = 0
    · have : i = p i := hb.inj (sub_eq_zero.1 hi)
      rw [← this]
      simp
    · simp only [conditional_on_K_parameters]
      rw [← mul_assoc, div_mul_cancel₀ _ hi]

end bounded_height_framework.scheme_height_bounds.Val
