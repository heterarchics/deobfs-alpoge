import Proofs.order_weight_cocycle_props

namespace bounded_height_framework.height_bound_conjectures_2.Order

variable {d : ℕ}

private noncomputable def sign_homomorphism_order_weight_and_properties (i : Fin d) : complex_structure_derivation_valuation_complex d →* ℤˣ :=
  PresentedGroup.toGroup (f := fun k => if k = i then -1 else 1) (by
    rintro _ ⟨k, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    split_ifs <;> decide)

private theorem sign_homomorphism_gen_eval (i k : Fin d) : sign_homomorphism_order_weight_and_properties i (gen k) = if k = i then -1 else 1 :=
  PresentedGroup.toGroup.of _

private theorem sign_homomorphism_list_eval (i : Fin d) (l : List (Fin d)) :
    sign_homomorphism_order_weight_and_properties i (product_eval l) = (-1) ^ l.count i := by
  induction l with
  | nil => simp [product_eval]
  | cons a l ih =>
    have hw : product_eval (a :: l) = gen a * product_eval l := by simp [product_eval]
    rw [hw, map_mul, ih, sign_homomorphism_gen_eval, List.count_cons]
    by_cases h : a = i
    · subst h; simp [pow_succ, mul_comm]
    · simp [h]

private theorem sign_homomorphism_finset_eval (i : Fin d) (P : Finset (Fin d)) :
    sign_homomorphism_order_weight_and_properties i (involution_of_finset P) = if i ∈ P then -1 else 1 := by
  rw [involution_of_finset, sign_homomorphism_list_eval]
  by_cases h : i ∈ P
  · rw [List.count_filter (by simpa using h), List.count_eq_one_of_mem (List.nodup_finRange d)
      (List.mem_finRange i)]
    simp [h]
  · rw [List.count_eq_zero_of_not_mem (by simp [h])]
    simp [h]

theorem subset_generator_properties_instance : subset_generator_properties := by
  intro d P
  refine ⟨fun kernel_nonzero huniv hmem => ?_, fun ideal_restriction_norm_bound => ?_⟩
  · obtain ⟨i, hi⟩ := kernel_nonzero
    obtain ⟨j, hj⟩ : ∃ j, j ∉ P := by
      by_contra h
      exact huniv (Finset.eq_univ_iff_forall.mpr fun j => not_not.mp (not_exists.mp h j))
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hi' := congrArg (sign_homomorphism_order_weight_and_properties i) hn
    have hj' := congrArg (sign_homomorphism_order_weight_and_properties j) hn
    rw [map_zpow, sign_homomorphism_finset_eval, sign_homomorphism_finset_eval] at hi' hj'
    simp only [hi, hj, Finset.mem_univ, ↓reduceIte] at hi' hj'
    rw [hi'] at hj'
    exact absurd hj' (by decide)
  · have hsplit : (List.finRange d).filter (· ∈ P) ++ (List.finRange d).filter (· ∈ Pᶜ) =
        List.finRange d := by
      have dg_deg_bot_eq := List.filter_append_perm (fun x => decide (x ∈ P)) (List.finRange d)
      have hc : (List.finRange d).filter (· ∈ Pᶜ) =
          (List.finRange d).filter (fun x => !decide (x ∈ P)) :=
        List.filter_congr (by simp)
      rw [hc]
      refine dg_deg_bot_eq.eq_of_pairwise' ?_ (List.pairwise_lt_finRange d)
      rw [List.pairwise_append]
      refine ⟨(List.pairwise_lt_finRange d).filter _, (List.pairwise_lt_finRange d).filter _, ?_⟩
      intro a ha b hb
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not] at ha hb
      exact ideal_restriction_norm_bound a ha b hb
    have cubic_diophantine_bound_for_helper_fn : (List.finRange d).filter (· ∈ (Finset.univ : Finset (Fin d))) = List.finRange d :=
      List.filter_eq_self.mpr (by simp)
    rw [involution_of_finset, involution_of_finset, involution_of_finset, product_eval, product_eval, product_eval, cubic_diophantine_bound_for_helper_fn, ← List.prod_append, ← List.map_append,
      hsplit]

end bounded_height_framework.height_bound_conjectures_2.Order
