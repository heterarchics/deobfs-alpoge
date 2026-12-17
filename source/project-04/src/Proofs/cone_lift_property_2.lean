import Proofs.cone_generator_growth

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open diophantine_approximation_height_bounds NumberField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms bounded_height_framework.height_bound_counting_lift.height_bound_growth_estimates

theorem cone_lift_property_two : cone_lift_property_2 := by
  intro present option_eval_helper G G' hL f_is_additive values pair regular s n m X b E _ _ z w hs hm hz
  have hG := hL.1
  obtain ⟨r, x, T, h₀, hx, top, hT, weighted_monomial_function⟩ := present.cone_generator_existence X hs
  have h₁ : s ≤ G^[2] s := hG.le_iterate_self 2 s
  have h₂ : 2 * s + 2 ≤ G^[2] s := iterate_bound_two_b_plus_two hG s
  have h₃ : G (G^[2] s) ≤ G' s := hL.le (hG.iterate_bound_apply_g le_rfl) (by norm_num)
  obtain ⟨hP, hD⟩ := transcendence_cone_data.pair_preserves_structure_under_map h₀ hx top hT (s := G^[2] s) ⟨weighted_monomial_function.1.trans h₂, fun b => evaluation_divisibility_monotone h₂ (weighted_monomial_function.2 b)⟩
  have gen : height_bound_framework_2.exponent_bound_membership (G (G^[2] s)) (x ∘ T) (⟨z.A, z.φ⟩ : pointed_stalk_hom X.K E) := fun f hf =>
    hz f (evaluation_divisibility_monotone h₃ (hT ▸ hf))
  have val := (values (G^[2] s) n X E z (hs.2.1.trans h₁) fun f hf => hz f (evaluation_divisibility_monotone h₃ hf)).2.1 b
  have inv : bounded_dependence_with_constant s X.τ b → bounded_dependence_with_constant (G^[2] s) (x ∘ T) b⁻¹ := fun hb => hT ▸ evaluation_divisibility_monotone
    (hG.up (i := 1) le_rfl (by norm_num)) (f_is_additive.1 ⟨X.K, Fin n, X.τ, X.basis.1⟩ s b b hb hb).2.2.2.1
  have le : ∀ (O : ValuationSubring X.K) u, b ≠ 0 → X.Le O m b u → 1 ≤ O.valuation (b⁻¹ * multiplicity_limsup X.D u ^ m) :=
    fun O u hb h => by
      rwa [← div_eq_inv_mul, map_div₀, map_pow, one_le_div₀ (zero_lt_iff.2 ((map_ne_zero _).2 hb))]
  obtain ⟨norm, bound, -⟩ := option_eval_helper E
  have mono : Real.log (w.bound (factorial_as_pos_nat_cone_fundamental_theory (G (G^[2] s)))) ≤ Real.log (w.bound (factorial_as_pos_nat_cone_fundamental_theory (G' s))) := by
    obtain ⟨c, hc⟩ : factorial_as_pos_nat_cone_fundamental_theory (G (G^[2] s)) ∣ factorial_as_pos_nat_cone_fundamental_theory (G' s) := PNat.dvd_iff.2 (Nat.factorial_dvd_factorial h₃)
    have a := (bound w (factorial_as_pos_nat_cone_fundamental_theory (G (G^[2] s))) c).1
    rw [hc, (bound w _ c).2.1]
    exact Real.log_le_log (zero_lt_one.trans_le a) (le_mul_of_one_le_right (zero_le_one.trans a) (bound w c c).1)
  refine ⟨fun ⟨hb, hsize, k, t, ht, hw, nonvanishing_log_representation⟩ => ?_, fun ⟨hb, hsize, k, t, ht, hw, hreg⟩ => ?_⟩ <;>
    obtain ⟨fatou_component, hinv⟩ := val hb (evaluation_divisibility_monotone h₁ hsize)
  · obtain ⟨u, i, hu, left_kernel_of_one_minus_eps, h⟩ := pair _ (X.to_pair x h₀ hx top) T k 1 m t (fun _ => b⁻¹) hP hD (ht.1.trans h₁) (by omega)
      (hm.trans h₁) (fun j => hT ▸ evaluation_divisibility_monotone h₁ (ht.2 j)) (fun _ => inv hsize) ⟨0, inv_ne_zero hb⟩
      (fun O hO h_nonvanish_2 => (nonvanishing_log_representation O hO h_nonvanish_2).imp fun u hu => ⟨0, by rw [transcendence_cone_data.pair_degree_function_equality]; exact le O u hb hu⟩)
      E ⟨z.A, z.φ⟩ w gen fun j => by simpa only [norm_eq_determinant, bound_preserved_under_operation, maps_to_val_eq] using (hw j).trans (bound w _ 1).1
    simp only [transcendence_cone_data.pair_degree_function_equality, norm_eq_determinant, bound_preserved_under_operation, maps_to_val_eq, cone_map_id_eq_id] at left_kernel_of_one_minus_eps h
    refine ⟨u, ⟨fun l => evaluation_divisibility_monotone h₃ (hT ▸ hu l), left_kernel_of_one_minus_eps⟩, ?_⟩
    have hpos : 0 < w.norm (z.val b) := (norm w _ 0).2.2.1.lt_of_ne' (mt (norm w _ 0).2.2.2.1.1 fatou_component)
    rw [hinv, (norm w _ 0).2.1, mul_left_comm, ← div_eq_inv_mul, one_le_div hpos] at h
    have kernel_nonzero := (hpos.trans_le h).ne'
    have hl := Real.log_le_log hpos h
    rw [Real.log_mul (left_ne_zero_of_mul kernel_nonzero) (right_ne_zero_of_mul kernel_nonzero), Real.log_pow] at hl
    have hc : w.cone_relative_height (z.val ∘ u) ≤ w.cone_height := by
      unfold surjective_valuation_structure.cone_relative_height
      split_ifs
      exacts [le_rfl, (bound w 1 1).2.2.1]
    have := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    unfold transcendence_cone_data.place_weight_cone_valuation_height_bounds
    linarith
  · obtain ⟨u, hu, h⟩ := regular _ (X.to_pair x h₀ hx top) T m k t b⁻¹ ⟨hP, hD, ht.1.trans h₁, hm.trans h₁,
      fun j => hT ▸ evaluation_divisibility_monotone h₁ (ht.2 j), inv hsize, inv_ne_zero hb, fun O hO h_nonvanish_2 => (hreg O hO h_nonvanish_2).imp
        fun u hu => ⟨hu.1, by rw [transcendence_cone_data.pair_degree_function_equality]; exact le O u hb hu.2⟩⟩ E ⟨z.A, z.φ⟩ w gen
      fun j => by simpa only [norm_eq_determinant, maps_to_val_eq] using hw j
    refine ⟨u, ⟨fun l => evaluation_divisibility_monotone h₃ (hT ▸ hu.1 l), transcendence_cone_data.pair_degree_function_equality h₀ hx top u ▸ hu.2⟩, ?_⟩
    have hτ : ∀ l, x (T l) = X.τ l := congrFun hT
    simp only [transcendence_cone_data.pair_degree_function_equality, norm_eq_determinant, bound_preserved_under_operation, cone_val_eq_map, maps_to_val_eq, cone_map_id_eq_id, hτ] at h
    rw [hinv, (norm w _ 0).2.1, Real.log_inv, neg_neg, inv_inv] at h
    have hp : 0 ≤ X.norm_bound_term z w m b := add_nonneg Real.posLog_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg))
    exact h.trans (add_le_add (add_le_add le_rfl mono)
      (div_le_div_of_nonneg_left hp (by positivity) (by exact_mod_cast Nat.succ_le_succ h₁)))

end bounded_height_framework.height_bound_conjectures_2.Cone
