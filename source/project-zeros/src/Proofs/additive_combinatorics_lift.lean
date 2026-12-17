module
public import Proofs.capped_ratio_index
public import Proofs.product_approximation_density
public import Proofs.additive_combinatorics_sieve_14

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

def combined_modular_function_with_weight (H N' : ℕ) (v : ℤ) : product_finite_type → ℤ := fun o => weighted_index_function_def H N' o + v * difference_index_function_def N' o

def three_element_test_set (H N' : ℕ) : Finset pair_index_type_entropy_decomposition_determinant := {index_split H 0, index_split N' 1, index_split N' 2}

def carry_count_bound_additive_combinatorics_sieve (p n H N' : ℕ) : ℕ := H * N' / p ^ (n + 1)

structure lifting_data_structure_additive_combinatorics_sieve (p n H N' : ℕ) [NeZero p] (v : ℤ) (convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)) (τ : ℝ) where
  E₁ : product_finite_type → ZMod (p ^ (n + 1))
  E₂ : product_finite_type → ZMod (p ^ (n + 1))
  R : product_finite_type → Fin (carry_count_bound_additive_combinatorics_sieve p n H N')
  R' : product_finite_type → Fin (carry_count_bound_additive_combinatorics_sieve p n H N')
  unit_interval_measure : uniform_random_variable fun o => (E₁ o, E₂ o, R o, R' o)
  lift_congruence : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o
  val_eq_mod : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = convolution_arg o
  dec : probability_x (fun o => combined_modular_function_with_weight H N' v o ≠ ((E₁ o).val : ℤ) + (p : ℤ) ^ (n + 1) * ((R o : ℕ) : ℤ)) ≤ τ
  eigenvalue_2_decomposition_partial : probability_x (fun o => combined_modular_function_with_weight H N' (v + p) o ≠
    ((E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o).val : ℤ) + (p : ℤ) ^ (n + 1) * ((R' o : ℕ) : ℤ)) ≤ τ
  top : ∃ (f : ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (carry_count_bound_additive_combinatorics_sieve p n H N') × Fin (carry_count_bound_additive_combinatorics_sieve p n H N') →
      ((m : three_element_test_set H N') → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))))
    (g : ((m : three_element_test_set H N') → Fin (class_with_size_at_least_two.size (m : pair_index_type_entropy_decomposition_determinant))) →
      ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (carry_count_bound_additive_combinatorics_sieve p n H N') × Fin (carry_count_bound_additive_combinatorics_sieve p n H N')),
    probability_x (fun o => coordinate_projection_probabilistic_independence_bounds (three_element_test_set H N') o ≠ f (E₁ o, convolution_arg o, R o, R' o)) ≤ τ ∧
      probability_x (fun o => (E₁ o, convolution_arg o, R o, R' o) ≠ g (coordinate_projection_probabilistic_independence_bounds (three_element_test_set H N') o)) ≤ τ

theorem lifting_existence_additive_combinatorics_sieve {p n H N' H' : ℕ} [Fact p.Prime] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (boolean_component_weight : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (hQ : p ^ (n + 1) ≤ H * N') {convolution_arg_2 convolution_arg : product_finite_type → ZMod (p ^ n)}
    {τ₀ : ℝ} (h_box_reduction : uniform_random_variable (shifted_pair convolution_arg_2 convolution_arg)) (hi : Indep convolution_arg (shifted_pair (weighted_index_function_def H N') convolution_arg_2))
    (h₁ : probability_x (fun o => convolution_arg_2 o ≠ slice_by_fixed_q (p ^ n) (weighted_index_function_def H N') o) ≤ τ₀)
    (h₂ : probability_x (fun o => convolution_arg o ≠ slice_by_fixed_q (p ^ n) (difference_index_function_def N') o) ≤ τ₀) :
    Nonempty (lifting_data_structure_additive_combinatorics_sieve p n H N' v convolution_arg_2 convolution_arg
      (4 * τ₀ + 4 * (p : ℝ) ^ (n + 1) / (H * N') + 16 * H' / H)) := by
  classical
  have hpp : p.Prime := Fact.out
  have : NeZero p := ⟨hpp.ne_zero⟩
  have hc : 0 < H * N' / p ^ (n + 1) := Nat.div_pos hQ (pow_pos hpp.pos _)
  have : NeZero (H * N' / p ^ (n + 1)) := ⟨hc.ne'⟩
  have hTU : uniform_random_variable (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N')) := indep_finset_family _
  have analyticity_hyp := injection_density_bound hTU (encode_to_tuple p n H N' v) (encode_injective_on_valid hH) (card_target_le_source hH hN hHp)
  have loc_instance_2 : Loc fun o => encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) :=
    (independent_family_measure.reindex_is_local _).comp (encode_to_tuple p n H N' v)
  have proper_action : uniform_random_variable fun o => (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o) :=
    independent_family_measure.indep_equiv_map h_box_reduction
      ⟨fun index_map_fin2_to_fin7 => (index_map_fin2_to_fin7.1 + (v : ZMod (p ^ n)) * index_map_fin2_to_fin7.2, index_map_fin2_to_fin7.2), fun index_map_fin2_to_fin7 => (index_map_fin2_to_fin7.1 - (v : ZMod (p ^ n)) * index_map_fin2_to_fin7.2, index_map_fin2_to_fin7.2),
        fun index_map_fin2_to_fin7 => by simp, fun index_map_fin2_to_fin7 => by simp⟩
  have h0 : probability_x (fun o => (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o) ≠
      (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).1) ≤ τ₀ + τ₀ := by
    refine le_trans (modular_update_probability.measure_subadditivity_union ?_) (add_le_add h₁ h₂)
    intro o h1 h2 h3
    apply h3
    have hb1 := not_not.mp h1
    have hb2 := not_not.mp h2
    simp only [slice_by_fixed_q] at hb1 hb2
    rw [first_coord_via_embedding hH hN] at hb1
    rw [third_coord_via_embedding (H := H) hN] at hb2
    refine Prod.ext ?_ hb2
    show convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o = ((shifted_component_additive_combinatorics_sieve v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) : ℤ) : ZMod (p ^ n))
    rw [hb1, hb2]
    unfold shifted_component_additive_combinatorics_sieve
    push_cast
    ring
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, h_proper_analytic_11⟩ := product_approximation_split loc_instance_2 analyticity_hyp proper_action h0
  obtain ⟨e, he, h_level_bound_2⟩ := exists_independent_rename (ZMod p) one_point_weighted_sum_probabilistic_independence_bounds.1
  have l_pos_pow5 : uniform_random_variable (shifted_pair (shifted_pair (fun o => (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o)) Z) e) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨one_point_weighted_sum_probabilistic_independence_bounds, he, h_level_bound_2.symm⟩
  let F : ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × Fin (H * N' / p ^ (n + 1)) ×
      Fin (H * N' / p ^ (n + 1)))) × ZMod p →
      ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) :=
    fun t => (lift_zmod_succ p n t.1.1.1 t.1.2.1, lift_zmod_succ p n t.1.1.2 t.2, t.1.2.2.1, t.1.2.2.2)
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, d, R, R'⟩, d'⟩ ⟨⟨⟨x₂, y₂⟩, d₂, R₂, R₂'⟩, d₂'⟩ h
      simp only [F, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have ceiling_quotient_formula := lift_zmod_succ_injective (p := p) (n := n)
        (show (fun x_divides_polynomial_minus_constant_term : ZMod (p ^ n) × ZMod p => lift_zmod_succ p n x_divides_polynomial_minus_constant_term.1 x_divides_polynomial_minus_constant_term.2) (x, d) =
          (fun x_divides_polynomial_minus_constant_term : ZMod (p ^ n) × ZMod p => lift_zmod_succ p n x_divides_polynomial_minus_constant_term.1 x_divides_polynomial_minus_constant_term.2) (x₂, d₂) from h1)
      have degree_formula_local_embedding_approximation := lift_zmod_succ_injective (p := p) (n := n)
        (show (fun x_divides_polynomial_minus_constant_term : ZMod (p ^ n) × ZMod p => lift_zmod_succ p n x_divides_polynomial_minus_constant_term.1 x_divides_polynomial_minus_constant_term.2) (y, d') =
          (fun x_divides_polynomial_minus_constant_term : ZMod (p ^ n) × ZMod p => lift_zmod_succ p n x_divides_polynomial_minus_constant_term.1 x_divides_polynomial_minus_constant_term.2) (y₂, d₂') from h2)
      simp only [Prod.mk.injEq] at ceiling_quotient_formula degree_formula_local_embedding_approximation
      obtain ⟨rfl, rfl⟩ := ceiling_quotient_formula
      obtain ⟨rfl, rfl⟩ := degree_formula_local_embedding_approximation
      subst h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
      ring
  have h_pow_le_pow_29 := independent_family_measure.indep_equiv_map l_pos_pow5 (Equiv.ofBijective F hF)
  have hg := exceptional_set_density_bound_additive_combinatorics_sieve_3 (n := n) hH hN boolean_component_weight hv'
  have h_ideal_sheaf_eq : probability_x (fun o => Z o ≠ (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).2) ≤
      probability_x (fun o => ¬ valid_range_condition p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)) + (τ₀ + τ₀) := h_proper_analytic_11
  have key : ∀ A : product_finite_type → Prop, (∀ o, (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o) =
      (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).1 → Z o = (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).2 →
      valid_range_condition p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) → ¬ A o) →
      probability_x A ≤ 4 * τ₀ + 4 * (p : ℝ) ^ (n + 1) / (H * N') + 16 * H' / H := by
    intro A hA
    have s1 : probability_x A ≤ probability_x (fun o => (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o) ≠
        (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).1) +
        probability_x (fun o => Z o ≠ (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).2 ∨
          ¬ valid_range_condition p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)) := by
      refine modular_update_probability.measure_subadditivity_union ?_
      intro o h1 h2 h_is_open_2
      refine hA o (not_not.mp h1) ?_ ?_ h_is_open_2
      · by_contra h
        exact h2 (Or.inl h)
      · by_contra h
        exact h2 (Or.inr h)
    have s2 : probability_x (fun o => Z o ≠ (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).2 ∨
        ¬ valid_range_condition p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)) ≤
        probability_x (fun o => Z o ≠ (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).2) +
        probability_x (fun o => ¬ valid_range_condition p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)) := by
      refine modular_update_probability.measure_subadditivity_union ?_
      intro o h1 h2 h3
      exact h3.elim h1 h2
    have e1 : 6 * (H' : ℝ) / H = 6 * ((H' : ℝ) / H) := by ring
    have e2 : 16 * (H' : ℝ) / H = 16 * ((H' : ℝ) / H) := by ring
    have eval_rename_sum_inr_eq_aeval_map : 2 * (p : ℝ) ^ (n + 1) / (H * N') = 2 * ((p : ℝ) ^ (n + 1) / (H * N')) := by ring
    have bounded_rational_projection_from_linear_map : 4 * (p : ℝ) ^ (n + 1) / (H * N') = 4 * ((p : ℝ) ^ (n + 1) / (H * N')) := by ring
    have hnn : 0 ≤ (H' : ℝ) / H := by positivity
    rw [e1, eval_rename_sum_inr_eq_aeval_map] at hg
    rw [e2, bounded_rational_projection_from_linear_map]
    linarith
  have hL : ∀ o w, combined_modular_function_with_weight H N' w o = shifted_component_additive_combinatorics_sieve w (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) := by
    intro o w
    unfold combined_modular_function_with_weight shifted_component_additive_combinatorics_sieve
    rw [first_coord_via_embedding hH hN, third_coord_via_embedding hN]
  have tuple_encode_imp : ∀ o, (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o) = (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).1 →
      Z o = (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).2 → valid_range_condition p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) →
      (lift_zmod_succ p n (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) (Z o).1, convolution_arg o, (Z o).2.1, (Z o).2.2) =
        decode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) := by
    intro o hA hB hG
    have hA1 : convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o = (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).1.1 :=
      congrArg Prod.fst hA
    have hA2 : convolution_arg o = (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).1.2 := congrArg Prod.snd hA
    rw [hA1, hB, encode_roundtrip_zmod hG.1, hA2]
    rfl
  refine ⟨{
    E₁ := fun o => lift_zmod_succ p n (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) (Z o).1
    E₂ := fun o => lift_zmod_succ p n (convolution_arg o) (e o)
    R := fun o => (Z o).2.1
    R' := fun o => (Z o).2.2
    unit_interval_measure := h_pow_le_pow_29
    lift_congruence := fun o => lift_zmod_succ_reduce _ _
    val_eq_mod := fun o => lift_zmod_succ_reduce _ _
    dec := ?_
    eigenvalue_2_decomposition_partial := ?_
    top := ?_ }⟩
  · refine key _ ?_
    intro o hA hB hG kernel_nonzero_2
    apply kernel_nonzero_2
    have h := congrArg (fun t => t.1) (tuple_encode_imp o hA hB hG)
    have h' := congrArg (fun t => t.2.2.1) (tuple_encode_imp o hA hB hG)
    simp only at h h'
    rw [h, h', hL o v]
    have := decompose_zmod_val (c := H * N' / p ^ (n + 1)) (Q := p ^ (n + 1)) hG.1 hG.2.1
    push_cast at this
    exact this.symm
  · refine key _ ?_
    intro o hA hB hG kernel_nonzero_2
    apply kernel_nonzero_2
    have h := congrArg (fun t => t.1) (tuple_encode_imp o hA hB hG)
    have h' := congrArg (fun t => t.2.2.2) (tuple_encode_imp o hA hB hG)
    have hY : convolution_arg o = (difference_of_second_and_third_coordinates (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) : ZMod (p ^ n)) := congrArg Prod.snd hA
    simp only at h h'
    have hsum : lift_zmod_succ p n (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) (Z o).1 +
        (p : ZMod (p ^ (n + 1))) * lift_zmod_succ p n (convolution_arg o) (e o) =
        (shifted_component_additive_combinatorics_sieve (v + p) (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) : ZMod (p ^ (n + 1))) := by
      rw [h, mul_lift_eq_cast hY, shift_by_p_identity]
      unfold decode_to_tuple
      push_cast
      ring
    rw [hsum, h', hL o (v + p)]
    have := decompose_zmod_val (c := H * N' / p ^ (n + 1)) (Q := p ^ (n + 1)) hG.2.2.1 hG.2.2.2
    push_cast at this
    exact this.symm
  · refine ⟨encode_tuple_to p n H N' v, decode_to_tuple p n H N' v, key _ ?_, key _ ?_⟩
    · intro o hA hB hG kernel_nonzero_2
      apply kernel_nonzero_2
      exact ((congrArg (encode_tuple_to p n H N' v) (tuple_encode_imp o hA hB hG)).trans (inverse_map_recovers_x hH hG)).symm
    · intro o hA hB hG kernel_nonzero_2
      exact kernel_nonzero_2 (tuple_encode_imp o hA hB hG)

end additive_combinatorics_sieve
