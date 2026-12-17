module
public import Proofs.capped_ratio_index
public import Proofs.product_approximation_density
public import Proofs.sieve_density_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

def combined_modular_function_with_weight (H N' : ℕ) (v : ℤ) : saturation_set → ℤ := fun o => weighted_index_function_def H N' o + v * difference_index_function_def N' o

def three_element_test_set (H N' : ℕ) : Finset pair_index_type_entropy_decomposition_determinant := {trace_JAJA H 0, trace_JAJA N' 1, trace_JAJA N' 2}

def carry_count_bound_additive_combinatorics_sieve (p n H N' : ℕ) : ℕ := H * N' / p ^ (n + 1)

structure lifting_data_structure_additive_combinatorics_sieve (p n H N' : ℕ) [NeZero p] (v : ℤ) (convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)) (τ : ℝ) where
  E₁ : saturation_set → ZMod (p ^ (n + 1))
  E₂ : saturation_set → ZMod (p ^ (n + 1))
  R : saturation_set → Fin (carry_count_bound_additive_combinatorics_sieve p n H N')
  R' : saturation_set → Fin (carry_count_bound_additive_combinatorics_sieve p n H N')
  equiv_extension_preserves_injectivity : proper_analytic_action_data fun o => (E₁ o, E₂ o, R o, R' o)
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
    (boolean_component_weight : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (hQ : p ^ (n + 1) ≤ H * N') {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)}
    {τ₀ : ℝ} (h_box_reduction : proper_analytic_action_data (pair_height_add convolution_arg_2 convolution_arg)) (hi : Indep convolution_arg (pair_height_add (weighted_index_function_def H N') convolution_arg_2))
    (h₁ : probability_x (fun o => convolution_arg_2 o ≠ real_span_lie (p ^ n) (weighted_index_function_def H N') o) ≤ τ₀)
    (h₂ : probability_x (fun o => convolution_arg o ≠ real_span_lie (p ^ n) (difference_index_function_def N') o) ≤ τ₀) :
    Nonempty (lifting_data_structure_additive_combinatorics_sieve p n H N' v convolution_arg_2 convolution_arg
      (4 * τ₀ + 4 * (p : ℝ) ^ (n + 1) / (H * N') + 16 * H' / H)) := by
  classical
  have hpp : p.Prime := Fact.out
  have : NeZero p := ⟨hpp.ne_zero⟩
  have hc : 0 < H * N' / p ^ (n + 1) := Nat.div_pos hQ (pow_pos hpp.pos _)
  have : NeZero (H * N' / p ^ (n + 1)) := ⟨hc.ne'⟩
  have hTU : proper_analytic_action_data (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N')) := indep_finset_family _
  have analyticity_hyp_2 := injection_density_bound hTU (encode_to_tuple p n H N' v) (encode_injective_on_valid hH) (card_target_le_source hH hN hHp)
  have loc_instance_2 : Loc fun o => encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) :=
    (independent_family_measure.reindex_is_local _).comp (encode_to_tuple p n H N' v)
  have proper_action : proper_analytic_action_data fun o => (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o) :=
    independent_family_measure.equiv_preserves_valid_config h_box_reduction
      ⟨fun ad_orthogonality => (ad_orthogonality.1 + (v : ZMod (p ^ n)) * ad_orthogonality.2, ad_orthogonality.2), fun ad_orthogonality => (ad_orthogonality.1 - (v : ZMod (p ^ n)) * ad_orthogonality.2, ad_orthogonality.2),
        fun ad_orthogonality => by simp, fun ad_orthogonality => by simp⟩
  have h0 : probability_x (fun o => (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o) ≠
      (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).1) ≤ τ₀ + τ₀ := by
    refine le_trans (modular_update_probability.measure_subadditivity_union ?_) (add_le_add h₁ h₂)
    intro o h1 h2 h3
    apply h3
    have hb1 := not_not.mp h1
    have hb2 := not_not.mp h2
    simp only [real_span_lie] at hb1 hb2
    rw [first_coord_via_embedding hH hN] at hb1
    rw [third_coord_via_embedding (H := H) hN] at hb2
    refine Prod.ext ?_ hb2
    show convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o = ((shifted_component_additive_combinatorics_sieve v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) : ℤ) : ZMod (p ^ n))
    rw [hb1, hb2]
    unfold shifted_component_additive_combinatorics_sieve
    push_cast
    ring
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, h_proper_analytic_3⟩ := product_approximation_split loc_instance_2 analyticity_hyp_2 proper_action h0
  obtain ⟨e, he, h_level_bound_2⟩ := integer_module_rank_bound (ZMod p) one_point_weighted_sum_probabilistic_independence_bounds.1
  have l_pos_pow5 : proper_analytic_action_data (pair_height_add (pair_height_add (fun o => (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o)) Z) e) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨one_point_weighted_sum_probabilistic_independence_bounds, he, h_level_bound_2.symm⟩
  let F : ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × Fin (H * N' / p ^ (n + 1)) ×
      Fin (H * N' / p ^ (n + 1)))) × ZMod p →
      ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) :=
    fun t => (zmod_lift_pair p n t.1.1.1 t.1.2.1, zmod_lift_pair p n t.1.1.2 t.2, t.1.2.2.1, t.1.2.2.2)
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, d, R, R'⟩, d'⟩ ⟨⟨⟨x₂, y₂⟩, d₂, R₂, R₂'⟩, d₂'⟩ h
      simp only [F, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have matrix_right_inverse := lift_zmod_succ_injective (p := p) (n := n)
        (show (fun x_divides_polynomial_minus_constant_term : ZMod (p ^ n) × ZMod p => zmod_lift_pair p n x_divides_polynomial_minus_constant_term.1 x_divides_polynomial_minus_constant_term.2) (x, d) =
          (fun x_divides_polynomial_minus_constant_term : ZMod (p ^ n) × ZMod p => zmod_lift_pair p n x_divides_polynomial_minus_constant_term.1 x_divides_polynomial_minus_constant_term.2) (x₂, d₂) from h1)
      have matrix_left_inverse := lift_zmod_succ_injective (p := p) (n := n)
        (show (fun x_divides_polynomial_minus_constant_term : ZMod (p ^ n) × ZMod p => zmod_lift_pair p n x_divides_polynomial_minus_constant_term.1 x_divides_polynomial_minus_constant_term.2) (y, d') =
          (fun x_divides_polynomial_minus_constant_term : ZMod (p ^ n) × ZMod p => zmod_lift_pair p n x_divides_polynomial_minus_constant_term.1 x_divides_polynomial_minus_constant_term.2) (y₂, d₂') from h2)
      simp only [Prod.mk.injEq] at matrix_right_inverse matrix_left_inverse
      obtain ⟨rfl, rfl⟩ := matrix_right_inverse
      obtain ⟨rfl, rfl⟩ := matrix_left_inverse
      subst h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
      ring
  have h_pow_le_pow_19 := independent_family_measure.equiv_preserves_valid_config l_pos_pow5 (Equiv.ofBijective F hF)
  have hg := exceptional_set_density_bound_additive_combinatorics_sieve_3 (n := n) hH hN boolean_component_weight hv'
  have h_ideal_sheaf_eq : probability_x (fun o => Z o ≠ (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).2) ≤
      probability_x (fun o => ¬ valid_range_condition p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)) + (τ₀ + τ₀) := h_proper_analytic_3
  have key : ∀ A : saturation_set → Prop, (∀ o, (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o) =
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
    have g_inverse_lipschitz : 2 * (p : ℝ) ^ (n + 1) / (H * N') = 2 * ((p : ℝ) ^ (n + 1) / (H * N')) := by ring
    have eventually_property_c_at_top : 4 * (p : ℝ) ^ (n + 1) / (H * N') = 4 * ((p : ℝ) ^ (n + 1) / (H * N')) := by ring
    have hnn : 0 ≤ (H' : ℝ) / H := by positivity
    rw [e1, g_inverse_lipschitz] at hg
    rw [e2, eventually_property_c_at_top]
    linarith
  have hL : ∀ o w, combined_modular_function_with_weight H N' w o = shifted_component_additive_combinatorics_sieve w (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) := by
    intro o w
    unfold combined_modular_function_with_weight shifted_component_additive_combinatorics_sieve
    rw [first_coord_via_embedding hH hN, third_coord_via_embedding hN]
  have tuple_encode_imp : ∀ o, (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o, convolution_arg o) = (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).1 →
      Z o = (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).2 → valid_range_condition p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) →
      (zmod_lift_pair p n (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) (Z o).1, convolution_arg o, (Z o).2.1, (Z o).2.2) =
        decode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) := by
    intro o hA hB hG
    have hA1 : convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o = (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).1.1 :=
      congrArg Prod.fst hA
    have hA2 : convolution_arg o = (encode_to_tuple p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)).1.2 := congrArg Prod.snd hA
    rw [hA1, hB, encode_roundtrip_zmod hG.1, hA2]
    rfl
  refine ⟨{
    E₁ := fun o => zmod_lift_pair p n (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) (Z o).1
    E₂ := fun o => zmod_lift_pair p n (convolution_arg o) (e o)
    R := fun o => (Z o).2.1
    R' := fun o => (Z o).2.2
    equiv_extension_preserves_injectivity := h_pow_le_pow_19
    lift_congruence := fun o => lift_zmod_succ_reduce _ _
    val_eq_mod := fun o => lift_zmod_succ_reduce _ _
    dec := ?_
    eigenvalue_2_decomposition_partial := ?_
    top := ?_ }⟩
  · refine key _ ?_
    intro o hA hB hG kernel_nonzero
    apply kernel_nonzero
    have h := congrArg (fun t => t.1) (tuple_encode_imp o hA hB hG)
    have h' := congrArg (fun t => t.2.2.1) (tuple_encode_imp o hA hB hG)
    simp only at h h'
    rw [h, h', hL o v]
    have := decompose_zmod_val (c := H * N' / p ^ (n + 1)) (Q := p ^ (n + 1)) hG.1 hG.2.1
    push_cast at this
    exact this.symm
  · refine key _ ?_
    intro o hA hB hG kernel_nonzero
    apply kernel_nonzero
    have h := congrArg (fun t => t.1) (tuple_encode_imp o hA hB hG)
    have h' := congrArg (fun t => t.2.2.2) (tuple_encode_imp o hA hB hG)
    have hY : convolution_arg o = (difference_of_second_and_third_coordinates (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) : ZMod (p ^ n)) := congrArg Prod.snd hA
    simp only at h h'
    have hsum : zmod_lift_pair p n (convolution_arg_2 o + (v : ZMod (p ^ n)) * convolution_arg o) (Z o).1 +
        (p : ZMod (p ^ (n + 1))) * zmod_lift_pair p n (convolution_arg o) (e o) =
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
    · intro o hA hB hG kernel_nonzero
      apply kernel_nonzero
      exact ((congrArg (encode_tuple_to p n H N' v) (tuple_encode_imp o hA hB hG)).trans (inverse_map_recovers_x hH hG)).symm
    · intro o hA hB hG kernel_nonzero
      exact kernel_nonzero (tuple_encode_imp o hA hB hG)

end additive_combinatorics_sieve
