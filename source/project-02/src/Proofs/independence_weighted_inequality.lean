import Proofs.sieve_bilinear_axioms
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds
import Proofs.measure_total_variation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.E (integer_valued_function transcendence_basis_structure injective_avoidance_condition)
open bounded_height_framework.G (partition_block is_norm_on_R2)

private theorem weighted_sum_nonneg_implies_zero_bound_main_implication_chain_2 {β : Type} [Fintype β] {V : β → integer_valued_function} {w : β → ℝ} {I : Finset pair_index_type_entropy_decomposition_determinant}
    (h : injective_avoidance_condition V w I) : transcendence_basis_structure V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, total_variation_self_zero])⟩

private theorem independence_disjoint_union {α β : Type} [Fintype α] [Fintype β] {U : α → integer_valued_function} {V : β → integer_valued_function} {u : α → ℝ} {v : β → ℝ}
    {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hU : transcendence_basis_structure U u 0) (entrywise_differentiability_quadratic_form_factorization : ∀ a, DependsOn (U a) (I : Set pair_index_type_entropy_decomposition_determinant)) (hV : injective_avoidance_condition V v I')
    (disjoint_spans_preserved : Disjoint I I') : transcendence_basis_structure (Sum.elim U V) (Sum.elim u v) 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, approximation_sum_combination_encoding_approximation_entropy, -⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  simpa using approximation_sum_combination_encoding_approximation_entropy U u 0 0 V (fun _ _ => 0) v (fun _ => 0) I I' hV disjoint_spans_preserved (fun _ _ _ _ => rfl) entrywise_differentiability_quadratic_form_factorization hU
    (fun _ => le_rfl) (by simp [entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x])

theorem main_theorem_58 : implication_d := by
  intro filtration_from_base prop_k_axiom prop_f_sieve_bilinear power_two_le_n A n ι _ _ K dep τ h_log_height_5 h_degree_cond
  obtain ⟨restated_encoding_approximation_entropy_2, -, -, -, -, -, -, opaque_property_e_holds, -⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  have f_is_additive := filtration_from_base K dep τ h_log_height_5.num h_degree_cond
  obtain ⟨mean_width, I₀, -, h_moment_condition⟩ := opaque_property_e_holds (∅ : Finset pair_index_type_entropy_decomposition_determinant) (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep τ))
  obtain ⟨h_opaque_property_2, I₁, d₁, poly_degree_bound⟩ := opaque_property_e_holds I₀ fun x : index_pair_type_sieve_bilinear_intersection_axioms K dep => K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep τ) (.inl x, ∅)
  obtain ⟨h_disjoint, I₂, d₂, h_disj_property⟩ := opaque_property_e_holds (I₀ ∪ I₁) fun x : is_norm_on_R2 dep => K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep τ) (.inr x, ∅)
  have left : ∀ {V : integer_valued_function} {I : Finset pair_index_type_entropy_decomposition_determinant} (J : Finset pair_index_type_entropy_decomposition_determinant), DependsOn V (I : Set pair_index_type_entropy_decomposition_determinant) →
      DependsOn V ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := fun _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have right : ∀ {V : integer_valued_function} (I : Finset pair_index_type_entropy_decomposition_determinant) {J : Finset pair_index_type_entropy_decomposition_determinant}, DependsOn V (J : Set pair_index_type_entropy_decomposition_determinant) →
      DependsOn V ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have approx_sum_combo := independence_disjoint_union (independence_disjoint_union (weighted_sum_nonneg_implies_zero_bound_main_implication_chain_2 h_moment_condition) h_moment_condition.1 poly_degree_bound d₁)
    (Sum.rec (fun l => left I₁ (h_moment_condition.1 l)) fun x => right I₀ (poly_degree_bound.1 x)) h_disj_property d₂
  let e : extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C → (extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C ⊕ index_pair_type_sieve_bilinear_intersection_axioms K dep) ⊕ is_norm_on_R2 dep := fun l =>
    if l.2 = ∅ then Sum.map Sum.inr id l.1 else .inl (.inl l)
  have he : Function.Injective e := Function.LeftInverse.injective
    (g := Sum.elim (Sum.elim id fun x => (.inl x, ∅)) fun x => (.inr x, ∅)) (by
      rintro ⟨x | x, c⟩ <;> by_cases hc : c = ∅ <;> simp [e, hc])
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z, Z = Sum.elim (Sum.elim mean_width h_opaque_property_2) h_disjoint ∘ e := ⟨_, rfl⟩
  have h_trans_basis : transcendence_basis_structure Z (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep τ)) 0 := by
    convert restated_encoding_approximation_entropy_2 _ _ _ approx_sum_combo ⟨e, he⟩ using 1
    funext ⟨x, c⟩
    rcases x with x | x <;> by_cases hc : c = ∅ <;> simp [e, hc]
  have multi_convolution_from_vector : ∀ x c, c ≠ ∅ → DependsOn (Z (x, c)) (I₀ : Set pair_index_type_entropy_decomposition_determinant) := fun x c hc => by simpa [morphism_evaluation_at_points, e, hc] using h_moment_condition.1 (x, c)
  have imaginary_part_det : ∀ x, DependsOn (Z (.inl x, ∅)) (I₁ : Set pair_index_type_entropy_decomposition_determinant) := fun x => by simpa [morphism_evaluation_at_points, e] using poly_degree_bound.1 x
  have diagonal_twist : ∀ x, DependsOn (Z (.inr x, ∅)) (I₂ : Set pair_index_type_entropy_decomposition_determinant) := fun x => by simpa [morphism_evaluation_at_points, e] using h_disj_property.1 x
  have trans_basis_struct_2 : transcendence_basis_structure (Z ∘ Prod.map Sum.inl id) (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep τ ∘ Sum.inl)) 0 :=
    restated_encoding_approximation_entropy_2 _ _ _ h_trans_basis ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have transcendence_basis_structure_2 : transcendence_basis_structure (Z ∘ Prod.map (lift_to_extended_index K dep τ) id) (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep τ ∘ lift_to_extended_index K dep τ)) 0 :=
    restated_encoding_approximation_entropy_2 _ _ _ h_trans_basis ⟨Prod.map (lift_to_extended_index K dep τ) id, f_is_additive.fin3_embedding_injective.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := prop_k_axiom K h_log_height_5 (Z ∘ Prod.map Sum.inl id) (weight_function_sieve_bilinear_intersection_axioms K dep τ ∘ Sum.inl) (coefficient_inl K dep τ)
    trans_basis_struct_2 (fun x => (f_is_additive.size (.inl x)).1) f_is_additive.card.2.1 f_is_additive.sum.1
  obtain ⟨yp, y_exists, hyp, -⟩ := prop_k_axiom K h_log_height_5 Z (weight_function_sieve_bilinear_intersection_axioms K dep τ) (coefficient_with_base K dep τ) h_trans_basis
    (fun x => (f_is_additive.size x).1) f_is_additive.card.1 f_is_additive.sum.2.1
  have h_size_bound_6 : ∀ α : is_norm_on_R2 dep, K.has_nat_size (has_int_sieve_bilinear_intersection_axioms_2.int α) ((weight_function_sieve_bilinear_intersection_axioms K dep τ ∘ lift_to_extended_index K dep τ) α) := fun α => by
    rw [← f_is_additive.kind.2 α]
    exact (f_is_additive.size _).1
  choose Θ hΘ using fun ω => prop_k_axiom K h_log_height_5 (Z ∘ Prod.map (lift_to_extended_index K dep τ) id) (weight_function_sieve_bilinear_intersection_axioms K dep τ ∘ lift_to_extended_index K dep τ)
    (coefficient_true_branch K dep τ ω) transcendence_basis_structure_2 h_size_bound_6 f_is_additive.card.2.2 (f_is_additive.sum.2.2 ω)
  have ha0 : ∀ x : extended_index_type_sieve_bilinear_intersection_axioms K dep × Fin n, x.1 ∉ Set.range Sum.inl → coefficient_zero_on_inr K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have def_y_prime : K.circuit_decomposition_def Z (K.row_at_label _) (coefficient_zero_on_inr K dep τ) y₀ (K.scaled_lambda 60) 100 1 :=
    prop_f_sieve_bilinear K h_log_height_5.num Sum.inl Z _ _ _ _ _ _ h_trans_basis.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  obtain ⟨U, h, step_bound_transfer, hU⟩ := power_two_le_n K h_log_height_5.num Z (weight_function_sieve_bilinear_intersection_axioms K dep τ) I₀ (I₁ ∪ I₂) (coefficient_zero_on_inr K dep τ) y₀ h_trans_basis f_is_additive.card.1
    (Finset.disjoint_union_right.2 ⟨d₁, (Finset.disjoint_union_left.1 d₂).1⟩) multi_convolution_from_vector
    (Sum.rec (fun x => left I₂ (imaginary_part_det x)) fun x => right I₁ (diagonal_twist x)) def_y_prime
  exact ⟨{
    I₀ := I₀
    I := I₀ ∪ I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    disjoint_spans_preserved := d₂
    depends_on_inl := fun x c => if hc : c = ∅ then hc ▸ right I₀ (imaginary_part_det x) else left I₁ (multi_convolution_from_vector _ c hc)
    depends_on_z := diagonal_twist
    side := ⟨Finset.subset_union_left, multi_convolution_from_vector, step_bound_transfer⟩
    indexed_family_indep := h_trans_basis
    transcendence_basis_2 := transcendence_basis_structure_2
    lie_algebra_data := hy₀
    lie_algebra_data_3 := def_y_prime
    det_power_times_gamma := ⟨y_exists, hyp⟩
    lie_algebra_data_field := fun ω => (hΘ ω).2.1
    lie_algebra_bound := fun ω => prop_f_sieve_bilinear K h_log_height_5.num (lift_to_extended_index K dep τ) Z _ _ _ _ _ _ h_trans_basis.1 f_is_additive.fin3_embedding_injective
      f_is_additive.kind.2 (f_is_additive.coeff_extended_eq_true ω).1 (f_is_additive.coeff_extended_eq_true ω).2 (hΘ ω).2.1
    power_two_le_n := hU }⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
