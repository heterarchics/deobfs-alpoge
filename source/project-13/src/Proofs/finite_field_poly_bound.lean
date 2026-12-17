import Proofs.witt_vector_term_submodule
import Proofs.valid_weighted_assignment
import Proofs.witt_weight_filtration
import Proofs.witt_vector_weight_bounds
import Proofs.graded_ideal_membership

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.algebraic_number_theory_minkowski
  bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds height_bound_monomial_system
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

variable [size_parameter_class]

def over_base_case_monomial : Prop := axiom_distance_monotone → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) →
    ∀ (i : Fin s) (B : grid_index_type (fun _ : κ => n)) (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) (derivative_extension_analytic : ℝ),
      3 * base_scale_factor k s * N < degree_2 p 1 B → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * degree_2 p 1 B + derivative_extension_analytic < N →
      element_in_term_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl) (atom_collection κ n i ⊓ base_atom_hilbert_nullstellensatz_core κ n)
        (pair_shift (κ := κ) (φ := Unit) (s := s) p n
          (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (wit_vector_polynomial_eval p n ρ) (monomial B 1)) * A)

def over_atom_case : Prop := axiom_distance_monotone → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) (derivative_extension_analytic : ℝ),
      0 ≤ gg → (gg + 3 * base_scale_factor k s) * N < E → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * (E : ℝ) + derivative_extension_analytic < N →
      element_in_term_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)
        (atom_collection κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + base_scale_factor k s)))
        (pair_shift (κ := κ) (φ := Unit) (s := s) p n (map_stab p _ _ (X (pl i))) ^ E * A)

def over_decomposition_step : Prop := axiom_distance_monotone → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (C : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n))
        (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) (complex_invariance derivative_extension_analytic : ℝ),
      0 < (i : ℕ) → C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → complex_invariance + derivative_extension_analytic < N →
      ∃ S : Finset (grid_index_type (fun _ : ι => n)), (∀ J ∈ S, degree_2 p 1 J ≤ 2 * base_scale_factor k s * N ∧
          algebra_equiv_of_embedded_index (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (difference_reindexing_map_def (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance ∧
          ∀ i' : Fin s, i' < i → algebra_equiv_of_embedded_index (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (difference_reindexing_map_def (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i')) (2 * base_scale_factor k s * N)) ∧
        element_in_term_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl) (atom_collection κ n i)
            (pair_shift (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, algebra_equiv_of_embedded_index (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (difference_reindexing_map_def (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) * A)

def over_product_bound : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → good_state_structure ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι)
      (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : double_coset_submodule_action ι Unit s k) (N : ℝ),
    valid_assignment_conditions x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    size_parameter_class.sz k < p → (size_parameter_class.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (floor_scaled_decay k s (i + 1) N) → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)),
      (∀ a, P a ∈ filtration_submodule_def p n k (wit_vector_polynomial_eval p n ρ) τ γ (fun j (_ : Unit) => map_stab p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s),
          R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i)) (linear_weighted_base k s (i + 1) * N) →
        R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (accumulated_bound k s (i + 1) * N) →
        element_in_term_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl) (rule_kernel_hilbert_nullstellensatz_core κ n x i)
          ((∏ a, pair_shift (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def mapped_submodule_properties : Prop := axiom_distance_monotone → product_membership_in_module → degree_membership_lemma → over_base_case_monomial → over_atom_case → over_decomposition_step → over_product_bound

def over_norm_bound : Prop := axiom_distance_properties → axiom_distance_monotone → axiom_distance_evaluation_bound size_parameter_class.clamped_quantized_step →
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → good_state_structure ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι)
    (x : double_coset_submodule_action ι Unit s k) (N : ℝ) (dp : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ Unit s → ℝ)
    (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    size_parameter_class.sz k < p → (size_parameter_class.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → exp_dominance_condition x dq →
    E.length_bound_condition (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x) (normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N
        (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)) dp (1 / (size_parameter_class.sz k : ℝ)) →
    ∀ i : Fin s, normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N (dual_truncated_witt_component (s := s) (k := k) n z ρ pl) (atom_construction_hilbert_nullstellensatz_core_3 κ n i)
        (rule_kernel_hilbert_nullstellensatz_core κ n x i) ≤ growth_factor_expr k s i / size_parameter_class.sz k

def over_main_proposition : Prop := axiom_distance_properties → axiom_distance_lower_bound → axiom_distance_monotone → axiom_distance_evaluation_bound size_parameter_class.clamped_quantized_step → over_product_bound →
    over_norm_bound → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → good_state_structure ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : double_coset_submodule_action ι Unit s k) (N : ℝ)
    (dp : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    size_parameter_class.sz k < p → (size_parameter_class.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → exp_dominance_condition x dq →
    E.length_bound_condition (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x) (normalized_eval_ratio p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N
        (dual_truncated_witt_component (s := s) (k := k) n z ρ pl)) dp (1 / (size_parameter_class.sz k : ℝ)) →
    valid_assignment_conditions x (fun j _ => g j) τ γ → p_adic_vanishing_condition p n s k z ρ pl g τ γ

def over_statement : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : double_coset_submodule_action ι Unit s k),
  rules_have_short_pl (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x)

def over_number_field_step : Prop := house_support_cardinality → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type)
    [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k →
        good_state_structure ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : double_coset_submodule_action ι Unit s k),
    (((Q + 1) * size_parameter_class.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ normalized_norm (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * size_parameter_class.sz k : ℕ) : ℝ) *
        (log_house (y l) - e l * Real.log q) ≤ J) →
    (∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_3 k ((Q + 1) * size_parameter_class.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) →
        valid_assignment_conditions x (fun j _ => g j) τ γ →
    admissible_data_structure_algebraic_number_theory_minkowski (main_structure_instance_transcendence_size_parameter ι κ Unit n s k x) Q J q M (truncated_oval_component (s := s) (k := k) n y ρ pl)
      (truncated_exponent_component (s := s) (k := k) n e pl)

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

open bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds.over_base_case_monomial in
theorem over_base_case_monomial_instance [size_parameter_class] : over_base_case_monomial := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ i B A derivative_extension_analytic hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (diagram_energy_bounds ι κ Unit s)) l, 0 ≤ indicator_function_graded_ideal_witt_constructions T l := fun T l => by
    unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> norm_num
  rw [← ev_composition_monomial_swap (s := s) p ρ B, sum_split_at_j _ _ A
      (fun a => base_scale_factor k s * N < degree_2 p (indicator_function_graded_ideal_witt_constructions (false_bool_finset κ)) a)]
  set G := ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (sum_of_ghost_components κ n p) (monomial B 1) with hG
  set σ := ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_weight_function_witt_weight_filtration_ideal κ n) (witt_poly_construction (n := n) s p ρ) with hσ
  set y := dual_truncated_witt_component (s := s) (k := k) n z ρ pl with hy
  have total_coeff_degree : ∀ a ∈ G.support, degree_2 p (indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset (Bool × κ))) a = degree_2 p 1 B :=
      fun a ha => by
    have e1 : degree_2 p (1 : κ → ℝ) B = degree_2 p (indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [indicator_function_graded_ideal_witt_constructions]
    rw [e1, norm_of_multi_index_formula (p := p) (dep := constant_weight_function_witt_weight_filtration_ideal κ n) (n := n) (fun _ => le_rfl) _ a,
      norm_of_multi_index_formula (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B,
          weight_preserved_under_bool_extension p B a ha]
  have product_in_graded_ideal : ∀ S : Finset (grid_index_type (constant_weight_function_witt_weight_filtration_ideal κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ filtration_submodule_graded_ideal_witt_constructions p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := ev_monomial_degree_bound_witt_weight_filtration_ideal (s := s) p hn hk ρ hρ a
      rw [total_coeff_degree a (hS ha)] at h1
      have h2 := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_open_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => base_scale_factor k s * N < degree_2 p (indicator_function_graded_ideal_witt_constructions (false_bool_finset κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y (.inl ()))
          (indicator_function_graded_ideal_witt_constructions (special_nodes_set (ι := ι) (φ := Unit) (s := s) κ)) (base_scale_factor k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, ideal_at_zero_equals_base]
    refine Submodule.sum_mem _ fun a ha => ?_
    have main_implication_one_holds_number_theoretic_transfer := (Finset.mem_filter.1 ha).2
    have h1 := ev_monomial_filtration_membership (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weight_gt_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (indicator_function_graded_ideal_witt_constructions (special_nodes_set (ι := ι) (φ := Unit) (s := s) κ)) (base_scale_factor k s * N) :=
      mem_open_superlevel_iff.2 fun b hb => main_implication_one_holds_number_theoretic_transfer.trans_le (mem_closed_superlevel_iff.1 h1 b hb)
    have h3 := mul_mem_valuation_set_mixed_graded_ideal_witt_constructions_3 h2 (mem_closed_superlevel_iff.2 fun b _ => weighted_sum_nonneg_graded_ideal_witt_constructions (hω _) b : A ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_intro_var_19 : ∀ g : ι → Fin (block_count_from_fintype ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ base_scale_factor k s * N < degree_2 p (indicator_function_graded_ideal_witt_constructions (false_bool_finset κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y (.inr (.inr (i, g))))
          (indicator_function_graded_ideal_witt_constructions (prefix_filter_set (ι := ι) (φ := Unit) κ i)) (2 * base_scale_factor k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := Finset.mem_filter.1 ha
    have hsplit : degree_2 p (indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset (Bool × κ))) a =
        degree_2 p (indicator_function_graded_ideal_witt_constructions (false_bool_finset κ)) a + degree_2 p (indicator_function_graded_ideal_witt_constructions (true_bool_finset κ)) a := by
      rw [← weighted_sum_additive_in_weights]; congr 1; funext span_2
      rcases span_2 with ⟨b, c⟩; cases b <;> simp [indicator_function_graded_ideal_witt_constructions, false_bool_finset, true_bool_finset]
    have hE : 2 * base_scale_factor k s * N < degree_2 p (indicator_function_graded_ideal_witt_constructions (true_bool_finset κ)) a := by
      have := total_coeff_degree a imaginary_part_inequality; push Not at main_implication_one_holds_number_theoretic_transfer; linarith
    have h1 := ev_monomial_indexed_filtration_membership (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y (.inr (.inr (i, g))))
        (indicator_function_graded_ideal_witt_constructions (prefix_filter_set (ι := ι) (φ := Unit) κ i)) (2 * base_scale_factor k s * N) :=
      Submodule.mem_comap.2 (mem_open_superlevel_iff.2 fun b hb => hE.trans_le (mem_closed_superlevel_iff.1 h1 b hb))
    have h3 := ideal_closed_under_multiplication_graded_ideal_witt_constructions (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold element_in_term_submodule
  refine ⟨add_mem (product_in_graded_ideal _ (Finset.filter_subset _ _)) (product_in_graded_ideal _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ term_to_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y (atom_collection κ n i) ⊔ term_to_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y (base_atom_hilbert_nullstellensatz_core κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, product_in_graded_ideal _ (Finset.filter_subset _ _)⟩, ?_,
      ⟨_, product_in_graded_ideal _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold atom_collection
  refine approximation_set_list_membership p _ N y _ _ (h_intro_var_19 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_intro_var_19 _

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition (norm_monotonicity weight_nonneg_witt_filtration_valuation_bound) in
theorem over_decomposition_proved [size_parameter_class] : over_decomposition_step := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N i C A complex_invariance derivative_extension_analytic _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have pair_shift_succ : pair_shift (κ := κ) (φ := Unit) (s := s) p (m + 1) C =
      ∑ J ∈ (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support,
        algebra_equiv_of_embedded_index (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (difference_reindexing_map_def (κ := κ) (φ := Unit) (n := m + 1) p i)
              (monomial J 1) := by
    rw [← witt_vector_filter_evaluation.evaluation_of_combined_weight (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← witt_vector_filter_evaluation.weight_function_decomposition (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      truncated_binomial_matrix _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [witt_vector_filter_evaluation.evaluation_of_component_weight]
  have total_coeff_degree : ∀ J : grid_index_type (fun _ : ι => m + 1),
      algebra_equiv_of_embedded_index (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (difference_reindexing_map_def (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance := by
    intro J
    have hB := witt_vector_filter_evaluation.filter_element_evaluation_dep (witt_vector_submodule_bounds.over_decomposition_step.count_bound_by_m_plus_one (ι := ι) (κ := κ) (s := s)) zero_le_one
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_plus_one_univ (p := p) i) (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 J hC)
    have hH := witt_vector_filter_evaluation.monomial_evaluation_membership (witt_vector_submodule_bounds.over_decomposition_step.count_bound_by_m_plus_one (ι := ι) (κ := κ) (s := s))
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_plus_one_subset (p := p) Finset.univ i) J 1
    rw [witt_vector_filter_evaluation.evaluation_of_component_weight, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition.weight_univ_eq_one] at hB
    rw [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition.weight_univ_eq_one] at hH
    exact norm_monotonicity (fun _ => le_rfl) (by
        simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hB hH)
  have hoff : ∀ J : grid_index_type (fun _ : ι => m + 1), degree_2 p 1 J ≤ 2 * base_scale_factor k s * N → ∀ i' : Fin s, i' < i →
      algebra_equiv_of_embedded_index (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (difference_reindexing_map_def (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i')) (2 * base_scale_factor k s * N) := by
    intro J left_kernel_of_one_minus_eps i' hi'
    have hB := witt_vector_filter_evaluation.filter_element_evaluation_dep (witt_vector_submodule_bounds.over_decomposition_step.count_bound_by_m_plus_one (ι := ι) (κ := κ) (s := s)) le_rfl
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_for_predecessor (p := p) hi') (derivative_mem_valuation_set_graded_ideal_witt_constructions_2 J hC)
    have hH := witt_vector_filter_evaluation.monomial_evaluation_membership (witt_vector_submodule_bounds.over_decomposition_step.count_bound_by_m_plus_one (ι := ι) (κ := κ) (s := s))
      (witt_vector_filter_evaluation.congruence_mod_p_pow_m_plus_one_subset (p := p) (prefix_filter_set κ i') i) J 1
    rw [witt_vector_filter_evaluation.evaluation_of_component_weight] at hB
    exact norm_monotonicity (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact left_kernel_of_one_minus_eps)
          (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hB hH)
  refine ⟨(frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support.filter
      (fun J => degree_2 p 1 J ≤ 2 * base_scale_factor k s * N),
    fun J left_kernel_of_one_minus_eps => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 left_kernel_of_one_minus_eps).2
    exact ⟨hJ', total_coeff_degree J, hoff J hJ'⟩
  ·
    have hsplit : pair_shift (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support.filter
            (fun J => degree_2 p 1 J ≤ 2 * base_scale_factor k s * N),
          algebra_equiv_of_embedded_index (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (difference_reindexing_map_def (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A =
        ∑ J ∈ (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support.filter
            (fun J => ¬ degree_2 p 1 J ≤ 2 * base_scale_factor k s * N),
          algebra_equiv_of_embedded_index (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (difference_reindexing_map_def (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A := by
      rw [pair_shift_succ, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support
            (fun J => degree_2 p 1 J ≤ 2 * base_scale_factor k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have product_in_graded_ideal : ∑ J ∈ (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support.filter
            (fun J => ¬ degree_2 p 1 J ≤ 2 * base_scale_factor k s * N),
          algebra_equiv_of_embedded_index (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (difference_reindexing_map_def (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        filtration_submodule_graded_ideal_witt_constructions p (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N :=
      Submodule.sum_mem _ fun J _ => mem_open_sublevel_iff.2 fun a ha =>
          (mem_closed_sublevel_iff.1 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (total_coeff_degree J) hA) a ha).trans_lt hN
    have existence_special_eigenvector : ∀ g : ι → Fin (block_count_from_fintype ι (m + 1) s k + 1),
        ∑ J ∈ (frobenius_composition p (fun _ : ι => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) C).support.filter
            (fun J => ¬ degree_2 p 1 J ≤ 2 * base_scale_factor k s * N),
          algebra_equiv_of_embedded_index (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => m + 1) (difference_reindexing_map_def (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
            (dual_truncated_witt_component (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i)) (2 * base_scale_factor k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J left_kernel_of_one_minus_eps => ?_
      have hJ' : 2 * base_scale_factor k s * N < degree_2 p 1 J := not_le.1 (Finset.mem_filter.1 left_kernel_of_one_minus_eps).2
      have hI := witt_vector_filter_evaluation.unit_monomial_evaluation_membership (witt_vector_submodule_bounds.over_decomposition_step.count_bound_by_m_plus_one (ι := ι) (κ := κ) (s := s))
        (witt_vector_submodule_bounds.over_decomposition_step.coeff_of_shifted_witt_vector (p := p) i _ (witt_vector_submodule_bounds.over_decomposition_step.index_injection_equality (m + 1) z ρ pl i g)) hJ'
      have := ideal_closed_under_multiplication_graded_ideal_witt_constructions (weight_nonneg_witt_filtration_valuation_bound _) hI
          (algebra_equiv_of_embedded_index (κ := κ) (φ := Unit) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) * A)
      convert this using 1
      ring
    refine ⟨product_in_graded_ideal, ?_⟩
    unfold atom_collection
    refine witt_vector_submodule_bounds.over_decomposition_step.approximation_set_list_membership _ _ (existence_special_eigenvector _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact existence_special_eigenvector _

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
  hilbert_nullstellensatz_core.theory_with_continuous_lub hilbert_nullstellensatz_core.submodule_weight_bounds
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

section feasible_set_def
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → witt_vector_over_Zp p}

variable (p dep N y) in
private def submodule_of_witt_evaluations (w : entropy_decomposition_determinant.module_map_teichmuller.boolean_formula (move_type L V)) :
    Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep) :=
  (term_to_submodule p dep N y w).map (filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).subtype

private theorem witt_submodule_membership_iff {w : entropy_decomposition_determinant.module_map_teichmuller.boolean_formula (move_type L V)} {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep} :
    Q ∈ submodule_of_witt_evaluations p dep N y w ↔ element_in_term_submodule p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

private theorem witt_submodule_meets_to_join (w w' : entropy_decomposition_determinant.module_map_teichmuller.boolean_formula (move_type L V)) :
    submodule_of_witt_evaluations p dep N y (w ⊓ w') = submodule_of_witt_evaluations p dep N y w ⊔ submodule_of_witt_evaluations p dep N y w' :=
  Submodule.map_sup _ _ _

private theorem submodule_closed_under_combination {w : entropy_decomposition_determinant.module_map_teichmuller.boolean_formula (move_type L V)}
    {l : List (entropy_decomposition_determinant.module_map_teichmuller.boolean_formula (move_type L V))}
    {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep} (h : Q ∈ submodule_of_witt_evaluations p dep N y w)
    (hl : ∀ x ∈ l, Q ∈ submodule_of_witt_evaluations p dep N y x) :
    Q ∈ submodule_of_witt_evaluations p dep N y (.supList w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := witt_submodule_membership_iff.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := witt_submodule_membership_iff.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact witt_submodule_membership_iff.2 ⟨h1, h2, h3⟩

private theorem atom_submodule_membership {v : V} {T : Finset L} {θ : ℝ} {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep}
    (h : Q ∈ filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N)
    (hQ : Q ∈ comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y v) (indicator_function_graded_ideal_witt_constructions T) (θ * N)) :
    Q ∈ submodule_of_witt_evaluations p dep N y (.atom (.t v T θ)) :=
  witt_submodule_membership_iff.2 ⟨h, hQ⟩
end feasible_set_def

private theorem witt_vector_polynomial_eval_decomposition {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime]
    (y : tree_lift_data p L (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (l : L)
    (h : 0 < dep l) : sqrt_eight_lambda_eta dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y (X (witt_poly_var l h)) =
        C ((y l).coeff 0) + X (witt_poly_var l h) := by
  rw [sqrt_eight_lambda_eta, ev, aeval_X]
  show ((tree_lift_data.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep) y + teichm_ller_lift p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
      tree_lift_data p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, witt_poly_coeff_zero_is_X l h]
  rfl

private theorem frobenius_fixed_coeff_power_identity {p : ℕ} [Fact p.Prime] {w : witt_vector_over_Zp p}
    (hw : WittVector.frobenius w = w) (j : ℕ) :
    w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]

theorem over_atom_case_instance [size_parameter_class] : over_atom_case := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A derivative_extension_analytic _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have nat_equiv_unit_finsupp : pair_shift (κ := κ) (φ := Unit) (s := s) p (m + 1) (map_stab p _ _ (X (pl i))) =
      X (witt_poly_var _ hm0) ^ p ^ m := by
    rw [map_stab, aeval_X, map_pow, witt_poly_coeff_zero_is_X (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [nat_equiv_unit_finsupp]
  have entrywise_differentiability_quadratic_form_factorization := fun ω j => power_of_variable_in_ideal (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ω := ω) hm0 rfl j
  have pow_var_in_ideal := fun ω j => power_of_variable_in_ideal (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at pow_var_in_ideal
  have in_weight_submodule : (X (witt_poly_var _ h0) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k := by
    have := witt_filtration_valuation_bound.weight_eq_subset_weight_le (pow_var_in_ideal 1 1)
    rw [pow_one] at this
    exact monotone_submodule_weight_bounds (by simpa using hk) this
  have witt_vector_in_weight_le_submodule : (X (witt_poly_var _ hm0) ^ p ^ m : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _
      1 k := by
    have := witt_filtration_valuation_bound.weight_eq_subset_weight_le (entrywise_differentiability_quadratic_form_factorization 1 1)
    rw [pow_one] at this
    exact monotone_submodule_weight_bounds (by simpa using hk) this
  have iU : ∀ g : ι → Fin (block_count_from_fintype ι (m + 1) s k + 1), sqrt_eight_lambda_eta (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (dual_truncated_witt_component (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (witt_poly_var _ hm0) ^ p ^ m - X (witt_poly_var _ h0)) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i)) 1 := fun g => by
    have default_sup_element : dual_truncated_witt_component (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) =
        ((g (pl i) : ℕ) : witt_vector_over_Zp p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have fin_suffix : dual_truncated_witt_component (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g)))
        (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : witt_vector_over_Zp p) :=
      Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : witt_vector_over_Zp p) = ((g (pl i) : ℕ) : witt_vector_over_Zp p) :=
        map_natCast _ _
    rw [map_sub, map_pow, witt_vector_polynomial_eval_decomposition, witt_vector_polynomial_eval_decomposition, default_sup_element, fin_suffix, add_pow_char_pow, ← map_pow,
        frobenius_fixed_coeff_power_identity hw,
      add_sub_add_left_eq_sub]
    have h1 := witt_filtration_valuation_bound.weight_eq_submodule_subset_weight_ge_submodule_witt_filtration_valuation_bound (entrywise_differentiability_quadratic_form_factorization (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i)) 1)
    have h2 := witt_filtration_valuation_bound.weight_eq_submodule_subset_weight_ge_submodule_witt_filtration_valuation_bound (pow_var_in_ideal (indicator_function_graded_ideal_witt_constructions (prefix_filter_set κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, indicator_function_graded_ideal_witt_constructions, ite_eq_left (by simp [prefix_filter_set])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have residual_vector : dual_truncated_witt_component (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 :=
    funext fun _ => Function.iterate_fixed (map_zero _) _
  generalize (X (witt_poly_var _ hm0) ^ p ^ m : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s)) =
      U at witt_vector_in_weight_le_submodule iU ⊢
  generalize (X (witt_poly_var _ h0) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s)) = π at pow_var_in_ideal in_weight_submodule iU ⊢
  refine witt_submodule_membership_iff.1 ?_
  have nat_equiv_unit_finsupp : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [witt_submodule_meets_to_join, nat_equiv_unit_finsupp, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h_j_le_e : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have product_in_graded_ideal : π ^ j * (U - π) ^ (E - j) * A ∈ filtration_submodule_graded_ideal_witt_constructions p (node_weight_hilbert_nullstellensatz_core ι κ Unit (m + 1) s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N :=
    witt_filtration_valuation_bound.mem_set_c_with_larger_gamma (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 in_weight_submodule j)
        (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.sub_mem _ witt_vector_in_weight_le_submodule in_weight_submodule) _)) hA) (by
      rw [Nat.cast_sub h_j_le_e]
      linarith)
  by_cases hj' : (gg + base_scale_factor k s) * N < j
  · refine Submodule.mem_sup_right (atom_submodule_membership product_in_graded_ideal ?_)
    rw [residual_vector, ideal_at_zero_equals_base, mul_assoc]
    refine witt_filtration_valuation_bound.mem_set_closed_under_multiplication (witt_filtration_valuation_bound.weight_nonneg_witt_filtration_valuation_bound _)
      (witt_filtration_valuation_bound.strict_gamma_subset (witt_filtration_valuation_bound.weight_eq_submodule_subset_weight_ge_submodule_witt_filtration_valuation_bound (pow_var_in_ideal _ j)) ?_) _
    rwa [indicator_function_graded_ideal_witt_constructions, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have clamped_quantized_step : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ submodule_of_witt_evaluations p _ N
        (dual_truncated_witt_component (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (prefix_filter_set κ i) (2 * base_scale_factor k s))) := fun g =>
      atom_submodule_membership product_in_graded_ideal (ideal_membership_power_multiple (witt_filtration_valuation_bound.weight_nonneg_witt_filtration_valuation_bound _) (iU g) (by
        rw [Nat.cast_sub h_j_le_e]
        linarith) _ _)
    refine Submodule.mem_sup_left (submodule_closed_under_combination (clamped_quantized_step _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact clamped_quantized_step _

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter.Over

end

end
