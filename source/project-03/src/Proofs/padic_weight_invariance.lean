module
public import Proofs.diophantine_approx_bounds_6

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def embed_option_fin3_to_sum_indexed (R : ℕ) {n : ℕ} (v : tree_node_tree_pullback_submodule fun _ : Option (Fin 3) => n) : tree_node_tree_pullback_submodule fun _ : index_type_b_diophantine_approximation_bounds_3 R => n :=
  ⟨(Sum.inl 0, v.1.2), v.2⟩

def embed_option_fin3_to_another_indexed (R : ℕ) {n : ℕ} (v : tree_node_tree_pullback_submodule fun _ : Option (Fin 3) => n) : tree_node_tree_pullback_submodule fun _ : index_type_a_diophantine_approximation_bounds_3 R => n :=
  ⟨(Option.elim v.1.1 (embed_fin3_into_index_type_a R 0) (embed_fin3_into_index_type_a R), v.1.2), v.2⟩

private theorem weight_mapped_domain {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {h_dep : ι' → ℕ} (ω : ι → ℝ) (ω' : ι' → ℝ)
    (f : tree_node_tree_pullback_submodule dep → tree_node_tree_pullback_submodule h_dep) (a : grid_index_type dep)
    (hf : ∀ v ∈ a.support, ω' (f v).1.1 * monomial_weight p (f v) = ω v.1.1 * monomial_weight p v) :
    field_extension_degree p ω' (Finsupp.mapDomain f a) = field_extension_degree p ω a := by
  simp only [field_extension_degree, Finsupp.weight_apply]
  refine (Finsupp.sum_mapDomain_index
    (h := fun (i : {v : ι' × ℕ // v.2 < h_dep v.1}) (c : ℕ) => c • (ω' i.1.1 * monomial_weight p (dep := h_dep) i))
    (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)).trans ?_
  exact Finsupp.sum_congr fun v boolean_component_weight => by rw [hf v boolean_component_weight]

private theorem filter_none_preserves_p_adic_weight {p : ℕ} [Fact p.Prime] {n : ℕ} (a : grid_index_type fun _ : Option (Fin 3) => n) :
    field_extension_degree p indicator_none (a.filter fun v => v.1.1 = none) = field_extension_degree p indicator_none a := by
  classical
  conv_rhs => rw [← Finsupp.filter_add_filter_not a (fun v => v.1.1 = none)]
  rw [weighted_sum_additive_in_finsupp]
  suffices h : field_extension_degree p indicator_none (a.filter fun v => ¬ v.1.1 = none) = 0 by rw [h, add_zero]
  simp only [field_extension_degree, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v boolean_component_weight => ?_
  rw [Finsupp.support_filter, Finset.mem_filter] at boolean_component_weight
  have h0 : indicator_none v.1.1 = 0 := by simp [indicator_none, boolean_component_weight.2]
  rw [h0, zero_mul, smul_zero]

theorem norm_bound_under_polynomial_map : norm_bound_statement := by
  classical
  intro p _ n d k R F Q E hd _ desc_factor hQ
  obtain ⟨hE, hg⟩ := Submodule.mem_inf.1 hQ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_approx_bound_9 : ∀ l, indicator_none l ≤ degree_weight_function_diophantine_approximation_bounds_3 d l := fun l => by
    unfold indicator_none degree_weight_function_diophantine_approximation_bounds_3; split_ifs <;> linarith
  have hw1 : ∀ l, (1 : Option (Fin 3) → ℝ) l ≤ degree_weight_function_diophantine_approximation_bounds_3 d l := fun l => by
    unfold degree_weight_function_diophantine_approximation_bounds_3; split_ifs <;> simp [hd']
  have hw0 : ∀ l, 0 ≤ degree_weight_function_diophantine_approximation_bounds_3 d l := fun l => by
    unfold degree_weight_function_diophantine_approximation_bounds_3; split_ifs <;> linarith
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have aeval_homogeneous_scaling_span_integrality_transcendence : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [aeval_homogeneous_scaling_span_integrality_transcendence, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have h_root_set : field_extension_degree p (degree_weight_function_diophantine_approximation_bounds_3 d) a = E := mem_valuation_set_iff_val_eq.1 hE a ha
  have h_sum_le_tower : 1 ≤ field_extension_degree p indicator_none a := mem_closed_superlevel_iff.1 hg a ha
  set component_2 := a.filter fun v => v.1.1 = none with h_component
  set option_sign_int := a.filter fun v => ¬ v.1.1 = none with sign_int_eq
  have hsplit : field_extension_degree p (degree_weight_function_diophantine_approximation_bounds_3 d) a = field_extension_degree p (degree_weight_function_diophantine_approximation_bounds_3 d) component_2 + field_extension_degree p (degree_weight_function_diophantine_approximation_bounds_3 d) option_sign_int := by
    rw [← weighted_sum_additive_in_finsupp, h_component, sign_int_eq, Finsupp.filter_add_filter_not]
  have pairing_nonneg_4 : 0 ≤ field_extension_degree p (degree_weight_function_diophantine_approximation_bounds_3 d) component_2 := finsupp_nonneg_degree_nonneg hw0 component_2
  have h_pairing_bound : field_extension_degree p indicator_none component_2 ≤ k := by
    rw [filter_none_preserves_p_adic_weight]
    exact (weighted_sum_monotone_in_weights h_approx_bound_9 a).trans (h_root_set.trans_le desc_factor)
  have h_pairing_le_k : field_extension_degree p 1 option_sign_int ≤ k := by
    refine (weighted_sum_monotone_in_weights hw1 option_sign_int).trans ?_
    linarith
  rw [lift_homogeneous_polynomial_map, aeval_monomial, map_one, one_mul,
    ← Finsupp.prod_filter_mul_prod_filter_not (fun v => v.1.1 = none)]
  refine Submodule.mul_mem_mul ?_ ?_
  ·
    have total_coeff_degree : field_extension_degree p 1 (Finsupp.mapDomain (embed_option_fin3_to_sum_indexed R) component_2) = field_extension_degree p indicator_none component_2 := by
      refine weight_mapped_domain indicator_none 1 (embed_option_fin3_to_sum_indexed R (n := n)) component_2 fun v boolean_component_weight => ?_
      rw [h_component, Finsupp.support_filter, Finset.mem_filter] at boolean_component_weight
      have h1 : indicator_none v.1.1 = 1 := by simp [indicator_none, boolean_component_weight.2]
      rw [h1, Pi.one_apply]
      rfl
    refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain (embed_option_fin3_to_sum_indexed R) component_2) 1,
      Submodule.mem_inf.2 ⟨mem_closed_superlevel_iff.2 fun b hb => ?_, mem_closed_sublevel_iff.2 fun b hb => ?_⟩, ?_⟩
    · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [total_coeff_degree, filter_none_preserves_p_adic_weight]
      exact h_sum_le_tower
    · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [total_coeff_degree]
      exact h_pairing_bound
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      refine Finsupp.prod_congr fun v boolean_component_weight => ?_
      rw [h_component, Finsupp.support_filter, Finset.mem_filter] at boolean_component_weight
      obtain ⟨⟨l, j⟩, hj⟩ := v
      obtain rfl : l = none := boolean_component_weight.2
      rfl
  ·
    have key : monomial (Finsupp.mapDomain (embed_option_fin3_to_another_indexed R) option_sign_int) (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
      refine mem_closed_sublevel_iff.2 fun b hb => ?_
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [weight_mapped_domain 1 1 (embed_option_fin3_to_another_indexed R (n := n)) option_sign_int fun v _ => rfl]
      exact h_pairing_le_k
    convert key using 1
    rw [monomial_eq, C_1, one_mul,
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    refine Finsupp.prod_congr fun v boolean_component_weight => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at boolean_component_weight
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 boolean_component_weight.2
    rfl

end bounded_height_framework.diophantine_approximation_bounds_2
