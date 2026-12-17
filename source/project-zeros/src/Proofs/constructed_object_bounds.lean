module
public import Proofs.gauss_lemma_divisibility
public import Proofs.teichmuller_rep_linear_map
import Proofs.cone_inner_product
import Proofs.low_degree_space_decomposition

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}
namespace zeta_measure_structure
variable (S : zeta_measure_structure D) (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ)

def g_function_construction (g : transfer_structure_congruence p m) {d : ℕ} (j : Fin d → ℕ) : W.M.F :=
  span_of_finset_pairwise Finset.univ fun l : Fin d => S.G γ (m + 1) (j l) (teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g l))

open Classical in
def canonical_lift_to_function (N : cost_structure p m) : W.M.F :=
  if h : ∃ q : transfer_structure_congruence p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ N = pi_conjugates_u q.1 q.2.2 then
    S.g_function_construction γ ι h.choose.1 h.choose.2.2 else 0

variable {γ} {ι} [W.IsDense] (hγ : approximation_transfer_3 p γ) {g : transfer_structure_congruence p m} {d : ℕ} {j : Fin d → ℕ} {N N' : cost_structure p m}
include hγ

private theorem extend_index_to_larger_fin (hj : ∀ l, j l ≤ m + 1) {d' : ℕ} (h : d ≤ d') :
    S.g_function_construction γ ι g j = S.g_function_construction γ ι g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  unfold g_function_construction
  rw [low_degree_basis_decomposition.cone_sum_reindex_embedding S (Z := fun l : Fin d' => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g l)) (measurable_split_coordinates g d') hγ
    (fun l => by split_ifs; exacts [hj _, Nat.zero_le _]) (Fin.castLEEmb h)
    fun l hl => dite_eq_right fun hlt => hl ⟨⟨l, hlt⟩, Fin.ext rfl⟩]
  congr 1 with k
  simp [Fin.castLEEmb]

theorem coordinate_bound_via_quadratic_form (hj : ∀ l, j l ≤ m + 1) {a : finsupp_zmod_p_pow p m} (ha : is_initial_value a) {i : ℕ} (hi : i ≤ m + 1)
    (h : span_scaled_element a i ≤ pi_conjugates_u g j) : i * inner_product_module_map_teichmuller p γ γ ≤ inner_product_form (S.G γ (m + 1) i (teichmuller_rep_eval ι a)) (S.g_function_construction γ ι g j) := by
  obtain ⟨opaque_X_property_from_group_data, hout⟩ := (valuation_le_span_iff_divisibility hj hi).1 h
  obtain ⟨e, he⟩ := (fg_iff_exists_le_low (p := p)).1 (is_fg_module_map_teichmuller_3 (g.1.symm a) (m + 1))
  have hb : g.1.symm a ∈ low p m (max d e) := Finsupp.supported_mono
    (Set.Iio_subset_Iio (le_max_right _ _))
    (he ((span_scaled_succ_eq_span (g.1.symm a)).ge (Submodule.mem_span_singleton_self _)))
  have hA := coordinate_of_element_is_polynomial (ι := ι) ha
  rw [low_degree_basis_decomposition.expand_symm_a_as_sum hb] at hA ⊢
  rw [S.extend_index_to_larger_fin hγ hj (le_max_left d _)]
  refine low_degree_basis_decomposition.scaled_cone_lower_bound S (measurable_split_coordinates g _) hγ
    (fun l => by split_ifs; exacts [hj _, Nat.zero_le _]) hi (fun l => ?_) hA
  by_cases hl : (l : ℕ) < d
  · simpa [hl] using opaque_X_property_from_group_data ⟨l, hl⟩
  · simpa [hl] using hout l (not_lt.1 hl)

theorem constructed_object_norm_squared (hj : ∀ l, j l ≤ m + 1) :
    norm_from_origin (S.g_function_construction γ ι g j) ^ 2 = inner_product_module_map_teichmuller p γ γ * log_relative_index (pi_conjugates_u g j) ⊥ := by
  rw [← norm_sq_eq_sq_norm, g_function_construction, low_degree_basis_decomposition.inner_product_gamma_cone_formula S (measurable_split_coordinates g d) hγ hγ hj hj, entropy_of_direct_sum_equals_sum_indices hj]
  simp

private theorem pairing_monotone_in_element_order {g' : transfer_structure_congruence p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (le : pi_conjugates_u g j ≤ pi_conjugates_u g' j') :
    inner_product_module_map_teichmuller p γ γ * log_relative_index (pi_conjugates_u g j) ⊥ ≤ inner_product_form (S.g_function_construction γ ι g j) (S.g_function_construction γ ι g' j') := by
  rw [entropy_of_direct_sum_equals_sum_indices hj, Finset.mul_sum, inner_symm_normed_cone_structure, g_function_construction]
  refine (Finset.sum_le_sum fun l _ => ?_).trans (pairing_finset_sum _ _ _)
  rw [inner_symm_normed_cone_structure, mul_comm]
  exact S.coordinate_bound_via_quadratic_form hγ hj' (basis_vector_is_unit g l) (hj l) ((le_iSup _ l).trans le)

private theorem constructed_object_well_defined_on_equal_evaluations {g' : transfer_structure_congruence p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (e : pi_conjugates_u g j = pi_conjugates_u g' j') : S.g_function_construction γ ι g j = S.g_function_construction γ ι g' j' := by
  have h := S.pairing_monotone_in_element_order (ι := ι) hγ hj hj' e.le
  have n := S.constructed_object_norm_squared (ι := ι) (g := g) hγ hj
  have n' := S.constructed_object_norm_squared (ι := ι) (g := g') hγ hj'
  rw [← e] at n'
  unfold inner_product_form at h
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem constructed_object_factors_through_evaluation (hj : ∀ l, j l ≤ m + 1) : S.canonical_lift_to_function γ ι (pi_conjugates_u g j) = S.g_function_construction γ ι g j := by
  have ex : ∃ q : transfer_structure_congruence p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ pi_conjugates_u g j = pi_conjugates_u q.1 q.2.2 :=
    ⟨(g, ⟨d, j⟩), hj, rfl⟩
  unfold canonical_lift_to_function
  rw [dite_eq_left ex]
  exact S.constructed_object_well_defined_on_equal_evaluations hγ ex.choose_spec.1 hj ex.choose_spec.2.symm

theorem constructed_object_at_bottom_is_zero : S.canonical_lift_to_function γ ι (⊥ : cost_structure p m) = 0 := by
  have e : (⊥ : cost_structure p m) = pi_conjugates_u (1 : transfer_structure_congruence p m) (Fin.elim0 : Fin 0 → ℕ) := by simp [pi_conjugates_u]
  rw [e, S.constructed_object_factors_through_evaluation hγ fun l => l.elim0, g_function_construction]
  simp [span_of_finset_pairwise]

theorem constructed_object_at_coordinate_equals_G {a : finsupp_zmod_p_pow p m} (ha : is_initial_value a) {i : ℕ} (hi : i ≤ m + 1) :
    S.canonical_lift_to_function γ ι (span_scaled_element a i) = S.G γ (m + 1) i (teichmuller_rep_eval ι a) := by
  obtain ⟨g, rfl⟩ := ha
  have e : span_scaled_element (probabilistic_independence_bounds.no_bad_pair_up_to_r g 0) i = pi_conjugates_u g fun _ : Fin 1 => i := by simp [pi_conjugates_u]
  rw [e, S.constructed_object_factors_through_evaluation hγ fun _ => hi, g_function_construction]
  simp [span_of_finset_pairwise, op_zero_right]

theorem constructed_object_properties_for_finitely_generated (h : N.FG) : is_nonpositive_on_special_set (S.canonical_lift_to_function γ ι N) ∧ stabilizer_of_coloring (teichmuller_rep_on_submodule ι N) (S.canonical_lift_to_function γ ι N) ∧
    norm_from_origin (S.canonical_lift_to_function γ ι N) ^ 2 = inner_product_module_map_teichmuller p γ γ * log_relative_index N ⊥ := by
  obtain ⟨g, d, j, hj, rfl⟩ := low_degree_basis_decomposition.decomposition_of_fg_element h
  rw [S.constructed_object_factors_through_evaluation hγ hj]
  refine ⟨(low_degree_basis_decomposition.cone_sum_nonneg_and_bounded_conclusion S (measurable_split_coordinates g d) hγ hj).1, ?_, S.constructed_object_norm_squared hγ hj⟩
  refine stabilizer_of_coloring.mono (fun r hr => ?_) (eval_map_equivalent_to_truncation_map hj).2
  rw [g_function_construction, smul_finite_sum]
  congr 1
  funext l
  exact S.g_is_in_cone hγ (hj l) (coordinate_of_element_is_polynomial (basis_vector_is_unit g l)) r (funext fun ω => congrFun (congrFun hr ω) l)

theorem smul_siegel_transform_eq_transform_of_map (h : N.FG) (g : transfer_structure_congruence p m) : density_x _ ι g • S.canonical_lift_to_function γ ι N = S.canonical_lift_to_function γ ι (cyclic_permutation g N) := by
  obtain ⟨g', d, j, hj, rfl⟩ := low_degree_basis_decomposition.decomposition_of_fg_element h
  rw [map_mul_module_map_teichmuller_2, S.constructed_object_factors_through_evaluation hγ hj, S.constructed_object_factors_through_evaluation hγ hj, g_function_construction, g_function_construction, smul_finite_sum]
  congr 1 with l
  rw [(S.G_satisfies_property hγ (hj l)).eqv _ _ (coordinate_of_element_is_polynomial (basis_vector_is_unit g' l)), coordinate_map_commutes_with_g]
  rfl

theorem siegel_transform_monotone (h : N'.FG) (le : N ≤ N') :
    inner_product_module_map_teichmuller p γ γ * log_relative_index N ⊥ ≤ inner_product_form (S.canonical_lift_to_function γ ι N) (S.canonical_lift_to_function γ ι N') := by
  obtain ⟨g', d', j', hj', rfl⟩ := low_degree_basis_decomposition.decomposition_of_fg_element h
  obtain ⟨g, d, j, hj, rfl⟩ := low_degree_basis_decomposition.decomposition_of_fg_element (submodule_fg_of_le_fg h le)
  rw [S.constructed_object_factors_through_evaluation hγ hj, S.constructed_object_factors_through_evaluation hγ hj']
  exact S.pairing_monotone_in_element_order hγ hj hj' le

theorem siegel_transform_pairing_with_low {γ' : ℝ → ℝ≥0} (hγ' : approximation_transfer_3 p γ') (le : N ≤ low p m d) :
    inner_product_form (S.canonical_lift_to_function γ ι N) (S.canonical_lift_to_function γ' ι (low p m d)) = inner_product_module_map_teichmuller p γ γ' * log_relative_index N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := decomposition_below_low le
  rw [low_degree_basis_decomposition.low_eq_constant_vector hg hg', S.constructed_object_factors_through_evaluation hγ hj, S.constructed_object_factors_through_evaluation hγ' fun _ => le_rfl, g_function_construction, g_function_construction,
    low_degree_basis_decomposition.inner_product_gamma_cone_formula S (measurable_split_coordinates g d) hγ hγ' hj fun _ => le_rfl, entropy_of_direct_sum_equals_sum_indices hj]
  simp [hj]

theorem siegel_transform_nonneg (h : N.FG) {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u) : 0 ≤ inner_product_form (S.canonical_lift_to_function γ ι N) u := by
  obtain ⟨g, d, j, hj, rfl⟩ := low_degree_basis_decomposition.decomposition_of_fg_element h
  rw [S.constructed_object_factors_through_evaluation hγ hj, g_function_construction, inner_symm_normed_cone_structure]
  refine (Finset.sum_nonneg fun l _ => ?_).trans (pairing_finset_sum _ _ _)
  rw [inner_symm_normed_cone_structure]
  exact nonneg_pairing_probabilistic_independence_bounds_3 (S.G_satisfies_property hγ (hj l)) (S.g_monotone_in_gamma_and_level hγ hγ le_rfl le_rfl (hj l))
    (coordinate_of_element_is_polynomial (basis_vector_is_unit g l)) hu

theorem siegel_transform_pairing_with_indicator (h : N ≤ low p m d) :
    inner_product_form (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (m + 1)) ι d))) (S.canonical_lift_to_function γ ι N) = integral_single p γ * log_relative_index N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := decomposition_below_low h
  obtain ⟨f, f'⟩ := low_degree_basis_decomposition.mutual_inverse_relation (ι := ι) hg hg'
  rw [W_eq_of_mutual_equiv f f', S.constructed_object_factors_through_evaluation hγ hj, g_function_construction,
    low_degree_basis_decomposition.inner_product_span_cone_formula S (measurable_split_coordinates g d) hγ hj, entropy_of_direct_sum_equals_sum_indices hj]

end zeta_measure_structure
end entropy_decomposition_determinant.module_map_teichmuller
