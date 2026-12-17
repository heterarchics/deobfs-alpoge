module
public import Proofs.gauss_lemma_divisibility
public import Proofs.teichmuller_representative
import Proofs.cone_inner_product
import Proofs.low_degree_basis_decomposition

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}
namespace graded_system
variable (S : graded_system D) (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ)

def g_function_construction (g : transfer_structure_congruence p m) {d : ℕ} (j : Fin d → ℕ) : W.M.F :=
  box_finset_sum Finset.univ fun l : Fin d => S.G γ (m + 1) (j l) (teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l))

open Classical in
def canonical_lift_to_function (N : cost_structure p m) : W.M.F :=
  if h : ∃ q : transfer_structure_congruence p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ N = const_map_witt_vector_valuation_filtration_2 q.1 q.2.2 then
    S.g_function_construction γ ι h.choose.1 h.choose.2.2 else 0

variable {γ} {ι} [W.IsDense] (hγ : approximation_transfer_3 p γ) {g : transfer_structure_congruence p m} {d : ℕ} {j : Fin d → ℕ} {N N' : cost_structure p m}
include hγ

private theorem g_function_padding_invariance (hj : ∀ l, j l ≤ m + 1) {d' : ℕ} (h : d ≤ d') :
    S.g_function_construction γ ι g j = S.g_function_construction γ ι g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  refine Eq.symm ((low_degree_basis_decomposition.gamut_sum_reindex_embedding S (coordinate_eval_is_measurable g d') hγ (fun l => ?_) (Fin.castLEEmb h) fun l hl => ?_).trans
    (finsum_congr_probabilistic_independence_bounds fun l _ => by simp))
  · split_ifs
    exacts [hj _, Nat.zero_le _]
  · exact dite_eq_right fun lt => hl ⟨⟨l, lt⟩, rfl⟩

theorem norm_inequality_from_ordering (hj : ∀ l, j l ≤ m + 1) {a : localization_at_prime_derivation_existence_localization p m} (ha : is_initial_value a) {i : ℕ} (hi : i ≤ m + 1)
    (h : span_scaled_element a i ≤ const_map_witt_vector_valuation_filtration_2 g j) : i * inner_product_module_map_teichmuller p γ γ ≤ inner_product_form (S.G γ (m + 1) i (teichmuller_rep_eval ι a)) (S.g_function_construction γ ι g j) := by
  obtain ⟨d₀, hd₀⟩ := fg_iff_bounded_support.1 (Submodule.fg_span_singleton (g.1.symm a))
  have low : g.1.symm a ∈ low p m (max d d₀) := low_degree_basis_decomposition.low_iff_vanishing_above_degree.2 fun l hl =>
    low_degree_basis_decomposition.low_iff_vanishing_above_degree.1 (hd₀ (Submodule.mem_span_singleton_self _)) l ((le_max_right d d₀).trans hl)
  rw [extend_index (le_max_left d d₀)] at h
  rw [S.g_function_padding_invariance hγ hj (le_max_left d d₀)]
  have hj' : ∀ l : Fin (max d d₀), (if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0) ≤ m + 1 := fun l => by
    split_ifs
    exacts [hj _, Nat.zero_le _]
  have pair_AD_satisfies := single_eval_is_measurable (ι := ι) ha
  rw [low_degree_basis_decomposition.evaluation_of_low_element_via_transform low] at pair_AD_satisfies ⊢
  exact low_degree_basis_decomposition.gamut_inner_product_lower_bound S (coordinate_eval_is_measurable g _) hγ hj' hi ((le_iff_divisibility hj' hi).1 h).1 pair_AD_satisfies
theorem squared_norm_identity_weighted_sum_generators (hj : ∀ l, j l ≤ m + 1) : norm_from_origin (S.g_function_construction γ ι g j) ^ 2 = inner_product_module_map_teichmuller p γ γ * log_relative_index (const_map_witt_vector_valuation_filtration_2 g j) ⊥ := by
  rw [← dist_self_eq_norm_sq, distance_of_flag_sum hj, g_function_construction, low_degree_basis_decomposition.gamut_inner_product_formula S (coordinate_eval_is_measurable g d) hγ hγ hj hj]
  simp only [min_self]

private theorem monotonicity_of_norm_under_ordering {g' : transfer_structure_congruence p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (le : const_map_witt_vector_valuation_filtration_2 g j ≤ const_map_witt_vector_valuation_filtration_2 g' j') :
    inner_product_module_map_teichmuller p γ γ * log_relative_index (const_map_witt_vector_valuation_filtration_2 g j) ⊥ ≤ inner_product_form (S.g_function_construction γ ι g j) (S.g_function_construction γ ι g' j') := by
  rw [dist_symm_normed_cone_structure, distance_of_flag_sum hj, mul_comm, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (pair_finsum_distrib _ _ _)
  rw [dist_symm_normed_cone_structure]
  exact S.norm_inequality_from_ordering hγ hj' (unnamed_module_map_teichmuller g l) (hj l) ((le_iSup (fun l : Fin d => span_scaled_element (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l) (j l)) l).trans le)

private theorem well_defined_on {g' : transfer_structure_congruence p m} {d' : ℕ} {j' : Fin d' → ℕ} (hj : ∀ l, j l ≤ m + 1)
    (hj' : ∀ l, j' l ≤ m + 1) (e : const_map_witt_vector_valuation_filtration_2 g j = const_map_witt_vector_valuation_filtration_2 g' j') : S.g_function_construction γ ι g j = S.g_function_construction γ ι g' j' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_sq_formula_geodesic_square_embedding, S.squared_norm_identity_weighted_sum_generators hγ hj, S.squared_norm_identity_weighted_sum_generators hγ hj', ← e]
  linarith [S.monotonicity_of_norm_under_ordering (ι := ι) hγ hj hj' e.le]

theorem lift_agrees_with_construction (hj : ∀ l, j l ≤ m + 1) : S.canonical_lift_to_function γ ι (const_map_witt_vector_valuation_filtration_2 g j) = S.g_function_construction γ ι g j := by
  have ex : ∃ q : transfer_structure_congruence p m × Σ d, Fin d → ℕ, (∀ l, q.2.2 l ≤ m + 1) ∧ const_map_witt_vector_valuation_filtration_2 g j = const_map_witt_vector_valuation_filtration_2 q.1 q.2.2 :=
    ⟨(g, ⟨d, j⟩), hj, rfl⟩
  rw [canonical_lift_to_function, dite_eq_left ex]
  exact S.well_defined_on hγ ex.choose_spec.1 hj ex.choose_spec.2.symm
theorem lift_of_bottom_is_zero : S.canonical_lift_to_function γ ι (⊥ : cost_structure p m) = 0 := by
  rw [show (⊥ : cost_structure p m) = const_map_witt_vector_valuation_filtration_2 1 (Fin.elim0 : Fin 0 → ℕ) from (iSup_of_empty _).symm,
    S.lift_agrees_with_construction hγ fun l => l.elim0, g_function_construction, Finset.univ_eq_empty, finsum_empty_is_zero]
theorem lift_of_component {a : localization_at_prime_derivation_existence_localization p m} (ha : is_initial_value a) {i : ℕ} (hi : i ≤ m + 1) :
    S.canonical_lift_to_function γ ι (span_scaled_element a i) = S.G γ (m + 1) i (teichmuller_rep_eval ι a) := by
  obtain ⟨g, rfl⟩ := ha
  have line : span_scaled_element (probabilistic_independence_bounds.derivation_wronskian_property_transfer g 0) i = const_map_witt_vector_valuation_filtration_2 g fun _ : Fin 1 => i :=
    (iSup_unique (f := fun l : Fin 1 => span_scaled_element (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l) i)).symm
  rw [line, S.lift_agrees_with_construction hγ fun _ => hi, g_function_construction, Finset.univ_unique, independent_family_singleton]
  rfl
theorem lift_properties_for_fg_elements (h : N.FG) : is_nonpositive_on_special_set (S.canonical_lift_to_function γ ι N) ∧ stabilizer_of_fixed_point (teichmuller_rep_on_submodule ι N) (S.canonical_lift_to_function γ ι N) ∧
    norm_from_origin (S.canonical_lift_to_function γ ι N) ^ 2 = inner_product_module_map_teichmuller p γ γ * log_relative_index N ⊥ := by
  obtain ⟨g, d, j, hj, rfl⟩ := low_degree_basis_decomposition.fg_module_has_basis_decomposition h
  rw [S.lift_agrees_with_construction hγ hj]
  refine ⟨(low_degree_basis_decomposition.gamut_sum_cone_and_norm S (coordinate_eval_is_measurable g d) hγ hj).1, (config_range_nonempty_closed _).1.box_finset_sum fun l _ => ?_, S.squared_norm_identity_weighted_sum_generators hγ hj⟩
  exact (S.S_G_in_truncation_image hγ (hj l) (single_eval_is_measurable (unnamed_module_map_teichmuller g l))).mono fun ω ω' e =>
    congrFun ((eval_and_truncation_mutually_determine hj).2 ω ω' e) l
theorem fg_smul_eq_map (h : N.FG) (g : transfer_structure_congruence p m) : sq_2 _ ι g • S.canonical_lift_to_function γ ι N = S.canonical_lift_to_function γ ι (to_mv_poly_unit g N) := by
  obtain ⟨g', d, j, hj, rfl⟩ := low_degree_basis_decomposition.fg_module_has_basis_decomposition h
  rw [map_of_shifted_submodule, S.lift_agrees_with_construction hγ hj, S.lift_agrees_with_construction hγ hj, g_function_construction, smul_finsum_x]
  refine finsum_congr_probabilistic_independence_bounds fun l _ => ?_
  rw [(S.S_G_is hγ (hj l)).eqv _ _ (single_eval_is_measurable (unnamed_module_map_teichmuller g' l)), eval_of_composed_map_eq]
  rfl
theorem fg_le_mul_bot_ineq (h : N'.FG) (le : N ≤ N') : inner_product_module_map_teichmuller p γ γ * log_relative_index N ⊥ ≤ inner_product_form (S.canonical_lift_to_function γ ι N) (S.canonical_lift_to_function γ ι N') := by
  obtain ⟨g, d, j, hj, rfl⟩ := low_degree_basis_decomposition.fg_module_has_basis_decomposition (fg_downward_closed h le)
  obtain ⟨g', d', j', hj', rfl⟩ := low_degree_basis_decomposition.fg_module_has_basis_decomposition h
  rw [S.lift_agrees_with_construction hγ hj, S.lift_agrees_with_construction hγ hj']
  exact S.monotonicity_of_norm_under_ordering hγ hj hj' le
theorem fg_eq_scalar_mul_bot {γ' : ℝ → ℝ≥0} (hγ' : approximation_transfer_3 p γ') (le : N ≤ low p m d) :
    inner_product_form (S.canonical_lift_to_function γ ι N) (S.canonical_lift_to_function γ' ι (low p m d)) = inner_product_module_map_teichmuller p γ γ' * log_relative_index N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := height_equality_existence le
  rw [low_degree_basis_decomposition.low_equals hg hg', S.lift_agrees_with_construction hγ hj, S.lift_agrees_with_construction hγ' fun _ => le_rfl, distance_of_flag_sum hj, g_function_construction, g_function_construction,
    low_degree_basis_decomposition.gamut_inner_product_formula S (coordinate_eval_is_measurable g d) hγ hγ' hj fun _ => le_rfl]
  simp only [min_eq_left (hj _)]
theorem fg_nonneg_pairing (h : N.FG) {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_2 u) : 0 ≤ inner_product_form (S.canonical_lift_to_function γ ι N) u := by
  obtain ⟨g, d, j, hj, rfl⟩ := low_degree_basis_decomposition.fg_module_has_basis_decomposition h
  rw [S.lift_agrees_with_construction hγ hj, dist_symm_normed_cone_structure]
  refine le_trans (Finset.sum_nonneg fun l _ => ?_) (pair_finsum_distrib _ _ _)
  rw [dist_symm_normed_cone_structure]
  exact nonneg_pairing_probabilistic_independence_bounds_2 (S.S_G_is hγ (hj l)) (S.g_monotone_in_gamma hγ hγ le_rfl le_rfl (hj l)) (single_eval_is_measurable (unnamed_module_map_teichmuller g l)) hu
theorem fg_pairing_eq_scalar_bot (h : N ≤ low p m d) :
    inner_product_form (kernel_quotient_path_construction W (main_implication_from_degree (variable_set_upto_n (p ^ (m + 1)) ι d))) (S.canonical_lift_to_function γ ι N) = integral_single p γ * log_relative_index N ⊥ := by
  obtain ⟨g, j, hg, hg', hj, rfl⟩ := height_equality_existence h
  rw [S.lift_agrees_with_construction hγ hj, distance_of_flag_sum hj, invariant_under_mutual_refinement (low_degree_basis_decomposition.dual_pair_of_transformed_bases hg hg').1 (low_degree_basis_decomposition.dual_pair_of_transformed_bases hg hg').2, g_function_construction,
    low_degree_basis_decomposition.gamut_vs_full_inner_product S (coordinate_eval_is_measurable g d) hγ hj]

end graded_system
end entropy_decomposition_determinant.module_map_teichmuller
