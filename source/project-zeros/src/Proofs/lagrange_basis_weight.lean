module
public import Proofs.roots_of_unity_algebraic_integer
public import Proofs.cone_eval_mod_p
public import Proofs.witt_vector_frobenius
public import Proofs.witt_vector_unit_product

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.filtration_basis_expansion.lagrange_basis_weighted_set
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

section section_scope_4

variable {p : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)}

private theorem zero_is_in_norm_one_set (N : filtration_pair Ω) : N.good_matrix_predicate 0 := (N.top_relation.step_partition_characterization 0).2 (by simp)

private theorem nonneg_scalar_mul_preserves_predicate {N : filtration_pair Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.bounded_lattice_approximation p D c y) (hc : 0 ≤ c) (a : ℝ≥0) :
    N.bounded_lattice_approximation p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using filtration_pair.bounded_lattice_approximation.zero_base_norm_bound_properties (N := N) (p := p) (D := D) (zero_is_in_norm_one_set N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ha, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ha, e]
    exact h1

private theorem nonneg_scalar_mul_family_preserves_predicate {N : filtration_pair Ω} {ι : Type} {y : ℕ → ι → Ω.F} (h : eventually_bounded_family N p y) (a : ℝ≥0) :
    eventually_bounded_family N p fun D i => a • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => nonneg_scalar_mul_preserves_predicate ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

private theorem finite_sum_preserves_predicate_lagrange_basis_weighted_set {N : filtration_pair Ω} {σ : Type} (s : Finset σ) (u : σ → Ω.F)
    (hu : ∀ i, eventually_bounded_family N p fun _ (_ : Unit) => u i) : eventually_bounded_family N p fun _ (_ : Unit) => span_of_finset_pairwise s u := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => exact eventually_bounded_family.zero_base_norm_bound_properties fun _ _ => zero_is_in_norm_one_set _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (hu i).box ih

private theorem hom_commutes_with_finite_sum {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {σ : Type}
    (s : Finset σ) (u : σ → Ω.F) :
    finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (span_of_finset_pairwise s u) = span_of_finset_pairwise s fun i => finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (u i) := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => simp [finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, ih]

private theorem eval_distributes_over_finsupp_sum {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} (s : Finset σ) (t : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) (ω : product_finite_type) :
    probabilistic_independence_bounds.submodule_x q ι (∑ i ∈ s, t i • a i) ω = ∑ i ∈ s, t i * probabilistic_independence_bounds.submodule_x q ι (a i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [probabilistic_independence_bounds.submodule_x]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, probabilistic_independence_bounds.binary_form_additive, probabilistic_independence_bounds.eval_smul_probabilistic_independence_bounds_3]
    simp only [ih]

private def lagrange_basis_element_lagrange_basis_weighted_set (p r m : ℕ) (α : Fin (r + 1)) : finsupp_zmod_p_pow p m :=
  ∑ l : Fin (r + 1), binomial_lower_triangular_matrix r (1 : ZMod (p ^ (m + 1))) α l • (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p m)

private theorem lagrange_basis_diagonal_is_one (r m : ℕ) (α : Fin (r + 1)) : lagrange_basis_element_lagrange_basis_weighted_set p r m α (α : ℕ) = 1 := by
  unfold lagrange_basis_element_lagrange_basis_weighted_set
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [binomial_lower_triangular_matrix, single_finsupp_probabilistic_independence_bounds]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ α := fun h => hb (Fin.ext h)
    simp [single_finsupp_probabilistic_independence_bounds, Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ α) h

private theorem lagrange_basis_satisfies_property (r m : ℕ) (α : Fin (r + 1)) : is_initial_value (lagrange_basis_element_lagrange_basis_weighted_set p r m α) := by
  rw [is_unit_iff_nonzero_invariant]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [reduce_mod_p_probabilistic_independence_bounds_3, Finsupp.mapRange_apply, lagrange_basis_diagonal_is_one, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [tensor_decomposition_constrained] at h1

private theorem lagrange_basis_eval_commutes_with_embedding (ι : ℕ ↪ ℕ) (r m : ℕ) (α : Fin (r + 1)) :
    (fun ω => binomial_power_matrix ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p m) ω) α) =
      teichmuller_rep_eval ι (lagrange_basis_element_lagrange_basis_weighted_set p r m α) := by
  funext ω
  simp only [teichmuller_rep_eval, lagrange_basis_element_lagrange_basis_weighted_set, eval_distributes_over_finsupp_sum, binomial_power_matrix, Matrix.mulVec, dotProduct, Int.cast_one]

private theorem difference_of_is_scalar_multiple_lagrange_basis_weighted_set {r : ℕ} {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (scalar_multiple_of_set_sequence c U α j - scalar_multiple_of_set_sequence c U α (j + 1)) = (c α j - c α (j + 1)) • combined_subspace U := by
  funext μ
  simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, scalar_multiple_of_set_sequence, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [entropy_decomposition_determinant.module_map_teichmuller.combined_subspace, hμ]


private theorem finite_sum_of_norm_one_elements {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (N : filtration_pair M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.good_matrix_predicate (u α)) : N.good_matrix_predicate (span_of_finset_pairwise s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.good_matrix_predicate (u α)) → N.good_matrix_predicate ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.top_relation.mirror_smul_x N.top_relation.mirror_point_n 0
    | cons a l ih =>
      intro hl
      exact N.top_relation.between_add_closed (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private def uniform_weight_finsupp (r : ℕ) : ℕ →₀ ℤ := (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)

private theorem uniform_weight_finsupp_evaluates_to_r (r : ℕ) (l : Fin (r + 1)) : uniform_weight_finsupp r (l : ℕ) = r := by
  unfold uniform_weight_finsupp
  rw [Finsupp.smul_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem lagrange_basis_in_weighted_set (r m : ℕ) (α : Fin (r + 1)) : lagrange_basis_element_lagrange_basis_weighted_set p r m α ∈ level_set_submodule p m (uniform_weight_finsupp r) (r : ℤ) := by
  unfold lagrange_basis_element_lagrange_basis_weighted_set level_set_submodule
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported _ _ (uniform_weight_finsupp_evaluates_to_r r l)

private theorem flat_homogeneity_property_on_lagrange_basis (r m : ℕ) (α : Fin (r + 1)) (i : ℕ) :
    diophantine_approximation_main_4 (uniform_weight_finsupp r) (span_scaled_element (lagrange_basis_element_lagrange_basis_weighted_set p r m α) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => span_scaled_element (lagrange_basis_element_lagrange_basis_weighted_set p r m α) i ⊓ level_set_submodule p m _ d)
    (r : ℤ))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (lagrange_basis_in_weighted_set r m α)))

end section_scope_4

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ)

theorem existence_of_special_point_lagrange_basis_weighted_set (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : antitone_finitely_supported (m + 1) c) :
    ∃ y : Ω.F, (X.sum_inr_zero_extension ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).good_matrix_predicate y ∧
      transported_element hφ y = cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) (fun ω α => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) ω) 1 := by
  classical
  have hγ : approximation_transfer_3 p (combined_subspace U) := integrable_indicator_set hU.measurableSet hUI
  refine ⟨span_of_finset_pairwise Finset.univ fun α : Fin (r + 1) => span_of_finset_pairwise (Finset.range (m + 1)) fun j =>
      (c α j - c α (j + 1)) • X.ζ (span_scaled_element (lagrange_basis_element_lagrange_basis_weighted_set p r m α) (j + 1)), ?_, ?_⟩
  · exact finite_sum_of_norm_one_elements _ _ _ fun α _ => finite_sum_of_norm_one_elements _ _ _ fun j _ =>
      (X.sum_inr_zero_extension _).top_relation.mirror_smul_x (X.unnamed_witt_ring_over_predicate (.inl (is_fg_module_map_teichmuller_3 _ _)) (flat_homogeneity_property_on_lagrange_basis r m α (j + 1))) _
  · show finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) _ = _
    rw [hom_commutes_with_finite_sum]
    unfold cone_with_integer_shift additive_combinatorics_sieve.Cone.cone_module_from_family
    congr 1
    funext α
    rw [hom_commutes_with_finite_sum]
    unfold additive_combinatorics_sieve.mollifier_function_construction span_of_finset_pairwise
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (span_scaled_element (lagrange_basis_element_lagrange_basis_weighted_set p r m α) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : is_initial_value (lagrange_basis_element_lagrange_basis_weighted_set p r m α) := lagrange_basis_satisfies_property r m α
    have hE := lagrange_basis_eval_commutes_with_embedding (p := p) ι r m α
    rw [finite_strict_complete_distance.map_preserves_smul, hX (span_scaled_element (lagrange_basis_element_lagrange_basis_weighted_set p r m α) (j + 1)) (Or.inl hN), S.fg_case_simplifies hN, S.constructed_object_at_coordinate_equals_G hγ hu hj',
      difference_of_is_scalar_multiple_lagrange_basis_weighted_set hUI, ← S.g_homogeneous_in_gamma hγ _ hj' (coordinate_of_element_is_polynomial (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm

end spectral_character_approximation.cone_evaluation_bounds.filtration_basis_expansion.lagrange_basis_weighted_set
