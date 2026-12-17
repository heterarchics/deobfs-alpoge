module
public import Proofs.measure_convolution_construction
public import Proofs.cone_measure_pairing
public import Proofs.cone_decomposition_validity
public import Proofs.constructed_object_bounds

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure.matrix_linear_map_equivalence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

section Frame
variable {R : Type} [CommRing R]

private def matrix_to_finsupp_linear_map (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  Finsupp.linearCombination R fun l =>
    if h : l < r + 1 then ∑ k, M ⟨l, h⟩ k • Finsupp.single (k : ℕ) (1 : R) else Finsupp.single l 1

private theorem matrix_linear_map_on_basis (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (l : Fin (r + 1)) :
    matrix_to_finsupp_linear_map M (Finsupp.single (l : ℕ) 1) = ∑ k, M l k • Finsupp.single (k : ℕ) (1 : R) := by
  simp only [matrix_to_finsupp_linear_map, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · rfl
  · exact absurd l.isLt h

private theorem matrix_linear_map_outside_range (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) {l : ℕ} (hl : r + 1 ≤ l) :
    matrix_to_finsupp_linear_map M (Finsupp.single l 1) = Finsupp.single l (1 : R) := by
  simp only [matrix_to_finsupp_linear_map, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · exact absurd hl (not_le.2 h)
  · rfl

private theorem matrix_linear_map_composition (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    matrix_to_finsupp_linear_map A ∘ₗ matrix_to_finsupp_linear_map B = matrix_to_finsupp_linear_map (B * A) := by
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  by_cases hl : l < r + 1
  · obtain ⟨l, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
    rw [matrix_linear_map_on_basis, matrix_linear_map_on_basis, map_sum]
    simp only [map_smul, matrix_linear_map_on_basis, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  · rw [matrix_linear_map_outside_range _ (not_lt.1 hl), matrix_linear_map_outside_range _ (not_lt.1 hl), matrix_linear_map_outside_range _ (not_lt.1 hl)]

private theorem matrix_linear_map_identity : matrix_to_finsupp_linear_map (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
  by_cases hl : l < r + 1
  · obtain ⟨l, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
    rw [matrix_linear_map_on_basis]
    simp [Matrix.one_apply]
  · exact matrix_linear_map_outside_range _ (not_lt.1 hl)

end Frame

private def matrix_apply_to_pair (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det) : transfer_structure_congruence p 0 :=
  ⟨LinearEquiv.ofLinearMap (matrix_to_finsupp_linear_map C) (matrix_to_finsupp_linear_map C⁻¹)
      (by rw [matrix_linear_map_composition, Matrix.nonsing_inv_mul _ hC, matrix_linear_map_identity])
      (by rw [matrix_linear_map_composition, Matrix.mul_nonsing_inv _ hC, matrix_linear_map_identity]),
    Filter.eventually_atTop.2 ⟨r + 1, fun _ hn => matrix_linear_map_outside_range C hn⟩⟩

omit [Fact p.Prime] in
private theorem matrix_equiv_apply_as_sum (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det)
    (l : Fin (r + 1)) : probabilistic_independence_bounds.no_bad_pair_up_to_r (matrix_apply_to_pair C hC) l = ∑ k, C l k • (single_finsupp_probabilistic_independence_bounds (k : ℕ) : finsupp_zmod_p_pow p 0) :=
  matrix_linear_map_on_basis C l

omit [Fact p.Prime] in
private theorem evaluation_additive_on_sum {κ : Type} (s : Finset κ) (f : κ → finsupp_zmod_p_pow p 0) (ω : product_finite_type) :
    teichmuller_rep_eval ι (∑ k ∈ s, f k) ω = ∑ k ∈ s, teichmuller_rep_eval ι (f k) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [teichmuller_rep_eval, submodule_x]
  | insert a s ha ih =>
    simp only [teichmuller_rep_eval] at ih ⊢
    simp only [Finset.sum_insert ha, binary_form_additive, ih]

omit [Fact p.Prime] in
private theorem matrix_equiv_eval_equals_matrix_vector_product (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det)
    (l : Fin (r + 1)) (ω : product_finite_type) : teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r (matrix_apply_to_pair C hC) l) ω = (C *ᵥ index_split (p := p) ι r ω) l := by
  rw [matrix_equiv_apply_as_sum, evaluation_additive_on_sum]
  simp only [Matrix.mulVec, dotProduct, cone_separation_and_measure.index_split]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [teichmuller_rep_eval, eval_smul_probabilistic_independence_bounds_3]

omit [Fact p.Prime] in
private theorem matrix_equiv_preserves_low_degree (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det) :
    module_map_teichmuller.pi_conjugates_u (matrix_apply_to_pair C hC) (fun _ : Fin (r + 1) => 1) = low p 0 (r + 1) := by
  have hln : ∀ a : finsupp_zmod_p_pow p 0, span_scaled_element a 1 = Submodule.span _ {a} := fun a => by simp [span_scaled_element]
  simp only [module_map_teichmuller.pi_conjugates_u, hln]
  rw [← Submodule.span_iUnion, Set.iUnion_singleton_eq_range, low, Finsupp.supported_eq_span_single]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    dsimp only
    rw [matrix_equiv_apply_as_sum]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k : ℕ), k.isLt, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    have e : Finsupp.single (i : ℕ) (1 : ZMod (p ^ 1)) = ∑ l, C⁻¹ i l • probabilistic_independence_bounds.no_bad_pair_up_to_r (matrix_apply_to_pair C hC) l := by
      have h := congrArg (fun f => f (Finsupp.single (i : ℕ) (1 : ZMod (p ^ 1)))) (matrix_linear_map_composition C C⁻¹)
      simp only [LinearMap.comp_apply, Matrix.nonsing_inv_mul _ hC, matrix_linear_map_identity, LinearMap.id_apply] at h
      rw [← h, matrix_linear_map_on_basis, map_sum]
      simp only [map_smul]
      rfl
    dsimp only
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem cone_integral_matrix_transform (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    {C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))} (hC : IsUnit C.det) :
    additive_combinatorics_sieve.Cone.cone_module_from_family S 1 (constant_scalar_cone_sequence r 1 (combined_subspace U)) (fun ω => C *ᵥ index_split (p := p) ι r ω) =
      (r : ℝ≥0) • S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) := by
  have hF : (fun ω => C *ᵥ index_split (p := p) ι r ω) =
      fun ω (l : Fin (r + 1)) => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r (matrix_apply_to_pair C hC) l) ω := by
    funext ω l
    exact (matrix_equiv_eval_equals_matrix_vector_product C hC l ω).symm
  have hU : uniform_random_variable fun ω (l : Fin (r + 1)) => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r (matrix_apply_to_pair C hC) l) ω :=
    measurable_split_coordinates (matrix_apply_to_pair C hC) (r + 1)
  have hV : constant_scalar_cone_sequence r 1 (combined_subspace U) = (r : ℝ≥0) • fun _ : Fin (r + 1) => additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U) := by
    funext i k μ
    simp [constant_scalar_cone_sequence, nsmul_eq_mul]
  have hst : ∀ _ : Fin (r + 1), additive_combinatorics_sieve.decreasing_truncated_sequence_prop 1 (additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) := fun _ =>
    additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_measure_is_fejer_kernel_sequence (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  rw [hF, hV, additive_combinatorics_sieve.Cone.smul_rational_approximation_construction S hst _ hU, ← matrix_equiv_preserves_low_degree C hC, S.constructed_object_factors_through_evaluation h_theta_param_2.pf (fun _ => le_rfl)]
  congr 1
  simp only [additive_combinatorics_sieve.Cone.cone_module_from_family, zeta_measure_structure.g_function_construction]
  refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
  have hc : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (combined_subspace U) = combined_subspace U := by simpa using additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_scaling_idempotent (p := p) hUI 1
  simp [additive_combinatorics_sieve.mollifier_function_construction, additive_combinatorics_sieve.Cone.truncate_at_j, hc]

end spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure.matrix_linear_map_equivalence
