module
public import Proofs.roots_of_unity_algebraic_integer
public import Proofs.cone_eval_mod_p
public import Proofs.witt_vector_frobenius
public import Proofs.witt_vector_unit_product
public import Proofs.finset_sum_cone_lemmas
public import Proofs.zmod_coeff_map_surjective
public import Proofs.cone_isometry_preservation
public import Proofs.normed_cone_structure
public import Proofs.filtration_complement_evaluation
public import Proofs.constructed_object_bounds
public import Proofs.cone_map_cauchy_sequence
public import Proofs.zmod_gauss_sum_decomposition_2

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section

namespace spectral_character_approximation.cone_evaluation_bounds.finsupp_transfer_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

variable {p m : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem span_scaled_succ_eq_span (v : finsupp_zmod_p_pow p m) : entropy_decomposition_determinant.module_map_teichmuller.span_scaled_element v (m + 1) = q0_pow_2b_minus_1 v := by
  unfold entropy_decomposition_determinant.module_map_teichmuller.span_scaled_element
  simp

omit [Fact p.Prime] in
theorem zero_is_bot_finsupp_transfer_identities (v : finsupp_zmod_p_pow p m) : entropy_decomposition_determinant.module_map_teichmuller.span_scaled_element v 0 = ⊥ := by
  unfold entropy_decomposition_determinant.module_map_teichmuller.span_scaled_element
  have h : ((p : ZMod (p ^ (m + 1)))) ^ (m + 1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simp [h]

omit [Fact p.Prime] in
theorem one_le_proj_of_gen (l : ℕ) : matrix_split_data (1 : transfer_structure_congruence p m) (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then m + 1 else 0, fun i => by dsimp only; split_ifs <;> omega, Or.inl ?_⟩
  unfold pi_conjugates_u
  apply le_antisymm
  · refine le_iSup_of_le ⟨l, by omega⟩ ?_
    simp [scaled_grid_lattice.identity_coeff_at_index, span_scaled_succ_eq_span]
  · refine iSup_le fun i => ?_
    by_cases h : (i : ℕ) = l
    · simp [h, scaled_grid_lattice.identity_coeff_at_index, span_scaled_succ_eq_span]
    · simp [h, zero_is_bot_finsupp_transfer_identities]

theorem zero_index_identity {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : binomial_power_matrix (0 : R) Z = Z := by
  funext i
  simp only [binomial_power_matrix, binomial_lower_triangular_matrix, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hli) with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp

theorem zero_right_id {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (z : X) : inner_product_form z (0 : X) = 0 := by
  simp [inner_product_form, norm_from_origin]

theorem finsupp_single_sum_eval_finsupp_transfer_identities {r : ℕ} (b : Fin (r + 1) → ℕ) (l : ℕ) :
    (∑ i : Fin (r + 1), Finsupp.single (i : ℕ) (b i : ℤ)) l =
      ∑ i : Fin (r + 1), if (i : ℕ) = l then (b i : ℤ) else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem flat_rep_sum_commutes {R : Type} [CommRing R] {M N : finite_strict_complete_distance.{0} R} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (h : ∀ A : M.Sub Unit, finite_strict_complete_distance.is_pow_of_succ (M := N) (φ.app Unit A) = finite_strict_complete_distance.is_pow_of_succ A) {σ : Type} (s : Finset σ)
    (u : σ → M.F) : finite_strict_complete_distance.lift_filter_from_submodule φ h (span_of_finset_pairwise s u) = span_of_finset_pairwise s fun l => finite_strict_complete_distance.lift_filter_from_submodule φ h (u l) := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => simp [finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation]
  | cons l L ih => simp [finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, ih]

end spectral_character_approximation.cone_evaluation_bounds.finsupp_transfer_identities

namespace spectral_character_approximation.cone_evaluation_bounds.filtration_basis_expansion
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ)

theorem cone_coefficient_identity (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) (b : Fin (r + 1) → ℕ) :
    cone_with_integer_shift S (m + 1) (fun i => b i • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U)) (fun ω α => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) ω) 0 =
      finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (b l : ℤ))).up := by
  classical
  have hpf : approximation_transfer_3 p (combined_subspace U) := ok.pf
  have cone_indep_bounds := S.cone_image_nonempty_weighted_sum_generators_3 ok (ι := ι) (1 : transfer_structure_congruence p m)
  have hmem : ∀ (c : ℝ≥0) (l : ℕ), c • S.modular_filter_def (combined_subspace U) lam ι (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) ∈
      {y | Cone (S.modular_filter_def (combined_subspace U) lam ι '' {N | matrix_split_data (1 : transfer_structure_congruence p m) N}) y} := fun c l =>
    Cone.smul c (Cone.gen ⟨_, finsupp_transfer_identities.one_le_proj_of_gen l, rfl⟩)
  have h_claim : ∀ α : Fin (r + 1), additive_combinatorics_sieve.mollifier_function_construction S (m + 1) (b α • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U))
      (fun ω => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) ω) = ((b α : ℕ) : ℝ≥0) • S.modular_filter_def (combined_subspace U) lam ι (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m)) := by
    intro α
    have hE : uniform_random_variable (fun ω => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) ω) := v_d_is_independent_set
    have htop : S.G (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((b α • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U)) m -
        (b α • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U)) (m + 1))) (m + 1) (m + 1) (fun ω => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) ω) =
        ((b α : ℕ) : ℝ≥0) • S.modular_filter_def (combined_subspace U) lam ι (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m)) := by
      have e1 : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((b α • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U)) m -
          (b α • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U)) (m + 1)) = ((b α : ℕ) : ℝ≥0) • combined_subspace U := by
        funext μ
        by_cases hμ : μ ∈ U
        · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, additive_combinatorics_sieve.Cone.truncate_at_j, Set.indicator_of_mem (hUI hμ), nsmul_eq_mul]
        · have h0 : combined_subspace U μ = 0 := Set.indicator_of_notMem hμ _
          simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, additive_combinatorics_sieve.Cone.truncate_at_j, Set.indicator_apply, h0]
      rw [e1, S.g_homogeneous_in_gamma hpf _ le_rfl hE, ← S.constructed_object_at_coordinate_equals_G hpf elements_satisfy_condition le_rfl, finsupp_transfer_identities.span_scaled_succ_eq_span,
        S.fg_case_simplifies (Submodule.fg_span_singleton _)]
    unfold additive_combinatorics_sieve.mollifier_function_construction
    rw [cone_indep_bounds.finprod_single (a := m) (Finset.self_mem_range_succ m) (by rw [htop]; exact hmem _ _)
      (fun j hj hjm => ?_)]
    · exact htop
    · have hj' : j < m := by
        have := Finset.mem_range.1 hj
        omega
      have e0 : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((b α • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U)) j -
          (b α • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U)) (j + 1)) = (0 : ℝ≥0) • combined_subspace U := by
        funext μ
        simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, additive_combinatorics_sieve.Cone.truncate_at_j, hj', hj'.le, show j + 1 < m + 1 by omega]
      rw [e0, S.g_homogeneous_in_gamma hpf _ (by omega) hE, normed_smul_metric_space.zero_smul']
  have hL : cone_with_integer_shift S (m + 1) (fun i => b i • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U))
      (fun ω α => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) ω) 0 =
      span_of_finset_pairwise Finset.univ fun α : Fin (r + 1) => ((b α : ℕ) : ℝ≥0) • S.modular_filter_def (combined_subspace U) lam ι (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m)) := by
    unfold cone_with_integer_shift additive_combinatorics_sieve.Cone.cone_module_from_family
    simp only [Int.cast_zero, finsupp_transfer_identities.zero_index_identity]
    exact congrArg _ (funext h_claim)
  set k : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (b l : ℤ) with k_def
  have hk : ∀ l, 0 ≤ k l := by
    intro l
    rw [k_def, finsupp_transfer_identities.finsupp_single_sum_eval_finsupp_transfer_identities]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hR : finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension k).up =
      span_of_finset_pairwise k.support fun l => ((k l).toNat : ℝ≥0) • S.modular_filter_def (combined_subspace U) lam ι (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) := by
    rw [up_of_nonneg X hk, finsupp_transfer_identities.flat_rep_sum_commutes]
    refine finset_sum_congr_modular_pair_constructions fun l _ => ?_
    rw [finite_strict_complete_distance.map_preserves_smul, hX _ (Or.inl (Submodule.fg_span_singleton _))]
  rw [hL, hR]
  refine cone_indep_bounds.ext (cone_indep_bounds.finsum_mem_cone fun α _ => hmem _ _) (cone_indep_bounds.finsum_mem_cone fun l _ => hmem _ _) fun z hz => ?_
  rw [cone_indep_bounds.pairing_finset_sum hz fun α _ => hmem _ _, cone_indep_bounds.pairing_finset_sum hz fun l _ => hmem _ _]
  have hkv : ∀ l, k l = if h : l < r + 1 then (b ⟨l, h⟩ : ℤ) else 0 := by
    intro l
    rw [k_def, finsupp_transfer_identities.finsupp_single_sum_eval_finsupp_transfer_identities]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨l, h⟩]
      · simp
      · intro i _ hi
        rw [if_neg]
        intro e
        exact hi (Fin.ext e)
      · simp
    · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
  have hsub : k.support ⊆ Finset.range (r + 1) := by
    intro l hl
    rw [Finsupp.mem_support_iff, hkv] at hl
    rw [Finset.mem_range]
    by_contra h
    exact hl (dif_neg h)
  rw [Finset.sum_subset hsub ?_, Finset.sum_range]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [hkv, dif_pos α.isLt]
    simp
  · intro l _ hl
    rw [Finsupp.notMem_support_iff.1 hl]
    simp [normed_smul_metric_space.zero_smul', finsupp_transfer_identities.zero_right_id]

end spectral_character_approximation.cone_evaluation_bounds.filtration_basis_expansion
