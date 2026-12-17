module
public import Proofs.witt_vector_teichmuller_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.shift_identity_evaluation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

section cone_module_product_expansion

variable {p : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)}

private theorem shift_zero_base_case {R : Type*} [CommRing R] (r : ℕ) : binomial_lower_triangular_matrix r (0 : R) = 1 := by
  ext i l
  simp only [binomial_lower_triangular_matrix, Matrix.one_apply]
  split_ifs with h
  · subst h
    simp
  · rcases lt_or_gt_of_ne (fun e : (l : ℕ) = i => h (Fin.ext e.symm)) with hl | hl
    · simp [Nat.choose_eq_zero_of_lt hl]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hl)]

private theorem zero_scalar_mul_eq_id {n r : ℕ} (x : Fin (r + 1) → ZMod (p ^ n)) :
    binomial_power_matrix ((0 : ℤ) : ZMod (p ^ n)) x = x := by
  simp [binomial_power_matrix, shift_zero_base_case]

private theorem binomial_index_identity (r : ℕ) (l : Fin (r + 1)) : graded_weight_vector r (l : ℕ) = l := by
  unfold graded_weight_vector
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem nat_cast_in_indexed_family (r m : ℕ) (α : Fin (r + 1)) :
    (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) ∈ level_set_submodule p m (-graded_weight_vector r) (-(α : ℤ)) := by
  unfold level_set_submodule
  simp only [single_finsupp_probabilistic_independence_bounds]
  refine Finsupp.single_mem_supported _ _ ?_
  show (-graded_weight_vector r) (α : ℕ) = -(α : ℤ)
  rw [Finsupp.neg_apply, binomial_index_identity]

private theorem applied_to_family_element (r m : ℕ) (α : Fin (r + 1)) (i : ℕ) :
    diophantine_approximation_main_4 (-graded_weight_vector r) (span_scaled_element (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => span_scaled_element (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) i ⊓ level_set_submodule p m _ d)
    (-(α : ℤ)))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (nat_cast_in_indexed_family r m α)))

private theorem elements_satisfy_condition (m : ℕ) (a : ℕ) : is_initial_value (single_finsupp_probabilistic_independence_bounds a : finsupp_zmod_p_pow p m) := by
  rw [is_unit_iff_nonzero_invariant]
  intro h
  have h1 := congrArg (fun b => b a) h
  simp [reduce_mod_p_probabilistic_independence_bounds_3, single_finsupp_probabilistic_independence_bounds, tensor_decomposition_constrained] at h1

private theorem sub_mem_of_all_mem {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (N : filtration_pair M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.good_matrix_predicate (u α)) : N.good_matrix_predicate (span_of_finset_pairwise s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.good_matrix_predicate (u α)) → N.good_matrix_predicate ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.top_relation.mirror_smul_x N.top_relation.mirror_point_n 0
    | cons a l ih =>
      intro hl
      exact N.top_relation.between_add_closed (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private theorem linear_map_preserves_finset_sum {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {σ : Type}
    (s : Finset σ) (u : σ → Ω.F) :
    finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (span_of_finset_pairwise s u) = span_of_finset_pairwise s fun i => finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (u i) := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => simp [finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, ih]

private theorem difference_of_is_scalar_multiple_shift_identity_evaluation {r : ℕ} {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (scalar_multiple_of_set_sequence c U α j - scalar_multiple_of_set_sequence c U α (j + 1)) = (c α j - c α (j + 1)) • combined_subspace U := by
  funext μ
  simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, scalar_multiple_of_set_sequence, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [entropy_decomposition_determinant.module_map_teichmuller.combined_subspace, hμ]

end cone_module_product_expansion

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ)

theorem main_evaluation_theorem (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N)
    {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : antitone_finitely_supported (m + 1) y) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (mapped_polynomial_element hφ (X := X) r).up (mapped_polynomial_element hφ (X := X) r).eval_composed_with_w_nonzero
      (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power ι r α ω) 0) := by
  classical
  have hγ : approximation_transfer_3 p (combined_subspace U) := integrable_indicator_set hU.measurableSet hUI
  have h_weyl_norm : (X.sum_inr_zero_extension (-graded_weight_vector r)).good_matrix_predicate (span_of_finset_pairwise Finset.univ fun α : Fin (r + 1) =>
      span_of_finset_pairwise (Finset.range (m + 1)) fun j => (y α j - y α (j + 1)) • X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) (j + 1))) :=
    sub_mem_of_all_mem _ _ _ fun α _ => sub_mem_of_all_mem _ _ _ fun j _ =>
      (X.sum_inr_zero_extension _).top_relation.mirror_smul_x (X.unnamed_witt_ring_over_predicate (.inl (is_fg_module_map_teichmuller_3 _ _)) (applied_to_family_element r m α (j + 1))) _
  have h_zero_locus_prop : finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (span_of_finset_pairwise Finset.univ fun α : Fin (r + 1) =>
      span_of_finset_pairwise (Finset.range (m + 1)) fun j => (y α j - y α (j + 1)) • X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) (j + 1))) =
      cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power ι r α ω) 0 := by
    rw [linear_map_preserves_finset_sum]
    unfold cone_with_integer_shift additive_combinatorics_sieve.Cone.cone_module_from_family
    congr 1
    funext α
    rw [linear_map_preserves_finset_sum]
    unfold additive_combinatorics_sieve.mollifier_function_construction span_of_finset_pairwise
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (span_scaled_element (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : is_initial_value (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) := elements_satisfy_condition m _
    have hE : (fun ω => binomial_power_matrix ((0 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => lift_to_zmod_power ι r l ω) α) =
        teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) := by
      funext ω
      rw [zero_scalar_mul_eq_id]
      rfl
    rw [finite_strict_complete_distance.map_preserves_smul, hX (span_scaled_element (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) (j + 1)) (Or.inl hN), S.fg_case_simplifies hN, S.constructed_object_at_coordinate_equals_G hγ hu hj',
      difference_of_is_scalar_multiple_shift_identity_evaluation hUI, ← S.g_homogeneous_in_gamma hγ _ hj' (coordinate_of_element_is_polynomial (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm
  rw [← h_zero_locus_prop]
  exact (probabilistic_independence_bounds.preserves_relation_matroid_filtration_valuation_3 φ (hφ Unit)).2 h_weyl_norm

end spectral_character_approximation.cone_evaluation_bounds.shift_identity_evaluation
