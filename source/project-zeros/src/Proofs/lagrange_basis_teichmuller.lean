module

public import Proofs.witt_vector_modular_forms
public import Proofs.finsupp_transfer_identities
public import Proofs.adelic_point_membership
public import Proofs.zmod_shift_identity
public import Proofs.gauge_function_additivity
public import Proofs.lattice_eval_orthogonal

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.entropy_bilinear_form_bounds.compatible_weight_decomposition.sieve_convolution_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction

namespace lagrange_basis_cone_properties

section sigma_type_of_fin_pairs

variable {p : ℕ} [Fact p.Prime]

private theorem sum_mem_submodule {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (N : filtration_pair M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.good_matrix_predicate (u α)) : N.good_matrix_predicate (span_of_finset_pairwise s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.good_matrix_predicate (u α)) → N.good_matrix_predicate ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.top_relation.mirror_smul_x N.top_relation.mirror_point_n 0
    | cons a l ih =>
      intro hl
      exact N.top_relation.between_add_closed (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

private theorem hom_commutes_with_sum {Ω M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ)
    {σ : Type} (s : Finset σ) (u : σ → Ω.F) :
    finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (span_of_finset_pairwise s u) = span_of_finset_pairwise s fun i => finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (u i) := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => simp [finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation]
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation, ih]

private theorem dft_linearity {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} (s : Finset σ) (t : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) (ω : product_finite_type) :
    probabilistic_independence_bounds.submodule_x q ι (∑ i ∈ s, t i • a i) ω = ∑ i ∈ s, t i * probabilistic_independence_bounds.submodule_x q ι (a i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [probabilistic_independence_bounds.submodule_x]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, probabilistic_independence_bounds.binary_form_additive, probabilistic_independence_bounds.eval_smul_probabilistic_independence_bounds_3]
    simp only [ih]

private def lagrange_basis_element_lagrange_basis_cone_properties (p r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) : finsupp_zmod_p_pow p m :=
  ∑ l : Fin (r + 1), binomial_lower_triangular_matrix r s α l • (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p m)

private theorem lagrange_basis_diagonal (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    lagrange_basis_element_lagrange_basis_cone_properties p r m s α (α : ℕ) = 1 := by
  unfold lagrange_basis_element_lagrange_basis_cone_properties
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [binomial_lower_triangular_matrix, single_finsupp_probabilistic_independence_bounds]
  · intro b _ hb
    have hb' : (b : ℕ) ≠ α := fun h => hb (Fin.ext h)
    simp [single_finsupp_probabilistic_independence_bounds, Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ α) h

private theorem lagrange_basis_unit_property (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    is_initial_value (lagrange_basis_element_lagrange_basis_cone_properties p r m s α) := by
  rw [is_unit_iff_nonzero_invariant]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [reduce_mod_p_probabilistic_independence_bounds_3, Finsupp.mapRange_apply, lagrange_basis_diagonal, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [tensor_decomposition_constrained] at h1

private theorem teichmuller_lift_composition (ι : ℕ ↪ ℕ) (r m : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => binomial_power_matrix ((v : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (l : ℕ) : finsupp_zmod_p_pow p m) ω) α) =
      teichmuller_rep_eval ι (lagrange_basis_element_lagrange_basis_cone_properties p r m (v : ZMod (p ^ (m + 1))) α) := by
  funext ω
  simp only [teichmuller_rep_eval, lagrange_basis_element_lagrange_basis_cone_properties, dft_linearity, binomial_power_matrix, Matrix.mulVec, dotProduct]

private theorem cone_diff_is_scalar_multiple {r : ℕ} {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) (c : Fin (r + 1) → ℕ → ℝ≥0)
    (α : Fin (r + 1)) (j : ℕ) :
    additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (scalar_multiple_of_set_sequence c U α j - scalar_multiple_of_set_sequence c U α (j + 1)) = (c α j - c α (j + 1)) • combined_subspace U := by
  funext μ
  simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, scalar_multiple_of_set_sequence, Set.indicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · exact (tsub_mul _ _ _).symm
  · have hμ : μ ∉ U := fun h' => h (hUI h')
    simp [entropy_decomposition_determinant.module_map_teichmuller.combined_subspace, hμ]

private def uniform_weight_vector_lagrange_basis_cone_properties (r : ℕ) : ℕ →₀ ℤ := (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)

private theorem uniform_weight_vector_eval (r : ℕ) (l : Fin (r + 1)) : uniform_weight_vector_lagrange_basis_cone_properties r (l : ℕ) = r := by
  unfold uniform_weight_vector_lagrange_basis_cone_properties
  rw [Finsupp.smul_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ l := fun h => hb (Fin.ext h)
    simp [Finsupp.single_apply, hb']
  · intro h
    exact absurd (Finset.mem_univ l) h

private theorem teichmuller_vector_in_weight_set (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) :
    lagrange_basis_element_lagrange_basis_cone_properties p r m s α ∈ level_set_submodule p m (uniform_weight_vector_lagrange_basis_cone_properties r) (r : ℤ) := by
  unfold lagrange_basis_element_lagrange_basis_cone_properties level_set_submodule
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
  exact Finsupp.single_mem_supported _ _ (uniform_weight_vector_eval r l)

private theorem teichmuller_vector_support_bound (r m : ℕ) (s : ZMod (p ^ (m + 1))) (α : Fin (r + 1)) (i : ℕ) :
    diophantine_approximation_main_4 (uniform_weight_vector_lagrange_basis_cone_properties r) (span_scaled_element (lagrange_basis_element_lagrange_basis_cone_properties p r m s α) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => span_scaled_element (lagrange_basis_element_lagrange_basis_cone_properties p r m s α) i ⊓ level_set_submodule p m _ d)
    (r : ℤ))) (iSup_le fun _ => inf_le_left)
  exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (teichmuller_vector_in_weight_set r m s α)))

theorem at_zero_is_one {R : Type*} [CommRing R] (r : ℕ) : binomial_lower_triangular_matrix r (0 : R) = 1 := by
  ext i l
  simp only [binomial_lower_triangular_matrix, Matrix.one_apply]
  by_cases h : i = l
  · subst h
    simp
  · rw [if_neg h]
    have kernel_nonzero_2 : (i : ℕ) ≠ l := fun e => h (Fin.ext e)
    rcases lt_or_gt_of_ne kernel_nonzero_2 with hl | hl
    · rw [zero_pow (Nat.sub_ne_zero_of_lt hl), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt hl]
      simp

theorem cone_eval_zero_eq_cone_map {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ} (a : mono_data r)
    (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) : cone_with_integer_shift S n a Z 0 = additive_combinatorics_sieve.Cone.cone_module_from_family S n a Z := by
  simp only [cone_with_integer_shift, binomial_power_matrix, Int.cast_zero, at_zero_is_one, Matrix.one_mulVec]

theorem cone_eval_reversed_index_identity {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ} (y : Fin (r + 1) → ℕ → ℝ≥0)
    (U : Set ℝ) (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) :
    cone_reversed_coefficients S n (scalar_multiple_of_set_sequence y U) Z = cone_with_integer_shift S n (scalar_multiple_of_set_sequence (fun i => y (Fin.rev i)) U) Z 0 := by
  rw [cone_eval_zero_eq_cone_map]
  rfl

end sigma_type_of_fin_pairs

theorem cone_scaled_eq_matrix_transform {r : ℕ} (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • additive_combinatorics_sieve.Cone.truncate_at_j n (combined_subspace U)) =
      scalar_multiple_of_set_sequence (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [scalar_multiple_of_set_sequence, additive_combinatorics_sieve.Cone.truncate_at_j, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem matrix_transform_is_admissible {r : ℕ} (k : Fin (r + 1) → ℕ) (n : ℕ) :
    antitone_finitely_supported n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem valid_sequences_closed_under_addition {r n : ℕ} {c d : Fin (r + 1) → ℕ → ℝ≥0} (hc : antitone_finitely_supported n c) (hd : antitone_finitely_supported n d) :
    antitone_finitely_supported n (c + d) :=
  ⟨fun i => (hc.1 i).add (hd.1 i), fun i j hj => by simp [hc.2 i j hj, hd.2 i j hj]⟩

theorem cone_map_additive {r : ℕ} (c d : Fin (r + 1) → ℕ → ℝ≥0) (U : Set ℝ) : scalar_multiple_of_set_sequence (c + d) U = scalar_multiple_of_set_sequence c U + scalar_multiple_of_set_sequence d U := by
  funext i j
  simp [scalar_multiple_of_set_sequence, add_smul]

theorem index_sum_identity {r : ℕ} (y : Fin (r + 1) → ℕ → ℝ≥0) (n : ℕ) (U : Set ℝ) :
    scalar_multiple_of_set_sequence (fun i j => if j < n then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U +
                                     (scalar_multiple_of_set_sequence y U + scalar_multiple_of_set_sequence (fun i j => if j < n then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U) =
      scalar_multiple_of_set_sequence y U + scalar_multiple_of_set_sequence (fun _ j => if j < n then ((r : ℕ) : ℝ≥0) else 0) U := by
  funext i j μ
  have hri : (((r - (i : ℕ) : ℕ)) : ℝ≥0) + ((i : ℕ) : ℝ≥0) = (r : ℝ≥0) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  simp only [scalar_multiple_of_set_sequence, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [← hri]
    ring
  · simp

end lagrange_basis_cone_properties

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ)

namespace lagrange_basis_cone_properties

theorem teichmuller_map_is_measurable : uniform_random_variable (fun ω α => lift_to_zmod_power (p := p) (m := m) ι r α ω) := by
  have h := measurable_split_coordinates (p := p) (m := m) (ι := ι) (1 : transfer_structure_congruence p m) (r + 1)
  simpa [lift_to_zmod_power, probabilistic_independence_bounds.no_bad_pair_up_to_r] using h

theorem existence_of_fiber_element_matching_cone (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (v : ℤ) :
    ∃ y : Ω.F, (X.sum_inr_zero_extension ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).good_matrix_predicate y ∧
      transported_element hφ y = cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) (fun ω α => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (α : ℕ) : finsupp_zmod_p_pow p m) ω) v := by
  classical
  have hγ : approximation_transfer_3 p (combined_subspace U) := integrable_indicator_set hU.measurableSet hUI
  refine ⟨span_of_finset_pairwise Finset.univ fun α : Fin (r + 1) => span_of_finset_pairwise (Finset.range (m + 1)) fun j =>
      (c α j - c α (j + 1)) • X.ζ (span_scaled_element (lagrange_basis_element_lagrange_basis_cone_properties p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)), ?_, ?_⟩
  · exact sum_mem_submodule _ _ _ fun α _ => sum_mem_submodule _ _ _ fun j _ =>
      (X.sum_inr_zero_extension _).top_relation.mirror_smul_x (X.unnamed_witt_ring_over_predicate (.inl (is_fg_module_map_teichmuller_3 _ _)) (teichmuller_vector_support_bound r m _ α (j + 1))) _
  · show finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) _ = _
    rw [hom_commutes_with_sum]
    unfold cone_with_integer_shift additive_combinatorics_sieve.Cone.cone_module_from_family
    congr 1
    funext α
    rw [hom_commutes_with_sum]
    unfold additive_combinatorics_sieve.mollifier_function_construction span_of_finset_pairwise
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j + 1 ≤ m + 1 := Nat.succ_le_of_lt (Finset.mem_range.1 (Finset.mem_toList.1 hj))
    have hN : (span_scaled_element (lagrange_basis_element_lagrange_basis_cone_properties p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)).FG := Submodule.fg_span_singleton _
    have hu : is_initial_value (lagrange_basis_element_lagrange_basis_cone_properties p r m (v : ZMod (p ^ (m + 1))) α) := lagrange_basis_unit_property r m _ α
    have hE := teichmuller_lift_composition (p := p) ι r m v α
    rw [finite_strict_complete_distance.map_preserves_smul, hX (span_scaled_element (lagrange_basis_element_lagrange_basis_cone_properties p r m (v : ZMod (p ^ (m + 1))) α) (j + 1)) (Or.inl hN), S.fg_case_simplifies hN,
      S.constructed_object_at_coordinate_equals_G hγ hu hj', cone_diff_is_scalar_multiple hUI, ← S.g_homogeneous_in_gamma hγ _ hj' (coordinate_of_element_is_polynomial (ι := ι) hu)]
    exact congrArg (S.G _ (m + 1) (j + 1)) hE.symm

theorem sieve_bound_with_shifted_index (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (v : ℤ) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (cone_with_integer_shift S (m + 1) (constant_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0)
      (finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (-((r : ℤ) • uniform_weight_vector_cone_evaluation_bounds_3 r))).up)
      (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) v) := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have mem_v : cone_with_integer_shift S (m + 1) (constant_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0 =
      finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact filtration_basis_expansion.cone_coefficient_identity S ι hφ hU hUI ok hX (fun _ => r)
  have hneg : finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (-((r : ℤ) • uniform_weight_vector_cone_evaluation_bounds_3 r))).up =
      finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).eval_composed_with_w_nonzero := by
    rw [uniform_weight_vector_cone_evaluation_bounds_3, X.negation_witt_ring_over_predicate]
    rfl
  obtain ⟨y, hy, hyΦ⟩ := existence_of_fiber_element_matching_cone S ι hφ (c := c) hU hUI hX v
  have existence_special_eigenvector : cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) v = transported_element hφ y := hyΦ.symm
  rw [mem_v, hneg, existence_special_eigenvector]
  exact (probabilistic_independence_bounds.preserves_relation_matroid_filtration_valuation_3 φ (hφ Unit)).2 hy

end lagrange_basis_cone_properties

theorem sieve_decomposition_identity_sieve_convolution_identities (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N)
    {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : antitone_finitely_supported (m + 1) y) (hfy : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence y U)) :
    cone_reversed_coefficients S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) =
        (mapped_polynomial_element hφ (X := X) r).eval_composed_with_w_nonzero ⊞₂
          ((cone_reversed_coefficients S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) ⊞₂
              cone_with_integer_shift S (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0) ⊞₂
            (finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (-((r : ℤ) • uniform_weight_vector_cone_evaluation_bounds_3 r))).up)) ∧
      (mapped_polynomial_element hφ (X := X) r).good_matrix_predicate
        ((cone_reversed_coefficients S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) ⊞₂
            cone_with_integer_shift S (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0) ⊞₂
          (finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (-((r : ℤ) • uniform_weight_vector_cone_evaluation_bounds_3 r))).up)) := by
  classical
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (fun ω α => lift_to_zmod_power (p := p) (m := m) ι r α ω) := lagrange_basis_cone_properties.teichmuller_map_is_measurable ι
  have h_chi_mul : MeasurableSet U := hU.measurableSet
  have hyr : antitone_finitely_supported (m + 1) (fun i => y (Fin.rev i)) := ⟨fun i => hy.1 _, fun i j hj => hy.2 _ j hj⟩
  have hu := lagrange_basis_cone_properties.matrix_transform_is_admissible (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1)
  have hd := lagrange_basis_cone_properties.matrix_transform_is_admissible (fun i : Fin (r + 1) => (i : ℕ)) (m + 1)
  have boolean_component_weight := lagrange_basis_cone_properties.matrix_transform_is_admissible (fun _ : Fin (r + 1) => r) (m + 1)
  have hUT : decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U) =
      scalar_multiple_of_set_sequence (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U :=
    lagrange_basis_cone_properties.cone_scaled_eq_matrix_transform (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) U
  have mem_v : constant_scalar_cone_sequence r (m + 1) (combined_subspace U) = scalar_multiple_of_set_sequence (fun _ j => if j < m + 1 then ((r : ℕ) : ℝ≥0) else 0) U :=
    lagrange_basis_cone_properties.cone_scaled_eq_matrix_transform (fun _ : Fin (r + 1) => r) (m + 1) U
  have h_d_in_adjoin : (fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U)) =
      scalar_multiple_of_set_sequence (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U :=
    lagrange_basis_cone_properties.cone_scaled_eq_matrix_transform (fun i : Fin (r + 1) => (i : ℕ)) (m + 1) U
  have hdn : (mapped_polynomial_element hφ (X := X) r).eval_composed_with_w_nonzero =
      cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U)
        (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0 := by
    rw [(cone_base_point_characterization S ι hφ hU hUI ok hX).1, h_d_in_adjoin]
  have adelic_point_in_open := adelic_cone_construction.adelic_point_membership_in_open_set S ι hφ (r := r) hU hUI ok hX
  have variable_inl_shifted := lagrange_basis_cone_properties.sieve_bound_with_shifted_index S ι hφ (r := r) (c := fun i => y (Fin.rev i)) hU hUI ok hX 0
  have prob_ind_bounds := lagrange_basis_cone_properties.sieve_bound_with_shifted_index S ι hφ (r := r)
    (c := fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) hU hUI ok hX 0
  have diff_times_count := lagrange_basis_cone_properties.sieve_bound_with_shifted_index S ι hφ (r := r)
    (c := fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) hU hUI ok hX 0
  have norm_via_algebra_map := binomial_matrix_interpolation_properties.single_term_is_good hyr h_chi_mul hUI
  have trans_basis_subset := binomial_matrix_interpolation_properties.single_term_is_good hu h_chi_mul hUI
  have cubic_expansion_param := binomial_matrix_interpolation_properties.single_term_is_good hd h_chi_mul hUI
  have tV := binomial_matrix_interpolation_properties.single_term_is_good boolean_component_weight h_chi_mul hUI
  have h_all_satisfy : all_satisfy_predicate (m + 1) (scalar_multiple_of_set_sequence (fun i => y (Fin.rev i)) U +
      scalar_multiple_of_set_sequence (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U) := by
    rw [← lagrange_basis_cone_properties.cone_map_additive]
    exact binomial_matrix_interpolation_properties.single_term_is_good (lagrange_basis_cone_properties.valid_sequences_closed_under_addition hyr hu) h_chi_mul hUI
  have a1 := cone_eval_additive S norm_via_algebra_map trans_basis_subset one_point_weighted_sum_probabilistic_independence_bounds (some 0)
  have a2 := cone_eval_additive S cubic_expansion_param h_all_satisfy one_point_weighted_sum_probabilistic_independence_bounds (some 0)
  have a3 := cone_eval_additive S norm_via_algebra_map tV one_point_weighted_sum_probabilistic_independence_bounds (some 0)
  simp only [cone_family_by_option_int] at a1 a2 a3
  have e1 : cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence (fun i j => if j < m + 1 then (((i : ℕ) : ℕ) : ℝ≥0) else 0) U)
        (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0 ⊞₂
        (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence (fun i => y (Fin.rev i)) U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0 ⊞₂
          cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence (fun i j => if j < m + 1 then (((r - (i : ℕ) : ℕ)) : ℝ≥0) else 0) U)
            (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0) =
      cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence (fun i => y (Fin.rev i)) U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0 ⊞₂
        cone_with_integer_shift S (m + 1) (constant_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0 := by
    rw [← a1, ← a2, lagrange_basis_cone_properties.index_sum_identity, mem_v, a3]
  have kY := shift_identity_evaluation.main_evaluation_theorem S ι hφ hU hUI ok hX hyr
  have alg_struct := shift_identity_evaluation.main_evaluation_theorem S ι hφ hU hUI ok hX hu
  have eventually_relation_at_top : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (mapped_polynomial_element hφ (X := X) r).up (mapped_polynomial_element hφ (X := X) r).eval_composed_with_w_nonzero
      (finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (-((r : ℤ) • uniform_weight_vector_cone_evaluation_bounds_3 r))).up) :=
    (probabilistic_independence_bounds.preserves_relation_matroid_filtration_valuation_3 φ (hφ Unit)).2 (X.single_index_up_down_compatible _ _).1
  rw [lagrange_basis_cone_properties.cone_eval_reversed_index_identity, hUT, hdn]
  refine ⟨?_, (mapped_polynomial_element hφ (X := X) r).top_relation.between_add_closed ((mapped_polynomial_element hφ (X := X) r).top_relation.between_add_closed kY alg_struct) eventually_relation_at_top⟩
  calc _ = cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence (fun i => y (Fin.rev i)) U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0 ⊞₂
          cone_with_integer_shift S (m + 1) (constant_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) 0 ⊞₂
          finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (-((r : ℤ) • uniform_weight_vector_cone_evaluation_bounds_3 r))).up := (adelic_point_in_open.between_add_n_identity variable_inl_shifted).symm
    _ = _ := by rw [← e1]
    _ = _ := adelic_point_in_open.symm.indep_add_assoc diff_times_count.symm (adelic_point_in_open.between_add_closed variable_inl_shifted prob_ind_bounds).symm

end spectral_character_approximation.cone_evaluation_bounds.entropy_bilinear_form_bounds.compatible_weight_decomposition.sieve_convolution_identities
