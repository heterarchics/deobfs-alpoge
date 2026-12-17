module
public import Proofs.step_function_degree_bounds
public import Proofs.indicator_matrix_lattice
import Proofs.height_sublattice_bounds
import Proofs.submodule_relation_props

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_submodule_construction
open matroid_structure_entropy_decomposition_determinant_3 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def matrix_injection {R : Type} [CommRing R] (t : Matrix κ ι R) : Matrix κ (ι ⊕ κ) R := fromCols t (-1)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem map_commutes_with_adjugate (R : Type) [CommRing R] (t : Matrix κ ι ℤ) : matrix_map_int_to_ring R (matrix_injection t) = matrix_injection (matrix_map_int_to_ring R t) := by
  ext k (i | k')
  · simp [matrix_injection]
  · by_cases h : k = k' <;> simp [matrix_injection, h]

section Graph
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev section_agrees_on_neighborhood : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).sum_submodule Λ ⊓ preimage_2 (matrix_injection t) ⊥

omit [DecidableEq ι] in
theorem mem_affine_chart_iff {x : ι ⊕ κ → M.W} : x ∈ (section_agrees_on_neighborhood t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ multiplicative_action_instance M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_top_carrier, Submodule.mem_top,
    true_and, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot, matrix_injection, matrix_vec_mul_fromCols, action_neg_invariant,
    gl_rep_one, add_neg_eq_zero]

theorem graph_inl_map_top : (section_agrees_on_neighborhood t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.preimage_2 t := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h₁, h₂⟩ := (mem_affine_chart_iff t Λ).1 hx
    rwa [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matrix_vec_mul_fromCols, gl_rep_one, graded_map_preserves_zero, add_zero, h₂]
  · refine ⟨Sum.elim y (multiplicative_action_instance M.W t y), (mem_affine_chart_iff t Λ).2 ⟨hy, rfl⟩, ?_⟩
    rw [matrix_vec_mul_fromCols, gl_rep_one, graded_map_preserves_zero, add_zero]; rfl

theorem inf_complement_is_bot_matrix_submodule_construction : section_agrees_on_neighborhood t Λ ⊓ preimage_2 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun x ⟨hg, hp⟩ => ?_
  have h0 : (fun i => x (.inl i)) = 0 := by simpa [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matrix_vec_mul_fromCols] using hp
  have hx := h0 ▸ (mem_affine_chart_iff t Λ).1 hg
  ext (i | k)
  exacts [congrFun h0 i, by simpa using (congrFun hx.2 k).symm]

theorem rank_graph_full : finite_strict_complete_distance.theta_log_map (section_agrees_on_neighborhood t Λ) = finite_strict_complete_distance.theta_log_map (M := M) (Λ.preimage_2 t) := by
  rw [finite_strict_complete_distance.rank_map_decomposition (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), graph_inl_map_top, inf_complement_is_bot_matrix_submodule_construction, finite_strict_complete_distance.rank_bot_zero,
    add_zero]

omit [DecidableEq ι] in
theorem top_map_preservation (h : (⊤ : M.Sub ι).map t = ⊤) : ((⊤ : M.Sub ι).sum_submodule Λ).map (matrix_injection t) = ⊤ := by
  rw [matrix_injection, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, h, top_sup_eq]
end Graph

variable {A : matroid_structure_entropy_decomposition_determinant_3} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem eq_matrix_submodule_construction (Λ : A.M.Sub κ) : equiv_extension_pointwise_iff (matrix_injection t) (finsum_is_O_of_each_is_O ⊤ Λ) = section_agrees_on_neighborhood (matrix_map_int_to_ring ℚ t) Λ := by
  rw [matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff, map_commutes_with_adjugate]

theorem rank_reduction_bound (d : entropy_structure A) (hΛ : A.sub_module_closure_inductive Λ) (P : Nat.Primes) :
    finite_strict_complete_distance.theta_log_map (M := (A.res P).M) ((A.red P Λ).preimage_2 (matrix_map_int_to_ring _ t)) - finite_strict_complete_distance.theta_log_map (M := A.M) (Λ.preimage_2 (matrix_map_int_to_ring ℚ t)) ≤
      A.local_relative_measure P (matrix_injection t) (finsum_is_O_of_each_is_O ⊤ Λ) := by
  set S : A.M.Sub (ι ⊕ κ) := finsum_is_O_of_each_is_O ⊤ Λ with hS
  have hQ := finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring ℚ (matrix_injection t)) S
  rw [show S ⊓ preimage_2 (matrix_map_int_to_ring ℚ (matrix_injection t)) ⊥ = equiv_extension_pointwise_iff (matrix_injection t) S from rfl, hS, eq_matrix_submodule_construction, rank_graph_full, ← hS] at hQ
  have h_main_bound_2 : A.red P S = (⊤ : (A.res P).M.Sub ι).sum_submodule (A.red P Λ) := by
    rw [hS, finsum_is_O_of_each_is_O, A.dual_map_preserves_submodule_join, matroid_structure_entropy_decomposition_determinant_3.red_top_is_top_ring_hom_reduction_properties]
  have hK := finite_strict_complete_distance.rank_map_decomposition (matrix_map_int_to_ring _ (matrix_injection t)) (A.red P S)
  rw [map_commutes_with_adjugate, h_main_bound_2, rank_graph_full, ← h_main_bound_2, ← map_commutes_with_adjugate, A.preserves_lattice_configuration_box_element] at hK
  have hr := ENNReal.toReal_mono (matroid_structure_entropy_decomposition_determinant_3.bilinear_pairing_finite P
    (d.summable _ _ (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type matroid_structure_entropy_decomposition_determinant_3.top_submodule_is_good hΛ))) (A.image_map_matrix_compatibility P (matrix_injection t) S).2
  rw [finite_strict_complete_distance.rel_toReal_eq_rank_diff (A.image_map_matrix_compatibility P (matrix_injection t) S).1, A.preserves_lattice_configuration_box_element] at hr
  rw [matroid_structure_entropy_decomposition_determinant_3.eq_measure_toReal]; linarith

variable (d : entropy_structure A) (ν : geometric_data A)

theorem valuation_bound_with_cardinality (hΛ : A.sub_module_closure_inductive Λ) : d.degree_plus_weighted_log ν (equiv_extension_pointwise_iff (matrix_injection t) (finsum_is_O_of_each_is_O ⊤ Λ)) ≤
    d.degree_plus_weighted_log ν (Λ.preimage_2 (matrix_map_int_to_ring ℚ t) : A.M.Sub ι) + entropy_bound_m (Fintype.card ι + Fintype.card κ) := by
  have hG := matroid_structure_entropy_decomposition_determinant_3.good_closed_under_integer_matrix (matrix_injection t) (matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type matroid_structure_entropy_decomposition_determinant_3.top_submodule_is_good hΛ)
  set p := fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)
  have hp : matrix_map_int_to_ring ℚ p = fromCols 1 0 := by ext i (j | j) <;> simp [p, Matrix.one_apply]
  have h := d.degree_lower_bound_partial_sum ν p hG ∅ (Finset.disjoint_empty_left _)
  have boolean_component_weight := d.rank_bound_identity_cols hG
  rw [← d.height_coe_integer_matrix hG, hp] at h
  rw [eq_matrix_submodule_construction] at h boolean_component_weight ⊢
  rw [matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff, matroid_structure_entropy_decomposition_determinant_3.g_S_bound, hp, inf_complement_is_bot_matrix_submodule_construction, graph_inl_map_top, d.degree_bot_is_zero] at h
  simp only [Finset.sum_empty, add_zero, sub_zero] at h
  linarith

def error_term_def (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * entropy_bound_m (m + 2 * n)

theorem valuation_inequality_with_prime_sum (hΛ : A.sub_module_closure_inductive Λ) {N : ℝ} (hN : 1 ≤ N) (ht : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ t) N) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.degree_plus_weighted_log ν Λ - d.degree_plus_weighted_log ν (g_S_bound (matrix_injection t) (finsum_is_O_of_each_is_O ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ * A.local_relative_measure ℓ (matrix_injection t) (finsum_is_O_of_each_is_O ⊤ Λ) -
      error_term_def (Fintype.card ι) (Fintype.card κ) N ≤ d.degree_plus_weighted_log ν (Λ.preimage_2 (matrix_map_int_to_ring ℚ t) : A.M.Sub ι) := by
  have hS := matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type (matroid_structure_entropy_decomposition_determinant_3.top_submodule_is_good (ι := ι)) hΛ
  have h := d.degree_lower_bound_partial_sum ν (matrix_injection t) hS s hs
  have hk := valuation_bound_with_cardinality t d ν hΛ
  have hn : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (matrix_injection t)) N := by
    rw [map_commutes_with_adjugate]; rintro k (i | k')
    · simpa [matrix_injection] using ht k i
    · by_cases e : k = k' <;> simp [matrix_injection, e, hN, zero_le_one.trans hN]
  have boolean_component_weight := d.height_upper_bound_height_and_prime_bounds hS (by linarith) hn
  rw [d.height_coe_integer_matrix hS, Fintype.card_sum, add_assoc, ← two_mul] at boolean_component_weight
  have hl := finite_strict_complete_distance.rank_monotone_in_naturals (M := A.M) (le_top : (finsum_is_O_of_each_is_O ⊤ Λ).map (matrix_map_int_to_ring ℚ (matrix_injection t)) ≤ ⊤)
  rw [finite_strict_complete_distance.rank_top_formula, A.mass, mul_one] at hl
  have := mul_le_mul_of_nonneg_right hl (Real.log_nonneg hN)
  have hm : entropy_bound_m (Fintype.card ι + Fintype.card κ) ≤ entropy_bound_m (Fintype.card ι + 2 * Fintype.card κ) :=
    entropy_bound_m_is_monotone (by omega)
  rw [d.degree_additive_on_subspaces ν matroid_structure_entropy_decomposition_determinant_3.top_submodule_is_good hΛ, d.degree_top_is_zero, zero_add] at h
  unfold error_term_def
  linarith

end matrix_submodule_construction
end entropy_decomposition_determinant
