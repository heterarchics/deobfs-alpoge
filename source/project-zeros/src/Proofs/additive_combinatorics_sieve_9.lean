module
public import Proofs.convex_sum_pairing_bounds

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, product_finite_type → Γ j}

theorem foldr_binary_op_support {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} [DecidableEq σ]
    (u : σ → X) {i j : σ} (hij : i ≠ j) (hu : ∀ k, k ≠ i → k ≠ j → u k = 0) :
    ∀ l : List σ, l.Nodup →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if i ∈ l then u i else 0) ⊞₂ (if j ∈ l then u j else 0)
  | [], _ => by simp
  | a :: t, hl => by
    have ha : a ∉ t := (List.nodup_cons.1 hl).1
    have ih := foldr_binary_op_support u hij hu t (List.nodup_cons.1 hl).2
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    rw [ih]
    by_cases hai : a = i
    · subst hai
      have h_val_lt_one_2 : j ≠ a := Ne.symm hij
      simp [ha, h_val_lt_one_2]
    · by_cases haj : a = j
      · subst haj
        have hia : i ≠ a := Ne.symm hai
        simp only [ha, hia, false_or, if_false, true_or, if_true, op_zero_right]
        exact op_commutativity _ _
      · have hia : i ≠ a := Ne.symm hai
        have h_val_lt_one_2 : j ≠ a := Ne.symm haj
        simp [hu a hai haj, hia, h_val_lt_one_2]

theorem linearity_additive_combinatorics_sieve (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (hL : ∀ j, Loc (Z j)) {κ : Type} (s : Finset κ) (τ : κ → ι → ℝ≥0) :
    span_of_finset_pairwise s (fun i => matrix_patch W Z (τ i)) = matrix_patch W Z (∑ i ∈ s, τ i) := by
  have h0 : matrix_patch W Z 0 = 0 := by simpa using weighted_sum_smul_linearity W (Z := Z) (0 : ℝ≥0) (0 : ι → ℝ≥0)
  have key : ∀ l : List κ, (l.map fun i => matrix_patch W Z (τ i)).foldr (· ⊞₂ ·) 0 = matrix_patch W Z (l.map τ).sum := by
    intro l
    induction l with
    | nil => simp [h0]
    | cons a t ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, ih, pair_quantity_additive W hK one_point_weighted_sum_probabilistic_independence_bounds hL]
  unfold span_of_finset_pairwise
  rw [key]
  congr 1
  exact Finset.sum_map_toList s τ

theorem pair_expansion [DecidableEq ι] (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (hL : ∀ j, Loc (Z j)) {i j : ι} (hij : i ≠ j) :
    kernel_quotient_path_construction W (shifted_pair (Z i) (Z j)) = matrix_patch W Z (Pi.single i 1 + Pi.single j 1) := by
  have hR : matrix_patch W Z (Pi.single i 1 + Pi.single j 1) = kernel_quotient_path_construction W (Z i) ⊞₂ kernel_quotient_path_construction W (Z j) := by
    unfold matrix_patch span_of_finset_pairwise
    rw [foldr_binary_op_support _ hij ?_ _ (Finset.nodup_toList _)]
    · simp [Pi.single_apply, hij, Ne.symm hij]
    · intro k hki hkj
      simp [Pi.single_apply, hki, hkj]
  rw [hR]
  obtain ⟨g, I, hd, not_indep_x⟩ := one_point_weighted_sum_probabilistic_independence_bounds.cardinality_injection_bound
  have key := (indep_pair_map_add_and_orthogonal (W := W) (indep_of_disjoint_index_sets (not_indep_x i) (not_indep_x j) (hd hij))).1
  have boolean_component_weight : loc_action g (shifted_pair (Z i) (Z j)) = shifted_pair (loc_action g (Z i)) (loc_action g (Z j)) := rfl
  rw [← boolean_component_weight, ← W_equivariance g ((hL i).shifted_pair (hL j)), ← W_equivariance g (hL i), ← W_equivariance g (hL j), ← smul_add_distributive] at key
  exact MulAction.injective g key

theorem injective_family_expansion [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (one_point_weighted_sum_probabilistic_independence_bounds : mutually_independent Z) (hL : ∀ j, Loc (Z j)) {κ : Type} [Fintype κ]
    (e : κ → ι) (he : Function.Injective e) :
    kernel_quotient_path_construction W (fun ω k => Z (e k) ω) = matrix_patch W Z (∑ k, Pi.single (e k) 1) := by
  obtain ⟨g, I, hd, not_indep_x⟩ := one_point_weighted_sum_probabilistic_independence_bounds.cardinality_injection_bound
  have subfield_gen_canonical_le : ∀ j, Loc (loc_action g (Z j)) := fun j => (hL j).loc_action g
  have hY : mutually_independent fun j => loc_action g (Z j) := independent_family_measure.mutually_indep_of_disjoint_supports not_indep_x hd
  have h_im_symm : mutually_independent fun k => loc_action g (Z (e k)) :=
    independent_family_measure.mutually_indep_of_disjoint_supports (fun k => not_indep_x (e k)) fun a b hab => hd (he.ne hab)
  have derivation_coefficient_uniqueness : kernel_quotient_path_construction W (fun ω k => loc_action g (Z (e k)) ω) =
      matrix_patch W (fun j => loc_action g (Z j)) (∑ k, Pi.single (e k) 1) := by
    rw [← linearity_additive_combinatorics_sieve W hK hY subfield_gen_canonical_le Finset.univ,
      show kernel_quotient_path_construction W (fun ω k => loc_action g (Z (e k)) ω) = matrix_patch W (fun k => loc_action g (Z (e k))) 1 from
        (scale_one_gives_second W h_im_symm fun k => subfield_gen_canonical_le (e k)).symm]
    simp only [weighted_sum_single_index]
    unfold matrix_patch
    simp
  have h_kernel_bound_2 : kernel_quotient_path_construction W (fun ω k => loc_action g (Z (e k)) ω) = g • kernel_quotient_path_construction W (fun ω k => Z (e k) ω) :=
    (W_equivariance g (Loc.iInf_mem_x fun k => hL (e k))).symm
  have bilinear_sum_eq : ∀ t : ι → ℝ≥0, matrix_patch W (fun j => loc_action g (Z j)) t = g • matrix_patch W Z t := by
    intro t
    unfold matrix_patch
    rw [smul_finite_sum]
    congr 1
    funext j
    rw [smul_comm, W_equivariance g (hL j)]
  refine MulAction.injective g ?_
  show g • _ = g • _
  rw [← h_kernel_bound_2, ← bilinear_sum_eq]
  exact derivation_coefficient_uniqueness

theorem dist_bound_additive_combinatorics_sieve (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) {Z' : ∀ j, product_finite_type → Γ j} (h_transform_inv_cancel : mutually_independent fun j => shifted_pair (Z j) (Z' j)) (hL : ∀ j, Loc (Z j))
    (hL' : ∀ j, Loc (Z' j)) (t : ι → ℝ≥0) :
    dist (matrix_patch W Z t) (matrix_patch W Z' t) ^ 2 ≤ ∑ j, (t j : ℝ) ^ 2 * dist (kernel_quotient_path_construction W (Z j)) (kernel_quotient_path_construction W (Z' j)) ^ 2 := by
  obtain ⟨g, I, hd, not_indep_x⟩ := h_transform_inv_cancel.cardinality_injection_bound
  have h1 : ∀ j, DependsOn (loc_action g (Z j)) (I j : Set pair_index_type_entropy_decomposition_determinant) := fun j _ _ h => congrArg Prod.fst (not_indep_x j h)
  have h2 : ∀ j, DependsOn (loc_action g (Z' j)) (I j : Set pair_index_type_entropy_decomposition_determinant) := fun j _ _ h => congrArg Prod.snd (not_indep_x j h)
  have subfield_gen_canonical_le : ∀ j, Loc (loc_action g (Z j)) := fun j => (hL j).loc_action g
  have h_log_discr_bound : ∀ j, Loc (loc_action g (Z' j)) := fun j => (hL' j).loc_action g
  have h_diag_nonneg : mutually_independent fun j => loc_action g (Z j) := independent_family_measure.mutually_indep_of_disjoint_supports h1 hd
  have h_mul_inv_eq_one : mutually_independent fun j => loc_action g (Z' j) := independent_family_measure.mutually_indep_of_disjoint_supports h2 hd
  have bilinear_sum_eq : ∀ V : ∀ j, product_finite_type → Γ j, (∀ j, Loc (V j)) → matrix_patch W (fun j => loc_action g (V j)) t = g • matrix_patch W V t := by
    intro V hV
    unfold matrix_patch
    rw [smul_finite_sum]
    congr 1
    funext j
    rw [smul_comm, W_equivariance g (hV j)]
  have hF : ∀ j, dist (kernel_quotient_path_construction W (Z j)) (kernel_quotient_path_construction W (Z' j)) = dist (kernel_quotient_path_construction W (loc_action g (Z j))) (kernel_quotient_path_construction W (loc_action g (Z' j))) := by
    intro j
    rw [← W_equivariance g (hL j), ← W_equivariance g (hL' j), _root_.dist_smul]
  rw [← _root_.dist_smul g (matrix_patch W Z t) (matrix_patch W Z' t), ← bilinear_sum_eq Z hL, ← bilinear_sum_eq Z' hL']
  simp only [hF]
  have h_shift_degree_eq : ∀ j, (t j : ℝ) * inner_product_form (kernel_quotient_path_construction W (loc_action g (Z j))) (kernel_quotient_path_construction W (loc_action g (Z' j))) ≤
      inner_product_form (kernel_quotient_path_construction W (loc_action g (Z j))) (matrix_patch W (fun j => loc_action g (Z' j)) t) := by
    intro j
    have hsum : ∑ k, inner_product_form (kernel_quotient_path_construction W (loc_action g (Z j))) (t k • kernel_quotient_path_construction W (loc_action g (Z' k))) =
        (t j : ℝ) * inner_product_form (kernel_quotient_path_construction W (loc_action g (Z j))) (kernel_quotient_path_construction W (loc_action g (Z' j))) := by
      rw [Finset.sum_eq_single j]
      · rw [inner_smul_right_normed_cone_structure]
      · intro k _ hkj
        rw [inner_smul_right_normed_cone_structure, (indep_pair_map_add_and_orthogonal (W := W) (indep_of_disjoint_index_sets (h1 j) (h2 k) (hd (Ne.symm hkj)))).2, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [← hsum]
    unfold matrix_patch
    exact pairing_finset_sum _ _ _
  have hab : ∑ j, (t j : ℝ) ^ 2 * inner_product_form (kernel_quotient_path_construction W (loc_action g (Z j))) (kernel_quotient_path_construction W (loc_action g (Z' j))) ≤
      inner_product_form (matrix_patch W (fun j => loc_action g (Z j)) t) (matrix_patch W (fun j => loc_action g (Z' j)) t) := by
    have hb : ∑ j, inner_product_form (matrix_patch W (fun j => loc_action g (Z' j)) t) (t j • kernel_quotient_path_construction W (loc_action g (Z j))) ≤
        inner_product_form (matrix_patch W (fun j => loc_action g (Z' j)) t) (matrix_patch W (fun j => loc_action g (Z j)) t) := by
      conv_rhs => rw [show matrix_patch W (fun j => loc_action g (Z j)) t =
        span_of_finset_pairwise Finset.univ (fun j => t j • kernel_quotient_path_construction W (loc_action g (Z j))) from rfl]
      exact pairing_finset_sum _ _ _
    calc ∑ j, (t j : ℝ) ^ 2 * inner_product_form (kernel_quotient_path_construction W (loc_action g (Z j))) (kernel_quotient_path_construction W (loc_action g (Z' j)))
        = ∑ j, (t j : ℝ) * ((t j : ℝ) * inner_product_form (kernel_quotient_path_construction W (loc_action g (Z j))) (kernel_quotient_path_construction W (loc_action g (Z' j)))) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j, (t j : ℝ) * inner_product_form (kernel_quotient_path_construction W (loc_action g (Z j))) (matrix_patch W (fun j => loc_action g (Z' j)) t) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h_shift_degree_eq j) (t j).2
      _ = ∑ j, inner_product_form (matrix_patch W (fun j => loc_action g (Z' j)) t) (t j • kernel_quotient_path_construction W (loc_action g (Z j))) :=
          Finset.sum_congr rfl fun j _ => by rw [inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure]
      _ ≤ _ := hb
      _ = _ := inner_symm_normed_cone_structure _ _
  have hna : norm_from_origin (matrix_patch W (fun j => loc_action g (Z j)) t) ^ 2 = ∑ j, (t j : ℝ) * t j * H (loc_action g (Z j)) := by
    rw [← norm_sq_eq_sq_norm, pairing_of_weighted_sums_formula W hK h_diag_nonneg subfield_gen_canonical_le]
  have hnb : norm_from_origin (matrix_patch W (fun j => loc_action g (Z' j)) t) ^ 2 = ∑ j, (t j : ℝ) * t j * H (loc_action g (Z' j)) := by
    rw [← norm_sq_eq_sq_norm, pairing_of_weighted_sums_formula W hK h_mul_inv_eq_one h_log_discr_bound]
  have hr : ∀ j, (t j : ℝ) ^ 2 * dist (kernel_quotient_path_construction W (loc_action g (Z j))) (kernel_quotient_path_construction W (loc_action g (Z' j))) ^ 2 =
      (t j : ℝ) * t j * H (loc_action g (Z j)) + (t j : ℝ) * t j * H (loc_action g (Z' j)) -
        2 * ((t j : ℝ) ^ 2 * inner_product_form (kernel_quotient_path_construction W (loc_action g (Z j))) (kernel_quotient_path_construction W (loc_action g (Z' j)))) := by
    intro j
    rw [dist_sq_expansion_normed_cone_structure, norm_sq_W_eq_H (subfield_gen_canonical_le j), norm_sq_W_eq_H (h_log_discr_bound j)]
    ring
  rw [dist_sq_expansion_normed_cone_structure, hna, hnb, Finset.sum_congr rfl fun j _ => hr j, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [hab]

end additive_combinatorics_sieve
