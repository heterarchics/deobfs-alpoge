module

public import Proofs.setoid_comap_filtration
public import Proofs.entropy_level_sets
public import Proofs.normed_cone_structure
public import Proofs.admissible_group_action

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.step_function_inner_product

open entropy_decomposition_determinant entropy_decomposition_determinant.approximation_probability_convergence normed_smul_metric_space

def iterative_join : List (tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant × ℝ) → path_x pair_index_type_entropy_decomposition_determinant
  | [] => step_indicator_diff_orthogonal_pair_lattice_steps fun _ => ⊤
  | p :: l => step_indicator_diff_orthogonal_pair_lattice_steps fun t => if t ≤ p.2 then p.1 else iterative_join l (t - p.2)

def good_function_structure_probabilistic_independence_bounds (I : Finset pair_index_type_entropy_decomposition_determinant) (l : List (tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant × ℝ)) : Prop :=
  l.Pairwise (fun p q => p.1 ≤ q.1) ∧ ∀ p ∈ l, p.1.is_pull_family I ∧ 0 ≤ p.2

def capped_weight_sum (I : Finset pair_index_type_entropy_decomposition_determinant) (l : List (tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant × ℝ)) (r : ℝ) : ℝ :=
  (l.map fun p => if r ≤ main_entropy_bound_existence I p.1 then p.2 else 0).sum

theorem step_function_nil_eq_top {t : ℝ} (ht : 0 < t) : iterative_join [] t = ⊤ := by
  simp [iterative_join, step_indicator_diff_orthogonal_pair_lattice_steps, not_le.2 ht]

theorem step_function_cons_unfold (Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) (a : ℝ) (l : List (tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant × ℝ)) {t : ℝ} (ht : 0 < t) :
    iterative_join ((Y, a) :: l) t = if t ≤ a then Y else iterative_join l (t - a) := by
  simp [iterative_join, step_indicator_diff_orthogonal_pair_lattice_steps, not_le.2 ht]

theorem step_function_nonpos_eq_bot (l : List (tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant × ℝ)) {t : ℝ} (ht : t ≤ 0) : iterative_join l t = ⊥ := by
  cases l <;> simp [iterative_join, step_indicator_diff_orthogonal_pair_lattice_steps, ht]

theorem step_function_positive_range (l : List (tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant × ℝ)) {t : ℝ} (ht : 0 < t) :
    iterative_join l t = ⊤ ∨ ∃ p ∈ l, iterative_join l t = p.1 := by
  induction l generalizing t with
  | nil => exact Or.inl (step_function_nil_eq_top ht)
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    rw [step_function_cons_unfold Y a l ht]
    split_ifs with h
    · exact Or.inr ⟨(Y, a), List.mem_cons_self, rfl⟩
    · rcases ih (t := t - a) (by linarith [not_le.1 h]) with h' | ⟨q, hq, e⟩
      · exact Or.inl h'
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem good_function_structure_probabilistic_independence_bounds.gaussian_rel_value {I : Finset pair_index_type_entropy_decomposition_determinant} {p : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant × ℝ} {l : List (tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant × ℝ)} (h : good_function_structure_probabilistic_independence_bounds I (p :: l)) :
    good_function_structure_probabilistic_independence_bounds I l :=
  ⟨(List.pairwise_cons.1 h.1).2, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩

theorem step_function_valid_properties {I : Finset pair_index_type_entropy_decomposition_determinant} {l : List (tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant × ℝ)} (h : good_function_structure_probabilistic_independence_bounds I l) :
    (iterative_join l).filtration_data_field_galois_approximation ∧ (iterative_join l).is_valid_path I := by
  induction l with
  | nil =>
    refine properties_approximation_probability_convergence_2 monotone_const ?_ (fun _ => ⟨1, one_pos, fun _ _ => rfl⟩) ⟨0, rfl⟩
      (fun _ _ => show rescaled_eta I ≤ ⊤ from le_top)
    rw [Set.range_const]
    exact Set.finite_singleton _
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    obtain ⟨hc, hon⟩ := ih h.gaussian_rel_value
    have hY : Y.is_pull_family I := (h.2 (Y, a) List.mem_cons_self).1
    have hle : ∀ q ∈ l, Y ≤ q.1 := (List.pairwise_cons.1 h.1).1
    have complex_sign_to_zmod2 : ∀ s, 0 < s → Y ≤ iterative_join l s := fun s hs => by
      rcases step_function_positive_range l hs with e | ⟨q, hq, e⟩
      · rw [e]; exact le_top
      · rw [e]; exact hle q hq
    refine properties_approximation_probability_convergence_2 (φ := fun t => if t ≤ a then Y else iterative_join l (t - a)) ?_ ?_ ?_ ?_ ?_
    · intro t₁ t₂ h₁₂
      simp only
      split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exact complex_sign_to_zmod2 _ (by linarith [not_le.1 h₂])
      · exact absurd (h₁₂.trans h₂) h₁
      · exact hon.mono (by linarith)
    · refine ((Set.finite_singleton Y).union hon.finite).subset ?_
      rintro _ ⟨t, rfl⟩
      simp only
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr ⟨_, rfl⟩
    · intro t
      by_cases ht : t ≤ a
      · exact ⟨1, one_pos, fun s hs => by simp only [ht, hs.2.trans ht, ite_true]⟩
      · obtain ⟨ε, hε, hε'⟩ := hon.left (t - a)
        refine ⟨min ε (t - a), lt_min hε (by linarith [not_le.1 ht]), fun s hs => ?_⟩
        have hm := min_le_right ε (t - a)
        have hm' := min_le_left ε (t - a)
        have hs₁ : ¬ s ≤ a := by linarith [hs.1]
        simp only [hs₁, ht, ite_false]
        exact hε' _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · obtain ⟨t₀, ht₀⟩ := hon.high
      refine ⟨a + max t₀ 1, ?_⟩
      have h₁ : ¬ a + max t₀ 1 ≤ a := by linarith [le_max_right t₀ 1]
      simp only [h₁, ite_false, add_sub_cancel_left]
      exact top_unique (ht₀ ▸ hon.mono (le_max_left t₀ 1))
    · intro t ht
      by_cases h₁ : t ≤ a
      · simp only [h₁, ite_true]; exact hY
      · simp only [h₁, ite_false]; exact hon.pos _ (by linarith [not_le.1 h₁])

theorem fold_cons_positive_weight (Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) {a : ℝ} (ha : 0 < a) (l : List (tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant × ℝ)) :
    shift_erase a (iterative_join ((Y, a) :: l)) = iterative_join l := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [shift_erase, step_indicator_diff_orthogonal_pair_lattice_steps, ht, ite_true]; exact (step_function_nonpos_eq_bot l ht).symm
  · simp only [shift_erase, step_indicator_diff_orthogonal_pair_lattice_steps, ht, ite_false]
    rw [step_function_cons_unfold Y a l (by linarith [not_le.1 ht])]
    simp only [show ¬ t + a ≤ a by linarith [not_le.1 ht], ite_false, add_sub_cancel_right]

theorem fold_cons_zero_weight (Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) (l : List (tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant × ℝ)) : iterative_join ((Y, 0) :: l) = iterative_join l := by
  funext t
  by_cases ht : t ≤ 0
  · rw [step_function_nonpos_eq_bot _ ht, step_function_nonpos_eq_bot _ ht]
  · rw [step_function_cons_unfold Y 0 l (not_le.1 ht)]
    simp only [ht, ite_false, sub_zero]

theorem F_singleton_fold (Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) : path_x.F Y = iterative_join [(Y, 1)] := by
  funext t
  by_cases ht : t ≤ 0
  · rw [step_function_nonpos_eq_bot _ ht]; simp [path_x.F, ht]
  · rw [step_function_cons_unfold Y 1 [] (not_le.1 ht)]
    by_cases h₁ : t ≤ 1
    · simp [path_x.F, ht, h₁]
    · simp only [path_x.F, ht, h₁, ite_false]
      exact (step_function_nil_eq_top (by linarith [not_le.1 h₁])).symm

theorem sSup_F_threshold (I : Finset pair_index_type_entropy_decomposition_determinant) (Y : tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    sSup (gen_set_at_j I ((path_x.F Y).scaling a) r) = if r ≤ main_entropy_bound_existence I Y then a else 0 := by
  split_ifs with hY
  · have e : gen_set_at_j I ((path_x.F Y).scaling a) r = Ioc 0 a := by
      ext t
      simp only [gen_set_at_j, mem_ofPred_eq, mem_Ioc]
      constructor
      · rintro ⟨ht, hr'⟩
        refine ⟨ht, ?_⟩
        by_contra hypotheses_imply_all_satisfying
        rw [F_indicator_apply Y ha ht, ite_eq_right hypotheses_imply_all_satisfying, top_eq_zero_adapted_process_renaming] at hr'
        linarith
      · rintro ⟨ht, hypotheses_imply_all_satisfying⟩
        exact ⟨ht, by rw [F_indicator_apply Y ha ht, ite_eq_left hypotheses_imply_all_satisfying]; exact hY⟩
    rw [e, csSup_Ioc ha]
  · have e : gen_set_at_j I ((path_x.F Y).scaling a) r = ∅ := by
      ext t
      simp only [gen_set_at_j, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro ht
      rw [F_indicator_apply Y ha ht]
      split_ifs
      · exact lt_of_not_ge hY
      · rw [top_eq_zero_adapted_process_renaming]; exact hr
    rw [e, Real.sSup_empty]

theorem sSup_fold_eq {I : Finset pair_index_type_entropy_decomposition_determinant} {l : List (tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant × ℝ)} (h : good_function_structure_probabilistic_independence_bounds I l) {r : ℝ} (hr : 0 < r) :
    sSup (gen_set_at_j I (iterative_join l) r) = capped_weight_sum I l r := by
  induction l with
  | nil =>
    have e : gen_set_at_j I (iterative_join []) r = ∅ := by
      ext t
      simp only [gen_set_at_j, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro ht
      rw [step_function_nil_eq_top ht, top_eq_zero_adapted_process_renaming]; exact hr
    simp [e, capped_weight_sum]
  | cons p l ih =>
    obtain ⟨Y, a⟩ := p
    have ha : 0 ≤ a := (h.2 (Y, a) List.mem_cons_self).2
    have hl : capped_weight_sum I ((Y, a) :: l) r = (if r ≤ main_entropy_bound_existence I Y then a else 0) + capped_weight_sum I l r := by
      simp [capped_weight_sum]
    rw [hl]
    rcases ha.eq_or_lt with h₀ | hpos
    · subst h₀
      rw [fold_cons_zero_weight, ih h.gaussian_rel_value]
      simp
    · have h_decomp_14 : iterative_join ((Y, a) :: l) a = Y := by
        rw [step_function_cons_unfold Y a l hpos, ite_eq_left le_rfl]
      have first : ∀ t, 0 < t → t ≤ a → iterative_join ((Y, a) :: l) t = iterative_join ((Y, a) :: l) a := by
        intro t ht hypotheses_imply_all_satisfying
        rw [h_decomp_14, step_function_cons_unfold Y a l ht, ite_eq_left hypotheses_imply_all_satisfying]
      rw [sSup_decomposition (step_function_valid_properties h).2 hpos first hr, h_decomp_14, fold_cons_positive_weight Y hpos, ih h.gaussian_rel_value,
        sSup_F_threshold I Y hpos hr]

theorem threshold_monotone_fold {I : Finset pair_index_type_entropy_decomposition_determinant} {l : List (tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant × ℝ)} (h : good_function_structure_probabilistic_independence_bounds I l) :
    ∀ t, 0 < t → main_entropy_bound_existence I (iterative_join l t) ≤ main_entropy_bound_existence I (rescaled_eta I) :=
  fun t ht => antitone_in_Y I ((step_function_valid_properties h).2.pos t ht)

theorem fold_chain_comparable {I : Finset pair_index_type_entropy_decomposition_determinant} {S : Set (tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant)} (hS : IsChain (· ≤ ·) S)
    {l l' : List (tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant × ℝ)} (h : good_function_structure_probabilistic_independence_bounds I l) (h' : good_function_structure_probabilistic_independence_bounds I l') (h_large_prime : ∀ p ∈ l, p.1 ∈ S)
    (h_exists_l : ∀ p ∈ l', p.1 ∈ S) : path_x.comparable_admissible_path_inner_product I (iterative_join l) (iterative_join l') := by
  obtain ⟨hc, hon⟩ := step_function_valid_properties h
  obtain ⟨hc', h_eigen⟩ := step_function_valid_properties h'
  refine ⟨hon, h_eigen, fun s t => ?_⟩
  by_cases hs : s ≤ 0
  · left; rw [extension_is_bot_for_nonpositive hc hs]; exact le_sup_right
  by_cases ht : t ≤ 0
  · right; rw [extension_is_bot_for_nonpositive hc' ht]; exact le_sup_right
  rw [restriction_eq_on_I hon (not_le.1 hs), restriction_eq_on_I h_eigen (not_le.1 ht)]
  rcases step_function_positive_range l (not_le.1 hs) with e | ⟨p, hp, e⟩
  · right; rw [e]; exact le_top
  rcases step_function_positive_range l' (not_le.1 ht) with e' | ⟨q, hq, e'⟩
  · left; rw [e']; exact le_top
  rw [e, e']
  exact hS.total (h_large_prime p hp) (h_exists_l q hq)

theorem inner_product_integral_formula_step_function_inner_product {K : Type} [Field K] (A : admissible_structure_entropy_decomposition_determinant K) {I : Finset pair_index_type_entropy_decomposition_determinant} {S : Set (tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant)}
    (hS : IsChain (· ≤ ·) S) {l l' : List (tree_node_tree_pullback_submodule pair_index_type_entropy_decomposition_determinant × ℝ)} (h : good_function_structure_probabilistic_independence_bounds I l) (h' : good_function_structure_probabilistic_independence_bounds I l')
    (h_large_prime : ∀ p ∈ l, p.1 ∈ S) (h_exists_l : ∀ p ∈ l', p.1 ∈ S) :
    inner_product_form (A.F (iterative_join l)) (A.F (iterative_join l')) = ∫ r in Ioc 0 (main_entropy_bound_existence I (rescaled_eta I)), capped_weight_sum I l r * capped_weight_sum I l' r := by
  rw [A.inner_product_on_same_support (fold_chain_comparable hS h h' h_large_prime h_exists_l),
    cross_entropy_integral_formula (step_function_valid_properties h).1 (step_function_valid_properties h).2 (step_function_valid_properties h').1 (step_function_valid_properties h').2 (threshold_monotone_fold h)]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  rw [sSup_fold_eq h hr.1, sSup_fold_eq h' hr.1]

theorem norm_sq_eq_sq_norm {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (p : X) : inner_product_form p p = norm_from_origin p ^ 2 := by
  simp only [inner_product_form, dist_self]; ring

theorem inner_product_with_zero {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (p : X) : inner_product_form p 0 = 0 := by
  simp only [inner_product_form, norm_from_origin, dist_self]; ring

theorem eq_of_norm_sum_le_inner {X : Type*} [MetricSpace X] [normed_smul_metric_space X] {p q : X} (h₁ : inner_product_form p p = inner_product_form p q)
    (h₂ : inner_product_form q q = inner_product_form p q) : p = q := by
  have e : dist p q ^ 2 = inner_product_form p p + inner_product_form q q - 2 * inner_product_form p q := by
    rw [norm_sq_eq_sq_norm, norm_sq_eq_sq_norm]; simp only [inner_product_form]; ring
  rw [h₁, h₂] at e
  have : dist p q = 0 := by nlinarith [dist_nonneg (x := p) (y := q)]
  exact dist_eq_zero.1 this

end spectral_character_approximation.sieve_equidistribution.step_function_inner_product
