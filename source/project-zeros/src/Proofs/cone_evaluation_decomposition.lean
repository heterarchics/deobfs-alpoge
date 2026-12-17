module
public import Proofs.cone_sum_relations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.Order
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space probabilistic_independence_bounds.modular_pair_constructions

variable {p : ℕ} [Fact p.Prime]

def cone_element_selector (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : ℝ≥0 :=
  if j = 0 then max (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a 0) μ) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c 0) μ) else additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a (j - 1)) μ

def cone_cross_term (p : ℕ) (a c : ℕ → ℝ → ℝ≥0) (j j' : ℕ) (μ : ℝ) : ℝ≥0 :=
  cone_interval_gap_telescoping.cone_interval_gap (cone_element_selector p a c (j + 1) μ) (cone_element_selector p a c j μ) (cone_element_selector p c a (j' + 1) μ) (cone_element_selector p c a j' μ)

variable {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

open Classical in
theorem cone_eval_on_support (f : ℝ → ℝ≥0) (μ : ℝ) : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ = if μ ∈ open_interval_one_to_p p then f μ else 0 := by
  simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_apply]

theorem sequence_antitone_in_index (ha : decreasing_truncated_sequence_prop n a) (μ : ℝ) : Antitone fun m => a m μ :=
  antitone_nat_of_succ_le fun m => ha.2.2.1 m μ

theorem evaluation_antitone_in_index (ha : decreasing_truncated_sequence_prop n a) (μ : ℝ) : Antitone fun j => cone_element_selector p a c j μ := by
  refine antitone_nat_of_succ_le fun j => ?_
  rcases j with _ | j
  · simp [cone_element_selector, le_max_left]
  · simp only [cone_element_selector, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, cone_eval_on_support]
    split_ifs
    · exact ha.2.2.1 j μ
    · exact le_rfl

theorem evaluation_vanishes_beyond_n (ha : decreasing_truncated_sequence_prop n a) (μ : ℝ) : cone_element_selector p a c (n + 1) μ = 0 := by
  simp [cone_element_selector, ha.2.2.2 n le_rfl, cone_eval_on_support]

theorem evaluation_zero_symmetric (μ : ℝ) : cone_element_selector p a c 0 μ = cone_element_selector p c a 0 μ := by
  simp [cone_element_selector, max_comm]

theorem cone_decomposition_a (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (m : ℕ) :
    additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - a (m + 1)) = ∑ j' ∈ Finset.range (n + 1), cone_cross_term p a c (m + 1) j' := by
  funext μ
  rw [Finset.sum_apply]
  simp only [cone_cross_term]
  rw [cone_interval_gap_telescoping.cone_gap_telescoping_u (evaluation_antitone_in_index ha μ) (evaluation_antitone_in_index hc μ) (evaluation_zero_symmetric μ) (evaluation_vanishes_beyond_n hc μ)]
  simp only [cone_element_selector, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, cone_eval_on_support, Pi.sub_apply]
  split_ifs <;> simp

theorem cone_decomposition_c (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (m' : ℕ) :
    additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c m' - c (m' + 1)) = ∑ j ∈ Finset.range (n + 1), cone_cross_term p a c j (m' + 1) := by
  funext μ
  rw [Finset.sum_apply]
  simp only [cone_cross_term]
  rw [cone_interval_gap_telescoping.cone_gap_telescoping_v (evaluation_antitone_in_index ha μ) (evaluation_antitone_in_index hc μ) (evaluation_zero_symmetric μ) (evaluation_vanishes_beyond_n ha μ)]
  simp only [cone_element_selector, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, cone_eval_on_support, Pi.sub_apply]
  split_ifs <;> simp

theorem cross_term_vanishes_for_large_gap (ha : decreasing_truncated_sequence_prop n a) {i : ℕ} (h : ∀ m, ∀ μ ∈ open_interval_one_to_p p, a (m + i) μ ≤ c m μ) {j j' : ℕ}
    (j_eq_j_prime : j' + i < j) : cone_cross_term p a c j j' = 0 := by
  funext μ
  apply cone_interval_gap_telescoping.cone_interval_gap_zero_when_disjoint
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [cone_element_selector, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, cone_eval_on_support]
  split_ifs with hμ
  · exact (sequence_antitone_in_index ha μ (by omega : j' + i ≤ k)).trans (h j' μ hμ)
  · exact le_rfl

theorem measurable_p_norm {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) :=
  hf.indicator (by unfold open_interval_one_to_p; exact measurableSet_Ioo)

theorem le_each_member (f : ℝ → ℝ≥0) (μ : ℝ) : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ ≤ f μ := by
  rw [cone_eval_on_support]; split_ifs <;> simp

theorem evaluation_measurable (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (j : ℕ) :
    Measurable (cone_element_selector p a c j) := by
  rcases j with _ | j
  · unfold cone_element_selector
    simp only [↓reduceIte]
    exact (measurable_p_norm (ha.1 0)).max (measurable_p_norm (hc.1 0))
  · unfold cone_element_selector
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact measurable_p_norm (ha.1 _)

theorem cross_term_satisfies_property (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (j j' : ℕ) : approximation_transfer_3 p (cone_cross_term p a c j j') := by
  obtain ⟨A, hA⟩ := ha.2.1
  obtain ⟨C, hC⟩ := hc.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ((evaluation_measurable ha hc j).min (evaluation_measurable hc ha j')).sub
      ((evaluation_measurable ha hc (j + 1)).max (evaluation_measurable hc ha (j' + 1)))
  · refine ⟨max A C, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    calc cone_cross_term p a c j j' μ ≤ cone_element_selector p a c j μ := tsub_le_self.trans (min_le_left _ _)
      _ ≤ cone_element_selector p a c 0 μ := evaluation_antitone_in_index ha μ (Nat.zero_le j)
      _ ≤ max A C := by
        simp only [cone_element_selector, if_true]
        exact max_le_max ((le_each_member _ μ).trans (hA 0 μ)) ((le_each_member _ μ).trans (hC 0 μ))
  · intro μ hμ
    simp [cone_cross_term, cone_element_selector, cone_eval_on_support, hμ, cone_interval_gap_telescoping.cone_interval_gap]

section valuation_pullback_relations
variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)

theorem s_g_vanishes_beyond_n {j : ℕ} (hj : j ≤ n) {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) : S.G 0 n j E = 0 := by
  have h := S.g_homogeneous_in_gamma (approximation_transfer_3.zero_2 (p := p)) 0 hj hE
  rw [_root_.smul_zero] at h
  rw [h, normed_smul_metric_space.zero_smul']

theorem cone_order_shift_inequality (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ open_interval_one_to_p p, a (m + i) μ ≤ c m μ)
    (χ : ZMod (p ^ n)) : cone_pairing_decomposition.approx_condition_A ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (mollifier_function_construction S n a) (mollifier_function_construction S n c) := by
  have hγ : ∀ j j', approximation_transfer_3 p (cone_cross_term p a c j j') := cross_term_satisfies_property ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), approximation_transfer_3 p γ → l ≤ n → ∀ E : product_finite_type → ZMod (p ^ n),
      Cone (S.def_dense_subspace_set n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  refine cone_pairing_decomposition.approx_condition_A.congr (cone_relation_finset_sum S (Finset.range (n + 1))
    (x := fun j E => span_of_finset_pairwise (Finset.range (n + 1)) fun j' => S.G (cone_cross_term p a c j j') n j E)
    (y := fun j E => span_of_finset_pairwise (Finset.range (n + 1)) fun j' => S.G (cone_cross_term p a c j j') n j' E)
    (fun j hj E hE => cone_sum_in_cone (S.cone_nonempty_and_members_in_E hE).1 fun j' _ =>
      gen _ _ (hγ j j') (by simp at hj; omega) E)
    (fun j _ E hE => cone_sum_in_cone (S.cone_nonempty_and_members_in_E hE).1 fun j' hj' =>
      gen _ _ (hγ j j') (by simp at hj'; omega) E)
    fun j hj => cone_relation_finset_sum S (Finset.range (n + 1)) (x := fun j' => S.G (cone_cross_term p a c j j') n j)
      (y := fun j' => S.G (cone_cross_term p a c j j') n j')
      (fun j' _ E _ => gen _ _ (hγ j j') (by simp at hj; omega) E)
      (fun j' hj' E _ => gen _ _ (hγ j j') (by simp at hj'; omega) E) fun j' hj' => ?_) ?_ ?_
  · simp only [Finset.mem_range] at hj hj'
    by_cases j_eq_j_prime : j ≤ j' + i
    · exact (S.sh (cone_cross_term p a c j j') n j j' i (hγ j j') (by omega) (by omega) j_eq_j_prime).mul χ
    · rw [cross_term_vanishes_for_large_gap ha h (by omega)]
      intro E E' hE
      rw [s_g_vanishes_beyond_n S (by omega) (cone_pairing_decomposition.independence_add_scalar_multiple hE _).fst_2, s_g_vanishes_beyond_n S (by omega) hE.fst_2,
        s_g_vanishes_beyond_n S (by omega) hE.snd]
  · intro E hE
    have hK := (S.cone_nonempty_and_members_in_E hE).1
    rw [finsum_range_succ_zero hK (g := fun j => span_of_finset_pairwise (Finset.range (n + 1)) fun j' => S.G (cone_cross_term p a c j j') n j E) n
      fun j hj => cone_sum_in_cone hK fun j' _ => gen _ _ (hγ _ _) hj E]
    beta_reduce
    rw [modular_pair_constructions.sum_zero_is_zero_group_action_rational_approximation (s := Finset.range (n + 1)) (u := fun j' => S.G (cone_cross_term p a c 0 j') n 0 E)
      fun j' _ => S.G_at_zero_vanishes (hγ _ _) hE, midpoint_zero_left]
    unfold mollifier_function_construction
    refine probabilistic_independence_bounds.finset_sum_congr_modular_pair_constructions fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [cone_decomposition_a ha hc m, S.g_finite_additivity (fun j' _ => hγ _ _) (by omega) hE]
  · intro E hE
    have hK := (S.cone_nonempty_and_members_in_E hE).1
    rw [cone_double_sum_swap hK (Finset.range (n + 1)) (Finset.range (n + 1))
      (f := fun j j' => S.G (cone_cross_term p a c j j') n j' E) fun j _ j' hj' => gen _ _ (hγ _ _) (by simp at hj'; omega) E]
    rw [finsum_range_succ_zero hK (g := fun j' => span_of_finset_pairwise (Finset.range (n + 1)) fun j => S.G (cone_cross_term p a c j j') n j' E) n
      fun j' hj' => cone_sum_in_cone hK fun j _ => gen _ _ (hγ _ _) hj' E]
    beta_reduce
    rw [modular_pair_constructions.sum_zero_is_zero_group_action_rational_approximation (s := Finset.range (n + 1)) (u := fun j => S.G (cone_cross_term p a c j 0) n 0 E)
      fun j _ => S.G_at_zero_vanishes (hγ _ _) hE, midpoint_zero_left]
    unfold mollifier_function_construction
    refine probabilistic_independence_bounds.finset_sum_congr_modular_pair_constructions fun m hm => ?_
    simp only [Finset.mem_range] at hm
    rw [cone_decomposition_c ha hc m, S.g_finite_additivity (fun j _ => hγ _ _) (by omega) hE]

end valuation_pullback_relations

end additive_combinatorics_sieve.Cone.Order
