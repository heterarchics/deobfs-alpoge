module
public import Proofs.weighted_finsupp_ideal
public import Proofs.graded_algebra_additive_relation

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem prime_pos : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

theorem p_gt_one_approximation_error_and_difference_quotients : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] [DecidableEq ι] in
theorem finsupp_weight_as_sum_witt_vector_filtration_construction (w : tree_node_tree_pullback_submodule dep → ℝ) (s : grid_index_type dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem weighted_degree_additive_witt_vector_filtration_construction (ω : ι → ℝ) (s s' : grid_index_type dep) : weighted_finsupp_weight_graded_ideal_witt_constructions p ω (s + s') = weighted_finsupp_weight_graded_ideal_witt_constructions p ω s + weighted_finsupp_weight_graded_ideal_witt_constructions p ω s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem additive_witt_vector_filtration_construction_2 (s s' : grid_index_type dep) : weighted_sum_sieve_parameters_and_approximation p (s + s') = weighted_sum_sieve_parameters_and_approximation p s + weighted_sum_sieve_parameters_and_approximation p s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem weighted_degree_single_witt_vector_filtration_construction (ω : ι → ℝ) (β : tree_node_tree_pullback_submodule dep) (e : ℕ) :
    weighted_finsupp_weight_graded_ideal_witt_constructions p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  simp [weighted_finsupp_weight_graded_ideal_witt_constructions, Finsupp.weight_single]

omit [Fact p.Prime] [Fintype ι] in
theorem singleton_indicator_witt_vector_filtration_construction_2 (l l' : ι) : indicator_function_graded_ideal_witt_constructions {l} l' = if l' = l then 1 else 0 := by simp [indicator_function_graded_ideal_witt_constructions]

omit [Fact p.Prime] [Fintype ι] in
theorem weight_nonneg_witt_filtration_valuation_bound (l l' : ι) : 0 ≤ indicator_function_graded_ideal_witt_constructions {l} l' := by
  rw [singleton_indicator_witt_vector_filtration_construction_2]
  split_ifs <;> norm_num

theorem weighted_degree_singleton_lower_bound {s : grid_index_type dep} {β : tree_node_tree_pullback_submodule dep} (h : s β ≠ 0) : 1 / (p : ℝ) ^ β.1.2 ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {β.1.1}) s := by
  have hp := prime_pos (p := p)
  rw [weighted_finsupp_weight_graded_ideal_witt_constructions, finsupp_weight_as_sum_witt_vector_filtration_construction]
  refine le_trans ?_ (Finset.single_le_sum (f := fun γ : tree_node_tree_pullback_submodule dep => s γ * (indicator_function_graded_ideal_witt_constructions {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2))
    (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (weight_nonneg_witt_filtration_valuation_bound _ _) (by positivity))) (Finset.mem_univ β))
  rw [singleton_indicator_witt_vector_filtration_construction_2, ite_eq_left rfl]
  exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero h))

variable (p) in
def filtration_submodule_transfer (u : ι → ℕ) (s : grid_index_type dep) : Prop := ∀ l, weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) s = (u l : ℝ) * p / (p : ℝ) ^ dep l

variable (p) in
def weighted_degree_condition_with_degree_bound (u : ι → ℕ) (s : grid_index_type dep) : Prop := filtration_submodule_transfer p u s ∧ 2 ≤ s.degree

omit [Fact p.Prime] [Fintype ι] in
theorem weighted_degree_condition_zero_case : additive_relation (filtration_submodule_transfer p (dep := dep)) where
  zero l := by simp [weighted_finsupp_weight_graded_ideal_witt_constructions]
  add u u' s s' h h' l := by
    rw [weighted_degree_additive_witt_vector_filtration_construction, h l, h' l, Pi.add_apply, Nat.cast_add]
    ring

omit [Fintype ι] in
theorem filtration_submodule_transfer.weighted_degree_condition_implies_degree_at_least_one {u : ι → ℕ} {s : grid_index_type dep} (h : filtration_submodule_transfer p u s) (hu : u ≠ 0) : 1 ≤ s.degree := by
  have hp := prime_pos (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  rw [Nat.one_le_iff_ne_zero, Ne, Finsupp.degree_eq_zero_iff]
  rintro rfl
  have h1 : (0 : ℝ) < (u l : ℝ) * p / (p : ℝ) ^ dep l := by
    have : (0 : ℝ) < u l := Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)
    positivity
  rw [← h l] at h1
  simp [weighted_finsupp_weight_graded_ideal_witt_constructions] at h1

omit [Fintype ι] in
theorem relation_additive_witt_vector_filtration_construction (u u' : ι → ℕ) (s s' : grid_index_type dep) (hu : u ≠ 0) (hu' : u' ≠ 0) (h : filtration_submodule_transfer p u s) (h' : filtration_submodule_transfer p u' s') :
    weighted_degree_condition_with_degree_bound p (u + u') (s + s') :=
  ⟨weighted_degree_condition_zero_case.add _ _ _ _ h h', by
    rw [map_add]
    exact add_le_add (h.weighted_degree_condition_implies_degree_at_least_one hu) (h'.weighted_degree_condition_implies_degree_at_least_one hu')⟩

omit [Fintype ι] in
theorem single_index_relation (β : tree_node_tree_pullback_submodule dep) {k : ℕ} (hk : k ≤ β.1.2) :
    filtration_submodule_transfer p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k))) (Finsupp.single β (p ^ (β.1.2 - k))) := by
  have hp := prime_pos (p := p)
  intro l
  rw [weighted_degree_single_witt_vector_filtration_construction, singleton_indicator_witt_vector_filtration_construction_2]
  split_ifs with h
  · subst h
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt β.2
    have e1 : β.1.2 - k = a := by omega
    have e2 : dep β.1.1 - 1 - k = a + b := by omega
    rw [Pi.single_eq_same, e1, e2, hb, ha]
    push_cast
    field_simp
    ring
  · rw [Pi.single_eq_of_ne' h]
    simp

variable (p) in
def approximation_exponent_transfer (a s : grid_index_type dep) : Prop := (∀ l, weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) s = weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) a) ∧ weighted_sum_sieve_parameters_and_approximation p a ≤ weighted_sum_sieve_parameters_and_approximation p s

variable (p) in
def same_coeff_lt_degree (a s : grid_index_type dep) : Prop := (∀ l, weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) s = weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) a) ∧ weighted_sum_sieve_parameters_and_approximation p a < weighted_sum_sieve_parameters_and_approximation p s

omit [Fact p.Prime] [Fintype ι] in
theorem same_coeff_le_degree_zero : additive_relation (approximation_exponent_transfer p (dep := dep)) where
  zero := ⟨fun _ => rfl, le_rfl⟩
  add a b s s' h h' := ⟨fun l => by rw [weighted_degree_additive_witt_vector_filtration_construction, weighted_degree_additive_witt_vector_filtration_construction, h.1, h'.1], by
    rw [additive_witt_vector_filtration_construction_2, additive_witt_vector_filtration_construction_2]
    exact add_le_add h.2 h'.2⟩

omit [Fact p.Prime] [Fintype ι] in
theorem strict_dominance_additive (a b s s' : grid_index_type dep) (h : same_coeff_lt_degree p a s) (h' : approximation_exponent_transfer p b s') : same_coeff_lt_degree p (a + b) (s + s') :=
  ⟨fun l => by rw [weighted_degree_additive_witt_vector_filtration_construction, weighted_degree_additive_witt_vector_filtration_construction, h.1, h'.1], by
    rw [additive_witt_vector_filtration_construction_2, additive_witt_vector_filtration_construction_2]
    exact add_lt_add_of_lt_of_le h.2 h'.2⟩

theorem weighted_degree_condition_with_degree_bound.single_strict_dominance {β : tree_node_tree_pullback_submodule dep} {s : grid_index_type dep} (h : weighted_degree_condition_with_degree_bound p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2))) s) :
    same_coeff_lt_degree p (Finsupp.single β 1) s := by
  have hp := prime_pos (p := p)
  have total_coeff_degree : ∀ l, weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) s = weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) (Finsupp.single β 1) := fun l => by
    have := single_index_relation (p := p) β le_rfl l
    rw [Nat.sub_self, pow_zero] at this
    rw [h.1 l, this]
  have hβ : weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {β.1.1}) s = 1 / (p : ℝ) ^ β.1.2 := by
    rw [total_coeff_degree, weighted_degree_single_witt_vector_filtration_construction, singleton_indicator_witt_vector_filtration_construction_2, ite_eq_left rfl, Nat.cast_one, one_mul]
  have rules_z : ∀ γ, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := weighted_degree_singleton_lower_bound (p := p) hγ
    have hl : γ.1.1 = β.1.1 := by
      by_contra kernel_nonzero
      rw [total_coeff_degree, weighted_degree_single_witt_vector_filtration_construction, singleton_indicator_witt_vector_filtration_construction_2, ite_eq_right (Ne.symm kernel_nonzero), zero_div, mul_zero] at h1
      exact absurd h1 (not_le.2 (by positivity))
    rw [hl, hβ, one_div_le_one_div (by positivity) (by positivity), pow_le_pow_iff_right₀ p_gt_one_approximation_error_and_difference_quotients] at h1
    exact ⟨hl, h1⟩
  obtain ⟨γ, hγ, hlt⟩ : ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra hn
    have hs : s = Finsupp.single β (s β) := by
      ext γ
      by_cases e : γ = β
      · simp [e]
      · rw [Finsupp.single_eq_of_ne e]
        by_contra hγ
        exact e (Subtype.ext (Prod.ext (rules_z γ hγ).1 (le_antisymm (not_lt.1 fun hlt => hn ⟨γ, hγ, hlt⟩)
          (rules_z γ hγ).2)))
    have h2 := h.2
    rw [hs, Finsupp.degree_single] at h2
    rw [hs, weighted_degree_single_witt_vector_filtration_construction, singleton_indicator_witt_vector_filtration_construction_2, ite_eq_left rfl, mul_eq_right₀ (by positivity), Nat.cast_eq_one] at hβ
    omega
  refine ⟨total_coeff_degree, ?_⟩
  have e : weighted_sum_sieve_parameters_and_approximation p (Finsupp.single β 1) = β.1.2 * weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {β.1.1}) s := by
    rw [hβ, weighted_sum_sieve_parameters_and_approximation, Finsupp.weight_single, one_smul, mul_one_div]
  have key : ∀ γ : tree_node_tree_pullback_submodule dep, s γ ≠ 0 → (β.1.2 : ℝ) * (s γ * (indicator_function_graded_ideal_witt_constructions {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2)) =
      s γ * (β.1.2 / (p : ℝ) ^ γ.1.2) := fun γ hγ => by
    rw [singleton_indicator_witt_vector_filtration_construction_2, ite_eq_left (rules_z γ hγ).1]
    ring
  rw [e, weighted_finsupp_weight_graded_ideal_witt_constructions, weighted_sum_sieve_parameters_and_approximation, finsupp_weight_as_sum_witt_vector_filtration_construction, finsupp_weight_as_sum_witt_vector_filtration_construction, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ, Finset.mem_univ _, ?_⟩
  · by_cases h0 : s γ = 0
    · simp [h0]
    · rw [key γ h0]
      gcongr
      exact (rules_z γ h0).2
  · rw [key γ hγ]
    have : (0 : ℝ) < s γ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hγ)
    gcongr

theorem filtration_submodule_transfer.sum_lower_bound_witt_vector_filtration_construction {l : ι} {n : ℕ} {s : grid_index_type dep} (h : filtration_submodule_transfer p (Pi.single l n) s) (hn : p ^ dep l ≤ n) (D : ℕ) :
    (p : ℝ) ≤ ∑ β, ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := prime_pos (p := p)
  have h1 : (p : ℝ) ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    gcongr
    exact_mod_cast hn
  rw [weighted_finsupp_weight_graded_ideal_witt_constructions, finsupp_weight_as_sum_witt_vector_filtration_construction] at h1
  refine h1.trans (Finset.sum_le_sum fun β _ => ?_)
  have e : ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) = s β * (1 / (p : ℝ) ^ β.1.2) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [e, singleton_indicator_witt_vector_filtration_construction_2]
  gcongr
  split_ifs <;> norm_num

theorem geometric_sum_bound_witt_vector_filtration_construction_2 (D j : ℕ) : ∑ i ∈ Finset.range D, p ^ (j + 1) * p ^ i ≤ 2 * p ^ (D + j) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h2 : 2 * p ^ (D + j) ≤ p * p ^ (D + j) := Nat.mul_le_mul_right _ (Fact.out : p.Prime).two_le
    have e1 : p ^ (j + 1) * p ^ D = p * p ^ (D + j) := by ring
    have e2 : p ^ (D + 1 + j) = p * p ^ (D + j) := by ring
    rw [Finset.sum_range_succ, e1, e2]
    omega

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
