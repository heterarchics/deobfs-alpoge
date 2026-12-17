module
public import Proofs.weighted_finsupp_ideal
public import Proofs.graded_submodule_system

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem prime_positive : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

theorem p_is_greater_than_one : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] [DecidableEq ι] in
theorem shifted_exp_indicator_formula (w : tree_node_tree_pullback_submodule dep → ℝ) (s : spanning_communicator_condition dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype s (fun i c => c • w i) fun _ => zero_smul ℕ _]
  exact Finset.sum_congr rfl fun _ _ => nsmul_eq_mul _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem weighted_sum_additive_witt_vector_filtration_construction (ω : ι → ℝ) (s s' : spanning_communicator_condition dep) : weighted_finsupp_weight_graded_ideal_witt_constructions p ω (s + s') = weighted_finsupp_weight_graded_ideal_witt_constructions p ω s + weighted_finsupp_weight_graded_ideal_witt_constructions p ω s' :=
  (Finsupp.weight _).map_add s s'

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem additive_witt_vector_filtration_construction_3 (s s' : spanning_communicator_condition dep) : weighted_sum_sieve_parameters_and_approximation p (s + s') = weighted_sum_sieve_parameters_and_approximation p s + weighted_sum_sieve_parameters_and_approximation p s' :=
  (Finsupp.weight _).map_add s s'

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem weighted_sum_single_witt_vector_filtration_construction (ω : ι → ℝ) (β : tree_node_tree_pullback_submodule dep) (e : ℕ) :
    weighted_finsupp_weight_graded_ideal_witt_constructions p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  rw [weighted_finsupp_weight_graded_ideal_witt_constructions, Finsupp.weight_single, nsmul_eq_mul]

omit [Fact p.Prime] [Fintype ι] in
theorem singleton_indicator_witt_vector_filtration_construction_3 (l l' : ι) : coefficients_small_mod_p {l} l' = if l' = l then 1 else 0 := by
  unfold coefficients_small_mod_p; by_cases h : l' = l <;> simp [h]

omit [Fact p.Prime] [Fintype ι] in
theorem weight_nonneg_graded_ideal_witt_constructions (l l' : ι) : 0 ≤ coefficients_small_mod_p {l} l' := by
  unfold coefficients_small_mod_p; split_ifs <;> norm_num

theorem one_div_p_pow_beta_le_coeff {s : spanning_communicator_condition dep} {β : tree_node_tree_pullback_submodule dep} (h : s β ≠ 0) :
    1 / (p : ℝ) ^ β.1.2 ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p (coefficients_small_mod_p {β.1.1}) s := by
  have hp := prime_positive (p := p)
  have hs : (1 : ℝ) ≤ s β := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  calc 1 / (p : ℝ) ^ β.1.2 ≤ s β * (coefficients_small_mod_p {β.1.1} β.1.1 / (p : ℝ) ^ β.1.2) := by
        rw [singleton_indicator_witt_vector_filtration_construction_3, if_pos rfl]; exact le_mul_of_one_le_left (by positivity) hs
    _ ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p (coefficients_small_mod_p {β.1.1}) s := by
        rw [weighted_finsupp_weight_graded_ideal_witt_constructions, shifted_exp_indicator_formula]
        exact Finset.single_le_sum
          (f := fun γ : tree_node_tree_pullback_submodule dep => (s γ : ℝ) * (coefficients_small_mod_p {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2))
          (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (weight_nonneg_graded_ideal_witt_constructions _ _) (by positivity)))
          (Finset.mem_univ β)

variable (p) in
def coeff_ratio_eq (u : ι → ℕ) (s : spanning_communicator_condition dep) : Prop :=
  ∀ l, weighted_finsupp_weight_graded_ideal_witt_constructions p (coefficients_small_mod_p {l}) s = (u l : ℝ) * p / (p : ℝ) ^ dep l

variable (p) in
def weighted_degree_condition_with_degree_bound (u : ι → ℕ) (s : spanning_communicator_condition dep) : Prop := coeff_ratio_eq p u s ∧ 2 ≤ s.degree

omit [Fact p.Prime] [Fintype ι] in
theorem coeff_ratio_eq_is_well_founded : additive_relation (coeff_ratio_eq p (dep := dep)) :=
  ⟨fun l => by rw [weighted_finsupp_weight_graded_ideal_witt_constructions, map_zero, Pi.zero_apply, Nat.cast_zero, zero_mul, zero_div],
    fun u u' s s' h h' l => by
      rw [weighted_sum_additive_witt_vector_filtration_construction, h l, h' l, Pi.add_apply, Nat.cast_add, add_mul, add_div]⟩

omit [Fintype ι] in
theorem coeff_ratio_eq.coeff_ratio_eq_degree_ge_one {u : ι → ℕ} {s : spanning_communicator_condition dep} (h : coeff_ratio_eq p u s) (hu : u ≠ 0) :
    1 ≤ s.degree := by
  have hp := prime_positive (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have h1 := h l
  rw [show s = 0 by simpa [Finsupp.degree_eq_zero_iff] using h0, weighted_finsupp_weight_graded_ideal_witt_constructions, map_zero] at h1
  have hul : (0 : ℝ) < u l := by exact_mod_cast Nat.pos_of_ne_zero hl
  linarith [show (0 : ℝ) < (u l : ℝ) * p / (p : ℝ) ^ dep l by positivity]

omit [Fintype ι] in
theorem coeff_ratio_eq_add (u u' : ι → ℕ) (s s' : spanning_communicator_condition dep) (hu : u ≠ 0) (hu' : u' ≠ 0) (h : coeff_ratio_eq p u s)
    (h' : coeff_ratio_eq p u' s') : weighted_degree_condition_with_degree_bound p (u + u') (s + s') := by
  have h1 := h.coeff_ratio_eq_degree_ge_one hu
  have h2 := h'.coeff_ratio_eq_degree_ge_one hu'
  exact ⟨coeff_ratio_eq_is_well_founded.add _ _ _ _ h h', by rw [map_add]; omega⟩

omit [Fintype ι] in
theorem coeff_ratio_eq_single (β : tree_node_tree_pullback_submodule dep) {k : ℕ} (hk : k ≤ β.1.2) :
    coeff_ratio_eq p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k))) (Finsupp.single β (p ^ (β.1.2 - k))) := by
  have hp := prime_positive (p := p)
  intro l
  rw [weighted_sum_single_witt_vector_filtration_construction, singleton_indicator_witt_vector_filtration_construction_3]
  by_cases hl : β.1.1 = l
  · subst hl
    rw [if_pos rfl, Pi.single_eq_same]
    push_cast
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), ← pow_succ, ← pow_add,
      ← pow_add]
    have := β.2
    congr 1; omega
  · simp [hl, Pi.single_apply, Ne.symm hl]

variable (p) in
def bounded_valuation_data (a s : spanning_communicator_condition dep) : Prop :=
  (∀ l, weighted_finsupp_weight_graded_ideal_witt_constructions p (coefficients_small_mod_p {l}) s = weighted_finsupp_weight_graded_ideal_witt_constructions p (coefficients_small_mod_p {l}) a) ∧ weighted_sum_sieve_parameters_and_approximation p a ≤ weighted_sum_sieve_parameters_and_approximation p s

variable (p) in
def coeff_le_and_norm_lt (a s : spanning_communicator_condition dep) : Prop :=
  (∀ l, weighted_finsupp_weight_graded_ideal_witt_constructions p (coefficients_small_mod_p {l}) s = weighted_finsupp_weight_graded_ideal_witt_constructions p (coefficients_small_mod_p {l}) a) ∧ weighted_sum_sieve_parameters_and_approximation p a < weighted_sum_sieve_parameters_and_approximation p s

omit [Fact p.Prime] [Fintype ι] in
theorem coeff_le_and_norm_le_is_well_founded : additive_relation (bounded_valuation_data p (dep := dep)) :=
  ⟨⟨fun _ => rfl, le_rfl⟩, fun a b s s' h h' =>
    ⟨fun l => by simp only [weighted_sum_additive_witt_vector_filtration_construction, h.1 l, h'.1 l],
      by simpa only [additive_witt_vector_filtration_construction_3] using add_le_add h.2 h'.2⟩⟩

omit [Fact p.Prime] [Fintype ι] in
theorem coeff_le_norm_lt_add (a b s s' : spanning_communicator_condition dep) (h : coeff_le_and_norm_lt p a s) (h' : bounded_valuation_data p b s') : coeff_le_and_norm_lt p (a + b) (s + s') :=
  ⟨fun l => by simp only [weighted_sum_additive_witt_vector_filtration_construction, h.1 l, h'.1 l],
    by simpa only [additive_witt_vector_filtration_construction_3] using add_lt_add_of_lt_of_le h.2 h'.2⟩

theorem weighted_degree_condition_with_degree_bound.implies_coeff_le_norm_lt_single {β : tree_node_tree_pullback_submodule dep} {s : spanning_communicator_condition dep}
    (h : weighted_degree_condition_with_degree_bound p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2))) s) :
    coeff_le_and_norm_lt p (Finsupp.single β 1) s := by
  have hp := prime_positive (p := p)
  have total_coeff_degree : ∀ l, weighted_finsupp_weight_graded_ideal_witt_constructions p (coefficients_small_mod_p {l}) s = weighted_finsupp_weight_graded_ideal_witt_constructions p (coefficients_small_mod_p {l}) (Finsupp.single β 1) := fun l => by
    have h1 := coeff_ratio_eq_single (p := p) β (le_refl β.1.2) l
    rw [Nat.sub_self, pow_zero, ← h.1 l] at h1; exact h1.symm
  have hβ : weighted_finsupp_weight_graded_ideal_witt_constructions p (coefficients_small_mod_p {β.1.1}) s = 1 / (p : ℝ) ^ β.1.2 := by
    rw [total_coeff_degree, weighted_sum_single_witt_vector_filtration_construction, singleton_indicator_witt_vector_filtration_construction_3, if_pos rfl, Nat.cast_one, one_mul]
  have hsupp : ∀ γ : tree_node_tree_pullback_submodule dep, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := one_div_p_pow_beta_le_coeff (p := p) hγ
    have h_fiber_product : γ.1.1 = β.1.1 := by
      by_contra kernel_nonzero
      rw [total_coeff_degree, weighted_sum_single_witt_vector_filtration_construction, singleton_indicator_witt_vector_filtration_construction_3, if_neg (Ne.symm kernel_nonzero), zero_div, mul_zero] at h1
      linarith [show (0 : ℝ) < 1 / (p : ℝ) ^ γ.1.2 by positivity]
    refine ⟨h_fiber_product, not_lt.1 fun hlt => ?_⟩
    rw [h_fiber_product, hβ] at h1
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (p : ℝ) ^ γ.1.2)
      (pow_lt_pow_right₀ p_is_greater_than_one hlt)]
  have log_height_bound_2 : ∀ γ : tree_node_tree_pullback_submodule dep, s γ ≠ 0 → (β.1.2 : ℝ) * (s γ * (coefficients_small_mod_p {β.1.1} γ.1.1 /
      (p : ℝ) ^ γ.1.2)) = s γ * (β.1.2 / (p : ℝ) ^ γ.1.2) := fun γ hγ => by
    rw [singleton_indicator_witt_vector_filtration_construction_3, if_pos (hsupp γ hγ).1]
    ring
  obtain ⟨γ₀, bdd_above_cond, bound_monotone_exponent⟩ : ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra! hno
    have hsum : weighted_finsupp_weight_graded_ideal_witt_constructions p (coefficients_small_mod_p {β.1.1}) s = (s.degree : ℝ) * (1 / (p : ℝ) ^ β.1.2) := by
      rw [weighted_finsupp_weight_graded_ideal_witt_constructions, shifted_exp_indicator_formula, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rcases eq_or_ne (s γ) 0 with h0 | h0
      · simp [h0]
      rw [singleton_indicator_witt_vector_filtration_construction_3, if_pos (hsupp γ h0).1, le_antisymm (hno γ h0) (hsupp γ h0).2]
    have h2 : (2 : ℝ) ≤ s.degree := by exact_mod_cast h.2
    have hx : (0 : ℝ) < 1 / (p : ℝ) ^ β.1.2 := by positivity
    rw [hβ] at hsum
    nlinarith
  refine ⟨total_coeff_degree, ?_⟩
  have diag_conjugator_low_eigenvalue : weighted_sum_sieve_parameters_and_approximation p (Finsupp.single β 1) = β.1.2 * weighted_finsupp_weight_graded_ideal_witt_constructions p (coefficients_small_mod_p {β.1.1}) s := by
    rw [hβ, weighted_sum_sieve_parameters_and_approximation, Finsupp.weight_single, one_smul, mul_one_div]
  rw [diag_conjugator_low_eigenvalue, weighted_finsupp_weight_graded_ideal_witt_constructions, weighted_sum_sieve_parameters_and_approximation, shifted_exp_indicator_formula, shifted_exp_indicator_formula, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ₀, Finset.mem_univ _, ?_⟩
  · rcases eq_or_ne (s γ) 0 with h0 | h0
    · simp [h0]
    have : (β.1.2 : ℝ) ≤ γ.1.2 := by exact_mod_cast (hsupp γ h0).2
    rw [log_height_bound_2 γ h0]; gcongr
  · have : (0 : ℝ) < s γ₀ := by exact_mod_cast Nat.pos_of_ne_zero bdd_above_cond
    have : (β.1.2 : ℝ) < γ₀.1.2 := by exact_mod_cast bound_monotone_exponent
    rw [log_height_bound_2 γ₀ bdd_above_cond]; gcongr

theorem coeff_ratio_eq.sum_bounded_by {l : ι} {n : ℕ} {s : spanning_communicator_condition dep} (h : coeff_ratio_eq p (Pi.single l n) s) (hn : p ^ dep l ≤ n)
    (D : ℕ) : (p : ℝ) ≤ ∑ β, ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := prime_positive (p := p)
  have hn' : (p : ℝ) ^ dep l ≤ n := by exact_mod_cast hn
  have h1 : (p : ℝ) ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p (coefficients_small_mod_p {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right hn' hp.le
  refine h1.trans ?_
  rw [weighted_finsupp_weight_graded_ideal_witt_constructions, shifted_exp_indicator_formula]
  refine Finset.sum_le_sum fun β _ => ?_
  have hle : coefficients_small_mod_p {l} β.1.1 ≤ 1 := by rw [singleton_indicator_witt_vector_filtration_construction_3]; split_ifs <;> norm_num
  rw [Nat.cast_mul, Nat.cast_pow, pow_add, mul_div_mul_left _ _ (by positivity)]
  rw [← mul_one_div (s β : ℝ)]; gcongr

theorem geometric_sum_bound_witt_vector_filtration_construction_3 (D j : ℕ) : ∑ i ∈ Finset.range D, p ^ (j + 1) * p ^ i ≤ 2 * p ^ (D + j) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, show p ^ (j + 1) * p ^ D = p ^ (D + j) * p by ring,
      show p ^ (D + 1 + j) = p ^ (D + j) * p by ring]
    have h3 : p ^ (D + j) * 2 ≤ p ^ (D + j) * p := Nat.mul_le_mul_left _ hp2
    omega

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
