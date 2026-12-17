module
public import Proofs.lipschitz_sieve_bounds
public import Proofs.weighted_indicator_sieve
public import Proofs.scaling_parameter_bounds
public import Proofs.cone_mollifier_construction
public import Proofs.weighted_prime_exception
public import Proofs.independent_family_properties
public import Proofs.convex_finsum_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.sieve_weight_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem exponential_monotone_in_index (g : Parameters) {i i' : ℕ} (h : i ≤ i') :
    g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (i' * g.η) := by
  have : (i : ℝ) * g.η ≤ i' * g.η := mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.h_eta_pos_3.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) g.beta_pos_x.le

theorem disjoint_sieve_intervals (g : Parameters) {i i' : ℕ} (h : i ≠ i') :
    Disjoint (g.scaled_indicator i) (g.scaled_indicator i') := by
  rw [Set.disjoint_left]
  intro μ hμ hμ'
  simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hμ hμ'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have e := exponential_monotone_in_index g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.2, hμ'.1]
  · have e := exponential_monotone_in_index g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.1, hμ'.2]

theorem weight_formula_in_interval (g : Parameters) (S : CoefficientData g) (hi s : ℝ) (P : ℕ) (matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ) (k : ℕ) {i : ℕ}
    (h_dim_extension : i < g.K) {μ : ℝ} (hμ : μ ∈ g.scaled_indicator i) (m : ℕ) :
    weighted_indicator_sum_additive_combinatorics_sieve g S hi s P matrix_entrywise_analytic_analytic_matrix_implicit_function k m μ =
      (((S.f i - (m + k) : ℕ) : ℝ) * coefficient_threshold_function g S hi s P i / matrix_entrywise_analytic_analytic_matrix_implicit_function).toNNReal := by
  unfold weighted_indicator_sum_additive_combinatorics_sieve
  rw [Finset.sum_eq_single i]
  · simp [hμ]
  · intro i' _ kernel_nonzero
    have hn : μ ∉ g.scaled_indicator i' := fun h' => Set.disjoint_left.1 (disjoint_sieve_intervals g kernel_nonzero) h' hμ
    simp [hn]
  · intro h
    exact absurd (Finset.mem_range.2 h_dim_extension) h

theorem weight_vanishes_outside_intervals (g : Parameters) (S : CoefficientData g) (hi s : ℝ) (P : ℕ) (matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ) (k : ℕ)
    {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.scaled_indicator i) (m : ℕ) : weighted_indicator_sum_additive_combinatorics_sieve g S hi s P matrix_entrywise_analytic_analytic_matrix_implicit_function k m μ = 0 := by
  unfold weighted_indicator_sum_additive_combinatorics_sieve
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [hμ i (Finset.mem_range.1 hi)]

theorem weight_nonnegativity_sieve_weight_properties (g : Parameters) (S : CoefficientData g) (hi : ℝ) {s : ℝ} (P i : ℕ) (hs : 0 ≤ s) :
    0 ≤ coefficient_threshold_function g S hi s P i := by
  unfold coefficient_threshold_function
  split_ifs
  · exact le_min (mul_nonneg g.beta_pos_x.le (Real.exp_pos _).le) (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

theorem weight_monotonicity_in_k (g : Parameters) (S : CoefficientData g) (hi s : ℝ) (P : ℕ) {matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ} (hs : 0 ≤ s)
    (h_key_result_3 : 0 < matrix_entrywise_analytic_analytic_matrix_implicit_function) (m : ℕ) (μ : ℝ) :
    weighted_indicator_sum_additive_combinatorics_sieve g S hi s P matrix_entrywise_analytic_analytic_matrix_implicit_function 1 m μ ≤ weighted_indicator_sum_additive_combinatorics_sieve g S hi s P matrix_entrywise_analytic_analytic_matrix_implicit_function 0 m μ ∧
      weighted_indicator_sum_additive_combinatorics_sieve g S hi s P matrix_entrywise_analytic_analytic_matrix_implicit_function 0 (m + 1) μ ≤ weighted_indicator_sum_additive_combinatorics_sieve g S hi s P matrix_entrywise_analytic_analytic_matrix_implicit_function 1 m μ := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.scaled_indicator i
  · obtain ⟨i, h_dim_extension, h_is_integral_9⟩ := hμ
    rw [weight_formula_in_interval g S hi s P matrix_entrywise_analytic_analytic_matrix_implicit_function 1 h_dim_extension h_is_integral_9 m, weight_formula_in_interval g S hi s P matrix_entrywise_analytic_analytic_matrix_implicit_function 0 h_dim_extension h_is_integral_9 m,
      weight_formula_in_interval g S hi s P matrix_entrywise_analytic_analytic_matrix_implicit_function 0 h_dim_extension h_is_integral_9 (m + 1)]
    have hq : 0 ≤ coefficient_threshold_function g S hi s P i / matrix_entrywise_analytic_analytic_matrix_implicit_function := div_nonneg (weight_nonnegativity_sieve_weight_properties g S hi P i hs) h_key_result_3.le
    refine ⟨?_, ?_⟩
    · apply Real.toNNReal_le_toNNReal
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.f i - (m + 1) ≤ S.f i - (m + 0) by omega)) hq
    · simp only [add_zero, le_refl]
  · push Not at hμ
    simp only [weight_vanishes_outside_intervals g S hi s P matrix_entrywise_analytic_analytic_matrix_implicit_function _ hμ, le_refl, and_self]

theorem core_map_commutes_with_finset_sum_sieve_weight_properties {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (c : Core W) {ι : Type}
    (s : Finset ι) (u : ι → c.W'.M.F) : c.core_morphism_map (span_of_finset_pairwise s u) = span_of_finset_pairwise s fun i => c.core_morphism_map (u i) := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => simp [c.zero_probabilistic_independence_bounds]
  | cons x l ih => simp [c.additive_probabilistic_independence_bounds, ih]

theorem sum_eq_zero_of_all_zero {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type}
    (s : Finset ι) {u : ι → X} (h : ∀ i, u i = 0) : span_of_finset_pairwise s u = 0 := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons x l ih => simp [h x, ih]

theorem sum_invariant_under_equiv (w : main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (n : ℕ) {τ σ : Type} [Fintype τ]
    [DecidableEq τ] [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, decreasing_truncated_sequence_prop n (a k)) {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data fun ω k => E k ω) :
    (span_of_finset_pairwise Finset.univ fun t => w.span_membership_set P n (a (e t)) (E (e t))) =
      span_of_finset_pairwise Finset.univ fun k => w.span_membership_set P n (a k) (E k) := by
  by_cases hP : 7 ≤ (P : ℕ)
  · have hc : ∀ k, w.span_membership_set P n (a k) (E k) = (w.core P).core_morphism_map (mollifier_function_construction (w.sys P hP) n (a k) (E k)) := by
      intro k
      simp [main_construction_data_additive_combinatorics_sieve.span_membership_set, hP]
    simp only [hc]
    rw [← core_map_commutes_with_finset_sum_sieve_weight_properties, ← core_map_commutes_with_finset_sum_sieve_weight_properties]
    congr 1
    obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := (w.sys P hP).existence_orthogonal_cone_family hE
    have hu : ∀ k, mollifier_function_construction (w.sys P hP) n (a k) (E k) ∈ ℒ := fun k => hmem k _ (Cone.cone_construction_forms_cone _ (ha k))
    rw [← Finset.map_univ_equiv e, convex_finset_sum_and_digit_independence.sum_embedding_map convex_set_exists e.toEmbedding (fun i _ => hu _)]
    rfl
  · have hc : ∀ k, w.span_membership_set P n (a k) (E k) = 0 := by
      intro k
      simp [main_construction_data_additive_combinatorics_sieve.span_membership_set, hP]
    rw [sum_eq_zero_of_all_zero _ (fun t => hc (e t)), sum_eq_zero_of_all_zero _ hc]

theorem predicate_invariant_under_equiv_sieve_weight_properties (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) {τ σ : Type} [Fintype τ] [DecidableEq τ]
    [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, decreasing_truncated_sequence_prop sc.n (a k))
    {V : σ → saturation_set → ℤ} {x : w.A.M.F} (h : w.good_reduction_element sc a V x) :
    w.good_reduction_element sc (fun t => a (e t)) (fun t => V (e t)) x := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, prime_weight_structure.weight_exception_sum_bound.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E trunc_error_bound_2 h_trunc_error_bound
  have h_k_exists_3 : proper_analytic_action_data fun ω k => E (e.symm k) ω := proper_analytic_action_data.indep_family_reindex trunc_error_bound_2 e.symm.injective
  have hp' : ∀ k, probability_x (fun ω => E (e.symm k) ω ≠ real_span_lie _ (V k) ω) ≤ sc.τ := by
    intro k
    have := h_trunc_error_bound (e.symm k)
    simpa only [Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e.symm k)) h_k_exists_3 hp'
  have hb := sum_invariant_under_equiv w P sc.n e ha h_k_exists_3
  simp only [Equiv.symm_apply_apply] at hb
  rw [hb]
  exact hd

theorem modular_linearity_failure_bound {exponent_bound dehydrate_polynomial : ℕ} [NeZero exponent_bound] [NeZero dehydrate_polynomial] {X : saturation_set → ZMod exponent_bound} {Y : saturation_set → ZMod dehydrate_polynomial}
    (h : proper_analytic_action_data (pair_height_add X Y)) (P : ℕ) {τ : ℝ} (h4 : 4 * (P : ℝ) * dehydrate_polynomial ≤ τ * exponent_bound) :
    probability_x (fun ω => inv_apply_2 (fun ω => X ω - ((P * (Y ω).val : ℕ) : ZMod exponent_bound)) ω ≠ inv_apply_2 X ω + (-(P : ℤ)) * inv_apply_2 Y ω) ≤
      τ / 4 := by
  obtain ⟨hX, -, hXY⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  have hi : Indep X (fun ω => -(P : ℤ) * inv_apply_2 Y ω) :=
    hXY.mono (independent_family_measure.Z_independent_of_itself X) (independent_family_measure.measurable_function_is_renaming Y (fun y => -(P : ℤ) * ((y.val : ℕ) : ℤ)))
  have hm : ∀ ω, |(((fun ω => -(P : ℤ) * inv_apply_2 Y ω) ω : ℤ) : ℝ)| ≤ (P : ℝ) * dehydrate_polynomial := by
    intro ω
    have boolean_component_weight : ((Y ω).val : ℝ) < dehydrate_polynomial := by exact_mod_cast ZMod.val_lt (Y ω)
    simp only [inv_apply_2]
    push_cast
    rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left boolean_component_weight.le (Nat.cast_nonneg _)
  have hw := entropy_decomposition_determinant.probabilistic_independence_bounds.exceptional_set_degree_bound hX hi hm
  have h_approx_cond_3 : coprimality_of_Z_up X (fun ω => -(P : ℤ) * inv_apply_2 Y ω) = fun ω => X ω - ((P * (Y ω).val : ℕ) : ZMod exponent_bound) := by
    funext ω
    simp only [coprimality_of_Z_up, inv_apply_2]
    push_cast
    ring
  rw [h_approx_cond_3] at hw
  refine hw.trans ?_
  have hq : (0 : ℝ) < exponent_bound := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne exponent_bound)
  rw [div_le_iff₀ hq]
  linarith

def sum_elim_nat_pair {σ : Type} (exponent_bound dehydrate_polynomial : σ → ℕ) : σ ⊕ σ → ℕ := Sum.elim exponent_bound dehydrate_polynomial

def cone_pair_construction {σ : Type} [DecidableEq σ] {exponent_bound dehydrate_polynomial : σ → ℕ} (P : ℕ) (A : Finset σ) (U : ∀ α, saturation_set → ZMod (exponent_bound α))
    (local_index_type : ∀ α, saturation_set → ZMod (dehydrate_polynomial α)) : ∀ k : σ ⊕ σ, saturation_set → ZMod (sum_elim_nat_pair exponent_bound dehydrate_polynomial k)
  | .inl β => if β ∈ A then (fun ω => U β ω - ((P * (local_index_type β ω).val : ℕ) : ZMod (exponent_bound β))) else U β
  | .inr β => local_index_type β

def option_sum_equiv_sigma {σ : Type} [DecidableEq σ] (α : σ) :
    Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) ≃ σ ⊕ σ where
  toFun o := match o with
    | none => .inl α
    | some (.inl k) => k.1
    | some (.inr _) => .inr α
  invFun k := if h : k = .inl α then none else if h' : k = .inr α then some (.inr ()) else some (.inl ⟨k, h, h'⟩)
  left_inv o := by
    rcases o with _ | ⟨⟨k, h1, h2⟩⟩ | ⟨⟨⟩⟩ <;> simp [*]
  right_inv k := by
    by_cases h : k = .inl α
    · subst h; simp
    by_cases h' : k = .inr α
    · subst h'; simp
    simp [h, h']

end additive_combinatorics_sieve.sieve_weight_properties
