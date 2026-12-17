import Proofs.witt_vector_binomial_series

open scoped BigOperators Pointwise
noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {ι κ φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime]

section WittVector

variable {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ}

private theorem frobenius_zero_level (c : ℤ) : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using valuation_weight_filtration.coeff_in_filter_scaled.zero_2
  | succ i ih => simpa using ih.add valuation_weight_filtration.coeff_in_filter_scaled.one_2
  | pred i ih => simpa [sub_eq_add_neg] using ih.add valuation_weight_filtration.coeff_in_filter_scaled.one_2.tag_negate

private theorem frobenius_product {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ)
    (γ : σ → ℤ) (h : ∀ v ∈ t, valuation_weight_filtration.coeff_in_filter_scaled Φ (γ v) m (f v)) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using valuation_weight_filtration.coeff_in_filter_scaled.one_2
  | insert v t boolean_component_weight ih =>
    rw [Finset.prod_insert boolean_component_weight, Finset.sum_insert boolean_component_weight]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

end WittVector

section valuation_matrix_supremum_identity

variable (p) (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

private def restricted_support_set (N : ℤ) : Set (grid_index_type (fun _ : variable_index_type_bounds_group ι φ s => n)) :=
  {a | (weighted_degree_on_finsupp p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = zero_marker ∧ 0 < v.1.2}

private def restricted_support_filter : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)) where
  F N := (restrictSupport K (restricted_support_set (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    have h : (1 : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)) ∈ restrictSupport K 0 := by
      rw [restrictSupport_zero]
      exact Submodule.one_le.1 le_rfl
    refine restrictSupport_mono (R := K) ?_ h
    rintro _ rfl
    simp [restricted_support_set, weighted_degree_on_finsupp]
  mul {x y f g} hf hg := by
    have hfg : f * g ∈ restrictSupport K (restricted_support_set (ι := ι) (φ := φ) (s := s) p n k τ x +
        restricted_support_set p n k τ y) := by
      rw [restrictSupport_add]
      exact Submodule.mul_mem_mul hf hg
    refine restrictSupport_mono (R := K) ?_ hfg
    rintro _ ⟨a, ⟨ha₁, ha₂⟩, b, ⟨hb₁, hb₂⟩, rfl⟩
    refine ⟨by simpa [weighted_degree_on_finsupp] using add_le_add ha₁ hb₁, fun v boolean_component_weight => ?_⟩
    by_cases h : a v = 0
    · exact hb₂ v (by simpa [h] using boolean_component_weight)
    · exact ha₂ v h

variable {p K n k τ}

omit [Fact p.Prime] in
private theorem restricted_support_filter_mem {N : ℤ} {F : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)} :
    F ∈ (restricted_support_filter p K n k τ).F N ↔
      ∀ a ∈ F.support, a ∈ restricted_support_set (ι := ι) (φ := φ) (s := s) p n k τ N :=
  (mem_restrictSupport_iff _).trans ⟨fun h _ ha => h ha, fun h a ha => h a ha⟩

omit [Fact p.Prime] in
private theorem restricted_support_filter_monotone :
    Monotone (restricted_support_filter (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy F hF
  rw [restricted_support_filter_mem] at hF ⊢
  exact fun a ha => ⟨(hF a ha).1.trans hxy, (hF a ha).2⟩

omit [Fact p.Prime] in
private theorem restricted_support_filter_one (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (restricted_support_filter (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (witt_vector_x_generator p K n) := by
  classical
  intro j _
  rw [witt_vector_x_generator, WittVector.coeff_mk]
  split_ifs with h
  · rw [restricted_support_filter_mem]
    intro a ha
    obtain rfl : a =
        Finsupp.single (⟨(zero_marker, j), h.2⟩ : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => n)) 1 :=
      Finset.mem_singleton.1 (support_monomial_subset ha)
    refine ⟨?_, fun v boolean_component_weight => ?_⟩
    · change (weighted_degree_on_finsupp p n k τ (Finsupp.single _ 1) : ℤ) ≤ 1 * (p : ℤ) ^ j
      rw [weighted_degree_on_finsupp]
      erw [Finsupp.weight_single]
      simp [nat_eval_on_sum_type, zero_marker]
    obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 boolean_component_weight
    exact ⟨rfl, h.1⟩
  · exact zero_mem _

theorem coeff_in_filtration_bounds_group (K : Type) [Field K] (n k : ℕ)
    (τ : ι → ℝ) (m : ℕ) {j : ℕ} (hj : j < n) :
    (witt_vector_binomial_series (ι := ι) (φ := φ) (s := s) p K n m).coeff j ∈
      weighted_degree_subgroup p K n k τ ((n - 1) * p ^ j) ⊓
        restrictSupport K {a : grid_index_type (fun _ : variable_index_type_bounds_group ι φ s => n) |
          ∀ v, a v ≠ 0 → v.1.1 = zero_marker ∧ 0 < v.1.2} := by
  have hb : valuation_weight_filtration.coeff_in_filter_scaled (restricted_support_filter (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) j
      (witt_vector_binomial_series p K n m) := by
    refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun i hi => ?_
    have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
      have := Finset.mem_range.1 hi
      omega
    exact ((frobenius_zero_level _).mul (((restricted_support_filter_one j).pow i).mono restricted_support_filter_monotone
      (by simpa using hi'))).approx_eq_gamma (zero_add _)
  have h := restricted_support_filter_mem.1 (hb j le_rfl)
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff _).2 fun a ha => ?_,
    (mem_restrictSupport_iff _).2 fun a ha => (h a ha).2⟩
  exact_mod_cast (h a ha).1

end valuation_matrix_supremum_identity

section Relation

variable (p) (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

private def weighted_degree_bounds_group (v : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => n)) : ℤ :=
  (nat_eval_on_sum_type n k τ v.1.1 * p ^ v.1.2 : ℕ)

private def weighted_homogeneous_filter : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
    (weighted_degree_bounds_group (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := isWeightedHomogeneous_one _ _
  mul ha hb := IsWeightedHomogeneous.mul ha hb

variable {p K n k τ}

omit [Fact p.Prime] in
private theorem mem_filter_set_implies_mem_target {F : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)}
    {N : ℕ} (h : F ∈ (weighted_homogeneous_filter p K n k τ).F N) : F ∈ exact_support_submodule p K n k τ N :=
  (mem_restrictSupport_iff _).2 fun a ha => by
    have h' := h (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, weighted_degree_bounds_group, nsmul_eq_mul] at h'
    change Finsupp.weight _ a = N
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact_mod_cast h'

omit [Fact p.Prime] in
private theorem indicator_divisibility (l : variable_index_type_bounds_group ι φ s) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (weighted_homogeneous_filter p K n k τ) (nat_eval_on_sum_type n k τ l) m
      (teichm_ller_lift p (fun _ : variable_index_type_bounds_group ι φ s => n) K l) := by
  intro j _
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h
  · change IsWeightedHomogeneous (weighted_degree_bounds_group p n k τ) _ _
    convert isWeightedHomogeneous_X K (weighted_degree_bounds_group p n k τ)
      (⟨(l, j), h⟩ : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => n)) using 1
    simp [weighted_degree_bounds_group]
  · exact zero_mem _

end Relation

theorem coeff_j_in_target_set (n k : ℕ)
    (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : κ) {j : ℕ}
    (hj : j < n) :
    (combined_aeval_map (s := s) p n k τ ρ u (Sum.inl i)).coeff j ∈
      exact_support_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (max_weight (ceiling_weighted_value n k τ) (ρ i) * p ^ j) := by
  classical
  refine mem_filter_set_implies_mem_target ?_
  have key : valuation_weight_filtration.coeff_in_filter_scaled (weighted_homogeneous_filter p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ)
      (max_weight (ceiling_weighted_value n k τ) (ρ i) : ℤ) j
      (combined_aeval_map (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [combined_aeval_map, polynomial_relation_generator, homogenize_from_univariate, map_sum]
    refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun a ha => ?_
    have hwt : Finsupp.weight (ceiling_weighted_value n k τ) a ≤ max_weight (ceiling_weighted_value n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (ceiling_weighted_value n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine ((frobenius_zero_level _).mul (frobenius_product _ _ _ (fun v => (nat_eval_on_sum_type n k τ v : ℤ))
      fun v _ => indicator_divisibility v j)).approx_eq_gamma ?_
    have hw : Finsupp.weight (nat_eval_on_sum_type (φ := φ) (s := s) n k τ)
        (Finsupp.mapDomain Sum.inl a + Finsupp.single zero_marker
          (max_weight (ceiling_weighted_value n k τ) (ρ i) - Finsupp.weight (ceiling_weighted_value n k τ) a)) =
        max_weight (ceiling_weighted_value n k τ) (ρ i) := by
      rw [map_add, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]),
        Finsupp.weight_single]
      change Finsupp.weight (ceiling_weighted_value n k τ) a + (_ - _) • 1 = _
      rw [smul_eq_mul, mul_one]
      omega
    have hsum (S : variable_index_type_bounds_group ι φ s →₀ ℕ) :
        ∑ v ∈ S.support, (S v : ℤ) * (nat_eval_on_sum_type n k τ v : ℤ) =
          (Finsupp.weight (nat_eval_on_sum_type n k τ) S : ℤ) := by
      rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, Nat.cast_mul]
    rw [zero_add, hsum, hw]
  simpa using key j le_rfl

end multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
