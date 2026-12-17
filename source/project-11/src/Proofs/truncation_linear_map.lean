import Proofs.witt_vector_binomial_series

open scoped BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {ι φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k : ℕ} {hn : 0 < n}
  {τ : ι → ℝ}

omit [Fact p.Prime] in
private theorem weight_single_bounds_group (m : ℕ) :
    weighted_degree_on_finsupp (φ := φ) (s := s) p n k τ (Finsupp.single (constant_degree_instance n hn) m) = m := by
  rw [weighted_degree_on_finsupp, Finsupp.weight_single]
  simp [constant_degree_instance, zero_marker, nat_eval_on_sum_type]

omit [Fact p.Prime] in
private theorem weight_additive_bounds_group (a b : grid_index_type (fun _ : variable_index_type_bounds_group ι φ s => n)) :
    weighted_degree_on_finsupp p n k τ (a + b) = weighted_degree_on_finsupp p n k τ a + weighted_degree_on_finsupp p n k τ b :=
  map_add _ a b

omit [Fact p.Prime] in
private theorem truncation_expansion (N : ℕ) (F : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n))
    {S : Finset (grid_index_type (fun _ : variable_index_type_bounds_group ι φ s => n))} (hS : F.support ⊆ S) :
    shift_monomial_support p K n k hn τ N F = ∑ a ∈ S,
      monomial (a + Finsupp.single (constant_degree_instance n hn) (N - weighted_degree_on_finsupp p n k τ a)) (F.coeff a) :=
  Finset.sum_subset hS fun a _ ha => by rw [notMem_support_iff.mp ha, monomial_zero]

omit [Fact p.Prime] in
theorem truncation_additive (N : ℕ) (F G : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)) :
    shift_monomial_support p K n k hn τ N (F + G) =
      shift_monomial_support p K n k hn τ N F + shift_monomial_support p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := fun a ha => by
    contrapose! ha
    simp_all [Finset.mem_union, not_or]
  rw [truncation_expansion N _ hS,
    truncation_expansion N F Finset.subset_union_left,
    truncation_expansion N G Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => map_add _ _ _

omit [Fact p.Prime] in
theorem truncation_smul_bounds_group (N : ℕ) (c : K) (F : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)) :
    shift_monomial_support p K n k hn τ N (c • F) = c • shift_monomial_support p K n k hn τ N F := by
  rw [truncation_expansion N _ support_smul, shift_monomial_support, Finset.smul_sum]
  simp only [coeff_smul, smul_monomial]

private def truncation_linear_map_bounds_group (N : ℕ) :
    computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n) →ₗ[K] computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n) where
  toFun := shift_monomial_support p K n k hn τ N
  map_add' := truncation_additive N
  map_smul' := truncation_smul_bounds_group N

omit [Fact p.Prime] in
private theorem truncation_finset_sum {α : Type*} (N : ℕ) (S : Finset α)
    (f : α → computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)) :
    shift_monomial_support p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, shift_monomial_support p K n k hn τ N (f i) :=
  map_sum (truncation_linear_map_bounds_group (p := p) (k := k) (hn := hn) (τ := τ) N) f S

omit [Fact p.Prime] in
private theorem truncation_monomial (N : ℕ) (b : grid_index_type (fun _ : variable_index_type_bounds_group ι φ s => n)) (c : K) :
    shift_monomial_support p K n k hn τ N (monomial b c) =
      monomial (b + Finsupp.single (constant_degree_instance n hn) (N - weighted_degree_on_finsupp p n k τ b)) c := by
  classical
  rw [truncation_expansion N _ support_monomial_subset, Finset.sum_singleton]
  simp

omit [Fact p.Prime] in
private theorem truncation_support_in_set (N : ℕ) (F : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n))
    {S : Set (grid_index_type (fun _ : variable_index_type_bounds_group ι φ s => n))}
    (h : ∀ a ∈ F.support,
      a + Finsupp.single (constant_degree_instance n hn) (N - weighted_degree_on_finsupp p n k τ a) ∈ S) :
    shift_monomial_support p K n k hn τ N F ∈ restrictSupport K S :=
  Submodule.sum_mem _ fun a ha => (mem_restrictSupport_iff K).mpr fun x hx => by
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact h a ha

omit [Fact p.Prime] in
private theorem weight_le_degree_in_filtered {N : ℕ}
    {F : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)} (hF : F ∈ weighted_degree_subgroup p K n k τ N)
    {a : grid_index_type (fun _ : variable_index_type_bounds_group ι φ s => n)} (ha : a ∈ F.support) :
    weighted_degree_on_finsupp p n k τ a ≤ N :=
  (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

omit [Fact p.Prime] in
theorem truncation_mul_bounds_group {N N' : ℕ} {F G : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)}
    (hF : F ∈ weighted_degree_subgroup p K n k τ N) (hG : G ∈ weighted_degree_subgroup p K n k τ N') :
    shift_monomial_support p K n k hn τ (N + N') (F * G) =
      shift_monomial_support p K n k hn τ N F * shift_monomial_support p K n k hn τ N' G := by
  have hFG : F * G =
      ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [F.as_sum, G.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [hFG, truncation_expansion N F subset_rfl,
    truncation_expansion N' G subset_rfl, Finset.sum_mul_sum, truncation_finset_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [truncation_finset_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [truncation_monomial]
  have := weight_le_degree_in_filtered hF ha
  have := weight_le_degree_in_filtered hG hb
  rw [monomial_mul_monomial, weight_additive_bounds_group,
    show N + N' - (weighted_degree_on_finsupp p n k τ a + weighted_degree_on_finsupp p n k τ b) =
      (N - weighted_degree_on_finsupp p n k τ a) + (N' - weighted_degree_on_finsupp p n k τ b) by omega,
    Finsupp.single_add, add_add_add_comm]

omit [Fact p.Prime] in
theorem truncation_one (N : ℕ) :
    shift_monomial_support (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (constant_degree_instance n hn) ^ N := by
  rw [← C_1, C_apply, truncation_monomial, X_pow_eq_monomial]
  simp [weighted_degree_on_finsupp]

omit [Fact p.Prime] in
theorem mem_range_of_mem_witt_vector_set {N : ℕ} {F : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)}
    (hF : F ∈ weighted_degree_subgroup p K n k τ N) :
    shift_monomial_support p K n k hn τ N F ∈ exact_support_submodule p K n k τ N := by
  refine truncation_support_in_set N F fun a ha => ?_
  have := weight_le_degree_in_filtered hF ha
  simp only [Set.mem_ofPred_eq, weight_additive_bounds_group, weight_single_bounds_group]
  omega

private theorem weight_add_single_bounds_group (ω : variable_index_type_bounds_group ι φ s → ℝ)
    (a : grid_index_type (fun _ : variable_index_type_bounds_group ι φ s => n)) (m : ℕ) :
    field_extension_degree p ω (a + Finsupp.single (constant_degree_instance n hn) m) =
      field_extension_degree p ω a + m * (ω zero_marker / (p : ℝ) ^ (n - 1)) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have h_forall_k_j : monomial_weight p (constant_degree_instance (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
    simp only [monomial_weight, constant_degree_instance, zero_add, pow_one, hpn]
    field_simp
  rw [field_extension_degree, field_extension_degree, map_add, Finsupp.weight_single, nsmul_eq_mul, h_forall_k_j, mul_one_div]
  rfl

theorem mem_bound_shifted {N : ℕ} {F : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)} {d : ℝ}
    (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 d) :
    shift_monomial_support p K n k hn τ N F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  refine truncation_support_in_set N F fun a ha => ?_
  have h1 : field_extension_degree p 1 a ≤ d := (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)
  have h2 : ((N - weighted_degree_on_finsupp p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  simp only [Set.mem_ofPred_eq, weight_add_single_bounds_group, Pi.one_apply, mul_one_div]
  gcongr

theorem mem_bound_preserved {N : ℕ} {F : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)}
    {d : ℝ}
    (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (indicator_weight_function_bounds_group (ι := ι) (φ := φ) (s := s)) d) :
    shift_monomial_support p K n k hn τ N F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K indicator_weight_function_bounds_group d := by
  refine truncation_support_in_set N F fun a ha => ?_
  rw [Set.mem_ofPred_eq, weight_add_single_bounds_group]
  simpa [indicator_weight_function_bounds_group, zero_marker] using
    (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

omit [Fact p.Prime] in
private theorem ghost_component_eq (l : variable_index_type_bounds_group ι φ s) :
    vertex_weight_fn n k τ l = nat_eval_on_sum_type n k τ l := by
  rcases l with l | _ | _ <;> simp [vertex_weight_fn, nat_eval_on_sum_type]

private theorem weight_of_ghost_component (a : grid_index_type (fun _ : variable_index_type_bounds_group ι φ s => n)) :
    field_extension_degree p (vertex_weight_fn n k τ) a = (weighted_degree_on_finsupp p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [field_extension_degree, weighted_degree_on_finsupp, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.zero_lt_of_lt hj)]
  simp only [monomial_weight, ghost_component_eq, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, hpn, pow_succ]
  field_simp
  push_cast
  ring

theorem mem_iff_scaled_bound (E : ℕ) (F : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)) :
    F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (vertex_weight_fn n k τ) E ↔ F ∈ weighted_degree_subgroup p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have h_set_eq_singleton : {a : grid_index_type (fun _ : variable_index_type_bounds_group ι φ s => n) | field_extension_degree p (vertex_weight_fn n k τ) a ≤ E} =
      {a | weighted_degree_on_finsupp p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, weight_of_ghost_component, div_le_iff₀ hp, mul_comm]
    exact_mod_cast Iff.rfl
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, weighted_degree_subgroup, h_set_eq_singleton]

omit [Fact p.Prime] in
private theorem map_monomial_zero_coeff (e : grid_index_type (fun _ : variable_index_type_bounds_group ι φ s => n))
    (he : e (constant_degree_instance n hn) = 0) (m : ℕ) (c : K) :
    alg_hom_option_elim K n hn (monomial (e + Finsupp.single (constant_degree_instance n hn) m) c) = monomial e c := by
  have h1 : alg_hom_option_elim K n hn (X (constant_degree_instance (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by
    simp [alg_hom_option_elim]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one, alg_hom_option_elim, aeval_monomial,
    monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v boolean_component_weight => ?_
  have : v ≠ constant_degree_instance n hn := by rintro rfl; exact Finsupp.mem_support_iff.mp boolean_component_weight he
  simp [this]

omit [Fact p.Prime] in
theorem left_inverse_on_set {N : ℕ} {G : computable_with_exp_bound K (fun _ : variable_index_type_bounds_group ι φ s => n)}
    (hG : G ∈ exact_support_submodule p K n k τ N) :
    shift_monomial_support p K n k hn τ N (alg_hom_option_elim K n hn G) = G := by
  classical
  conv_rhs => rw [G.as_sum]
  conv_lhs => rw [G.as_sum, map_sum, truncation_finset_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hw : weighted_degree_on_finsupp p n k τ b = N :=
    (mem_restrictSupport_iff K).mp hG (Finset.mem_coe.mpr hb)
  have hsplit := Finsupp.erase_add_single (constant_degree_instance n hn) b
  rw [← hsplit, weight_additive_bounds_group, weight_single_bounds_group] at hw
  conv_lhs => rw [← hsplit]
  rw [map_monomial_zero_coeff _ Finsupp.erase_same, truncation_monomial,
    show N - weighted_degree_on_finsupp p n k τ (b.erase (constant_degree_instance n hn)) = b (constant_degree_instance n hn) by omega,
    hsplit]

end

end multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
