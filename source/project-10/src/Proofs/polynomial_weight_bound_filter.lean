import Proofs.weight_bound_inductive_step
import Proofs.recursive_sequence_weight_bounds
import Proofs.witt_vector_variables

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem one_in_filter_zero_weight_bound_inductive_estimates (ω : ι → ℝ) : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0)) 0

theorem filter_monotone_in_radius {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem filter_product_bound_weight_bound_inductive_estimates {σ : Type} (s : Finset σ) (f : σ → computable_with_exp_bound K dep) (g : σ → ℝ) {ω : ι → ℝ}
    (h : ∀ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (g i)) : (∏ i ∈ s, f i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ s, g i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using one_in_filter_zero_weight_bound_inductive_estimates (p := p) (K := K) (dep := dep) ω
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h a (Finset.mem_insert_self a s)) (ih fun i substitute_two_var_weight_bound_inductive_estimates => h i (Finset.mem_insert_of_mem substitute_two_var_weight_bound_inductive_estimates))

theorem homogeneous_poly_filter_bound {σ : Type} (φ : MvPolynomial σ K →ₐ[K] computable_with_exp_bound K dep) {ω : ι → ℝ} {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    φ f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have total_coeff_degree : ∑ i ∈ e.support, (e i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 he)
    have h2 : ∑ i ∈ e.support, e i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    exact_mod_cast h2
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [← total_coeff_degree, Finset.sum_mul]
  exact filter_product_bound_weight_bound_inductive_estimates _ _ _ fun i _ => by rw [map_pow]; exact pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hX i) (e i)

omit [Fact p.Prime] in
theorem valuation_on_single_finsupp (ω : ι → ℝ) (v : tree_node_tree_pullback_submodule dep) (k : ℕ) :
    dual_vector_sum_formula p ω (Finsupp.single v k) = k * (ω v.1.1 * monomial_weight p v) := by
  rw [dual_vector_sum_formula, Finsupp.weight_single, nsmul_eq_mul]

variable {m : ℕ}

theorem variable_in_filter_weight_bound_inductive_estimates (ω : ι → ℝ) (l : ι) :
    map_stab p (fun _ : ι => m + 1) K (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => m + 1) K ω (ω l) := by
  have boolean_component_weight : (0 : ℕ) < (fun _ : ι => m + 1) l := Nat.succ_pos m
  have e : map_stab p (fun _ : ι => m + 1) K (X l) =
      X (⟨(l, 0), boolean_component_weight⟩ : tree_node_tree_pullback_submodule (fun _ : ι => m + 1)) ^ p ^ (m + 1 - 1) := by
    rw [map_stab, aeval_X, variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (p := p) (K := K) (dep := fun _ : ι => m + 1) (l := l) boolean_component_weight]
    rfl
  rw [e]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  have ha' := Finset.mem_singleton.1 (support_monomial_subset ha)
  subst ha'
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine le_of_eq ?_
  refine (valuation_on_single_finsupp (p := p) ω _ _).trans ?_
  simp only [monomial_weight, Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  field_simp
  ring

end gen

section F
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ}

theorem homogeneous_poly_weight_bound_single_index (ω : index_type_convenience r × Fin d → ℝ) {M : ℝ} (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hh : h.IsHomogeneous δ)
    (i : Fin d) (ha : ω (index_type_convenience.a, i) ≤ M) (hc : ω (index_type_convenience.c, i) ≤ M) :
    map_stab p (constant_ring_dimension_map d r m) K (substitute_two_var_weight_bound_inductive_estimates K d r h i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) K ω (δ * M) := by
  refine homogeneous_poly_filter_bound ((map_stab p (constant_ring_dimension_map d r m) K).comp (aeval ![X (index_type_convenience.a, i), X (index_type_convenience.c, i) - X (index_type_convenience.a, i)])) ?_ hh
  intro j
  fin_cases j
  · simpa using filter_monotone_in_radius ha (variable_in_filter_weight_bound_inductive_estimates (p := p) (K := K) (m := m) ω (index_type_convenience.a, i))
  · simpa using Submodule.sub_mem _ (filter_monotone_in_radius hc (variable_in_filter_weight_bound_inductive_estimates (p := p) (K := K) (m := m) ω (index_type_convenience.c, i)))
      (filter_monotone_in_radius ha (variable_in_filter_weight_bound_inductive_estimates (p := p) (K := K) (m := m) ω (index_type_convenience.a, i)))

theorem weight_bound_with_coefficient_sum (ω : index_type_convenience r × Fin d → ℝ) (κ δ : ℕ) (i : Fin d) :
    map_stab p (constant_ring_dimension_map d r m) K (monomial_product_weight_bound_inductive_estimates K d r κ δ i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) K ω
      (δ * ω (index_type_convenience.c, i) + (monodromy_exponent_at_index d κ i : ℝ) * (ω (index_type_convenience.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (index_type_convenience.c, i'))) := by
  simp only [monomial_product_weight_bound_inductive_estimates, map_mul, map_pow, map_prod]
  have hP := filter_product_bound_weight_bound_inductive_estimates (p := p) (Finset.univ.erase i) (fun i' => map_stab p (constant_ring_dimension_map d r m) K (X (index_type_convenience.c, i')))
    (fun i' => ω (index_type_convenience.c, i')) fun i' _ => variable_in_filter_weight_bound_inductive_estimates (p := p) (K := K) (m := m) ω (index_type_convenience.c, i')
  have := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_filter_weight_bound_inductive_estimates (p := p) (K := K) (m := m) ω (index_type_convenience.c, i)) δ)
    (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_filter_weight_bound_inductive_estimates (p := p) (K := K) (m := m) ω (index_type_convenience.m, i)) (monodromy_exponent_at_index d κ i))) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hP (monodromy_exponent_at_index d κ i))
  convert this using 2
  ring

theorem filter_univ_eq_range_sum {d j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), f i = ∑ i ∈ Finset.range j, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else 0) d, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_constant_over_univ_erase {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (c : ℝ) :
    ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]

theorem split_constant_sum_equals_d_times_c {d j : ℕ} (c : ℝ) :
    ∑ _i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), c +
      ∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), c = d * c := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun (i : Fin d) _ => show (if j ≤ (i : ℕ) then c else 0) + (if (i : ℕ) < j then c else 0) = c by
    split_ifs <;> first | omega | simp]
  simp

theorem weight_bound_multi_index_homogeneous (ω : index_type_convenience r × Fin d → ℝ) {M E : ℝ} (κ : ℕ) (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (ha : ∀ i, ω (index_type_convenience.a, i) ≤ M) (hc : ∀ i, ω (index_type_convenience.c, i) ≤ M)
    (hE : ∀ i, ω (index_type_convenience.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (index_type_convenience.c, i') ≤ E) (j : ℕ) :
    map_stab p (constant_ring_dimension_map d r m) K (factored_polynomial K d r h κ δ j) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_ring_dimension_map d r m) K ω
      (d * δ * M + E * ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), (monodromy_exponent_at_index d κ i : ℝ)) := by
  rw [factored_polynomial, map_mul, map_prod, map_prod]
  have h1 := filter_product_bound_weight_bound_inductive_estimates (p := p) (Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ))
    (fun i => map_stab p (constant_ring_dimension_map d r m) K (substitute_two_var_weight_bound_inductive_estimates K d r h i)) (fun _ => (δ : ℝ) * M)
    fun i _ => homogeneous_poly_weight_bound_single_index ω h hh i (ha i) (hc i)
  have h2 := filter_product_bound_weight_bound_inductive_estimates (p := p) (Finset.univ.filter fun i : Fin d => (i : ℕ) < j)
    (fun i => map_stab p (constant_ring_dimension_map d r m) K (monomial_product_weight_bound_inductive_estimates K d r κ δ i)) (fun i => (δ : ℝ) * M + (monodromy_exponent_at_index d κ i : ℝ) * E)
    fun i _ => filter_monotone_in_radius (add_le_add (mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hE i) (Nat.cast_nonneg _))) (weight_bound_with_coefficient_sum ω κ δ i)
  refine filter_monotone_in_radius (le_of_eq ?_) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h1 h2)
  rw [Finset.sum_add_distrib, ← add_assoc, split_constant_sum_equals_d_times_c, ← Finset.sum_mul]
  ring

end F

theorem iterate_bound_property_main : iterate_bound_property := by
  intro s l m κ d r hd hr p _ h δ hh hδ τ hτ j hj1 h_j_def
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j + 1), (monodromy_exponent_at_index d κ i : ℝ) =
      ∑ k ∈ Finset.range (j + 1), (exists_renaming_subgroup d κ (k + 1) : ℝ) :=
    filter_univ_eq_range_sum h_j_def (fun k => (exists_renaming_subgroup d κ (k + 1) : ℝ))
  refine ⟨?_, ?_⟩
  · have H := weight_bound_multi_index_homogeneous (p := p) (K := entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (r := r) (m := m) (1 : index_type_convenience r × Fin d → ℝ) (M := 1)
      (E := d) κ h hh (fun _ => by simp) (fun _ => by simp)
      (fun i => by simp only [Pi.one_apply]; rw [sum_constant_over_univ_erase hd]; linarith) (j + 1)
    refine filter_monotone_in_radius ?_ H
    rw [hsum]
    have h1 := recursive_sequence_partial_sum_bound hd κ (j + 1)
    have h2 := recursive_sequence_monotonicity_height_bound_monomial_system hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := recursive_sequence_lower_bound hd κ d
    have h4 : d * δ ≤ d * κ := Nat.mul_le_mul_left d hδ
    have h5 : 2 * exists_renaming_subgroup d κ (d + 1) ≤ threshold_k d r s l m κ := by
      have reduction_coordinate_height_dichotomy : 0 < d * r ^ 4 := Nat.mul_pos (by omega) (by positivity)
      have h7 := Nat.mul_le_mul_right (spectral_decomposition_core m * (l + s + 1) + exists_renaming_subgroup d κ (d + 1)) reduction_coordinate_height_dichotomy
      unfold threshold_k
      nlinarith
    have hN : d * δ + d * ∑ k ∈ Finset.range (j + 1), exists_renaming_subgroup d κ (k + 1) ≤ threshold_k d r s l m κ := by nlinarith
    have hR : ((d * δ + d * ∑ k ∈ Finset.range (j + 1), exists_renaming_subgroup d κ (k + 1) : ℕ) : ℝ) ≤ (threshold_k d r s l m κ : ℝ) := by
      exact_mod_cast hN
    push_cast at hR
    linarith
  · have hM : 0 ≤ max (τ index_type_convenience.a) (max (τ index_type_convenience.b) (τ index_type_convenience.c)) := (hτ _).trans (le_max_left _ _)
    have H := weight_bound_multi_index_homogeneous (p := p) (K := entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (d := d) (r := r) (m := m) (fun x => τ x.1)
      (M := max (τ index_type_convenience.a) (max (τ index_type_convenience.b) (τ index_type_convenience.c))) (E := ((d : ℝ) - 1) * τ index_type_convenience.c + τ index_type_convenience.m) κ h hh
      (fun _ => le_max_left _ _) (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      (fun (i : Fin d) => by simp only [sum_constant_over_univ_erase hd i]; linarith) (j + 1)
    refine filter_monotone_in_radius ?_ H
    simp only [indicator_nnreal_module_map_teichmuller]
    rw [hsum]
    have h1 : (d : ℝ) * δ * max (τ index_type_convenience.a) (max (τ index_type_convenience.b) (τ index_type_convenience.c)) ≤ d * κ * max (τ index_type_convenience.a) (max (τ index_type_convenience.b) (τ index_type_convenience.c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hδ) (Nat.cast_nonneg d)) hM
    linarith

end bounded_height_framework.A
