import Proofs.weighted_homogeneous_divisibility
import Proofs.witt_vector_valuation_rename

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {h_dep : ι' → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem weight_function_expansion_liouville_witt_cardinality (ω : ι → ℝ) (a : grid_index_type dep) :
    field_extension_degree p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * monomial_weight p v) := by
  simp only [field_extension_degree, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

omit [Fact p.Prime] in
theorem weight_function_scalar_mul (c : ℝ) (ω : ι → ℝ) (a : grid_index_type dep) :
    field_extension_degree p (fun l => c * ω l) a = c * field_extension_degree p ω a := by
  rw [weight_function_expansion_liouville_witt_cardinality, weight_function_expansion_liouville_witt_cardinality, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem constant_in_zero_piece (ω : ι → ℝ) (x : K) : (C x : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K ω 0 := by
  classical
  refine mem_valuation_set_iff_val_eq.2 fun b hb => ?_
  rw [mem_support_iff, coeff_C] at hb
  split_ifs at hb with h
  · subst h
    simp [field_extension_degree]
  · exact absurd rfl hb

theorem monomial_in_weight_space (ω : ι → ℝ) (a : grid_index_type dep) (x : K) :
    (monomial a x : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K ω (field_extension_degree p ω a) :=
  mem_valuation_set_iff_val_eq.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem weight_level_strict_decrease {ω : ι → ℝ} {γ γ' : ℝ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_eq_submodule p dep K ω γ)
    (h : γ' ≤ γ) :
    Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_superlevel_iff.2 fun b hb => by rw [mem_valuation_set_iff_val_eq.1 hQ b hb]; exact h

theorem filter_bound_with_weight {ω : ι → ℝ} {γ γ' : ℝ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_eq_submodule p dep K ω γ)
    (h : γ ≤ γ') :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun b hb => by rw [mem_valuation_set_iff_val_eq.1 hQ b hb]; exact h

theorem ball_monotonicity {ω : ι → ℝ} {γ γ' : ℝ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 hQ b hb).trans h

theorem weight_level_antitone_in_weight_function {ω ω' : ι → ℝ} {γ : ℝ} {Q : computable_with_exp_bound K dep} (hω : ∀ l, ω' l ≤ ω l)
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω' γ :=
  mem_closed_sublevel_iff.2 fun b hb => (weighted_sum_monotone_in_weights hω b).trans (mem_closed_sublevel_iff.1 hQ b hb)

theorem prod_in_weight_space {β : Type} (s : Finset β) (f : β → computable_with_exp_bound K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ weight_eq_submodule p dep K ω (g b)) : ∏ b ∈ s, f b ∈ weight_eq_submodule p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact constant_in_zero_piece ω 1
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_4 (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem product_in_valued_set {β : Type} (s : Finset β) (f : β → computable_with_exp_bound K dep) (g : β → ℝ) {ω : ι → ℝ}
    (h : ∀ b ∈ s, f b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (g b)) : ∏ b ∈ s, f b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ b ∈ s, g b) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (@fun b s hb ih h => ?_)
  · rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact filter_bound_with_weight (constant_in_zero_piece ω 1) le_rfl
  · rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h b (Finset.mem_insert_self b s))
        (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

theorem aeval_monomial_strict_weight (φ : tree_node_tree_pullback_submodule dep → computable_with_exp_bound K h_dep) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ weight_eq_submodule p h_dep K ω (c v.1.1 * monomial_weight p v)) (a : grid_index_type dep) (x : K) :
    aeval φ (monomial a x) ∈ weight_eq_submodule p h_dep K ω (field_extension_degree p c a) := by
  rw [aeval_monomial, weight_function_expansion_liouville_witt_cardinality, Finsupp.prod, algebraMap_eq]
  have h := mul_mem_valuation_set_graded_ideal_witt_constructions_4 (constant_in_zero_piece (p := p) ω x) (prod_in_weight_space a.support (fun v => φ v ^ a v)
    (fun v => (a v : ℝ) * (c v.1.1 * monomial_weight p v)) fun v _ => pow_mem_valuation_set_graded_ideal_witt_constructions_4 (hφ v) (a v))
  rwa [zero_add] at h

theorem aeval_monomial_nonstrict_weight (φ : tree_node_tree_pullback_submodule dep → computable_with_exp_bound K h_dep) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω (c v.1.1 * monomial_weight p v)) (a : grid_index_type dep) (x : K) :
    aeval φ (monomial a x) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K ω (field_extension_degree p c a) := by
  rw [aeval_monomial, weight_function_expansion_liouville_witt_cardinality, Finsupp.prod, algebraMap_eq]
  have h := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (filter_bound_with_weight (constant_in_zero_piece (p := p) ω x) le_rfl) (product_in_valued_set a.support
    (fun v => φ v ^ a v) (fun v => (a v : ℝ) * (c v.1.1 * monomial_weight p v)) fun v _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hφ v) (a v))
  rwa [zero_add] at h

theorem aeval_preserves_strict_weight (φ : tree_node_tree_pullback_submodule dep → computable_with_exp_bound K h_dep) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ weight_eq_submodule p h_dep K ω (c v.1.1 * monomial_weight p v)) {Q : computable_with_exp_bound K dep} {γ : ℝ}
        (hQ : Q ∈ weight_eq_submodule p dep K c γ) :
    aeval φ Q ∈ weight_eq_submodule p h_dep K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← mem_valuation_set_iff_val_eq.1 hQ a ha]
  exact aeval_monomial_strict_weight φ c hφ a _

theorem aeval_preserves_nonstrict_weight (φ : tree_node_tree_pullback_submodule dep → computable_with_exp_bound K h_dep) (c : ι → ℝ) {ω : ι' → ℝ}
    (hφ : ∀ v, φ v ∈ weight_eq_submodule p h_dep K ω (c v.1.1 * monomial_weight p v)) {Q : computable_with_exp_bound K dep} {γ : ℝ}
        (hQ : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K c γ) :
    aeval φ Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p h_dep K ω γ := by
  rw [Q.as_sum, map_sum]
  exact Submodule.sum_mem _ fun a ha =>
    weight_level_strict_decrease (aeval_monomial_strict_weight φ c hφ a _) (mem_closed_superlevel_iff.1 hQ a ha)

omit [Fact p.Prime] in
theorem rename_preserves_weighted_homogeneous_membership {κ : Type} {h_const_dep : κ → ℕ} {φ : κ → ι}
    (h : ∀ k, h_const_dep k = dep (φ k)) {ω : ι → ℝ}
    {c : κ → ℝ} (hω : ∀ k, ω (φ k) = c k) {γ : ℝ} {Q : computable_with_exp_bound K h_const_dep} (hQ : Q ∈ weight_eq_submodule p h_const_dep K c γ) :
    rename (witt_filtration_valuation_bound.reindex_dependency_map φ h) Q ∈ weight_eq_submodule p dep K ω γ := by
  classical
  have hc : (fun k => ω (φ k)) = c := funext hω
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show field_extension_degree p ω _ = γ
  rw [witt_filtration_valuation_bound.witt_vector_finsupp_map_domain_valuation, hc]
  exact hQ (mem_support_iff.2 hb)

theorem weighted_homogeneous_vanishing_liouville_witt_cardinality {ω : ι → ℝ} {γ : ℝ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_eq_submodule p dep K ω γ)
    (kernel_nonzero : ∀ b ∈ Q.support, field_extension_degree p ω b ≠ γ) : Q = 0 := by
  by_contra h0
  obtain ⟨b, hb⟩ := (MvPolynomial.ne_zero_iff).1 h0
  exact kernel_nonzero b (mem_support_iff.2 hb) (mem_valuation_set_iff_val_eq.1 hQ b (mem_support_iff.2 hb))

theorem aeval_monomial_product_factorization {σ : Type} (φ₁ φ₂ : σ → computable_with_exp_bound K h_dep) (a : σ →₀ ℕ) (x : K) :
    aeval (fun v => φ₁ v * φ₂ v) (monomial a x) = aeval φ₁ (monomial a (1 : K)) * aeval φ₂
        (monomial a x) := by
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_one, one_mul]
  ring

end degrees

section lifted_filtration_polynomial_filtration
variable {p : ℕ} [Fact p.Prime]

theorem witt_vector_sub_coeff_agreement {R : Type} [CommRing R] {n : ℕ} (z x y : WittVector p R)
    (h : ∀ i < n, x.coeff i = y.coeff i) {j : ℕ} (hj : j < n) : (z - x).coeff j =
        (z - y).coeff j := by
  have ht : WittVector.truncate n x = WittVector.truncate n y := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]
  have h2 : WittVector.truncate n (z - x) = WittVector.truncate n (z - y) := by
    rw [map_sub, map_sub, ht]
  have h3 := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h2
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h3

theorem witt_vector_map_commutes_with_aeval_liouville_witt_cardinality {σ R S : Type} [CommRing R] [CommRing S] (g : R →+* S)
    (x : σ → WittVector p R)
    (G : MvPolynomial σ ℤ) : WittVector.map g (aeval x G) = aeval
        (fun i => WittVector.map g (x i)) G := by
  exact AlgHom.congr_fun (MvPolynomial.comp_aeval (f := x) (WittVector.map g).toIntAlgHom) G

theorem X0_minus_X1_weighted_homogeneous (e : ℕ) :
    (X 0 - X 1 : MvPolynomial (Fin 2) ℤ).IsWeightedHomogeneous (fun _ => e) e := by
  have h0 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 0
  have h1 := isWeightedHomogeneous_X ℤ (fun _ : Fin 2 => e) 1
  have h : (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) ∈ weightedHomogeneousSubmodule ℤ
      (fun _ : Fin 2 => e) e :=
    Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h0)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 h

end lifted_filtration_polynomial_filtration

abbrev constant_option_fin3_weight (n : ℕ) : Option (Fin 3) → ℕ := fun _ => n

def option_elim_weight_liouville_witt_cardinality (ω : Fin 3 → ℝ) (c : ℝ) : Option (Fin 3) → ℝ := fun o => o.elim c ω

def fin3_two_value_weight (a b : ℝ) : Fin 3 → ℝ := fun l => if l = 2 then b else a

def base_p_expansion (p n : ℕ) (a : grid_index_type (constant_option_fin3_weight n)) (o : Option (Fin 3)) : ℝ := (level_weight p a o : ℝ) * p / (p :
    ℝ) ^ n

theorem normalized_digit_weight_nonneg (p n : ℕ) (a : grid_index_type (constant_option_fin3_weight n)) (o : Option (Fin
    3)) : 0 ≤ base_p_expansion p n a o :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)

theorem option_elim_weight_decomposition {p : ℕ} [Fact p.Prime] {n : ℕ} (ω : Fin 3 → ℝ) (c : ℝ) (a : grid_index_type (constant_option_fin3_weight
    n)) :
    field_extension_degree p (option_elim_weight_liouville_witt_cardinality ω c) a = ω 0 * base_p_expansion p n a (some 0) + ω 1 * base_p_expansion p n a (some
                           1) + ω 2 * base_p_expansion p n a
                           (some 2) +
      c * base_p_expansion p n a none := by
  rw [weight_one_eval_formula, Fintype.sum_option, Fin.sum_univ_three]
  simp only [option_elim_weight_liouville_witt_cardinality, Option.elim_none, Option.elim_some, base_p_expansion]
  ring

theorem fin3_two_value_at_zero (a b : ℝ) : fin3_two_value_weight a b 0 = a := if_neg (by decide)
theorem fin3_two_value_at_one (a b : ℝ) : fin3_two_value_weight a b 1 = a := if_neg (by decide)
theorem fin3_two_value_at_two (a b : ℝ) : fin3_two_value_weight a b 2 = b := if_pos rfl

theorem option_elim_weight_nonneg {ω : Fin 3 → ℝ} {c : ℝ} (hω : ∀ l, 0 ≤ ω l) (hc : 0 ≤ c) (o : Option
    (Fin 3)) :
    0 ≤ option_elim_weight_liouville_witt_cardinality ω c o := by
  cases o
  · exact hc
  · exact hω _

theorem fin3_weight_nonnegativity {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : Fin
    3) : 0 ≤ fin3_two_value_weight a b l := by
  unfold fin3_two_value_weight
  split_ifs
  · exact hb
  · exact ha

section relation
variable (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ)

def rename_fin_succ_alg_hom : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_option_fin3_weight
    n) :=
  rename (witt_filtration_valuation_bound.reindex_dependency_map (dep := constant_option_fin3_weight n) (h_dep := const_dep_two n)
      (fun i => some (Fin.castSucc i)) fun _ => rfl)

def rename_fin_two_to_three_alg_hom : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin 2 => n) →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2
    p)
    (constant_option_fin3_weight n) :=
  rename (witt_filtration_valuation_bound.reindex_dependency_map (dep := constant_option_fin3_weight n) (h_dep := fun _ : Fin 2 => n)
    (fun i => if i = 0 then some 2 else none) fun _ => rfl)

def witt_vector_diff_fin_two : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin 2 => n)) :=
  teichm_ller_lift p (fun _ : Fin 2 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 0 - teichm_ller_lift p (fun _ : Fin 2 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1

def witt_vector_diff_some_none : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_option_fin3_weight n)) :=
  teichm_ller_lift p (constant_option_fin3_weight n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (some 2) - teichm_ller_lift p (constant_option_fin3_weight n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) none

def mapped_witt_vector_fin_three : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin 3 => n) :=
  WittVector.map (rename_witt_vector_algebra_map p n).toRingHom (aeval_witt_vector_polynomial p n F)

def eval_unit_to_witt_vector (v : tree_node_tree_pullback_submodule (constant_option_fin3_weight n)) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Unit => n :=
  v.1.1.elim (X ⟨((), v.1.2), v.2⟩) fun _ => 1

def eval_fin3_to_witt_vector (v : tree_node_tree_pullback_submodule (constant_option_fin3_weight n)) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin 3 => n :=
  v.1.1.elim 1 fun l => X ⟨(l, v.1.2), v.2⟩

def combined_polynomial_element (v : tree_node_tree_pullback_submodule (constant_option_fin3_weight n)) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin 3 => n :=
  ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Unit => n) (witt_vector_polynomial_from_integer_poly p n F) (eval_unit_to_witt_vector p n v) * eval_fin3_to_witt_vector p n v

def aeval_to_fin_three_hom : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_option_fin3_weight n) →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound
    (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin 3 => n :=
  aeval (combined_polynomial_element p n F)

def aeval_fin_two_to_three_hom : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin 2 => n) →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound
    (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin 3 => n :=
  aeval fun v => if v.1.1 = 0 then X ⟨(2, v.1.2), v.2⟩ else (mapped_witt_vector_fin_three p n F).coeff v.1.2

theorem coeff_none_equals_coefficient (j : ℕ) (hj : j < n) : combined_polynomial_element p n F ⟨(none, j), hj⟩ =
    (witt_vector_polynomial_from_integer_poly p n F ()).coeff j := by
  show ev _ _ _ (X _) * 1 = _
  rw [mul_one]
  exact aeval_X _ _

theorem coeff_some_equals_X (l : Fin 3) (j : ℕ) (hj : j < n) : combined_polynomial_element p n F ⟨(some l, j),
    hj⟩ = X
    ⟨(l, j), hj⟩ := by
  show ev _ _ _ 1 * X _ = _
  rw [map_one, one_mul]

theorem variable_X_cast_succ_embedding (v : tree_node_tree_pullback_submodule (const_dep_two n)) :
    rename_witt_vector_algebra_map p n (X v) =
        (X ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin 3 => n) :=
  rename_X _ _

theorem aeval_rename_eq_map (q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n)) : aeval_to_fin_three_hom p n F
    (rename_fin_succ_alg_hom p n q) = rename_witt_vector_algebra_map p n q := by
  have h : (aeval_to_fin_three_hom p n F).comp (rename_fin_succ_alg_hom p n) = rename_witt_vector_algebra_map p n := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, rename_fin_succ_alg_hom, rename_X, aeval_to_fin_three_hom, aeval_X, variable_X_cast_succ_embedding]
    exact coeff_some_equals_X p n F (Fin.castSucc v.1.1) v.1.2 v.2
  exact AlgHom.congr_fun h q

theorem map_witt_component_cast_succ (i : Fin 2) :
    WittVector.map (rename_witt_vector_algebra_map p n).toRingHom (teichm_ller_lift p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) i) =
      teichm_ller_lift p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Fin.castSucc i) :=
  witt_filtration_valuation_bound.witt_vector_map_rename_coeff (dep := fun _ : Fin 3 => n) (h_dep := const_dep_two n) (φ := Fin.castSucc)
      (fun _ => rfl) i

theorem coeff_decomposition_identity_liouville_witt_cardinality : witt_vector_polynomial_from_integer_poly p n F () = teichm_ller_lift p (fun _ : Fin 3 => n)
    (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 - mapped_witt_vector_fin_three p n F := by
  simp only
      [witt_vector_polynomial_from_integer_poly, phi_polynomial_shift, mapped_witt_vector_fin_three, aeval_witt_vector_polynomial, witt_vector_map_commutes_with_aeval_liouville_witt_cardinality, map_witt_component_cast_succ, map_sub,
      aeval_X, aeval_rename] <;> rfl

theorem coeff_wise_equality {j : ℕ} (hj : j < n) :
    aeval_to_fin_three_hom p n F ((witt_vector_diff_some_none p n).coeff j) = (mapped_witt_vector_fin_three p n F).coeff j := by
  have hm : WittVector.map (aeval_to_fin_three_hom p n F).toRingHom (teichm_ller_lift p (constant_option_fin3_weight n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (some
      2)) =
      teichm_ller_lift p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X (combined_polynomial_element p n F) _).trans (coeff_some_equals_X p n F 2 i hi)
    · exact map_zero _
  have hg : ∀ i < n,
      (WittVector.map (aeval_to_fin_three_hom p n F).toRingHom (teichm_ller_lift p (constant_option_fin3_weight n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          none)).coeff i =
      (witt_vector_polynomial_from_integer_poly p n F ()).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk, dif_pos hi]
    exact (aeval_X (combined_polynomial_element p n F) _).trans (coeff_none_equals_coefficient p n F i hi)
  calc aeval_to_fin_three_hom p n F ((witt_vector_diff_some_none p n).coeff j)
      = (WittVector.map (aeval_to_fin_three_hom p n F).toRingHom (witt_vector_diff_some_none p n)).coeff j :=
        (WittVector.map_coeff (aeval_to_fin_three_hom p n F).toRingHom (witt_vector_diff_some_none p n) j).symm
    _ = (teichm_ller_lift p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 -
          WittVector.map (aeval_to_fin_three_hom p n F).toRingHom (teichm_ller_lift p (constant_option_fin3_weight n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) none)).coeff
              j := by
        rw [witt_vector_diff_some_none, map_sub, hm]
    _ = (teichm_ller_lift p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 - witt_vector_polynomial_from_integer_poly p n F ()).coeff j :=
        witt_vector_sub_coeff_agreement _ _ _ hg hj
    _ = (mapped_witt_vector_fin_three p n F).coeff j := by rw [coeff_decomposition_identity_liouville_witt_cardinality, sub_sub_cancel]

variable {p n F}

theorem coeff_membership_bound (hW : weighted_homogeneous_coeff_divisibility) {d : ℕ} (hF : F.IsHomogeneous d) {j : ℕ} (hj : j < n) :
    (witt_vector_polynomial_from_integer_poly p n F ()).coeff j ∈
      weight_eq_submodule p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fin3_two_value_weight 1 d)
                          ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => d) n d j (X 0 - X 1) (X0_minus_X1_weighted_homogeneous d) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have h0 : WittVector.map (aeval_fin_two_to_three_hom p n F).toRingHom (teichm_ller_lift p (fun _ : Fin 2 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      0) =
      teichm_ller_lift p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 := by
    ext1 i
    simp only [WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk]
    split_ifs with hi
    · exact (aeval_X _ _).trans (if_pos rfl)
    · exact map_zero _
  have h1 : ∀ i < n,
      (WittVector.map (aeval_fin_two_to_three_hom p n F).toRingHom
      (teichm_ller_lift p (fun _ : Fin 2 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1)).coeff i =
      (mapped_witt_vector_fin_three p n F).coeff i := by
    intro i hi
    simp only [WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk, dif_pos hi]
    exact (aeval_X _ _).trans (if_neg (by simp))
  have hr : (witt_vector_polynomial_from_integer_poly p n F ()).coeff j = aeval_fin_two_to_three_hom p n F
      ((teichm_ller_lift p (fun _ : Fin 2 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 0 -
      teichm_ller_lift p (fun _ : Fin 2 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1).coeff j) := by
    calc (witt_vector_polynomial_from_integer_poly p n F ()).coeff j
        = (teichm_ller_lift p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 - mapped_witt_vector_fin_three p n F).coeff j :=
            by rw [coeff_decomposition_identity_liouville_witt_cardinality]
      _ = (teichm_ller_lift p (fun _ : Fin 3 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 -
            WittVector.map (aeval_fin_two_to_three_hom p n F).toRingHom
                (teichm_ller_lift p (fun _ : Fin 2 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1)).coeff j :=
          (witt_vector_sub_coeff_agreement _ _ _ h1 hj).symm
      _ = (WittVector.map (aeval_fin_two_to_three_hom p n F).toRingHom (teichm_ller_lift p (fun _ : Fin 2 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 0 -
            teichm_ller_lift p (fun _ : Fin 2 => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1)).coeff j := by rw [map_sub, h0]
      _ = _ := WittVector.map_coeff _ _ _
  rw [hr, aeval_fin_two_to_three_hom]
  refine aeval_preserves_strict_weight _ (fun _ => (d : ℝ)) ?_ hD
  rintro ⟨⟨l, i⟩, hi⟩
  by_cases hl : l = 0
  · subst hl
    have h := witt_filtration_valuation_bound.witt_vector_power_in_valuation_set (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : Fin 3 => n)
        (ω := fin3_two_value_weight 1 d)
      ⟨(2, i), hi⟩ 1
    rw [pow_one, Nat.cast_one, one_mul, fin3_two_value_at_two] at h
    show (if (0 : Fin 2) = 0 then _ else _) ∈ _
    rw [if_pos rfl]
    exact h
  · have hf := hW p (Fin 2) 1 n d i F hF hi
    have hw : ∀ k : Fin 2, fin3_two_value_weight 1 d (Fin.castSucc k) = (((1 : Fin 2 → ℕ) k : ℕ) : ℝ) := by
      intro k
      fin_cases k <;> simp [fin3_two_value_weight, Fin.ext_iff]
    have he := rename_preserves_weighted_homogeneous_membership (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : Fin 3 => n)
        (h_const_dep := const_dep_two n)
      (φ := Fin.castSucc) (ω := fin3_two_value_weight 1 d) (fun _ => rfl) hw hf
    rw [mul_div_assoc] at he
    show (if l = 0 then _ else _) ∈ _
    rw [if_neg hl, mapped_witt_vector_fin_three, WittVector.map_coeff]
    exact he

theorem coeff_membership_with_weight (hW : weighted_homogeneous_coeff_divisibility) (e : ℕ) {w : Option (Fin 3) → ℝ} (hm : w (some 2) = e)
    (hg : w none = e) {j : ℕ} (hj : j < n) :
    (witt_vector_diff_some_none p n).coeff j ∈ weight_eq_submodule p (constant_option_fin3_weight n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) w
        ((e : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hD := hW p (Fin 2) (fun _ => e) n e j (X 0 - X 1) (X0_minus_X1_weighted_homogeneous e) hj
  rw [map_sub, aeval_X, aeval_X] at hD
  have hw : ∀ k : Fin 2, w (if k = 0 then some 2 else none) = (e : ℝ) := by
    intro k
    by_cases hk : k = 0
    · rw [if_pos hk, hm]
    · rw [if_neg hk, hg]
  have is_unit_preserved_under_ring_map : WittVector.map (rename_fin_two_to_three_alg_hom p n).toRingHom (witt_vector_diff_fin_two p n) = witt_vector_diff_some_none p n := by
    rw [witt_vector_diff_fin_two, map_sub, rename_fin_two_to_three_alg_hom, witt_filtration_valuation_bound.witt_vector_map_rename_coeff,
        witt_filtration_valuation_bound.witt_vector_map_rename_coeff] <;> rfl
  rw [← is_unit_preserved_under_ring_map, WittVector.map_coeff]
  exact rename_preserves_weighted_homogeneous_membership (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := constant_option_fin3_weight n) (h_const_dep := fun _ : Fin 2 =>
      n)
    (φ := fun i : Fin 2 => if i = 0 then some 2 else none) (ω := w) (c := fun _ => (e : ℝ))
        (fun _ => rfl) hw hD

end relation

end multivariate_polynomial_homogeneous.liouville_witt_cardinality

end
