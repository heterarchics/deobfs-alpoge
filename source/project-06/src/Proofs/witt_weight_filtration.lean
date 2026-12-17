import Proofs.multivariate_witt_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial hilbert_nullstellensatz_core
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)

namespace over_base_case_monomial

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem weighted_sum_additive_in_weights (ω₁ ω₂ : ι → ℝ) (a : grid_index_type dep) :
    degree_2 p (fun l => ω₁ l + ω₂ l) a = degree_2 p ω₁ a + degree_2 p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [degree_2]
  | add a b ha hb => rw [weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, ha, hb]; ring
  | single v c => simp only [degree_2, Finsupp.weight_single, nsmul_eq_mul]; ring

theorem norm_of_multi_index_formula [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : grid_index_type dep) :
    degree_2 p (indicator_function_graded_ideal_witt_constructions T) a = (Finsupp.weight (indicator_nonneg_real p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := weight_finsupp_identity (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp

omit [Fact p.Prime] in
theorem eval_monomial_in_filter {S : Type} [CommRing S] [Algebra K S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : tree_node_tree_pullback_submodule dep → ℤ) (z : tree_truncation_data p ι S)
    (hz : ∀ v : tree_node_tree_pullback_submodule dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : grid_index_type dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_exact_weight Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem polynomial_in_negative_weight_filter {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => -(w v : ℤ)).F 0 := valuation_weight_filtration.weight_filtration_mem_iff.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp; positivity
end gen

section weights
variable {σ : Type}

theorem finsupp_weight_negation (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← valuation_weight_filtration.weight_nat_to_int_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

theorem finsupp_weight_scalar_mul_weight_filtration_monomial (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← valuation_weight_filtration.weight_nat_to_int_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end weights

section subst
variable {p : ℕ} [Fact p.Prime] {S R σ : Type} [CommRing S] [CommRing R] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ}

theorem eval2_valuation_bound_nonneg (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (f a))
    {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (u i))
    {P : MvPolynomial σ R} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) : valuation_weight_filtration.coeff_in_filter_scaled Φ (e₀ * γ) m (eval₂ f u P) := by
  rw [eval₂_eq]
  refine valuation_weight_filtration.coeff_in_filter_scaled.eval_finset_sum_valuation_height_bounds_5 fun a ha => ?_
  have H_product_rule : ∀ t : Finset σ, valuation_weight_filtration.coeff_in_filter_scaled Φ (((∑ i ∈ t, a i : ℕ) : ℤ) * γ) m (∏ i ∈ t, u i ^ a i) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using valuation_weight_filtration.coeff_in_filter_scaled.one_2
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).approx_eq_gamma (by push_cast; ring)
  refine ((hf _).mul (H_product_rule a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem eval2_difference_witt_bound (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (f a))
    {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (c i))
    (hu : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (u i - c i)) (P : MvPolynomial σ R) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (eval₂ f u P - eval₂ f c P) := by
  have hu0 : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using valuation_weight_filtration.coeff_in_filter_scaled.zero_2
  | add P Q hP hQ =>
    have e : eval₂ f u (P + Q) - eval₂ f c (P + Q) = (eval₂ f u P - eval₂ f c P) + (eval₂ f u Q - eval₂ f c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ f u (P * X i) - eval₂ f c (P * X i) =
        (eval₂ f u P - eval₂ f c P) * u i + eval₂ f c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    have next_witness : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (eval₂ f c P) := by
      simpa using eval2_valuation_bound_nonneg hm f hf le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).approx_eq_gamma (add_zero γ)).add ((next_witness.mul (hu i)).approx_eq_gamma (zero_add γ))
end subst

section main_construction_combinatorial_weight_encoding
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

def constant_weight_function_witt_weight_filtration_ideal (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n

omit [Fintype ι] [Fintype κ] in
variable {p} in
theorem index_bound_by_n (hn : 0 < n) (l : diagram_energy_bounds ι κ Unit s) : node_weight_hilbert_nullstellensatz_core ι κ Unit n s l ≤ n := by
  unfold node_weight_hilbert_nullstellensatz_core; split <;> omega

variable (s) in
def ghost_component_map_witt_weight_filtration_ideal (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) : tree_truncation_data p (Bool × κ) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) :=
  fun span_2 =>
  if span_2.1 then eval₂ (WittVector.map C) (fun m => teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl m)) (ρ span_2.2) -
      teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inl span_2.2))
  else teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inl span_2.2))

theorem coefficient_degree_bound_for_variable_with_depth_n {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Finset.univ) 1 m (teichm_ller_lift p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) := by
  have h := graded_ideal_coefficient_property (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h

theorem constant_poly_divisibility {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (m : ℕ) (a : witt_vector_over_Zp p) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Finset.univ) 0 m
      (WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep) a) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact valuation_weight_filtration.constant_in_weight_filtration_zero _ _

theorem bounded_degree_divisibility {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (span_2 : Bool × κ) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Finset.univ) (k : ℤ) m (ghost_component_map_witt_weight_filtration_ideal s p ρ span_2) := by
  have hm : Monotone (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Finset.univ).F := valuation_weight_filtration.weight_filtration_monotone _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (coefficient_degree_bound_for_variable_with_depth_n (τ := diagram_energy_bounds ι κ Unit s) (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit n s) p (.inr (.inl span_2.2)) rfl m).mono hm hk'
  unfold ghost_component_map_witt_weight_filtration_ideal
  split_ifs
  · have hr := eval2_valuation_bound_nonneg hm _ (constant_poly_divisibility p m) zero_le_one
      (fun l => coefficient_degree_bound_for_variable_with_depth_n (τ := diagram_energy_bounds ι κ Unit s) (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit n s) p (.inl l) rfl m) (hρ span_2.2)
    rw [sub_eq_add_neg]
    exact (hr.approx_eq_gamma (by ring)).add hy.tag_negate
  · exact hy
end main_construction_combinatorial_weight_encoding

section split
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ) in
def false_bool_finset : Finset (Bool × κ) := Finset.univ.filter fun span_2 => span_2.1 = false
variable (κ) in
def true_bool_finset : Finset (Bool × κ) := Finset.univ.filter fun span_2 => span_2.1 = true

theorem coeff_below_dep_is_variable {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (teichm_ller_lift p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff j = X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule dep) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]; exact dite_eq_left hj

theorem coeff_above_dep_is_zero {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (teichm_ller_lift p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff j = 0 := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]; exact dite_eq_right hj

theorem negated_coeff_degree_bound {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun v : tree_node_tree_pullback_submodule dep => -(indicator_nonneg_real p n Finset.univ v : ℤ)) (-1) m
      (teichm_ller_lift p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [coeff_below_dep_is_variable p l hj]
    have hw : -1 * (p : ℤ) ^ j = -(indicator_nonneg_real p n Finset.univ (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule dep) : ℤ) := by
      simp [indicator_nonneg_real, hl]
    rw [hw]; exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration _ _
  · rw [coeff_above_dep_is_zero p l hj]; exact zero_mem _

theorem coeff_in_negative_weight_set (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (v : tree_node_tree_pullback_submodule (constant_weight_function_witt_weight_filtration_ideal κ n)) :
    (ghost_component_map_witt_weight_filtration_ideal s p ρ v.1.1).coeff v.1.2 ∈
      (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun w : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) =>
        -(indicator_nonneg_real p n (special_nodes_set (ι := ι) (φ := Unit) (s := s) κ) w : ℤ)).F (-(indicator_nonneg_real p n (false_bool_finset κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < node_weight_hilbert_nullstellensatz_core ι κ Unit n s (.inr (.inl c)) := hj
    have hc : (ghost_component_map_witt_weight_filtration_ideal s p ρ (false, c)).coeff j = X (⟨(.inr (.inl c), j), hj'⟩ : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) :=
      coeff_below_dep_is_variable p (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ false_bool_finset κ := by simp [false_bool_finset]
    have h2 : (.inr (.inl c) : diagram_energy_bounds ι κ Unit s) ∈ special_nodes_set (ι := ι) (φ := Unit) (s := s) κ := by simp [special_nodes_set]
    have hw : (indicator_nonneg_real p n (false_bool_finset κ) (⟨((false, c), j), hj⟩ : tree_node_tree_pullback_submodule (constant_weight_function_witt_weight_filtration_ideal κ n)) : ℤ) =
        indicator_nonneg_real p n (special_nodes_set (ι := ι) (φ := Unit) (s := s) κ) (⟨(.inr (.inl c), j), hj'⟩ : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) := by
      simp only [indicator_nonneg_real]; rw [ite_eq_left h1, ite_eq_left h2]; rfl
    rw [hc, hw]; exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration _ _
  · have hw : (indicator_nonneg_real p n (false_bool_finset κ) (⟨((true, c), j), hj⟩ : tree_node_tree_pullback_submodule (constant_weight_function_witt_weight_filtration_ideal κ n)) : ℤ) = 0 := by
      simp [indicator_nonneg_real, false_bool_finset]
    rw [hw]; exact polynomial_in_negative_weight_filter _ _

theorem monotone_filter_function {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : tree_truncation_data p τ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : Monotone (twisted_ideal_by_witt_vector dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (valuation_weight_filtration.weight_filtration_monotone _ h (AddSubgroup.mem_comap.1 hP))

theorem zero_in_twisted_ideal_filter {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : tree_truncation_data p τ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep) : P ∈ (twisted_ideal_by_witt_vector dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (polynomial_in_negative_weight_filter _ _)

theorem artin_hasse_divisibility {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : tree_truncation_data p τ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (m : ℕ) (w : WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep)) :
    valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n T y) 0 m w := fun j _ => by
  rw [zero_mul]; exact zero_in_twisted_ideal_filter p T y _

omit [Fintype κ] [DecidableEq κ] in
variable {p} in
theorem two_constructions_agree {k : ℕ} (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι)
    (v : message_type ι s (block_count_from_fintype ι n s k)) (l : diagram_energy_bounds ι κ Unit s) (hl : node_weight_hilbert_nullstellensatz_core ι κ Unit n s l = n) :
    dual_truncated_witt_component (s := s) (k := k) n z ρ pl v l = truncated_witt_component (s := s) (k := k) n z ρ pl v l := by
  simp only [dual_truncated_witt_component, tree_truncation_data.iterated_frobenius, hl, Nat.sub_self, Function.iterate_zero, id]

variable {p} in
theorem coeff_in_artin_hasse_filtration {k : ℕ} (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (pl : ℕ → ι)
    (i : Fin s) (g : ι → Fin (block_count_from_fintype ι n s k + 1)) (v : tree_node_tree_pullback_submodule (constant_weight_function_witt_weight_filtration_ideal κ n)) :
    (ghost_component_map_witt_weight_filtration_ideal s p ρ v.1.1).coeff v.1.2 ∈
      (twisted_ideal_by_witt_vector (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (prefix_filter_set (ι := ι) (φ := Unit) κ i)
        (dual_truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))).F
        (-(indicator_nonneg_real p n (true_bool_finset κ) v : ℤ)) := by
  set y := dual_truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) with hy
  have h_def_5 := monotone_filter_function p (n := n) (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (prefix_filter_set (ι := ι) (φ := Unit) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (indicator_nonneg_real p n (true_bool_finset κ) (⟨((false, c), j), hj⟩ : tree_node_tree_pullback_submodule (constant_weight_function_witt_weight_filtration_ideal κ n)) : ℤ) = 0 := by
      simp [indicator_nonneg_real, true_bool_finset]
    rw [hw]; exact zero_in_twisted_ideal_filter p _ _ _
  · have hn : 0 < n := by have : j < n := hj; omega
    have hU : ∀ l : diagram_energy_bounds ι κ Unit s, l ∈ prefix_filter_set (ι := ι) (φ := Unit) κ i → node_weight_hilbert_nullstellensatz_core ι κ Unit n s l = n →
        valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (prefix_filter_set (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
          (teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l -
            tree_truncation_data.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) y l) := fun l hl hd => by
      have h := coeff_neg_pow_eval (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (n := n)
        (prefix_filter_set (ι := ι) (φ := Unit) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have h3 : eval₂ (WittVector.map C)
        (fun m => tree_truncation_data.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) y (.inl m)) (ρ c) =
        tree_truncation_data.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) y (.inr (.inl c)) := by
      simp only [tree_truncation_data.map, hy, two_constructions_agree z ρ pl _ (.inl _) rfl,
        two_constructions_agree z ρ pl _ (.inr (.inl c)) rfl, truncated_witt_component, MvPolynomial.eval, coe_eval₂Hom]
      rw [hom_eval₂, RingHom.comp_id]
    have hsub := eval2_difference_witt_bound h_def_5 (WittVector.map C) (fun _ => artin_hasse_divisibility p _ y _ _) (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => tree_truncation_data.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) y (.inl m))
      (u := fun m => teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl m))
      (fun m => artin_hasse_divisibility p _ y _ _)
      (fun m => hU (.inl m) (by simp [prefix_filter_set]) rfl) (ρ c)
    have hE : valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (prefix_filter_set (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
        (ghost_component_map_witt_weight_filtration_ideal s p ρ (true, c)) := by
      have e : ghost_component_map_witt_weight_filtration_ideal s p ρ (true, c) =
          (eval₂ (WittVector.map C) (fun m => teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl m)) (ρ c) -
            eval₂ (WittVector.map C)
              (fun m => tree_truncation_data.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) y (.inl m)) (ρ c)) +
          -(teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inl c)) -
            tree_truncation_data.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) y (.inr (.inl c))) := by
        show eval₂ (WittVector.map C) (fun m => teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl m)) (ρ c) -
          teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [prefix_filter_set]) rfl).tag_negate
    have hw : (-(indicator_nonneg_real p n (true_bool_finset κ) (⟨((true, c), j), hj⟩ : tree_node_tree_pullback_submodule (constant_weight_function_witt_weight_filtration_ideal κ n)) : ℤ)) = -1 * (p : ℤ) ^ j := by
      simp [indicator_nonneg_real, true_bool_finset, constant_weight_function_witt_weight_filtration_ideal]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split

section section_start_10
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ n) in
def sum_of_ghost_components : tree_truncation_data p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_weight_function_witt_weight_filtration_ideal κ n)) := fun c =>
  teichm_ller_lift p (constant_weight_function_witt_weight_filtration_ideal κ n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (false, c) + teichm_ller_lift p (constant_weight_function_witt_weight_filtration_ideal κ n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (true, c)

theorem weight_preservation_under_sum (B : grid_index_type (fun _ : κ => n)) (a : grid_index_type (constant_weight_function_witt_weight_filtration_ideal κ n))
    (ha : a ∈ (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (sum_of_ghost_components κ n p) (monomial B 1)).support) :
    Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : tree_node_tree_pullback_submodule (constant_weight_function_witt_weight_filtration_ideal κ n) → ℤ) (c : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_weight_function_witt_weight_filtration_ideal κ n)) c ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact valuation_weight_filtration.constant_in_weight_filtration_zero _ c
  apply le_antisymm
  · have hV : ∀ c m, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_weight_function_witt_weight_filtration_ideal κ n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Finset.univ) 1 m (sum_of_ghost_components κ n p c) :=
      fun c m => (coefficient_degree_bound_for_variable_with_depth_n p (τ := Bool × κ) (dep := constant_weight_function_witt_weight_filtration_ideal κ n) (false, c) rfl m).add
        (coefficient_degree_bound_for_variable_with_depth_n p (τ := Bool × κ) (dep := constant_weight_function_witt_weight_filtration_ideal κ n) (true, c) rfl m)
    have h := eval_monomial_in_filter (graded_ideal_generator p (constant_weight_function_witt_weight_filtration_ideal κ n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Finset.univ) (hK _)
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => n) => (indicator_nonneg_real p n Finset.univ v : ℤ)) (sum_of_ghost_components κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (indicator_nonneg_real p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [indicator_nonneg_real]
        rw [e]; exact h1) B
    have h2 := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
    rw [valuation_weight_filtration.weight_nat_to_int_cast, valuation_weight_filtration.weight_nat_to_int_cast] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun v : tree_node_tree_pullback_submodule (constant_weight_function_witt_weight_filtration_ideal κ n) =>
        -(indicator_nonneg_real p n Finset.univ v : ℤ)) (-1) m (sum_of_ghost_components κ n p c) :=
      fun c m => (negated_coeff_degree_bound p (τ := Bool × κ) (dep := constant_weight_function_witt_weight_filtration_ideal κ n) (false, c) rfl m).add
        (negated_coeff_degree_bound p (τ := Bool × κ) (dep := constant_weight_function_witt_weight_filtration_ideal κ n) (true, c) rfl m)
    have h := eval_monomial_in_filter (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun v : tree_node_tree_pullback_submodule (constant_weight_function_witt_weight_filtration_ideal κ n) => -(indicator_nonneg_real p n Finset.univ v : ℤ))
      (hK _) (fun v : tree_node_tree_pullback_submodule (fun _ : κ => n) => -(indicator_nonneg_real p n Finset.univ v : ℤ)) (sum_of_ghost_components κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(indicator_nonneg_real p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [indicator_nonneg_real]
        rw [e]; exact h1) B
    have h2 := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
    rw [finsupp_weight_negation, finsupp_weight_negation] at h2
    exact_mod_cast neg_le_neg_iff.1 h2

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem evaluation_commutation_witt_weight_filtration_ideal (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (B : grid_index_type (fun _ : κ => n)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_weight_function_witt_weight_filtration_ideal κ n) (ghost_component_map_witt_weight_filtration_ideal s p ρ)
        (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (sum_of_ghost_components κ n p) (monomial B 1)) =
      pair_shift (κ := κ) (φ := Unit) (s := s) p n (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (wit_vector_polynomial_eval p n ρ) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_weight_function_witt_weight_filtration_ideal κ n) →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) :=
    (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_weight_function_witt_weight_filtration_ideal κ n) (ghost_component_map_witt_weight_filtration_ideal (n := n) s p ρ) :
      computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_weight_function_witt_weight_filtration_ideal κ n) →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s))
  let ε : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) :=
    (pair_shift (ι := ι) (κ := κ) (φ := Unit) (s := s) p n :
      computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s))
  have hb : ∀ b : Bool, WittVector.truncate n (WittVector.map σ (teichm_ller_lift p (constant_weight_function_witt_weight_filtration_ideal κ n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (b, c))) =
      WittVector.truncate n (ghost_component_map_witt_weight_filtration_ideal s p ρ (b, c)) := fun b =>
    truncate_map_ev_teichmuller (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := constant_weight_function_witt_weight_filtration_ideal κ n) (ghost_component_map_witt_weight_filtration_ideal (n := n) s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m) =
      teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [coeff_below_dep_is_variable p (dep := fun _ : ι => n) m hjm,
        coeff_below_dep_is_variable p (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (.inl m) (show j < node_weight_hilbert_nullstellensatz_core ι κ Unit n s (.inl m) from hjm)]
      show rename (embed_bounded_vector (κ := κ) (φ := Unit) (s := s) n)
        (X (⟨(m, j), hjm⟩ : tree_node_tree_pullback_submodule (fun _ : ι => n)) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [coeff_above_dep_is_zero p (dep := fun _ : ι => n) m hjm,
        coeff_above_dep_is_zero p (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (.inl m) (show ¬ j < node_weight_hilbert_nullstellensatz_core ι κ Unit n s (.inl m) from hjm), map_zero]
  have hC : (WittVector.map (p := p) ε).comp
        (WittVector.map (p := p) (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n))) =
      WittVector.map (p := p) (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ Unit n s)) := by
    refine RingHom.ext fun w => WittVector.ext fun j => ?_
    simp only [RingHom.comp_apply, WittVector.map_coeff]
    exact MvPolynomial.algHom_C (pair_shift (ι := ι) (κ := κ) (φ := Unit) (s := s) p n) _
  have pred_trace : WittVector.truncate n (WittVector.map σ (sum_of_ghost_components κ n p c)) =
      WittVector.truncate n (WittVector.map ε (wit_vector_polynomial_eval p n ρ c)) := by
    rw [wit_vector_polynomial_eval, hom_eval₂, hC, funext hε, sum_of_ghost_components, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inl c)) +
      (eval₂ (WittVector.map C) (fun m => teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl m)) (ρ c) -
        teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) pred_trace
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff] at h
  exact h
end section_start_10

section mono
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

theorem ev_monomial_in_ideal_bound (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p))
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : grid_index_type (constant_weight_function_witt_weight_filtration_ideal κ n)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_weight_function_witt_weight_filtration_ideal κ n) (ghost_component_map_witt_weight_filtration_ideal (n := n) s p ρ) (monomial a 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k * degree_2 p (indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset (Bool × κ))) a) := by
  have h := eval_monomial_in_filter (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := constant_weight_function_witt_weight_filtration_ideal κ n)
    (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact valuation_weight_filtration.constant_in_weight_filtration_zero _ c)
    (fun v : tree_node_tree_pullback_submodule (constant_weight_function_witt_weight_filtration_ideal κ n) => (k : ℤ) * (indicator_nonneg_real p n Finset.univ v : ℤ)) (ghost_component_map_witt_weight_filtration_ideal (n := n) s p ρ) (fun v => by
      have h1 := (bounded_degree_divisibility (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (indicator_nonneg_real p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by simp [indicator_nonneg_real, constant_weight_function_witt_weight_filtration_ideal]
      rw [e]; exact h1) a
  rw [finsupp_weight_scalar_mul_weight_filtration_monomial] at h
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  have h2 := valuation_weight_filtration.weight_filtration_mem_iff.1 h b hb
  rw [valuation_weight_filtration.weight_nat_to_int_cast] at h2
  have h3 : (Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (diagram_energy_bounds ι κ Unit s))) b : ℝ) ≤
      k * (Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : degree_2 p (1 : diagram_energy_bounds ι κ Unit s → ℝ) b = degree_2 p (indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset (diagram_energy_bounds ι κ Unit s))) b := by
    congr 1; funext l; simp [indicator_function_graded_ideal_witt_constructions]
  rw [e1, norm_of_multi_index_formula (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (n := n) (index_bound_by_n hn) Finset.univ b,
    norm_of_multi_index_formula (p := p) (dep := constant_weight_function_witt_weight_filtration_ideal κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (diagram_energy_bounds ι κ Unit s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (diagram_energy_bounds ι κ Unit s))) b : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
          ring
    _ ≤ k * (Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (Bool × κ))) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring

theorem ev_monomial_in_ideal (hn : 0 < n) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (a : grid_index_type (constant_weight_function_witt_weight_filtration_ideal κ n)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_weight_function_witt_weight_filtration_ideal κ n) (ghost_component_map_witt_weight_filtration_ideal (n := n) s p ρ) (monomial a 1) ∈
      weight_ge_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (indicator_function_graded_ideal_witt_constructions (special_nodes_set (ι := ι) (φ := Unit) (s := s) κ))
        (degree_2 p (indicator_function_graded_ideal_witt_constructions (false_bool_finset κ)) a) := by
  have h := eval_monomial_in_filter (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := constant_weight_function_witt_weight_filtration_ideal κ n)
    (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun w : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) =>
      -(indicator_nonneg_real p n (special_nodes_set (ι := ι) (φ := Unit) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact valuation_weight_filtration.constant_in_weight_filtration_zero _ c)
    (fun v : tree_node_tree_pullback_submodule (constant_weight_function_witt_weight_filtration_ideal κ n) => -(indicator_nonneg_real p n (false_bool_finset κ) v : ℤ)) (ghost_component_map_witt_weight_filtration_ideal (n := n) s p ρ) (coeff_in_negative_weight_set p ρ) a
  rw [finsupp_weight_negation] at h
  refine mem_closed_superlevel_iff.2 fun b hb => ?_
  have h2 := valuation_weight_filtration.weight_filtration_mem_iff.1 h b hb
  rw [finsupp_weight_negation] at h2
  have h3 : (Finsupp.weight (indicator_nonneg_real p n (false_bool_finset κ)) a : ℝ) ≤
      (Finsupp.weight (indicator_nonneg_real p n (special_nodes_set (ι := ι) (φ := Unit) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [norm_of_multi_index_formula (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (n := n) (index_bound_by_n hn) _ b,
    norm_of_multi_index_formula (p := p) (dep := constant_weight_function_witt_weight_filtration_ideal κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (indicator_nonneg_real p n (false_bool_finset κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (indicator_nonneg_real p n (false_bool_finset κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring

variable {p} in
theorem ev_monomial_in_ideal_with_index (hn : 0 < n) {k : ℕ} (z : ι → witt_vector_over_Zp p) (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p))
    (pl : ℕ → ι) (i : Fin s) (g : ι → Fin (block_count_from_fintype ι n s k + 1)) (a : grid_index_type (constant_weight_function_witt_weight_filtration_ideal κ n)) :
    sqrt_eight_lambda_eta (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dual_truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))
                           (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_weight_function_witt_weight_filtration_ideal κ n) (ghost_component_map_witt_weight_filtration_ideal (n := n) s p ρ) (monomial a 1)) ∈
      weight_ge_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (indicator_function_graded_ideal_witt_constructions (prefix_filter_set (ι := ι) (φ := Unit) κ i))
        (degree_2 p (indicator_function_graded_ideal_witt_constructions (true_bool_finset κ)) a) := by
  have h := eval_monomial_in_filter (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := constant_weight_function_witt_weight_filtration_ideal κ n)
    (twisted_ideal_by_witt_vector (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (prefix_filter_set (ι := ι) (φ := Unit) κ i)
      (dual_truncated_witt_component (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))))
    (fun c => zero_in_twisted_ideal_filter p _ _ _) (fun v : tree_node_tree_pullback_submodule (constant_weight_function_witt_weight_filtration_ideal κ n) => -(indicator_nonneg_real p n (true_bool_finset κ) v : ℤ))
    (ghost_component_map_witt_weight_filtration_ideal (n := n) s p ρ) (coeff_in_artin_hasse_filtration z ρ pl i g) a
  rw [finsupp_weight_negation] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine mem_closed_superlevel_iff.2 fun b hb => ?_
  have h2 := valuation_weight_filtration.weight_filtration_mem_iff.1 h' b hb
  rw [finsupp_weight_negation] at h2
  have h3 : (Finsupp.weight (indicator_nonneg_real p n (true_bool_finset κ)) a : ℝ) ≤
      (Finsupp.weight (indicator_nonneg_real p n (prefix_filter_set (ι := ι) (φ := Unit) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [norm_of_multi_index_formula (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (n := n) (index_bound_by_n hn) _ b,
    norm_of_multi_index_formula (p := p) (dep := constant_weight_function_witt_weight_filtration_ideal κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (indicator_nonneg_real p n (true_bool_finset κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (indicator_nonneg_real p n (true_bool_finset κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono

section main

theorem membership_closed_under_list_operation {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime] (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → witt_vector_over_Zp p) (x₀ : boolean_formula (move_type τ V)) (l : List (boolean_formula (move_type τ V)))
    {q : filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N} (h₀ : q ∈ term_to_submodule p dep N y x₀) (h : ∀ x ∈ l, q ∈ term_to_submodule p dep N y x) :
    q ∈ term_to_submodule p dep N y (boolean_formula.supList x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ term_to_submodule p dep N y x ⊓ term_to_submodule p dep N y (boolean_formula.supList x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')⟩

theorem split_algebra_map_by_predicate {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S] (σ : MvPolynomial τ K →ₐ[K] S)
    (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop) [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial a (G.coeff a) = G.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
end main

end over_base_case_monomial

open over_base_case_monomial in
theorem main_result_61 : over_base_case_monomial := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ _ _ i B A derivative_extension_analytic hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (diagram_energy_bounds ι κ Unit s)) l, 0 ≤ indicator_function_graded_ideal_witt_constructions T l := fun T l => by unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> norm_num
  rw [← evaluation_commutation_witt_weight_filtration_ideal (s := s) p ρ B, split_algebra_map_by_predicate _ _ A (fun a => base_scale_factor k s * N < degree_2 p (indicator_function_graded_ideal_witt_constructions (false_bool_finset κ)) a)]
  set G := ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (sum_of_ghost_components κ n p) (monomial B 1) with hG
  set σ := ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_weight_function_witt_weight_filtration_ideal κ n) (ghost_component_map_witt_weight_filtration_ideal (n := n) s p ρ) with hσ
  set y := dual_truncated_witt_component (s := s) (k := k) n z ρ pl with hy
  have total_coeff_degree : ∀ a ∈ G.support, degree_2 p (indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset (Bool × κ))) a = degree_2 p 1 B := fun a ha => by
    have e1 : degree_2 p (1 : κ → ℝ) B = degree_2 p (indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [indicator_function_graded_ideal_witt_constructions]
    rw [e1, norm_of_multi_index_formula (p := p) (dep := constant_weight_function_witt_weight_filtration_ideal κ n) (n := n) (fun _ => le_rfl) _ a,
      norm_of_multi_index_formula (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, weight_preservation_under_sum p B a ha]
  have product_in_graded_ideal : ∀ S : Finset (grid_index_type (constant_weight_function_witt_weight_filtration_ideal κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ filtration_submodule_graded_ideal_witt_constructions p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := ev_monomial_in_ideal_bound (s := s) p hn hk ρ hρ a
      rw [total_coeff_degree a (hS ha)] at h1
      have h2 := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_open_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => base_scale_factor k s * N < degree_2 p (indicator_function_graded_ideal_witt_constructions (false_bool_finset κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y (.inl ()))
          (indicator_function_graded_ideal_witt_constructions (special_nodes_set (ι := ι) (φ := Unit) (s := s) κ)) (base_scale_factor k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, ideal_at_zero_equals_base]
    refine Submodule.sum_mem _ fun a ha => ?_
    have main_implication_one_holds_number_theoretic_transfer := (Finset.mem_filter.1 ha).2
    have h1 := ev_monomial_in_ideal (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weight_gt_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (indicator_function_graded_ideal_witt_constructions (special_nodes_set (ι := ι) (φ := Unit) (s := s) κ)) (base_scale_factor k s * N) :=
      mem_open_superlevel_iff.2 fun b hb => main_implication_one_holds_number_theoretic_transfer.trans_le (mem_closed_superlevel_iff.1 h1 b hb)
    have h3 := mul_mem_valuation_set_mixed_graded_ideal_witt_constructions_3 h2 (mem_closed_superlevel_iff.2 fun b _ => finsupp_nonneg_degree_nonneg (hω _) b : A ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_intro_var_23 : ∀ g : ι → Fin (block_count_from_fintype ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ base_scale_factor k s * N < degree_2 p (indicator_function_graded_ideal_witt_constructions (false_bool_finset κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y (.inr (.inr (i, g))))
          (indicator_function_graded_ideal_witt_constructions (prefix_filter_set (ι := ι) (φ := Unit) κ i)) (2 * base_scale_factor k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := Finset.mem_filter.1 ha
    have hsplit : degree_2 p (indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset (Bool × κ))) a =
        degree_2 p (indicator_function_graded_ideal_witt_constructions (false_bool_finset κ)) a + degree_2 p (indicator_function_graded_ideal_witt_constructions (true_bool_finset κ)) a := by
      rw [← weighted_sum_additive_in_weights]; congr 1; funext span_2
      rcases span_2 with ⟨b, c⟩; cases b <;> simp [indicator_function_graded_ideal_witt_constructions, false_bool_finset, true_bool_finset]
    have hE : 2 * base_scale_factor k s * N < degree_2 p (indicator_function_graded_ideal_witt_constructions (true_bool_finset κ)) a := by
      have := total_coeff_degree a imaginary_part_inequality; push Not at main_implication_one_holds_number_theoretic_transfer; linarith
    have h1 := ev_monomial_in_ideal_with_index (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y (.inr (.inr (i, g))))
        (indicator_function_graded_ideal_witt_constructions (prefix_filter_set (ι := ι) (φ := Unit) κ i)) (2 * base_scale_factor k s * N) :=
      Submodule.mem_comap.2 (mem_open_superlevel_iff.2 fun b hb => hE.trans_le (mem_closed_superlevel_iff.1 h1 b hb))
    have h3 := ideal_closed_under_multiplication_graded_ideal_witt_constructions (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold element_in_term_submodule
  refine ⟨add_mem (product_in_graded_ideal _ (Finset.filter_subset _ _)) (product_in_graded_ideal _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ term_to_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y (atom_collection κ n i) ⊔ term_to_submodule p (node_weight_hilbert_nullstellensatz_core ι κ Unit n s) N y (base_atom_hilbert_nullstellensatz_core κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, product_in_graded_ideal _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, product_in_graded_ideal _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold atom_collection
  refine membership_closed_under_list_operation p _ N y _ _ (h_intro_var_23 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_intro_var_23 g

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_submodule_bounds
