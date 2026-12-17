import Proofs.hilbert_nullstellensatz_core
import Proofs.witt_filtration_frobenius

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace weight_filtration_monomial

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem additive_weight_filtration_monomial (ω₁ ω₂ : ι → ℝ) (a : grid_index_type dep) :
    dual_vector_sum_formula p (fun l => ω₁ l + ω₂ l) a = dual_vector_sum_formula p ω₁ a + dual_vector_sum_formula p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [dual_vector_sum_formula]
  | add a b ha hb => rw [support_sum_bound_add, support_sum_bound_add, support_sum_bound_add, ha, hb]; ring
  | single v c => simp only [dual_vector_sum_formula, Finsupp.weight_single, nsmul_eq_mul]; ring

theorem finsupp_weight_formula_weight_filtration_monomial [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : grid_index_type dep) :
    dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions T) a = (Finsupp.weight (indicator_nonneg_real p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := weight_finsupp_identity (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp

theorem ev_mono {S : Type} [CommRing S] [Algebra K S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : tree_node_tree_pullback_submodule dep → ℤ) (z : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S)
    (hz : ∀ v : tree_node_tree_pullback_submodule dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : grid_index_type dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_exact_weight Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem mvpoly_in_negative_weight_filtration {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => -(w v : ℤ)).F 0 := valuation_weight_filtration.weight_filtration_mem_iff.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp [smul_eq_mul]; positivity
end gen

section scale_factor
variable {σ : Type}
theorem finsupp_weight_negation (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← valuation_weight_filtration.weight_nat_to_int_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
theorem finsupp_weight_scalar_mul_weight_filtration_monomial (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← valuation_weight_filtration.weight_nat_to_int_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end scale_factor

section make_struct
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

def constant_degree_fn (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n

variable {p} in
theorem index_bound_by_n (hn : 0 < n) (l : diagram_energy_bounds ι κ φ s) : node_weight_hilbert_nullstellensatz_core ι κ φ n s l ≤ n := by
  unfold node_weight_hilbert_nullstellensatz_core; split <;> omega

variable (φ s) in
def eval_adjusted_poly (ρ : κ → MvPolynomial ι ℤ) : main_hypothesis_structure_valuation_geometric_conditions_2 p (Bool × κ) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) := fun span_2 =>
  if span_2.1 then aeval (fun m => teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl m)) (ρ span_2.2) -
      teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inl span_2.2))
  else teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inl span_2.2))

theorem coefficient_degree_bound_for_variable_with_depth_n {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Finset.univ) 1 m (teichm_ller_lift p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) := by
  have h := graded_ideal_coefficient_property (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h

theorem total_degree_bound_adjusted_eval_poly_coefficients {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (span_2 : Bool × κ) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Finset.univ) (k : ℤ) m (eval_adjusted_poly φ s p ρ span_2) := by
  have hm : Monotone (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Finset.univ).F := valuation_weight_filtration.weight_filtration_monotone _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (coefficient_degree_bound_for_variable_with_depth_n (τ := diagram_energy_bounds ι κ φ s) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) p (.inr (.inl span_2.2)) rfl m).mono hm hk'
  unfold eval_adjusted_poly
  split_ifs
  · have hr := frobenius_twist_weight_rename.filtration_aeval_bound hm zero_le_one
      (fun l => coefficient_degree_bound_for_variable_with_depth_n (τ := diagram_energy_bounds ι κ φ s) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) p (.inl l) rfl m) (hρ span_2.2)
    rw [sub_eq_add_neg]
    exact (hr.approx_eq_gamma (by ring)).add hy.val_le_neg
  · exact hy
end make_struct

section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ) in
def false_side_finset : Finset (Bool × κ) := Finset.univ.filter fun span_2 => span_2.1 = false
variable (κ) in
def true_side_finset : Finset (Bool × κ) := Finset.univ.filter fun span_2 => span_2.1 = true

theorem coeff_below_dep_is_variable {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (teichm_ller_lift p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff j = X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule dep) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]; exact dif_pos hj

theorem coeff_above_dep_is_zero {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (teichm_ller_lift p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff j = 0 := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]; exact dif_neg hj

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

theorem coeff_in_weighted_set_false (ρ : κ → MvPolynomial ι ℤ) (v : tree_node_tree_pullback_submodule (constant_degree_fn κ n)) :
    (eval_adjusted_poly φ s p ρ v.1.1).coeff v.1.2 ∈
      (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun w : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s) =>
        -(indicator_nonneg_real p n (special_nodes_set (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F (-(indicator_nonneg_real p n (false_side_finset κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < node_weight_hilbert_nullstellensatz_core ι κ φ n s (.inr (.inl c)) := hj
    have hc : (eval_adjusted_poly φ s p ρ (false, c)).coeff j = X (⟨(.inr (.inl c), j), hj'⟩ : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) :=
      coeff_below_dep_is_variable p (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ false_side_finset κ := by simp [false_side_finset]
    have h2 : (.inr (.inl c) : diagram_energy_bounds ι κ φ s) ∈ special_nodes_set (ι := ι) (φ := φ) (s := s) κ := by simp [special_nodes_set]
    have hw : (indicator_nonneg_real p n (false_side_finset κ) (⟨((false, c), j), hj⟩ : tree_node_tree_pullback_submodule (constant_degree_fn κ n)) : ℤ) =
        indicator_nonneg_real p n (special_nodes_set (ι := ι) (φ := φ) (s := s) κ) (⟨(.inr (.inl c), j), hj'⟩ : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) := by
      simp only [indicator_nonneg_real]; rw [if_pos h1, if_pos h2]; rfl
    rw [hc, hw]; exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration _ _
  · have hw : (indicator_nonneg_real p n (false_side_finset κ) (⟨((true, c), j), hj⟩ : tree_node_tree_pullback_submodule (constant_degree_fn κ n)) : ℤ) = 0 := by simp [indicator_nonneg_real, false_side_finset]
    rw [hw]; exact mvpoly_in_negative_weight_filtration _ _

theorem monotone_filter_function {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : main_hypothesis_structure_valuation_geometric_conditions_2 p τ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : Monotone (twisted_ideal_by_witt_vector dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (valuation_weight_filtration.weight_filtration_monotone _ h (AddSubgroup.mem_comap.1 hP))

theorem zero_in_twisted_ideal_filter {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : main_hypothesis_structure_valuation_geometric_conditions_2 p τ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep) : P ∈ (twisted_ideal_by_witt_vector dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (mvpoly_in_negative_weight_filtration _ _)

variable {p} in
theorem coeff_in_weighted_set_true (hn : 0 < n) {k : ℕ} (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (g : ι → Fin (block_count_from_fintype ι n s k + 1)) (v : tree_node_tree_pullback_submodule (constant_degree_fn κ n)) :
    (eval_adjusted_poly φ s p ρ v.1.1).coeff v.1.2 ∈
      (twisted_ideal_by_witt_vector (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (prefix_filter_set (ι := ι) (φ := φ) κ i)
        (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (four_tuple_map (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(indicator_nonneg_real p n (true_side_finset κ) v : ℤ)) := by
  set y := int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (four_tuple_map (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) with hy
  have h_def_3 := monotone_filter_function p (n := n) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (prefix_filter_set (ι := ι) (φ := φ) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (indicator_nonneg_real p n (true_side_finset κ) (⟨((false, c), j), hj⟩ : tree_node_tree_pullback_submodule (constant_degree_fn κ n)) : ℤ) = 0 := by simp [indicator_nonneg_real, true_side_finset]
    rw [hw]; exact zero_in_twisted_ideal_filter p _ _ _
  · have hU : ∀ l : diagram_energy_bounds ι κ φ s, l ∈ prefix_filter_set (ι := ι) (φ := φ) κ i → node_weight_hilbert_nullstellensatz_core ι κ φ n s l = n →
        valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (prefix_filter_set (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
          (teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l -
            main_hypothesis_structure_valuation_geometric_conditions_2.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) y l) := fun l hl hd => by
      have h := coeff_neg_pow_eval (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (n := n)
        (prefix_filter_set (ι := ι) (φ := φ) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have is_unit_preserved_under_ring_map : ∀ l, main_hypothesis_structure_valuation_geometric_conditions_2.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) y l =
        ((four_tuple_map (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) : WittVector p _) := fun l => by
      simp [main_hypothesis_structure_valuation_geometric_conditions_2.map, hy, int_to_witt_vector]
    have h3 : aeval (fun m => main_hypothesis_structure_valuation_geometric_conditions_2.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) y (.inl m)) (ρ c) =
        main_hypothesis_structure_valuation_geometric_conditions_2.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) y (.inr (.inl c)) := by
      have e1 : (fun m => main_hypothesis_structure_valuation_geometric_conditions_2.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) y (.inl m)) =
          int_to_witt_vector p _ (fun m => four_tuple_map (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m)) :=
        funext fun m => is_unit_preserved_under_ring_map (.inl m)
      rw [e1, frobenius_twist_weight_rename.aeval_of_integer_embedding, is_unit_preserved_under_ring_map]
      rfl
    have hsub := frobenius_twist_weight_rename.filtration_aeval_difference h_def_3 (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => main_hypothesis_structure_valuation_geometric_conditions_2.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) y (.inl m))
      (u := fun m => teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl m))
      (fun m => by rw [is_unit_preserved_under_ring_map]; exact frobenius_twist_weight_rename.phantom_id_degree_zero _)
      (fun m => hU (.inl m) (by simp [prefix_filter_set]) rfl) (ρ c)
    have hE : valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (prefix_filter_set (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
        (eval_adjusted_poly φ s p ρ (true, c)) := by
      have e : eval_adjusted_poly φ s p ρ (true, c) =
          (aeval (fun m => teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl m)) (ρ c) -
            aeval (fun m => main_hypothesis_structure_valuation_geometric_conditions_2.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) y (.inl m)) (ρ c)) +
          -(teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inl c)) -
            main_hypothesis_structure_valuation_geometric_conditions_2.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) y (.inr (.inl c))) := by
        show aeval (fun m => teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl m)) (ρ c) -
          teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [prefix_filter_set]) rfl).val_le_neg
    have hw : (-(indicator_nonneg_real p n (true_side_finset κ) (⟨((true, c), j), hj⟩ : tree_node_tree_pullback_submodule (constant_degree_fn κ n)) : ℤ)) = -1 * (p : ℤ) ^ j := by
      simp [indicator_nonneg_real, true_side_finset, constant_degree_fn]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split

section section_start_6
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ n) in
def mean_width : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_fn κ n)) := fun c =>
  teichm_ller_lift p (constant_degree_fn κ n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (false, c) + teichm_ller_lift p (constant_degree_fn κ n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (true, c)

theorem weight_preservation (B : grid_index_type (fun _ : κ => n)) (a : grid_index_type (constant_degree_fn κ n))
    (ha : a ∈ (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (mean_width κ n p) (monomial B 1)).support) :
    Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : tree_node_tree_pullback_submodule (constant_degree_fn κ n) → ℤ) (c : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_fn κ n)) c ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact valuation_weight_filtration.constant_in_weight_filtration_zero _ c
  apply le_antisymm
  · have hV : ∀ c m, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_degree_fn κ n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Finset.univ) 1 m (mean_width κ n p c) :=
      fun c m => (coefficient_degree_bound_for_variable_with_depth_n p (τ := Bool × κ) (dep := constant_degree_fn κ n) (false, c) rfl m).add
        (coefficient_degree_bound_for_variable_with_depth_n p (τ := Bool × κ) (dep := constant_degree_fn κ n) (true, c) rfl m)
    have h := ev_mono (graded_ideal_generator p (constant_degree_fn κ n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Finset.univ) (hK _)
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => n) => (indicator_nonneg_real p n Finset.univ v : ℤ)) (mean_width κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (indicator_nonneg_real p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [indicator_nonneg_real]
        rw [e]; exact h1) B
    have h2 := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
    rw [valuation_weight_filtration.weight_nat_to_int_cast, valuation_weight_filtration.weight_nat_to_int_cast] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun v : tree_node_tree_pullback_submodule (constant_degree_fn κ n) => -(indicator_nonneg_real p n Finset.univ v : ℤ))
        (-1) m (mean_width κ n p c) :=
      fun c m => (negated_coeff_degree_bound p (τ := Bool × κ) (dep := constant_degree_fn κ n) (false, c) rfl m).add
        (negated_coeff_degree_bound p (τ := Bool × κ) (dep := constant_degree_fn κ n) (true, c) rfl m)
    have h := ev_mono (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun v : tree_node_tree_pullback_submodule (constant_degree_fn κ n) => -(indicator_nonneg_real p n Finset.univ v : ℤ)) (hK _)
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => n) => -(indicator_nonneg_real p n Finset.univ v : ℤ)) (mean_width κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(indicator_nonneg_real p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [indicator_nonneg_real]
        rw [e]; exact h1) B
    have h2 := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
    rw [finsupp_weight_negation, finsupp_weight_negation] at h2
    exact_mod_cast neg_le_neg_iff.1 h2

theorem eval_monomial_substitution_identity (ρ : κ → MvPolynomial ι ℤ) (B : grid_index_type (fun _ : κ => n)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_fn κ n) (eval_adjusted_poly φ s p ρ) (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (mean_width κ n p) (monomial B 1)) =
      pair_shift (κ := κ) (φ := φ) (s := s) p n (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n)
        (fun c => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_fn κ n) →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s) :=
    (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_fn κ n) (eval_adjusted_poly (n := n) φ s p ρ) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_fn κ n) →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s))
  let ε : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s) :=
    (pair_shift (ι := ι) (κ := κ) (φ := φ) (s := s) p n : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s))
  have hb : ∀ b : Bool, WittVector.truncate n (WittVector.map σ (teichm_ller_lift p (constant_degree_fn κ n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (b, c))) =
      WittVector.truncate n (eval_adjusted_poly φ s p ρ (b, c)) := fun b =>
    truncate_map_ev_teichmuller (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := constant_degree_fn κ n) (eval_adjusted_poly (n := n) φ s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m) =
      teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [coeff_below_dep_is_variable p (dep := fun _ : ι => n) m hjm,
        coeff_below_dep_is_variable p (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (.inl m) (show j < node_weight_hilbert_nullstellensatz_core ι κ φ n s (.inl m) from hjm)]
      show rename (embed_bounded_vector (κ := κ) (φ := φ) (s := s) n)
        (X (⟨(m, j), hjm⟩ : tree_node_tree_pullback_submodule (fun _ : ι => n)) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [coeff_above_dep_is_zero p (dep := fun _ : ι => n) m hjm,
        coeff_above_dep_is_zero p (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (.inl m) (show ¬ j < node_weight_hilbert_nullstellensatz_core ι κ φ n s (.inl m) from hjm), map_zero]
  have pred_trace : WittVector.truncate n (WittVector.map σ (mean_width κ n p c)) =
      WittVector.truncate n (WittVector.map ε (aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ c))) := by
    rw [frobenius_twist_weight_rename.ring_hom_comm_aeval, funext hε, mean_width, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inl c)) +
      (aeval (fun m => teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl m)) (ρ c) -
        teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) pred_trace
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff] at h
  exact h
end section_start_6

section mono
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

theorem eval_monomial_degree_bound_weight_filtration_monomial (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : grid_index_type (constant_degree_fn κ n)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_fn κ n) (eval_adjusted_poly (n := n) φ s p ρ) (monomial a 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k * dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset (Bool × κ))) a) := by
  have h := ev_mono (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := constant_degree_fn κ n) (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact valuation_weight_filtration.constant_in_weight_filtration_zero _ c)
    (fun v : tree_node_tree_pullback_submodule (constant_degree_fn κ n) => (k : ℤ) * (indicator_nonneg_real p n Finset.univ v : ℤ)) (eval_adjusted_poly (n := n) φ s p ρ) (fun v => by
      have h1 := (total_degree_bound_adjusted_eval_poly_coefficients (φ := φ) (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (indicator_nonneg_real p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by simp [indicator_nonneg_real, constant_degree_fn]
      rw [e]; exact h1) a
  rw [finsupp_weight_scalar_mul_weight_filtration_monomial] at h
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  have h2 := valuation_weight_filtration.weight_filtration_mem_iff.1 h b hb
  rw [valuation_weight_filtration.weight_nat_to_int_cast] at h2
  have h3 : (Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (diagram_energy_bounds ι κ φ s))) b : ℝ) ≤
      k * (Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : dual_vector_sum_formula p (1 : diagram_energy_bounds ι κ φ s → ℝ) b = dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset (diagram_energy_bounds ι κ φ s))) b := by
    congr 1; funext l; simp [indicator_function_graded_ideal_witt_constructions]
  rw [e1, finsupp_weight_formula_weight_filtration_monomial (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (n := n) (index_bound_by_n hn) Finset.univ b, finsupp_weight_formula_weight_filtration_monomial (p := p) (dep := constant_degree_fn κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (diagram_energy_bounds ι κ φ s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (diagram_energy_bounds ι κ φ s))) b : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ k * (Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (Bool × κ))) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring

theorem eval_monomial_membership (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ) (a : grid_index_type (constant_degree_fn κ n)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_fn κ n) (eval_adjusted_poly (n := n) φ s p ρ) (monomial a 1) ∈
      weight_ge_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (indicator_function_graded_ideal_witt_constructions (special_nodes_set (ι := ι) (φ := φ) (s := s) κ)) (dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (false_side_finset κ)) a) := by
  have h := ev_mono (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := constant_degree_fn κ n) (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun w : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s) =>
      -(indicator_nonneg_real p n (special_nodes_set (ι := ι) (φ := φ) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact valuation_weight_filtration.constant_in_weight_filtration_zero _ c)
    (fun v : tree_node_tree_pullback_submodule (constant_degree_fn κ n) => -(indicator_nonneg_real p n (false_side_finset κ) v : ℤ)) (eval_adjusted_poly (n := n) φ s p ρ) (coeff_in_weighted_set_false p ρ) a
  rw [finsupp_weight_negation] at h
  refine mem_closed_superlevel_iff.2 fun b hb => ?_
  have h2 := valuation_weight_filtration.weight_filtration_mem_iff.1 h b hb
  rw [finsupp_weight_negation] at h2
  have h3 : (Finsupp.weight (indicator_nonneg_real p n (false_side_finset κ)) a : ℝ) ≤
      (Finsupp.weight (indicator_nonneg_real p n (special_nodes_set (ι := ι) (φ := φ) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [finsupp_weight_formula_weight_filtration_monomial (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (n := n) (index_bound_by_n hn) _ b, finsupp_weight_formula_weight_filtration_monomial (p := p) (dep := constant_degree_fn κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (indicator_nonneg_real p n (false_side_finset κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (indicator_nonneg_real p n (false_side_finset κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring

variable {p} in
theorem eval_monomial_indexed_membership (hn : 0 < n) {k : ℕ} (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (g : ι → Fin (block_count_from_fintype ι n s k + 1)) (a : grid_index_type (constant_degree_fn κ n)) :
    alg_ev_map (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (four_tuple_map (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
                (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_fn κ n) (eval_adjusted_poly (n := n) φ s p ρ) (monomial a 1)) ∈
      weight_ge_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (indicator_function_graded_ideal_witt_constructions (prefix_filter_set (ι := ι) (φ := φ) κ i)) (dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (true_side_finset κ)) a) := by
  have h := ev_mono (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := constant_degree_fn κ n) (twisted_ideal_by_witt_vector (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (prefix_filter_set (ι := ι) (φ := φ) κ i)
      (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (four_tuple_map (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))))
    (fun c => zero_in_twisted_ideal_filter p _ _ _) (fun v : tree_node_tree_pullback_submodule (constant_degree_fn κ n) => -(indicator_nonneg_real p n (true_side_finset κ) v : ℤ)) (eval_adjusted_poly (n := n) φ s p ρ)
    (coeff_in_weighted_set_true hn z ρ u i g) a
  rw [finsupp_weight_negation] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine mem_closed_superlevel_iff.2 fun b hb => ?_
  have h2 := valuation_weight_filtration.weight_filtration_mem_iff.1 h' b hb
  rw [finsupp_weight_negation] at h2
  have h3 : (Finsupp.weight (indicator_nonneg_real p n (true_side_finset κ)) a : ℝ) ≤
      (Finsupp.weight (indicator_nonneg_real p n (prefix_filter_set (ι := ι) (φ := φ) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [finsupp_weight_formula_weight_filtration_monomial (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (n := n) (index_bound_by_n hn) _ b, finsupp_weight_formula_weight_filtration_monomial (p := p) (dep := constant_degree_fn κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (indicator_nonneg_real p n (true_side_finset κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (indicator_nonneg_real p n (true_side_finset κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono

section main
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)

theorem list_fold_membership {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime] (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → ℤ) (x₀ : boolean_formula (move_type τ V)) (l : List (boolean_formula (move_type τ V)))
    {q : filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N} (h₀ : q ∈ submodule_from_lattice p dep N y x₀) (h : ∀ x ∈ l, q ∈ submodule_from_lattice p dep N y x) :
    q ∈ submodule_from_lattice p dep N y (boolean_formula.supList x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ submodule_from_lattice p dep N y x ⊓ submodule_from_lattice p dep N y (boolean_formula.supList x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')⟩

theorem dyadic_reindexing_split {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S] (σ : MvPolynomial τ K →ₐ[K] S)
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

end weight_filtration_monomial

open weight_filtration_monomial in
theorem main_result_monomial_case_bound : monomial_case_step := by
  intro h_intro_elem ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ _ _ hcong i B A derivative_extension_analytic hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (diagram_energy_bounds ι κ φ s)) l, 0 ≤ indicator_function_graded_ideal_witt_constructions T l := fun T l => by unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> norm_num
  have infimum_related_value : ∀ v l, four_tuple_map (s := s) (k := k) n z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ node_weight_hilbert_nullstellensatz_core ι κ φ n s l] := fun v l =>
    ((hcong v l).symm).of_dvd (pow_dvd_pow _ (index_bound_by_n hn l))
  rw [← eval_monomial_substitution_identity p ρ B, dyadic_reindexing_split _ _ A (fun a => base_scale_factor k s * N < dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (false_side_finset κ)) a)]
  set G := ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (mean_width κ n p) (monomial B 1) with hG
  set σ := ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_fn κ n) (eval_adjusted_poly (n := n) φ s p ρ) with hσ
  have total_coeff_degree : ∀ a ∈ G.support, dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset (Bool × κ))) a = dual_vector_sum_formula p 1 B := fun a ha => by
    have e1 : dual_vector_sum_formula p (1 : κ → ℝ) B = dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [indicator_function_graded_ideal_witt_constructions]
    rw [e1, finsupp_weight_formula_weight_filtration_monomial (p := p) (dep := constant_degree_fn κ n) (n := n) (fun _ => le_rfl) _ a,
      finsupp_weight_formula_weight_filtration_monomial (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, weight_preservation p B a ha]
  have product_in_graded_ideal : ∀ S : Finset (grid_index_type (constant_degree_fn κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ filtration_submodule_graded_ideal_witt_constructions p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := eval_monomial_degree_bound_weight_filtration_monomial (φ := φ) (s := s) p hn hk ρ hρ a
      rw [total_coeff_degree a (hS ha)] at h1
      have h2 := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_open_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => base_scale_factor k s * N < dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (false_side_finset κ)) a), G.coeff a • σ (monomial a 1) * A ∈
      comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y' (.inl ())))
        (indicator_function_graded_ideal_witt_constructions (special_nodes_set (ι := ι) (φ := φ) (s := s) κ)) (base_scale_factor k s * N) := by
    refine h_intro_elem p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (four_tuple_map (s := s) (k := k) n z ρ u (.inl ())) (y' (.inl ())) _ _ (base_scale_factor k s * N)
      (fun l _ => infimum_related_value _ l) subset_rfl ?_
    have h0 : int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (four_tuple_map (s := s) (k := k) n z ρ u (.inl ())) = 0 :=
      funext fun l => by simp [int_to_witt_vector, four_tuple_map]
    rw [h0, ideal_at_zero_equals_base]
    refine Submodule.sum_mem _ fun a ha => ?_
    have main_implication_one_holds_number_theoretic_transfer := (Finset.mem_filter.1 ha).2
    have h1 := eval_monomial_membership (φ := φ) (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weight_gt_submodule p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (indicator_function_graded_ideal_witt_constructions (special_nodes_set (ι := ι) (φ := φ) (s := s) κ)) (base_scale_factor k s * N) :=
      mem_open_superlevel_iff.2 fun b hb => main_implication_one_holds_number_theoretic_transfer.trans_le (mem_closed_superlevel_iff.1 h1 b hb)
    have h3 := mul_mem_valuation_set_mixed_graded_ideal_witt_constructions_3 h2 (mem_closed_superlevel_iff.2 fun b _ => weighted_sum_nonneg_graded_ideal_witt_constructions (hω _) b : A ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_intro_var_14 : ∀ g : ι → Fin (block_count_from_fintype ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ base_scale_factor k s * N < dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (false_side_finset κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y' (.inr (.inr (i, g)))))
          (indicator_function_graded_ideal_witt_constructions (prefix_filter_set (ι := ι) (φ := φ) κ i)) (2 * base_scale_factor k s * N) := by
    intro g
    refine h_intro_elem p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (four_tuple_map (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) (y' (.inr (.inr (i, g)))) _ _
      (2 * base_scale_factor k s * N) (fun l _ => infimum_related_value _ l) subset_rfl ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := Finset.mem_filter.1 ha
    have hsplit : dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset (Bool × κ))) a =
        dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (false_side_finset κ)) a + dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (true_side_finset κ)) a := by
      rw [← additive_weight_filtration_monomial]; congr 1; funext span_2
      rcases span_2 with ⟨b, c⟩; cases b <;> simp [indicator_function_graded_ideal_witt_constructions, false_side_finset, true_side_finset]
    have hE : 2 * base_scale_factor k s * N < dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (true_side_finset κ)) a := by
      have := total_coeff_degree a imaginary_part_inequality; push_neg at main_implication_one_holds_number_theoretic_transfer; linarith
    have h1 := eval_monomial_indexed_membership (p := p) (φ := φ) (s := s) hn z ρ u i g a
    have h2 : σ (monomial a 1) ∈ comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (four_tuple_map (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (indicator_function_graded_ideal_witt_constructions (prefix_filter_set (ι := ι) (φ := φ) κ i)) (2 * base_scale_factor k s * N) :=
      Submodule.mem_comap.2 (mem_open_superlevel_iff.2 fun b hb => hE.trans_le (mem_closed_superlevel_iff.1 h1 b hb))
    have h3 := ideal_closed_under_multiplication_graded_ideal_witt_constructions (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold mem_support_pair
  refine ⟨add_mem (product_in_graded_ideal _ (Finset.filter_subset _ _)) (product_in_graded_ideal _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_for_index_i κ n i) ⊔ submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (base_atom_hilbert_nullstellensatz_core κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, product_in_graded_ideal _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, product_in_graded_ideal _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold atom_for_index_i
  refine list_fold_membership p _ N y' _ _ (h_intro_var_14 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_intro_var_14 g

end bounded_height_framework.hilbert_nullstellensatz_core
