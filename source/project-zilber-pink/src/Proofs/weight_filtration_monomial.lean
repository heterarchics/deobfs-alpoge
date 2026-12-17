import Proofs.hilbert_nullstellensatz_core
import Proofs.witt_vector_filtration

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace weight_filtration_monomial

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem additive_weight_filtration_monomial (ω₁ ω₂ : ι → ℝ) (a : spanning_communicator_condition dep) :
    degree_2 p (fun l => ω₁ l + ω₂ l) a = degree_2 p ω₁ a + degree_2 p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [degree_2]
  | add a b ha hb => rw [total_degree_add, total_degree_add, total_degree_add, ha, hb]; ring
  | single v c => simp only [degree_2, Finsupp.weight_single, nsmul_eq_mul]; ring

theorem finsupp_weight_formula_weight_filtration_monomial [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : spanning_communicator_condition dep) :
    degree_2 p (coefficients_small_mod_p T) a = (Finsupp.weight (indicator_nonneg_real p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := weight_function_finsupp_weight (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp

theorem evaluation_mono {S : Type} [CommRing S] [Algebra K S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : tree_node_tree_pullback_submodule dep → ℤ) (z : triplet_structure p ι S)
    (hz : ∀ v : tree_node_tree_pullback_submodule dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : spanning_communicator_condition dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.valuation_filter_aeval_exact Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem polynomial_in_negative_weight_filter {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => -(w v : ℤ)).F 0 := valuation_weight_filtration.weight_filtration_mem_iff.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp [smul_eq_mul]; positivity
end gen

section scale_factor
variable {σ : Type}
theorem finsupp_weight_negation (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← valuation_weight_filtration.finsupp_weight_coe_int_valuation_weight_filtration]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
theorem finsupp_weight_scalar_mul_weight_filtration_monomial (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← valuation_weight_filtration.finsupp_weight_coe_int_valuation_weight_filtration]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end scale_factor

section main_structure_instance_transcendence_size_parameter
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

def constant_degree_fn (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n

variable {p} in
theorem index_bound_by_n (hn : 0 < n) (l : structure_equiv_lift ι κ φ s) : node_weight_hilbert_nullstellensatz_core ι κ φ n s l ≤ n := by
  unfold node_weight_hilbert_nullstellensatz_core; split <;> omega

variable (φ s) in
def eval_adjusted_poly (ρ : κ → MvPolynomial ι ℤ) : triplet_structure p (Bool × κ) (main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) := fun quarter_min =>
  if quarter_min.1 then aeval (fun m => teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (.inl m)) (ρ quarter_min.2) -
      teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (.inr (.inl quarter_min.2))
  else teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (.inr (.inl quarter_min.2))

theorem coefficient_degree_bound_for_variable_with_depth_n {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep (probabilistic_independence_bounds.positive_valuation_set p) n Finset.univ) 1 m (teichm_ller_lift p dep (probabilistic_independence_bounds.positive_valuation_set p) l) := by
  have h := valuation_on_basis_polynomial (p := p) (K := probabilistic_independence_bounds.positive_valuation_set p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h

theorem total_degree_bound_adjusted_eval_poly_coefficients {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (quarter_min : Bool × κ) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) n Finset.univ) (k : ℤ) m (eval_adjusted_poly φ s p ρ quarter_min) := by
  have hm : Monotone (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) n Finset.univ).F := valuation_weight_filtration.weighted_flag_monotone _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (coefficient_degree_bound_for_variable_with_depth_n (τ := structure_equiv_lift ι κ φ s) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) p (.inr (.inl quarter_min.2)) rfl m).mono hm hk'
  unfold eval_adjusted_poly
  split_ifs
  · have hr := paulson_type_abbreviation.filtration_multivar_poly_eval hm zero_le_one
      (fun l => coefficient_degree_bound_for_variable_with_depth_n (τ := structure_equiv_lift ι κ φ s) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) p (.inl l) rfl m) (hρ quarter_min.2)
    rw [sub_eq_add_neg]
    exact (hr.of_equality (by ring)).add hy.neg_2
  · exact hy
end main_structure_instance_transcendence_size_parameter

section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ) in
def false_side_finset : Finset (Bool × κ) := Finset.univ.filter fun quarter_min => quarter_min.1 = false
variable (κ) in
def true_side_finset : Finset (Bool × κ) := Finset.univ.filter fun quarter_min => quarter_min.1 = true

theorem coeff_below_dep_is_variable {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (teichm_ller_lift p dep (probabilistic_independence_bounds.positive_valuation_set p) l).coeff j = X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule dep) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]; exact dif_pos hj

theorem coeff_above_dep_is_zero {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (teichm_ller_lift p dep (probabilistic_independence_bounds.positive_valuation_set p) l).coeff j = 0 := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]; exact dif_neg hj

theorem negated_coeff_degree_bound {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.positive_valuation_set p) fun v : tree_node_tree_pullback_submodule dep => -(indicator_nonneg_real p n Finset.univ v : ℤ)) (-1) m
      (teichm_ller_lift p dep (probabilistic_independence_bounds.positive_valuation_set p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [coeff_below_dep_is_variable p l hj]
    have hw : -1 * (p : ℤ) ^ j = -(indicator_nonneg_real p n Finset.univ (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule dep) : ℤ) := by
      simp [indicator_nonneg_real, hl]
    rw [hw]; exact valuation_weight_filtration.monomial_in_finite_support_set _ _

  · rw [coeff_above_dep_is_zero p l hj]; exact zero_mem _

theorem coeff_in_weighted_set_false (ρ : κ → MvPolynomial ι ℤ) (v : tree_node_tree_pullback_submodule (constant_degree_fn κ n)) :
    (eval_adjusted_poly φ s p ρ v.1.1).coeff v.1.2 ∈
      (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.positive_valuation_set p) fun w : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s) =>
        -(indicator_nonneg_real p n (special_nodes_set (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F (-(indicator_nonneg_real p n (false_side_finset κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < node_weight_hilbert_nullstellensatz_core ι κ φ n s (.inr (.inl c)) := hj
    have hc : (eval_adjusted_poly φ s p ρ (false, c)).coeff j = X (⟨(.inr (.inl c), j), hj'⟩ : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) :=
      coeff_below_dep_is_variable p (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ false_side_finset κ := by simp [false_side_finset]
    have h2 : (.inr (.inl c) : structure_equiv_lift ι κ φ s) ∈ special_nodes_set (ι := ι) (φ := φ) (s := s) κ := by simp [special_nodes_set]
    have hw : (indicator_nonneg_real p n (false_side_finset κ) (⟨((false, c), j), hj⟩ : tree_node_tree_pullback_submodule (constant_degree_fn κ n)) : ℤ) =
        indicator_nonneg_real p n (special_nodes_set (ι := ι) (φ := φ) (s := s) κ) (⟨(.inr (.inl c), j), hj'⟩ : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) := by
      simp only [indicator_nonneg_real]; rw [if_pos h1, if_pos h2]; rfl
    rw [hc, hw]; exact valuation_weight_filtration.monomial_in_finite_support_set _ _
  · have hw : (indicator_nonneg_real p n (false_side_finset κ) (⟨((true, c), j), hj⟩ : tree_node_tree_pullback_submodule (constant_degree_fn κ n)) : ℤ) = 0 := by simp [indicator_nonneg_real, false_side_finset]
    rw [hw]; exact polynomial_in_negative_weight_filter _ _

theorem monotone_filter_function {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : triplet_structure p τ (probabilistic_independence_bounds.positive_valuation_set p)) : Monotone (weighted_ideal_valuation dep (probabilistic_independence_bounds.positive_valuation_set p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (valuation_weight_filtration.weighted_flag_monotone _ h (AddSubgroup.mem_comap.1 hP))

theorem zero_in_twisted_ideal_filter {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : triplet_structure p τ (probabilistic_independence_bounds.positive_valuation_set p)) (P : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) dep) : P ∈ (weighted_ideal_valuation dep (probabilistic_independence_bounds.positive_valuation_set p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (polynomial_in_negative_weight_filter _ _)

variable {p} in
theorem coeff_in_weighted_set_true (hn : 0 < n) {k : ℕ} (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (g : ι → Fin (majorant_bound_xkt ι n s k + 1)) (v : tree_node_tree_pullback_submodule (constant_degree_fn κ n)) :
    (eval_adjusted_poly φ s p ρ v.1.1).coeff v.1.2 ∈
      (weighted_ideal_valuation (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) n (prefix_filter_set (ι := ι) (φ := φ) κ i)
        (int_to_witt_vector p (probabilistic_independence_bounds.positive_valuation_set p) (x_var_high (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(indicator_nonneg_real p n (true_side_finset κ) v : ℤ)) := by
  set y := int_to_witt_vector p (probabilistic_independence_bounds.positive_valuation_set p) (x_var_high (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) with hy
  have h_def_5 := monotone_filter_function p (n := n) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (prefix_filter_set (ι := ι) (φ := φ) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (indicator_nonneg_real p n (true_side_finset κ) (⟨((false, c), j), hj⟩ : tree_node_tree_pullback_submodule (constant_degree_fn κ n)) : ℤ) = 0 := by simp [indicator_nonneg_real, true_side_finset]
    rw [hw]; exact zero_in_twisted_ideal_filter p _ _ _
  · have hU : ∀ l : structure_equiv_lift ι κ φ s, l ∈ prefix_filter_set (ι := ι) (φ := φ) κ i → node_weight_hilbert_nullstellensatz_core ι κ φ n s l = n →
        valuation_weight_filtration.coeff_in_filter_scaled (weighted_ideal_valuation (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) n (prefix_filter_set (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
          (teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) l -
            triplet_structure.map (C : probabilistic_independence_bounds.positive_valuation_set p →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) y l) := fun l hl hd => by
      have h := valuation_on_residual_polynomial (p := p) (K := probabilistic_independence_bounds.positive_valuation_set p) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (n := n)
        (prefix_filter_set (ι := ι) (φ := φ) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have is_unit_preserved_under_ring_map : ∀ l, triplet_structure.map (C : probabilistic_independence_bounds.positive_valuation_set p →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) y l =
        ((x_var_high (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) : WittVector p _) := fun l => by
      simp [triplet_structure.map, hy, int_to_witt_vector]
    have h3 : aeval (fun m => triplet_structure.map (C : probabilistic_independence_bounds.positive_valuation_set p →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) y (.inl m)) (ρ c) =
        triplet_structure.map (C : probabilistic_independence_bounds.positive_valuation_set p →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) y (.inr (.inl c)) := by
      have e1 : (fun m => triplet_structure.map (C : probabilistic_independence_bounds.positive_valuation_set p →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) y (.inl m)) =
          int_to_witt_vector p _ (fun m => x_var_high (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m)) :=
        funext fun m => is_unit_preserved_under_ring_map (.inl m)
      rw [e1, paulson_type_abbreviation.aeval_of_integer_witt_vector, is_unit_preserved_under_ring_map]
      rfl
    have hsub := paulson_type_abbreviation.filtration_poly_diff_bound h_def_5 (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => triplet_structure.map (C : probabilistic_independence_bounds.positive_valuation_set p →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) y (.inl m))
      (u := fun m => teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (.inl m))
      (fun m => by rw [is_unit_preserved_under_ring_map]; exact paulson_type_abbreviation.filtration_at_zero _)
      (fun m => hU (.inl m) (by simp [prefix_filter_set]) rfl) (ρ c)
    have hE : valuation_weight_filtration.coeff_in_filter_scaled (weighted_ideal_valuation (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) n (prefix_filter_set (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
        (eval_adjusted_poly φ s p ρ (true, c)) := by
      have e : eval_adjusted_poly φ s p ρ (true, c) =
          (aeval (fun m => teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (.inl m)) (ρ c) -
            aeval (fun m => triplet_structure.map (C : probabilistic_independence_bounds.positive_valuation_set p →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) y (.inl m)) (ρ c)) +
          -(teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (.inr (.inl c)) -
            triplet_structure.map (C : probabilistic_independence_bounds.positive_valuation_set p →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s)) y (.inr (.inl c))) := by
        show aeval (fun m => teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (.inl m)) (ρ c) -
          teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [prefix_filter_set]) rfl).neg_2
    have hw : (-(indicator_nonneg_real p n (true_side_finset κ) (⟨((true, c), j), hj⟩ : tree_node_tree_pullback_submodule (constant_degree_fn κ n)) : ℤ)) = -1 * (p : ℤ) ^ j := by
      simp [indicator_nonneg_real, true_side_finset, constant_degree_fn]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split

section section_start_16
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ n) in
def mean_width : triplet_structure p κ (main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (constant_degree_fn κ n)) := fun c =>
  teichm_ller_lift p (constant_degree_fn κ n) (probabilistic_independence_bounds.positive_valuation_set p) (false, c) + teichm_ller_lift p (constant_degree_fn κ n) (probabilistic_independence_bounds.positive_valuation_set p) (true, c)

theorem weight_preservation (B : spanning_communicator_condition (fun _ : κ => n)) (a : spanning_communicator_condition (constant_degree_fn κ n))
    (ha : a ∈ (ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : κ => n) (mean_width κ n p) (monomial B 1)).support) :
    Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : tree_node_tree_pullback_submodule (constant_degree_fn κ n) → ℤ) (c : probabilistic_independence_bounds.positive_valuation_set p),
      algebraMap (probabilistic_independence_bounds.positive_valuation_set p) (main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (constant_degree_fn κ n)) c ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.positive_valuation_set p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact valuation_weight_filtration.constant_in_flag_zero _ c
  apply le_antisymm
  · have hV : ∀ c m, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_degree_fn κ n) (probabilistic_independence_bounds.positive_valuation_set p) n Finset.univ) 1 m (mean_width κ n p c) :=
      fun c m => (coefficient_degree_bound_for_variable_with_depth_n p (τ := Bool × κ) (dep := constant_degree_fn κ n) (false, c) rfl m).add
        (coefficient_degree_bound_for_variable_with_depth_n p (τ := Bool × κ) (dep := constant_degree_fn κ n) (true, c) rfl m)
    have h := evaluation_mono (graded_ideal_generator p (constant_degree_fn κ n) (probabilistic_independence_bounds.positive_valuation_set p) n Finset.univ) (hK _)
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => n) => (indicator_nonneg_real p n Finset.univ v : ℤ)) (mean_width κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (indicator_nonneg_real p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [indicator_nonneg_real]
        rw [e]; exact h1) B
    have h2 := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
    rw [valuation_weight_filtration.finsupp_weight_coe_int_valuation_weight_filtration, valuation_weight_filtration.finsupp_weight_coe_int_valuation_weight_filtration] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.positive_valuation_set p) fun v : tree_node_tree_pullback_submodule (constant_degree_fn κ n) => -(indicator_nonneg_real p n Finset.univ v : ℤ))
        (-1) m (mean_width κ n p c) :=
      fun c m => (negated_coeff_degree_bound p (τ := Bool × κ) (dep := constant_degree_fn κ n) (false, c) rfl m).add
        (negated_coeff_degree_bound p (τ := Bool × κ) (dep := constant_degree_fn κ n) (true, c) rfl m)
    have h := evaluation_mono (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.positive_valuation_set p) fun v : tree_node_tree_pullback_submodule (constant_degree_fn κ n) => -(indicator_nonneg_real p n Finset.univ v : ℤ)) (hK _)
      (fun v : tree_node_tree_pullback_submodule (fun _ : κ => n) => -(indicator_nonneg_real p n Finset.univ v : ℤ)) (mean_width κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(indicator_nonneg_real p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [indicator_nonneg_real]
        rw [e]; exact h1) B
    have h2 := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
    rw [finsupp_weight_negation, finsupp_weight_negation] at h2
    exact_mod_cast neg_le_neg_iff.1 h2

theorem eval_monomial_substitution_identity (ρ : κ → MvPolynomial ι ℤ) (B : spanning_communicator_condition (fun _ : κ => n)) :
    ev (probabilistic_independence_bounds.positive_valuation_set p) (constant_degree_fn κ n) (eval_adjusted_poly φ s p ρ) (ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : κ => n) (mean_width κ n p) (monomial B 1)) =
      pair_shift (κ := κ) (φ := φ) (s := s) p n (ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : κ => n)
        (fun c => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.positive_valuation_set p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (constant_degree_fn κ n) →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s) :=
    (ev (probabilistic_independence_bounds.positive_valuation_set p) (constant_degree_fn κ n) (eval_adjusted_poly (n := n) φ s p ρ) : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (constant_degree_fn κ n) →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s))
  let ε : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n) →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s) :=
    (pair_shift (ι := ι) (κ := κ) (φ := φ) (s := s) p n : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n) →+* main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s))
  have hb : ∀ b : Bool, WittVector.truncate n (WittVector.map σ (teichm_ller_lift p (constant_degree_fn κ n) (probabilistic_independence_bounds.positive_valuation_set p) (b, c))) =
      WittVector.truncate n (eval_adjusted_poly φ s p ρ (b, c)) := fun b =>
    truncate_map_ev (K := probabilistic_independence_bounds.positive_valuation_set p) (dep := constant_degree_fn κ n) (eval_adjusted_poly (n := n) φ s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.positive_valuation_set p) m) =
      teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [coeff_below_dep_is_variable p (dep := fun _ : ι => n) m hjm,
        coeff_below_dep_is_variable p (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (.inl m) (show j < node_weight_hilbert_nullstellensatz_core ι κ φ n s (.inl m) from hjm)]
      show rename (embed_bounded_vector (κ := κ) (φ := φ) (s := s) n)
        (X (⟨(m, j), hjm⟩ : tree_node_tree_pullback_submodule (fun _ : ι => n)) : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [coeff_above_dep_is_zero p (dep := fun _ : ι => n) m hjm,
        coeff_above_dep_is_zero p (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (.inl m) (show ¬ j < node_weight_hilbert_nullstellensatz_core ι κ φ n s (.inl m) from hjm), map_zero]
  have pred_trace : WittVector.truncate n (WittVector.map σ (mean_width κ n p c)) =
      WittVector.truncate n (WittVector.map ε (aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.positive_valuation_set p)) (ρ c))) := by
    rw [paulson_type_abbreviation.aeval_ring_homomorphism_commute, funext hε, mean_width, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (.inr (.inl c)) +
      (aeval (fun m => teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (.inl m)) (ρ c) -
        teichm_ller_lift p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) pred_trace
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff] at h
  exact h
end section_start_16

section mono
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

theorem eval_monomial_degree_bound_weight_filtration_monomial (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : spanning_communicator_condition (constant_degree_fn κ n)) :
    ev (probabilistic_independence_bounds.positive_valuation_set p) (constant_degree_fn κ n) (eval_adjusted_poly (n := n) φ s p ρ) (monomial a 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) 1 (k * degree_2 p (coefficients_small_mod_p (Finset.univ : Finset (Bool × κ))) a) := by
  have h := evaluation_mono (K := probabilistic_independence_bounds.positive_valuation_set p) (dep := constant_degree_fn κ n) (graded_ideal_generator p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact valuation_weight_filtration.constant_in_flag_zero _ c)
    (fun v : tree_node_tree_pullback_submodule (constant_degree_fn κ n) => (k : ℤ) * (indicator_nonneg_real p n Finset.univ v : ℤ)) (eval_adjusted_poly (n := n) φ s p ρ) (fun v => by
      have h1 := (total_degree_bound_adjusted_eval_poly_coefficients (φ := φ) (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (indicator_nonneg_real p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by simp [indicator_nonneg_real, constant_degree_fn]
      rw [e]; exact h1) a
  rw [finsupp_weight_scalar_mul_weight_filtration_monomial] at h
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  have h2 := valuation_weight_filtration.weight_filtration_mem_iff.1 h b hb
  rw [valuation_weight_filtration.finsupp_weight_coe_int_valuation_weight_filtration] at h2
  have h3 : (Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (structure_equiv_lift ι κ φ s))) b : ℝ) ≤
      k * (Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : degree_2 p (1 : structure_equiv_lift ι κ φ s → ℝ) b = degree_2 p (coefficients_small_mod_p (Finset.univ : Finset (structure_equiv_lift ι κ φ s))) b := by
    congr 1; funext l; simp [coefficients_small_mod_p]
  rw [e1, finsupp_weight_formula_weight_filtration_monomial (p := p) (dep := node_weight_hilbert_nullstellensatz_core ι κ φ n s) (n := n) (index_bound_by_n hn) Finset.univ b, finsupp_weight_formula_weight_filtration_monomial (p := p) (dep := constant_degree_fn κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (structure_equiv_lift ι κ φ s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (structure_equiv_lift ι κ φ s))) b : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ k * (Finsupp.weight (indicator_nonneg_real p n (Finset.univ : Finset (Bool × κ))) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring

theorem eval_monomial_membership (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ) (a : spanning_communicator_condition (constant_degree_fn κ n)) :
    ev (probabilistic_independence_bounds.positive_valuation_set p) (constant_degree_fn κ n) (eval_adjusted_poly (n := n) φ s p ρ) (monomial a 1) ∈
      weight_ge_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (coefficients_small_mod_p (special_nodes_set (ι := ι) (φ := φ) (s := s) κ)) (degree_2 p (coefficients_small_mod_p (false_side_finset κ)) a) := by
  have h := evaluation_mono (K := probabilistic_independence_bounds.positive_valuation_set p) (dep := constant_degree_fn κ n) (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.positive_valuation_set p) fun w : tree_node_tree_pullback_submodule (node_weight_hilbert_nullstellensatz_core ι κ φ n s) =>
      -(indicator_nonneg_real p n (special_nodes_set (ι := ι) (φ := φ) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact valuation_weight_filtration.constant_in_flag_zero _ c)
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
    (i : Fin s) (g : ι → Fin (majorant_bound_xkt ι n s k + 1)) (a : spanning_communicator_condition (constant_degree_fn κ n)) :
    transpose_2 (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (int_to_witt_vector p (probabilistic_independence_bounds.positive_valuation_set p) (x_var_high (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
                 (ev (probabilistic_independence_bounds.positive_valuation_set p) (constant_degree_fn κ n) (eval_adjusted_poly (n := n) φ s p ρ) (monomial a 1)) ∈
      weight_ge_submodule_graded_ideal_witt_constructions_2 p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (coefficients_small_mod_p (prefix_filter_set (ι := ι) (φ := φ) κ i)) (degree_2 p (coefficients_small_mod_p (true_side_finset κ)) a) := by
  have h := evaluation_mono (K := probabilistic_independence_bounds.positive_valuation_set p) (dep := constant_degree_fn κ n) (weighted_ideal_valuation (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) n (prefix_filter_set (ι := ι) (φ := φ) κ i)
      (int_to_witt_vector p (probabilistic_independence_bounds.positive_valuation_set p) (x_var_high (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))))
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
    {q : forall_D_t_T_o_m_x_R p dep (probabilistic_independence_bounds.positive_valuation_set p) N} (h₀ : q ∈ submodule_from_lattice p dep N y x₀) (h : ∀ x ∈ l, q ∈ submodule_from_lattice p dep N y x) :
    q ∈ submodule_from_lattice p dep N y (boolean_formula.supList x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ submodule_from_lattice p dep N y x ⊓ submodule_from_lattice p dep N y (boolean_formula.supList x₀ l)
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

end weight_filtration_monomial

open weight_filtration_monomial in
theorem monomial_case_bound_proved : monomial_case_bound := by
  intro h_intro_elem ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ _ _ hcong i B A derivative_extension_analytic hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (structure_equiv_lift ι κ φ s)) l, 0 ≤ coefficients_small_mod_p T l := fun T l => by unfold coefficients_small_mod_p; split_ifs <;> norm_num
  have infimum_related_value : ∀ v l, x_var_high (s := s) (k := k) n z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ node_weight_hilbert_nullstellensatz_core ι κ φ n s l] := fun v l =>
    ((hcong v l).symm).of_dvd (pow_dvd_pow _ (index_bound_by_n hn l))
  rw [← eval_monomial_substitution_identity p ρ B, split_algebra_map_by_predicate _ _ A (fun a => base_scale_factor k s * N < degree_2 p (coefficients_small_mod_p (false_side_finset κ)) a)]
  set G := ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : κ => n) (mean_width κ n p) (monomial B 1) with hG
  set σ := ev (probabilistic_independence_bounds.positive_valuation_set p) (constant_degree_fn κ n) (eval_adjusted_poly (n := n) φ s p ρ) with hσ
  have total_coeff_degree : ∀ a ∈ G.support, degree_2 p (coefficients_small_mod_p (Finset.univ : Finset (Bool × κ))) a = degree_2 p 1 B := fun a ha => by
    have e1 : degree_2 p (1 : κ → ℝ) B = degree_2 p (coefficients_small_mod_p (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [coefficients_small_mod_p]
    rw [e1, finsupp_weight_formula_weight_filtration_monomial (p := p) (dep := constant_degree_fn κ n) (n := n) (fun _ => le_rfl) _ a,
      finsupp_weight_formula_weight_filtration_monomial (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, weight_preservation p B a ha]
  have product_in_graded_ideal : ∀ S : Finset (spanning_communicator_condition (constant_degree_fn κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ forall_D_t_T_o_m_x_R p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := eval_monomial_degree_bound_weight_filtration_monomial (φ := φ) (s := s) p hn hk ρ hρ a
      rw [total_coeff_degree a (hS ha)] at h1
      have h2 := mem_set_mul_add_grade (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_open_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => base_scale_factor k s * N < degree_2 p (coefficients_small_mod_p (false_side_finset κ)) a), G.coeff a • σ (monomial a 1) * A ∈
      comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (int_to_witt_vector p (probabilistic_independence_bounds.positive_valuation_set p) (y' (.inl ())))
        (coefficients_small_mod_p (special_nodes_set (ι := ι) (φ := φ) (s := s) κ)) (base_scale_factor k s * N) := by
    refine h_intro_elem p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (x_var_high (s := s) (k := k) n z ρ u (.inl ())) (y' (.inl ())) _ _ (base_scale_factor k s * N)
      (fun l _ => infimum_related_value _ l) subset_rfl ?_
    have h0 : int_to_witt_vector p (probabilistic_independence_bounds.positive_valuation_set p) (x_var_high (s := s) (k := k) n z ρ u (.inl ())) = 0 :=
      funext fun l => by simp [int_to_witt_vector, x_var_high]
    rw [h0, weighted_ideal_at_zero]
    refine Submodule.sum_mem _ fun a ha => ?_
    have main_implication_one_holds_number_theoretic_transfer := (Finset.mem_filter.1 ha).2
    have h1 := eval_monomial_membership (φ := φ) (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weight_gt_submodule p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p)
        (coefficients_small_mod_p (special_nodes_set (ι := ι) (φ := φ) (s := s) κ)) (base_scale_factor k s * N) :=
      mem_open_superlevel_iff.2 fun b hb => main_implication_one_holds_number_theoretic_transfer.trans_le (mem_closed_superlevel_iff.1 h1 b hb)
    have h3 := mem_set4_mul_add_grade h2 (mem_closed_superlevel_iff.2 fun b _ => weighted_sum_nonneg_graded_ideal_witt_constructions (hω _) b : A ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_intro_var_33 : ∀ g : ι → Fin (majorant_bound_xkt ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ base_scale_factor k s * N < degree_2 p (coefficients_small_mod_p (false_side_finset κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p) (int_to_witt_vector p (probabilistic_independence_bounds.positive_valuation_set p) (y' (.inr (.inr (i, g)))))
          (coefficients_small_mod_p (prefix_filter_set (ι := ι) (φ := φ) κ i)) (2 * base_scale_factor k s * N) := by
    intro g
    refine h_intro_elem p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (x_var_high (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) (y' (.inr (.inr (i, g)))) _ _
      (2 * base_scale_factor k s * N) (fun l _ => infimum_related_value _ l) subset_rfl ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := Finset.mem_filter.1 ha
    have hsplit : degree_2 p (coefficients_small_mod_p (Finset.univ : Finset (Bool × κ))) a =
        degree_2 p (coefficients_small_mod_p (false_side_finset κ)) a + degree_2 p (coefficients_small_mod_p (true_side_finset κ)) a := by
      rw [← additive_weight_filtration_monomial]; congr 1; funext quarter_min
      rcases quarter_min with ⟨b, c⟩; cases b <;> simp [coefficients_small_mod_p, false_side_finset, true_side_finset]
    have hE : 2 * base_scale_factor k s * N < degree_2 p (coefficients_small_mod_p (true_side_finset κ)) a := by
      have := total_coeff_degree a imaginary_part_inequality; push_neg at main_implication_one_holds_number_theoretic_transfer; linarith
    have h1 := eval_monomial_indexed_membership (p := p) (φ := φ) (s := s) hn z ρ u i g a
    have h2 : σ (monomial a 1) ∈ comap_submodule_graded_ideal_witt_constructions (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (probabilistic_independence_bounds.positive_valuation_set p)
        (int_to_witt_vector p (probabilistic_independence_bounds.positive_valuation_set p) (x_var_high (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (coefficients_small_mod_p (prefix_filter_set (ι := ι) (φ := φ) κ i)) (2 * base_scale_factor k s * N) :=
      Submodule.mem_comap.2 (mem_open_superlevel_iff.2 fun b hb => hE.trans_le (mem_closed_superlevel_iff.1 h1 b hb))
    have h3 := weighted_ideal_mul_right (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold mem_support_pair
  refine ⟨add_mem (product_in_graded_ideal _ (Finset.filter_subset _ _)) (product_in_graded_ideal _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (atom_collection κ n i) ⊔ submodule_from_lattice p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N y' (scaled_zeta_value κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, product_in_graded_ideal _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, product_in_graded_ideal _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold atom_collection
  refine list_fold_membership p _ N y' _ _ (h_intro_var_33 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_intro_var_33 g

end bounded_height_framework.hilbert_nullstellensatz_core
