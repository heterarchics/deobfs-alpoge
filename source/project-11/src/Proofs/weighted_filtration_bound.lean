import Proofs.lattice_interpolation_height
import Proofs.witt_filtration_frobenius
import Proofs.recursive_bound_estimates

section

noncomputable section
namespace multivariate_polynomial_homogeneous.tower_double_exp_bound
open scoped BigOperators
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)

private theorem finsupp_weight_neg_int_cast {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← valuation_weight_filtration.weight_as_integer_sum]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

private theorem finsupp_weight_scalar_mul_recursive_bound_estimates {σ : Type} (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← valuation_weight_filtration.weight_as_integer_sum]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem neg_weighted_valuation_zero {σ K : Type} [CommRing K] (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => -(w v : ℤ)).F 0 :=
  valuation_weight_filtration.weight_filtration_mem_iff.2 fun a _ => by rw [finsupp_weight_neg_int_cast]; exact neg_nonpos.2 (Int.natCast_nonneg _)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem weighted_sum_additive_in_weights (ω₁ ω₂ : ι → ℝ) (a : grid_index_type dep) :
    field_extension_degree p (fun l => ω₁ l + ω₂ l) a = field_extension_degree p ω₁ a + field_extension_degree p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [field_extension_degree]
  | add a b ha hb => rw [weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, ha, hb]; ring
  | single v c => simp only [field_extension_degree, Finsupp.weight_single, nsmul_eq_mul]; ring

omit [Fact p.Prime] in
private theorem eval_monomial_in_filter {S : Type} [CommRing S] [Algebra K S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : tree_node_tree_pullback_submodule dep → ℤ) (z : witt_vector_family p ι S)
    (hz : ∀ v : tree_node_tree_pullback_submodule dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : grid_index_type dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.aeval_in_filtered_ring_exact_weight Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

variable [DecidableEq ι] {n : ℕ}

theorem singleton_weight_formula_recursive_bound_estimates (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : grid_index_type dep) :
    field_extension_degree p (indicator_function_graded_ideal_witt_constructions T) a = Finsupp.weight (weight_exponent_function p n T) a * ((p : ℝ) / (p : ℝ) ^ n) := by
  have hp : (p : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [mul_div_assoc', weight_finsupp_identity hn T a, mul_div_cancel_right₀ _ hp]

private theorem negative_weight_to_scaled_filtration_membership (hn : ∀ l, dep l ≤ n) (T : Finset ι) {x : ℕ} {P : computable_with_exp_bound K dep}
    (h : P ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v => -(weight_exponent_function p n T v : ℤ)).F (-(x : ℤ))) :
    P ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K (indicator_function_graded_ideal_witt_constructions T) (x * ((p : ℝ) / (p : ℝ) ^ n)) :=
  mem_closed_superlevel_iff.2 fun b hb => by
    have hb' := valuation_weight_filtration.weight_filtration_mem_iff.1 h b hb
    rw [finsupp_weight_neg_int_cast, neg_le_neg_iff] at hb'
    rw [singleton_weight_formula_recursive_bound_estimates hn]
    gcongr
    exact_mod_cast hb'

end degrees

section lift_poly_to_extended_vars
variable (p : ℕ) [Fact p.Prime] {τ : Type} {dep : τ → ℕ} {n : ℕ}

private theorem generator_coeff_at_j (l : τ) {j : ℕ} (hj : j < dep l) :
    (teichm_ller_lift p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff j = X (⟨(l, j), hj⟩ : tree_node_tree_pullback_submodule dep) := by
  simp [teichm_ller_lift, hj]
  rfl

private theorem generator_coeff_above_degree_is_zero (l : τ) {j : ℕ} (hj : dep l ≤ j) :
    (teichm_ller_lift p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l).coeff j = 0 := by
  simp [teichm_ller_lift, not_lt.2 hj]

variable [DecidableEq τ]

private theorem filtration_y_F_is_monotone (T : Finset τ) (y : witt_vector_family p τ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    Monotone (twisted_ideal_by_witt_vector dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (valuation_weight_filtration.weight_filtration_monotone _ h (AddSubgroup.mem_comap.1 hP))

private theorem poly_in_zeroth_filtration (T : Finset τ) (y : witt_vector_family p τ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep) : P ∈ (twisted_ideal_by_witt_vector dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (neg_weighted_valuation_zero _ _)

variable [Fintype τ]

private theorem aux_coeff_membership_pos_one (l : τ) (hl : dep l = n) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Finset.univ) 1 m (teichm_ller_lift p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) := by
  simpa [hl] using graded_ideal_coefficient_property (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := dep) (n := n) .univ l m

private theorem negative_teck_in_ideal (l : τ) (hl : dep l = n) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun v : tree_node_tree_pullback_submodule dep => -(weight_exponent_function p n Finset.univ v : ℤ)) (-1) m
      (teichm_ller_lift p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [generator_coeff_at_j p l hj, show -1 * (p : ℤ) ^ j = -(weight_exponent_function p n .univ ⟨(l, j), hj⟩ : ℤ) by
      simp [weight_exponent_function, hl]]
    exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration _ _
  · rw [generator_coeff_above_degree_is_zero p l (not_lt.1 hj)]; exact zero_mem _

end lift_poly_to_extended_vars

section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ}
  (p : ℕ) [Fact p.Prime]

variable (κ n) in
def constant_degree_function_recursive_bound_estimates : Bool × κ → ℕ := fun _ => n

variable (κ) in
def false_bool_finite_set : Finset (Bool × κ) := Finset.univ.filter fun span_2 => span_2.1 = false

variable (κ) in
def true_bool_finite_set : Finset (Bool × κ) := Finset.univ.filter fun span_2 => span_2.1 = true

variable (φ n s) in
def extended_polynomial_map (ρ : κ → MvPolynomial ι ℤ) :
    witt_vector_family p (Bool × κ) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (color_assignment ι κ φ n s)) := fun span_2 =>
  if span_2.1 then aeval (fun m => teichm_ller_lift p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl m)) (ρ span_2.2) -
      teichm_ller_lift p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inl span_2.2))
  else teichm_ller_lift p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inl span_2.2))

private theorem coeff_in_negated_ideal (ρ : κ → MvPolynomial ι ℤ)
    (v : tree_node_tree_pullback_submodule (constant_degree_function_recursive_bound_estimates κ n)) :
    (extended_polynomial_map φ n s p ρ v.1.1).coeff v.1.2 ∈
      (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun w : tree_node_tree_pullback_submodule (color_assignment ι κ φ n s) =>
        -(weight_exponent_function p n (special_elements_subset (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F
        (-(weight_exponent_function p n (false_bool_finite_set κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · have hj' : j < color_assignment ι κ φ n s (.inr (.inl c)) := hj
    have hw : (weight_exponent_function p n (false_bool_finite_set κ) ⟨((false, c), j), hj⟩ : ℤ) =
        weight_exponent_function p n (special_elements_subset (ι := ι) (φ := φ) (s := s) κ) ⟨(.inr (.inl c), j), hj'⟩ := by
      have h1 : (false, c) ∈ false_bool_finite_set κ := by simp [false_bool_finite_set]
      have h2 : (.inr (.inl c) : entropy_method_data ι κ φ s) ∈ special_elements_subset κ := by simp [special_elements_subset]
      simp only [weight_exponent_function, h1, h2, ↓reduceIte]
      rfl
    rw [hw, show (extended_polynomial_map φ n s p ρ (false, c)).coeff j = X ⟨(.inr (.inl c), j), hj'⟩ from
      generator_coeff_at_j p _ hj']
    exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration _ _
  · rw [show (weight_exponent_function p n (false_bool_finite_set κ) ⟨((true, c), j), hj⟩ : ℤ) = 0 by simp [weight_exponent_function, false_bool_finite_set]]
    exact neg_weighted_valuation_zero _ _

private theorem coeff_in_ideal_for_true_vars (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (bound_index ι n s k + 1)) (v : tree_node_tree_pullback_submodule (constant_degree_function_recursive_bound_estimates κ n)) :
    (extended_polynomial_map φ n s p ρ v.1.1).coeff v.1.2 ∈
      (twisted_ideal_by_witt_vector (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (filtered_prefix_subset κ i)
        (int_to_witt_vector p _ (eval_sum_type_case (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(weight_exponent_function p n (true_bool_finite_set κ) v : ℤ)) := by
  let y := int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (eval_sum_type_case (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · rw [show (weight_exponent_function p n (true_bool_finite_set κ) ⟨((false, c), j), hj⟩ : ℤ) = 0 by simp [weight_exponent_function, true_bool_finite_set]]
    exact poly_in_zeroth_filtration p _ _ _
  let cayley_transform_cayley_transform_exponential := witt_vector_family.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (color_assignment ι κ φ n s)) y
  have hU : ∀ l ∈ filtered_prefix_subset κ i, color_assignment ι κ φ n s l = n →
      valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (filtered_prefix_subset κ i) y) (-1) (n - 1)
        (teichm_ller_lift p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l - cayley_transform_cayley_transform_exponential l) := fun l hl hd => by
    exact (coeff_neg_pow_eval (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := color_assignment ι κ φ n s) (n := n)
      (filtered_prefix_subset κ i) y l (m := n - 1) (by rw [hd]; omega)).approx_eq_gamma (by simp [hl, hd])
  have h_smul_eq : ∀ l, cayley_transform_cayley_transform_exponential l = ((eval_sum_type_case (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) :
      WittVector p _) := fun l => map_intCast (WittVector.map _) _
  have h_teichmuller_mem : aeval (fun m => cayley_transform_cayley_transform_exponential (.inl m)) (ρ c) = cayley_transform_cayley_transform_exponential (.inr (.inl c)) := by
    rw [show (fun m => cayley_transform_cayley_transform_exponential (.inl m)) = int_to_witt_vector p _ fun m =>
      eval_sum_type_case (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m) from
      funext fun m => h_smul_eq (.inl m), frobenius_twist_weight_rename.aeval_of_integer_embedding, h_smul_eq]
    rfl
  have hsub := frobenius_twist_weight_rename.filtration_aeval_difference (filtration_y_F_is_monotone p (filtered_prefix_subset κ i) y)
    (by norm_num : (-1 : ℤ) ≤ 0) (c := fun m => cayley_transform_cayley_transform_exponential (.inl m))
    (u := fun m => teichm_ller_lift p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl m))
    (fun m => by rw [h_smul_eq]; exact frobenius_twist_weight_rename.frobenius_zero_level _)
    (fun m => hU (.inl m) (by simp [filtered_prefix_subset]) rfl) (ρ c)
  have he : extended_polynomial_map φ n s p ρ (true, c) = (aeval (fun m => teichm_ller_lift p (color_assignment ι κ φ n s)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl m)) (ρ c) - aeval (fun m => cayley_transform_cayley_transform_exponential (.inl m)) (ρ c)) +
      -(teichm_ller_lift p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr (.inl c)) - cayley_transform_cayley_transform_exponential (.inr (.inl c))) := by
    rw [h_teichmuller_mem]; simp only [extended_polynomial_map, ↓reduceIte]; ring
  rw [show -(weight_exponent_function p n (true_bool_finite_set κ) ⟨((true, c), j), hj⟩ : ℤ) = -1 * (p : ℤ) ^ j by
    simp [weight_exponent_function, true_bool_finite_set, constant_degree_function_recursive_bound_estimates], he]
  exact (hsub.add (hU _ (by simp [filtered_prefix_subset]) rfl).tag_negate) j (by have : j < n := hj; omega)

variable (κ n) in
def combined_variable_sum : witt_vector_family p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_function_recursive_bound_estimates κ n)) := fun c =>
  teichm_ller_lift p (constant_degree_function_recursive_bound_estimates κ n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (false, c) +
    teichm_ller_lift p (constant_degree_function_recursive_bound_estimates κ n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (true, c)

theorem weight_preservation_under_combined_vars (B : grid_index_type (fun _ : κ => n)) (a : grid_index_type (constant_degree_function_recursive_bound_estimates κ n))
    (ha : a ∈ (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (combined_variable_sum κ n p) (monomial B 1)).support) :
    Finsupp.weight (weight_exponent_function p n (.univ : Finset (Bool × κ))) a =
      Finsupp.weight (weight_exponent_function p n (.univ : Finset κ)) B := by
  apply le_antisymm
  · have h := eval_monomial_in_filter (graded_ideal_generator p (constant_degree_function_recursive_bound_estimates κ n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n .univ)
      (valuation_weight_filtration.constant_in_weight_filtration_zero _) (fun v => (weight_exponent_function p n .univ v : ℤ)) (combined_variable_sum κ n p) (fun v => by
        rw [show (weight_exponent_function p n .univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 by simp [weight_exponent_function]]
        exact ((aux_coeff_membership_pos_one p (dep := constant_degree_function_recursive_bound_estimates κ n) (false, v.1.1) rfl v.1.2).add
          (aux_coeff_membership_pos_one p (dep := constant_degree_function_recursive_bound_estimates κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
    rw [valuation_weight_filtration.weight_as_integer_sum, valuation_weight_filtration.weight_as_integer_sum] at h2
    exact_mod_cast h2
  · have h := eval_monomial_in_filter
      (valuation_weight_filtration.weight_filtration_valuation_weight_filtration (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun v : tree_node_tree_pullback_submodule (constant_degree_function_recursive_bound_estimates κ n) => -(weight_exponent_function p n .univ v : ℤ))
      (valuation_weight_filtration.constant_in_weight_filtration_zero _) (fun v => -(weight_exponent_function p n .univ v : ℤ)) (combined_variable_sum κ n p) (fun v => by
        rw [show -(weight_exponent_function p n .univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 by simp [weight_exponent_function]]
        exact ((negative_teck_in_ideal p (dep := constant_degree_function_recursive_bound_estimates κ n) (false, v.1.1) rfl v.1.2).add
          (negative_teck_in_ideal p (dep := constant_degree_function_recursive_bound_estimates κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
    rw [finsupp_weight_neg_int_cast, finsupp_weight_neg_int_cast, neg_le_neg_iff] at h2
    exact_mod_cast h2

omit [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] in
theorem evaluation_composition_identity_recursive_bound_estimates (ρ : κ → MvPolynomial ι ℤ) (B : grid_index_type (fun _ : κ => n)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_function_recursive_bound_estimates κ n) (extended_polynomial_map φ n s p ρ)
        (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (combined_variable_sum κ n p) (monomial B 1)) =
      algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n)
        (fun c => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_function_recursive_bound_estimates κ n) →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (color_assignment ι κ φ n s) :=
    (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_function_recursive_bound_estimates κ n) (extended_polynomial_map φ n s p ρ)).toRingHom
  let ε : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (color_assignment ι κ φ n s) :=
    (algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n).toRingHom
  have hε : ∀ m, WittVector.map ε (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m) =
      teichm_ller_lift p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    by_cases hjm : j < n
    · rw [WittVector.map_coeff, generator_coeff_at_j p (dep := fun _ : ι => n) m hjm,
        generator_coeff_at_j p (dep := color_assignment ι κ φ n s) (.inl m) hjm]
      exact rename_X _ _
    · simp [teichm_ller_lift, hjm, ε, algebra_equiv_rename_constant_color, color_assignment]
  have pred_trace : WittVector.truncate n (WittVector.map σ (combined_variable_sum κ n p c)) =
      WittVector.truncate n
        (WittVector.map ε (aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ c))) := by
    have hb : ∀ b : Bool, WittVector.truncate n
        (WittVector.map σ (teichm_ller_lift p (constant_degree_function_recursive_bound_estimates κ n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (b, c))) =
        WittVector.truncate n (extended_polynomial_map φ n s p ρ (b, c)) := fun b =>
      truncate_map_ev_teichmuller (dep := constant_degree_function_recursive_bound_estimates κ n) (extended_polynomial_map φ n s p ρ) (b, c)
    rw [frobenius_twist_weight_rename.ring_hom_commutes_with_aeval_bounds_group, funext hε, combined_variable_sum, map_add, map_add, hb, hb, ← map_add]
    congr 1
    simp [extended_polynomial_map]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) pred_trace
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
    WittVector.map_coeff] at h

theorem degree_bound_evaluation (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k)
    (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : grid_index_type (constant_degree_function_recursive_bound_estimates κ n)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_function_recursive_bound_estimates κ n) (extended_polynomial_map φ n s p ρ) (monomial a 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (indicator_function_graded_ideal_witt_constructions .univ) (k * field_extension_degree p (indicator_function_graded_ideal_witt_constructions .univ) a) := by
  have hm : Monotone (graded_ideal_generator p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n .univ).F :=
    valuation_weight_filtration.weight_filtration_monotone _
  have hw : ∀ l : entropy_method_data ι κ φ s, color_assignment ι κ φ n s l = n → ∀ m, valuation_weight_filtration.coeff_in_filter_scaled
      (graded_ideal_generator p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n .univ) 1 m (teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) l) :=
    fun l hl m => aux_coeff_membership_pos_one p l hl m
  have hsplit : ∀ span_2 m, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n .univ) k m
      (extended_polynomial_map φ n s p ρ span_2) := fun ⟨b, c⟩ m => by
    have hy := (hw (.inr (.inl c)) rfl m).mono hm (by exact_mod_cast hk : (1 : ℤ) ≤ k)
    cases b
    · exact hy
    · have hr := frobenius_twist_weight_rename.filtration_aeval_bound hm zero_le_one (fun l => hw (.inl l) rfl m) (hρ c)
      change valuation_weight_filtration.coeff_in_filter_scaled _ _ _ (_ - _)
      rw [sub_eq_add_neg]
      exact (hr.approx_eq_gamma (by ring)).add hy.tag_negate
  have h := eval_monomial_in_filter (graded_ideal_generator p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n .univ)
    (valuation_weight_filtration.constant_in_weight_filtration_zero _)
    (fun v => (k : ℤ) * (weight_exponent_function p n .univ v : ℤ)) (extended_polynomial_map φ n s p ρ) (fun v => by
      rw [show (k : ℤ) * (weight_exponent_function p n .univ v : ℤ) = k * (p : ℤ) ^ v.1.2 by simp [weight_exponent_function, constant_degree_function_recursive_bound_estimates]]
      exact hsplit v.1.1 v.1.2 v.1.2 le_rfl) a
  rw [finsupp_weight_scalar_mul_recursive_bound_estimates] at h
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  have h2 := valuation_weight_filtration.weight_filtration_mem_iff.1 h b hb
  rw [valuation_weight_filtration.weight_as_integer_sum] at h2
  rw [singleton_weight_formula_recursive_bound_estimates (color_assignment_bounded_by_n hn), singleton_weight_formula_recursive_bound_estimates (dep := constant_degree_function_recursive_bound_estimates κ n) (fun _ => le_rfl),
    ← mul_assoc]
  gcongr
  exact_mod_cast h2

theorem evaluation_in_ideal_unscaled (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ)
    (a : grid_index_type (constant_degree_function_recursive_bound_estimates κ n)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_function_recursive_bound_estimates κ n) (extended_polynomial_map φ n s p ρ) (monomial a 1) ∈
      weight_ge_submodule_graded_ideal_witt_constructions_2 p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (indicator_function_graded_ideal_witt_constructions (special_elements_subset κ))
        (field_extension_degree p (indicator_function_graded_ideal_witt_constructions (false_bool_finite_set κ)) a) := by
  have h := eval_monomial_in_filter (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _
    (valuation_weight_filtration.constant_in_weight_filtration_zero _)
    _ (extended_polynomial_map φ n s p ρ) (coeff_in_negated_ideal p ρ) a
  rw [finsupp_weight_neg_int_cast] at h
  rw [singleton_weight_formula_recursive_bound_estimates (dep := constant_degree_function_recursive_bound_estimates κ n) (fun _ => le_rfl)]
  exact negative_weight_to_scaled_filtration_membership (color_assignment_bounded_by_n hn) _ h

theorem evaluation_in_ideal_for_true_vars (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (bound_index ι n s k + 1)) (a : grid_index_type (constant_degree_function_recursive_bound_estimates κ n)) :
    alg_ev_map (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
                (int_to_witt_vector p _ (eval_sum_type_case (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
                (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_function_recursive_bound_estimates κ n) (extended_polynomial_map φ n s p ρ) (monomial a 1)) ∈
      weight_ge_submodule_graded_ideal_witt_constructions_2 p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (indicator_function_graded_ideal_witt_constructions (filtered_prefix_subset κ i))
        (field_extension_degree p (indicator_function_graded_ideal_witt_constructions (true_bool_finite_set κ)) a) := by
  have h := eval_monomial_in_filter (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun _ => poly_in_zeroth_filtration p _ _ _) _
    (extended_polynomial_map φ n s p ρ)
    (coeff_in_ideal_for_true_vars p hn z ρ u i g) a
  rw [finsupp_weight_neg_int_cast] at h
  rw [singleton_weight_formula_recursive_bound_estimates (dep := constant_degree_function_recursive_bound_estimates κ n) (fun _ => le_rfl)]
  exact negative_weight_to_scaled_filtration_membership (color_assignment_bounded_by_n hn) _ (AddSubgroup.mem_comap.1 h)

end split

private theorem solution_set_closed_under_list_update (p : ℕ) [Fact p.Prime] {τ V : Type} [DecidableEq τ]
    (dep : τ → ℕ) (N : ℝ) (y : V → τ → ℤ) (x₀ : boolean_formula (bounded_height_framework.move_type τ V)) (l : List (boolean_formula (bounded_height_framework.move_type τ
        V)))
    {q : filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N} (h₀ : q ∈ bounded_height_framework.hilbert_nullstellensatz_core.submodule_from_lattice p dep N y x₀)
    (h : ∀ x ∈ l, q ∈ bounded_height_framework.hilbert_nullstellensatz_core.submodule_from_lattice p dep N y x) :
    q ∈ bounded_height_framework.hilbert_nullstellensatz_core.submodule_from_lattice p dep N y (boolean_formula.supList x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    change q ∈ bounded_height_framework.hilbert_nullstellensatz_core.submodule_from_lattice p dep N y x ⊓ bounded_height_framework.hilbert_nullstellensatz_core.submodule_from_lattice p dep N y (boolean_formula.supList x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (.tail _ hx')⟩

theorem split_sum_by_predicate {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (σ : MvPolynomial τ K →ₐ[K] S) (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop)
    [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem auxiliary_approximation_bound_holds : main_step_monomial_case := by
  intro hmono ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A derivative_extension_analytic hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (entropy_method_data ι κ φ s)) l, 0 ≤ indicator_function_graded_ideal_witt_constructions T l := fun T l => by
    unfold indicator_function_graded_ideal_witt_constructions; split_ifs <;> norm_num
  have infimum_related_value : ∀ v l, eval_sum_type_case (s := s) (k := k) n z ρ u v l ≡ y' v l
      [ZMOD (p : ℤ) ^ color_assignment ι κ φ n s l] := fun v l =>
    (hcong v l).symm.of_dvd (pow_dvd_pow _ (color_assignment_bounded_by_n hn l))
  rw [← evaluation_composition_identity_recursive_bound_estimates p ρ B,
    split_sum_by_predicate _ _ A (fun a => base_weight k s * N < field_extension_degree p (indicator_function_graded_ideal_witt_constructions (false_bool_finite_set κ)) a)]
  set G := ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) (combined_variable_sum κ n p) (monomial B 1)
  set σ := ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_degree_function_recursive_bound_estimates κ n) (extended_polynomial_map φ n s p ρ)
  have total_coeff_degree : ∀ a ∈ G.support, field_extension_degree p (indicator_function_graded_ideal_witt_constructions .univ) a = field_extension_degree p 1 B := fun a ha => by
    rw [show (1 : κ → ℝ) = indicator_function_graded_ideal_witt_constructions .univ from funext fun l => by simp [indicator_function_graded_ideal_witt_constructions],
      singleton_weight_formula_recursive_bound_estimates (dep := constant_degree_function_recursive_bound_estimates κ n) (fun _ => le_rfl),
      singleton_weight_formula_recursive_bound_estimates (dep := fun _ : κ => n) (fun _ => le_rfl),
      weight_preservation_under_combined_vars p B a ha]
  have product_in_graded_ideal_2 : ∀ S ⊆ G.support, ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈
      filtration_submodule_graded_ideal_witt_constructions p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N := fun S hS =>
    Submodule.sum_mem _ fun a ha => by
      have h1 := degree_bound_evaluation (φ := φ) (s := s) p hn hk ρ hρ a
      rw [total_coeff_degree a (hS ha), show (indicator_function_graded_ideal_witt_constructions .univ : entropy_method_data ι κ φ s → ℝ) = 1 from
        funext fun l => by simp [indicator_function_graded_ideal_witt_constructions]] at h1
      have h2 := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_open_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => base_weight k s * N < field_extension_degree p (indicator_function_graded_ideal_witt_constructions (false_bool_finite_set κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        comap_submodule_graded_ideal_witt_constructions (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p _ (y' (.inl ())))
          (indicator_function_graded_ideal_witt_constructions (special_elements_subset κ)) (base_weight k s * N) := by
    refine hmono p _ (eval_sum_type_case (s := s) (k := k) n z ρ u (.inl ())) _ _ _ _
      (fun l _ => infimum_related_value _ l) subset_rfl ?_
    rw [show int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (eval_sum_type_case (s := s) (k := k) n z ρ u (.inl ())) = 0 from
      funext fun l => by simp [int_to_witt_vector, eval_sum_type_case], ideal_at_zero_equals_base]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 : σ (monomial a 1) ∈ weight_gt_submodule p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (indicator_function_graded_ideal_witt_constructions (special_elements_subset κ)) (base_weight k s * N) :=
      mem_open_superlevel_iff.2 fun b hb => (Finset.mem_filter.1 ha).2.trans_le
        (mem_closed_superlevel_iff.1 (evaluation_in_ideal_unscaled (φ := φ) (s := s) p hn ρ a) b hb)
    have h2 := mul_mem_valuation_set_mixed_graded_ideal_witt_constructions_3 h1 (mem_closed_superlevel_iff.2 fun b _ => finsupp_nonneg_degree_nonneg (hω _) b : A ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ _ _ 0)
    rw [add_zero] at h2
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h2
  have h_intro_var_11 : ∀ g : ι → Fin (bound_index ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ base_weight k s * N < field_extension_degree p (indicator_function_graded_ideal_witt_constructions (false_bool_finite_set κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        comap_submodule_graded_ideal_witt_constructions (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p _ (y' (.inr (.inr (i, g)))))
          (indicator_function_graded_ideal_witt_constructions (filtered_prefix_subset κ i)) (2 * base_weight k s * N) := fun g => by
    refine hmono p _ (eval_sum_type_case (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) _ _ _ _
      (fun l _ => infimum_related_value _ l) subset_rfl (Submodule.sum_mem _ fun a ha => ?_)
    obtain ⟨imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer⟩ := Finset.mem_filter.1 ha
    have hsplit : field_extension_degree p (indicator_function_graded_ideal_witt_constructions .univ) a =
        field_extension_degree p (indicator_function_graded_ideal_witt_constructions (false_bool_finite_set κ)) a + field_extension_degree p (indicator_function_graded_ideal_witt_constructions (true_bool_finite_set κ)) a := by
      rw [← weighted_sum_additive_in_weights]; congr 1; funext ⟨b, c⟩
      cases b <;> simp [indicator_function_graded_ideal_witt_constructions, false_bool_finite_set, true_bool_finite_set]
    have hE : 2 * base_weight k s * N < field_extension_degree p (indicator_function_graded_ideal_witt_constructions (true_bool_finite_set κ)) a := by
      have := total_coeff_degree a imaginary_part_inequality; have := not_lt.1 main_implication_one_holds_number_theoretic_transfer; linarith
    have h1 : σ (monomial a 1) ∈ comap_submodule_graded_ideal_witt_constructions (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (int_to_witt_vector p _ (eval_sum_type_case (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (indicator_function_graded_ideal_witt_constructions (filtered_prefix_subset κ i)) (2 * base_weight k s * N) :=
      Submodule.mem_comap.2 (mem_open_superlevel_iff.2 fun b hb =>
        hE.trans_le (mem_closed_superlevel_iff.1 (evaluation_in_ideal_for_true_vars p hn z ρ u i g a) b hb))
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (ideal_closed_under_multiplication_graded_ideal_witt_constructions (hω _) h1 A)
  refine ⟨add_mem (product_in_graded_ideal_2 _ (Finset.filter_subset _ _)) (product_in_graded_ideal_2 _ (Finset.filter_subset _ _)), ?_⟩
  change _ ∈ bounded_height_framework.hilbert_nullstellensatz_core.submodule_from_lattice p (color_assignment ι κ φ n s) N y' (base_precondition_recursive_bound_estimates κ n i) ⊔
    bounded_height_framework.hilbert_nullstellensatz_core.submodule_from_lattice p (color_assignment ι κ φ n s) N y' (base_hyperedge κ n)
  refine Submodule.mem_sup.2
    ⟨⟨_, product_in_graded_ideal_2 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, product_in_graded_ideal_2 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  refine solution_set_closed_under_list_update p _ N y' _ _ (h_intro_var_11 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_intro_var_11 g

end multivariate_polynomial_homogeneous.tower_double_exp_bound
