import Proofs.geometric_weight_estimates

section

noncomputable section
namespace multivariate_polynomial_homogeneous.tower_double_exp_bound
open scoped NNReal BigOperators
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

def monotonicity_of_height_under_congruence : Prop :=
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y) (indicator_function_graded_ideal_witt_constructions T) θ ≤
    comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y') (indicator_function_graded_ideal_witt_constructions T') θ

def frobenius_twist_weight_rename : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], bounded_height_framework.hilbert_nullstellensatz_core.scaled_recursive_bound d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
        (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : computable_with_exp_bound K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈
          weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ bounded_height_framework.hilbert_nullstellensatz_core.scaled_recursive_bound d n M) →
        Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval ω (Ξ l)) (indicator_function_graded_ideal_witt_constructions T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ comap_submodule_graded_ideal_witt_constructions dep K (int_to_witt_vector p K fun l => eval z (Ξ l)) (indicator_function_graded_ideal_witt_constructions T) θ'

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
def pointwise_congruence_mod_p_n (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop :=
    ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def submodule_intersection_construction_recursive_bound_estimates (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : witt_vector_family p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) (j : ℕ) :
        Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n) :=
  weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ bounded_height_framework.evaluation_submodule_bounded_height_framework p _ n k r ⊔ bounded_height_framework.null p _ n k r τ γ U j) * weight_le_submodule_graded_ideal_witt_constructions_2 p
        _ _ 1 k

end

def logarithmic_height_bound_recursive_bound_estimates : Prop :=
    ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → bounded_height_framework.height_bound_algebraic_independence k Q J F →
  bounded_height_framework.negation_vector (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime]
    (N : ℝ)
def existence_of_lattice_element (y : number_field_height ι s (bound_index ι n s k) → entropy_method_data ι κ φ s → ℤ)
    (w : boolean_formula (bounded_height_framework.move_type (entropy_method_data ι κ φ s) (number_field_height ι s (bound_index ι n s k))))
    (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (color_assignment ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ filtration_submodule_graded_ideal_witt_constructions p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N,
      (⟨Q, h⟩ : filtration_submodule_graded_ideal_witt_constructions p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) ∈ bounded_height_framework.hilbert_nullstellensatz_core.submodule_from_lattice p _ N y w

variable (n) in
def embed_index_into_sum_type (i : Fin s) (v : tree_node_tree_pullback_submodule (fun _ : ι => n)) : tree_node_tree_pullback_submodule (color_assignment ι κ φ n s) :=
    ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩

def algebra_map_via_embedding (i : Fin s) :
    computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (color_assignment ι κ φ n s) :=
  rename (embed_index_into_sum_type (κ := κ) (φ := φ) n i)

def duality_pairing_construction_instance : witt_vector_family p (entropy_method_data ι κ φ s) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (color_assignment ι κ φ n s)) :=
    teichm_ller_lift p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)

def difference_map_for_index_i (i : Fin s) : witt_vector_family p ι (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (color_assignment ι κ φ n s)) :=
  fun l => duality_pairing_construction_instance (κ := κ) (φ := φ) (n := n) p (.inl l) -
      duality_pairing_construction_instance (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))

end

def main_step_monomial_case : Prop := monotonicity_of_height_under_congruence →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : number_field_height ι s (bound_index ι n s k) → entropy_method_data ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
        pointwise_congruence_mod_p_n p n y' (eval_sum_type_case (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : grid_index_type (fun _ : κ => n)) (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (color_assignment ι κ φ n s))
        (derivative_extension_analytic : ℝ),
      3 * base_weight k s * N < field_extension_degree p 1 B → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * field_extension_degree p 1 B + derivative_extension_analytic < N →
      existence_of_lattice_element p N y' (base_precondition_recursive_bound_estimates κ n i ⊓ base_hyperedge κ n)
          (algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n
        (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n)
            (fun c => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ c))
          (monomial B 1)) * A)

def main_step_atom_case : Prop := monotonicity_of_height_under_congruence →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : number_field_height ι s (bound_index ι n s k) → entropy_method_data ι κ φ s → ℤ),
        (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
        pointwise_congruence_mod_p_n p n y' (eval_sum_type_case (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (color_assignment ι κ φ n s)) (derivative_extension_analytic : ℝ),
      0 ≤ gg → (gg + 3 * base_weight k s) * N < E → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → k * (E : ℝ) + derivative_extension_analytic < N →
      existence_of_lattice_element p N y' (base_precondition_recursive_bound_estimates κ n i ⊓
          .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + base_weight k s)))
        (algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n
            (map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def main_lemma_step_two : Prop := monotonicity_of_height_under_congruence →
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime]
      (N : ℝ)
    (y' : number_field_height ι s (bound_index ι n s k) → entropy_method_data ι κ φ s → ℤ),
        pointwise_congruence_mod_p_n p n y' (eval_sum_type_case (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n))
        (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (color_assignment ι κ φ n s)) (complex_invariance derivative_extension_analytic : ℝ),
      0 < (i : ℕ) → C ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 derivative_extension_analytic → complex_invariance + derivative_extension_analytic < N →
      ∃ S : Finset (grid_index_type (fun _ : ι => n)), (∀ J ∈ S, field_extension_degree p 1 J ≤ 2 * base_weight k s * N ∧
          algebra_map_via_embedding (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (difference_map_for_index_i (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 complex_invariance ∧
          ∀ i' : Fin s, i' < i → algebra_map_via_embedding (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (difference_map_for_index_i (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) ∈
              weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions (filtered_prefix_subset κ i')) (2 * base_weight k s * N)) ∧
        existence_of_lattice_element p N y' (base_precondition_recursive_bound_estimates κ n i) (algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, algebra_map_via_embedding (κ := κ) (φ := φ) p i (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) J C) *
            ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => n) (difference_map_for_index_i (κ := κ) (φ := φ) (n := n) p i)
                (monomial J 1) * A)

def multivariate_hilbert_nullstellensatz_bound : Prop :=
    ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n
      (map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) ∧
  ∀ B : grid_index_type (fun _ : κ => n), algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n
      (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n)
          (fun c => aeval (teichm_ller_lift p (fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (ρ c)) (monomial B 1)) ∈
    weight_le_submodule_graded_ideal_witt_constructions_2 p (color_assignment ι κ φ n s) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k * field_extension_degree p 1 B)

end multivariate_polynomial_homogeneous.tower_double_exp_bound
