import Proofs.etale_point_height_bound

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.height_bound_implications.shift_invariance_bounds height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule)
open bounded_height_framework.V.number_field_p_adic_transfer (specialize unit_criterion_prop independent_pair_structure non_indep_bounded_is_small)
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent height_growth_bound_algebraic_independence_bounding)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

def eigenform_submodule_witt_vector_valuation_filtration_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) {κ S : Type} [CommRing S] [Algebra K S]
    (r : tree_lift_data p κ S) : Submodule K S :=
  (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 1 ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap

def filtration_existence_witt_vector_valuation_filtration_3 {K S φ : Type} [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S) (𝓕 : ℕ → φ → Submodule K S)
    (len : ℕ) : Prop := ∃ 𝒞 : ℕ → Submodule K S, 𝒞 0 = ⊥ ∧
  (∀ a < len, 𝒞 (a + 1) ≤ 𝒪 ∧ ∀ f, 𝒞 (a + 1) ≤ 𝓕 a f ⊔ (𝒞 a ⊔ 𝓡) * 𝒪) ∧ (1 : S) ∈ (𝒞 len ⊔ 𝓡) * 𝒪

structure multivariate_polynomial_data_witt_vector_valuation_filtration_3 (γ ι ζ φ μ κ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  z : μ → φ → ζ → MvPolynomial (γ ⊕ ι) ℤ
  β : μ → φ → MvPolynomial (γ ⊕ ι) ℤ
  ρ : κ → MvPolynomial (γ ⊕ ι) ℤ

namespace multivariate_polynomial_data_witt_vector_valuation_filtration_3
variable {γ ι ζ φ μ κ : Type} (𝒜 : multivariate_polynomial_data_witt_vector_valuation_filtration_3 γ ι ζ φ μ κ)
def size_parameter_class (g : ℕ) : Prop :=
  main_estimates_and_descent g 𝒜.D ∧ (∀ j f i, main_estimates_and_descent g (𝒜.z j f i)) ∧ (∀ j f, main_estimates_and_descent g (𝒜.β j f)) ∧ ∀ i, main_estimates_and_descent g (𝒜.ρ i)
def build_witt_vector_data (j : μ) : auxiliary_decomposition_data_height_bound_specialization γ ι ζ φ :=
  ⟨𝒜.D, Polynomial.X, fun f i => Polynomial.C (𝒜.z j f i), fun f => Polynomial.C (𝒜.β j f), Polynomial.monic_X⟩
def witt_vector_condition_witt_vector_construction (p : ℕ) [Fact p.Prime] (n k len : ℕ) (flat_case_split : ℕ → μ) (c : γ → witt_vector_over_Zp p) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_lift_data p ι S) (E : WittVector p S),
    let val := eval_split_vars_hom (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) x
    val 𝒜.D * E = 1 → filtration_existence_witt_vector_valuation_filtration_3 (witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (fun o : Option ι => o.elim E x) k)
      (eigenform_submodule_witt_vector_valuation_filtration_3 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k fun i => val (𝒜.ρ i))
      (fun a f => Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {(E * val (𝒜.β (flat_case_split a) f)).coeff 0 ^ p ^ (n - 1)} *
        witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (fun i => E * val (𝒜.z (flat_case_split a) f i)) k) len
end multivariate_polynomial_data_witt_vector_valuation_filtration_3

section System
variable (p : ℕ) [Fact p.Prime] (n : ℕ) {α β κ : Type} (den : MvPolynomial α (witt_vector_over_Zp p)) (num : β → MvPolynomial α (witt_vector_over_Zp p))
  (ρ : κ → MvPolynomial α (witt_vector_over_Zp p))
def tower_existence_property (u : ℕ → α) (τ : α ⊕ β → ℝ) (γ : ℕ → ℝ) (k len : ℕ) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_lift_data p (α ⊕ β) S) (E : WittVector p S),
    witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (x ∘ .inl) den * E = 1 → (∀ l, x (.inr l) = E * witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (x ∘ .inl) (num l)) →
    let 𝒪 := witt_vector_weight_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (fun o : Option α => o.elim E (x ∘ .inl)) k
    let 𝓡 := eigenform_submodule_witt_vector_valuation_filtration_3 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k fun i => witt_vector_eval_hom p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (x ∘ .inl) (ρ i)
    ∃ 𝒞 : ℕ → Submodule (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S, 𝒞 0 = ⊥ ∧ (∀ a < len, 𝒞 (a + 1) ≤ 𝒪 ∧ ∀ q ∈ 𝒞 (a + 1),
      ∃ P R : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (α ⊕ β), P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (γ a) ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧
        q ∈ Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x P} * 𝒪 ⊔ (𝒞 a ⊔ 𝓡) * 𝒪 ∧
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (P - localized_power p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (u a) * R) ∈ (𝒞 a ⊔ 𝓡) * 𝒪) ∧ (1 : S) ∈ (𝒞 len ⊔ 𝓡) * 𝒪
end System

def extended_polynomial_system {α β κ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) : Option (β ⊕ κ) → MvPolynomial ((α ⊕ β) ⊕ Bool) R
  | some (.inl l) => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | some (.inr i) => rename (.inl ∘ .inl) (ρ i)
  | none => X (.inr true) - (1 + X (.inr false) * rename (.inl ∘ .inl) den)

def poly_eval_specialization : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β S : Type) [Field K] [CharP K p] [Field S] [Algebra K S] (n : ℕ)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (x : tree_lift_data p (α ⊕ β) S)
  (A : witt_mv_polynomial K n (α ⊕ β)), 0 < n → Function.Injective (ev K (fun _ : α => n) (x ∘ .inl)) →
  (witt_vector_eval_hom p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, witt_vector_eval_hom p K (x ∘ .inl) den * x (.inr l) = witt_vector_eval_hom p K (x ∘ .inl) (num l)) → ev K _ x A = 0 →
    vanishing_on_rational_points p K n den num A

def degree_bound_transfer_witt_vector_valuation_filtration_3 : Prop := ∀ (N n k H len t c : ℕ), 0 < n → c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 →
  ∀ k' ≥ c ^ 3, ∀ (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ]
    (den : MvPolynomial α (witt_vector_over_Zp p)) (num : β → MvPolynomial α (witt_vector_over_Zp p)) (ρ : κ → MvPolynomial α (witt_vector_over_Zp p)) (u : ℕ → α)
    (τ : (α ⊕ β) ⊕ Bool → ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → (∀ l, (num l).totalDegree ≤ N) →
    (∀ i, (ρ i).totalDegree ≤ N) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → tower_existence_property p n den num ρ u (τ ∘ .inl) γ k len →
    ∀ x : (α ⊕ β) ⊕ Bool → witt_vector_over_Zp p, (∀ i, eval x (extended_polynomial_system den num ρ i) = 0) →
      p_adic_vanishing_condition p n (3 * len) k' x (extended_polynomial_system den num ρ)
        (fun j => if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)
        (fun j => if j % 3 = 1 then H * (H + 2) ^ (j / 3) else c + 1) τ
        (fun j => if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ (j / 3) + (t * (n * N + N + 1) : ℕ) else c) →
      (eval (fun l => x (.inl (.inl l))) den).coeff 0 = 0

variable (G : ℕ → ℕ)
def number_field_reduction : Prop := ∀ (γ α β κ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype κ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (u : ℕ → α)
  (n len y g : ℕ), 0 < n → n + len + card α + card β + card κ ≤ y → y ≤ g → main_estimates_and_descent g den → (∀ l, main_estimates_and_descent g (num l)) →
  (∀ i, main_estimates_and_descent g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (γ' : ℕ → ℝ) (c : γ → 𝓞 F) z τ M,
    solution_structure_number_field_height_approximation den num g (G y) (1 / (g + 2) ^ G y) J c z τ M → (∀ i, eval_split_vars_hom c (z ∘ .inl) (ρ i) = 0) →
    (∀ a < len, 0 ≤ γ' a ∧ (γ' a + 1 / g) * J ≤ normalized_norm (z (.inl (u a)))) →
    ¬ ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_over_Zp p), g < p → IsUnit (s M) →
      tower_existence_property p n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) (fun i => specialize (s ∘ c) (ρ i)) u τ γ'
        g len

def variable_reindexing_map {γ ι φ μ : Type} (j : μ) : Option γ ⊕ independent_pair_structure ι φ → Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) :=
  Sum.map id (Sum.map id fun w => (j, w))

def multi_family_witt_condition : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
  [Nonempty μ] (𝒜 : multivariate_polynomial_data_witt_vector_valuation_filtration_3 γ ι ζ φ μ κ) (n k len g : ℕ) (flat_case_split : ℕ → μ) (den cof : μ → _) (num : μ → _)
  (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ), 0 < n →
  (∀ j, unit_criterion_prop (𝒜.build_witt_vector_data j) (n * k) 0 (den j) (cof j) (num j)) → n + k + card φ + card μ ≤ g → 𝒜.size_parameter_class g →
  (∀ j, main_estimates_and_descent g (den j) ∧ main_estimates_and_descent g (cof j) ∧ ∀ l, main_estimates_and_descent g (num j l)) →
  (∀ (R : Type) [CommRing R] c' x (c : γ → R) (t : ι → R), (∀ a, c' (some a) = c' none * c a) →
    (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
    ∀ i, eval_split_vars_hom c' x (ρ' i) = (c' none * x (.inl none)) ^ g * eval_split_vars_hom c t (𝒜.ρ i)) →
  ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → witt_vector_over_Zp p) (c : γ → witt_vector_over_Zp p), (∀ a, c' (some a) = c' none * c a) →
    𝒜.witt_vector_condition_witt_vector_construction p n k len flat_case_split c → ∀ (τ : _ ⊕ μ × non_indep_bounded_is_small ζ φ → ℝ) (s s' : μ → ℝ), (∀ j, 0 ≤ s j ∧ ∀ f,
      τ (.inl (.inr (j, .inl (f, 1)))) ≤ s j ∧ τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' j ∧
        ∀ i, τ (.inr (j, some (f, true, i))) ≤ s j) → ∀ k' ≥ G g,
    tower_existence_property p n (specialize c' (∏ j, rename (variable_reindexing_map j) (den j)))
      (fun l => specialize c' (rename (variable_reindexing_map l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (variable_reindexing_map j) (den j)))
      (fun i => specialize c' (ρ' i)) (fun a => .inr (flat_case_split a, .inr 0)) τ
      (fun a => τ (.inl (.inr (flat_case_split a, .inr 1))) + s' (flat_case_split a) + (n * k : ℕ) * s (flat_case_split a)) k' len

def number_field_height_bound_witt_vector_valuation_filtration_3 : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [Fintype κ]
  [Nonempty μ] (𝒜 : multivariate_polynomial_data_witt_vector_valuation_filtration_3 γ ι ζ φ μ κ) (n len y g : ℕ) (flat_case_split : ℕ → μ), 0 < n →
  n + len + card ι + card κ + card μ * (card φ + 1) * (card ζ + 1) ≤ y → y ≤ g → card γ ≤ g → 𝒜.size_parameter_class g →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, 𝒜.witt_vector_condition_witt_vector_construction p n g len flat_case_split c) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (a : μ → InfinitePlace F → φ)
    (b : μ → FinitePlace F → φ), (g + 2) ^ G y * (field_jacobian_criterion_main.conductor_sum c + height_bound_function_number_field_height_approximation (G y) F) ≤ J → (∀ l, ht (t l) ≤ g * J) →
    eval_split_vars_hom c t 𝒜.D ≠ 0 → (∀ j f, eval_split_vars_hom c t (𝒜.β j f) ≠ 0) → (∀ i, eval_split_vars_hom c t (𝒜.ρ i) = 0) →
    (∀ j (w : InfinitePlace F) i, w (eval_split_vars_hom c t (𝒜.z j (a j w) i) / eval_split_vars_hom c t 𝒜.D) ≤ 1) →
    (∀ j (w : FinitePlace F) i, w (eval_split_vars_hom c t (𝒜.z j (b j w) i) / eval_split_vars_hom c t 𝒜.D) ≤ 1) →
    ¬ ∀ i < len, finrank ℚ F * J ≤
      log_absolute_value_diophantine_approximation_framework_2 (fun f => eval_split_vars_hom c t (𝒜.β (flat_case_split i) f) / eval_split_vars_hom c t 𝒜.D) (a (flat_case_split i)) (b (flat_case_split i))

def witt_polynomial_evaluation : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → poly_eval_specialization
def weight_filtration_arithmetic_bounds : Prop := derivation_height_bounds → auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → poly_eval_specialization → degree_bound_transfer_witt_vector_valuation_filtration_3
def implication_growth_bound : Prop := height_bound_monotonicity_number_field_height_approximation → good_function_property_number_field_approximation_and_witt_vectors → field_jacobian_criterion_main.prop_main_bound_statement (step_three 0 1) →
  field_jacobian_criterion_main.main_persistence_hypothesis fun y => (y + 2) ^ (6 * 10 ^ 18)
def implication_number_field_reduction_bound : Prop := height_bound_monotonicity_number_field_height_approximation → good_function_property_number_field_approximation_and_witt_vectors → inverse_approximation_element → algebraic_independence_bounding.matrix_word_data.specialization_degree_bound_teichmuller_lift_construction (step_three 0 1) →
  (field_jacobian_criterion_main.main_persistence_hypothesis fun y => (y + 2) ^ (6 * 10 ^ 18)) → degree_bound_transfer_witt_vector_valuation_filtration_3 → number_field_reduction fun y => (y + 2) ^ (2 * 10 ^ 19)
def implication_multi_family_bound : Prop := auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2 → graded_valuation_witt_vectors.ramification_existence_statement → multi_family_witt_condition fun g => (g + 2) ^ 20
def implication_height_bound_final : Prop := height_bound_monotonicity_number_field_height_approximation → good_function_property_number_field_approximation_and_witt_vectors → den_clearing_bound → algebraic_independence_bounding.polynomial_l1_norm_height →
  equal_sums_powers_main.main_height_bound_proposition (step_three 0 1) → algebraic_independence_bounding.matrix_word_data.linear_degree_factorization (step_three 0 1) → height_growth_bound_algebraic_independence_bounding (step_three 0 1) →
  (multi_family_witt_condition fun g => (g + 2) ^ 20) → (number_field_reduction fun y => (y + 2) ^ (2 * 10 ^ 19)) →
  number_field_height_bound_witt_vector_valuation_filtration_3 fun y => (y + 2) ^ 10 ^ 20

end bounded_height_framework.witt_vector_valuation_filtration
