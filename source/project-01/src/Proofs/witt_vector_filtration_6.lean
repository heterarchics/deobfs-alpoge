import Proofs.tale_point_data

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.height_bound_implications.ratio_in_submodule number_field_data
open bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule)
open bounded_height_framework_2.V.number_field_p_adic_transfer (specialize cone_lift_structure independent_pair_structure coordinate_dependence)
open bounded_height_framework_2.V.primcodable_structure (bounded_height_number_field_conditions height_bound_from_witness)
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

def eigenform_submodule_witt_vector_valuation_filtration_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) {κ S : Type} [CommRing S] [Algebra K S]
    (r : valuation_ring_structure p κ S) : Submodule K S :=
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
def size_bound_class (g : ℕ) : Prop :=
  bounded_height_number_field_conditions g 𝒜.D ∧ (∀ j f i, bounded_height_number_field_conditions g (𝒜.z j f i)) ∧ (∀ j f, bounded_height_number_field_conditions g (𝒜.β j f)) ∧ ∀ i, bounded_height_number_field_conditions g (𝒜.ρ i)
def exp_linear_map (j : μ) : abelian_variety_data γ ι ζ φ :=
  ⟨𝒜.D, Polynomial.X, fun f i => Polynomial.C (𝒜.z j f i), fun f => Polynomial.C (𝒜.β j f), Polynomial.monic_X⟩
def witt_vector_condition_witt_vector_construction (p : ℕ) [Fact p.Prime] (n k len : ℕ) (fg_implies_finite_span : ℕ → μ) (c : γ → witt_vector_over_Zp p) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (alg_closure p) S] (x : valuation_ring_structure p ι S) (E : WittVector p S),
    let val := ring_hom_from_pq (fun g => WittVector.map (algebraMap (alg_closure p) S) (c g)) x
    val 𝒜.D * E = 1 → filtration_existence_witt_vector_valuation_filtration_3 (witt_filter_submodule p (alg_closure p) n (fun o : Option ι => o.elim E x) k)
      (eigenform_submodule_witt_vector_valuation_filtration_3 p (alg_closure p) n k fun i => val (𝒜.ρ i))
      (fun a f => Submodule.span (alg_closure p) {(E * val (𝒜.β (fg_implies_finite_span a) f)).coeff 0 ^ p ^ (n - 1)} *
        witt_filter_submodule p (alg_closure p) n (fun i => E * val (𝒜.z (fg_implies_finite_span a) f i)) k) len
end multivariate_polynomial_data_witt_vector_valuation_filtration_3

section System
variable (p : ℕ) [Fact p.Prime] (n : ℕ) {α β κ : Type} (den : MvPolynomial α (witt_vector_over_Zp p)) (num : β → MvPolynomial α (witt_vector_over_Zp p))
  (ρ : κ → MvPolynomial α (witt_vector_over_Zp p))
def step_condition (u : ℕ → α) (τ : α ⊕ β → ℝ) (γ : ℕ → ℝ) (k len : ℕ) : Prop :=
  ∀ (S : Type) [Field S] [Algebra (alg_closure p) S] (x : valuation_ring_structure p (α ⊕ β) S) (E : WittVector p S),
    witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) (x ∘ .inl) den * E = 1 → (∀ l, x (.inr l) = E * witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) (x ∘ .inl) (num l)) →
    let 𝒪 := witt_filter_submodule p (alg_closure p) n (fun o : Option α => o.elim E (x ∘ .inl)) k
    let 𝓡 := eigenform_submodule_witt_vector_valuation_filtration_3 p (alg_closure p) n k fun i => witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) (x ∘ .inl) (ρ i)
    ∃ 𝒞 : ℕ → Submodule (alg_closure p) S, 𝒞 0 = ⊥ ∧ (∀ a < len, 𝒞 (a + 1) ≤ 𝒪 ∧ ∀ q ∈ 𝒞 (a + 1),
      ∃ P R : local_chart_data_theta_series_lie_algebra (alg_closure p) n (α ⊕ β), P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ (γ a) ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧
        q ∈ Submodule.span (alg_closure p) {ev (alg_closure p) _ x P} * 𝒪 ⊔ (𝒞 a ⊔ 𝓡) * 𝒪 ∧
        ev (alg_closure p) _ x (P - localized_power p (alg_closure p) n (u a) * R) ∈ (𝒞 a ⊔ 𝓡) * 𝒪) ∧ (1 : S) ∈ (𝒞 len ⊔ 𝓡) * 𝒪
end System

def extended_polynomial_system {α β κ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) : Option (β ⊕ κ) → MvPolynomial ((α ⊕ β) ⊕ Bool) R
  | some (.inl l) => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | some (.inr i) => rename (.inl ∘ .inl) (ρ i)
  | none => X (.inr true) - (1 + X (.inr false) * rename (.inl ∘ .inl) den)

def poly_eval_specialization : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β S : Type) [Field K] [CharP K p] [Field S] [Algebra K S] (n : ℕ)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (x : valuation_ring_structure p (α ⊕ β) S)
  (A : local_chart_data_theta_series_lie_algebra K n (α ⊕ β)), 0 < n → Function.Injective (ev K (fun _ : α => n) (x ∘ .inl)) →
  (witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ .inl) den * x (.inr l) = witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ .inl) (num l)) → ev K _ x A = 0 →
    witt_vanishing_criterion p K n den num A

def degree_bound_transfer_witt_vector_valuation_filtration_3 : Prop := ∀ (N n k H len t c : ℕ), 0 < n → c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 →
  ∀ k' ≥ c ^ 3, ∀ (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ]
    (den : MvPolynomial α (witt_vector_over_Zp p)) (num : β → MvPolynomial α (witt_vector_over_Zp p)) (ρ : κ → MvPolynomial α (witt_vector_over_Zp p)) (u : ℕ → α)
    (τ : (α ⊕ β) ⊕ Bool → ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → (∀ l, (num l).totalDegree ≤ N) →
    (∀ i, (ρ i).totalDegree ≤ N) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → step_condition p n den num ρ u (τ ∘ .inl) γ k len →
    ∀ x : (α ⊕ β) ⊕ Bool → witt_vector_over_Zp p, (∀ i, eval x (extended_polynomial_system den num ρ i) = 0) →
      Witt_vector_vanishing_condition p n (3 * len) k' x (extended_polynomial_system den num ρ)
        (fun j => if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)
        (fun j => if j % 3 = 1 then H * (H + 2) ^ (j / 3) else c + 1) τ
        (fun j => if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ (j / 3) + (t * (n * N + N + 1) : ℕ) else c) →
      (eval (fun l => x (.inl (.inl l))) den).coeff 0 = 0

variable (G : ℕ → ℕ)
def number_field_reduction : Prop := ∀ (γ α β κ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype κ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (u : ℕ → α)
  (n len y g : ℕ), 0 < n → n + len + card α + card β + card κ ≤ y → y ≤ g → bounded_height_number_field_conditions g den → (∀ l, bounded_height_number_field_conditions g (num l)) →
  (∀ i, bounded_height_number_field_conditions g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (γ' : ℕ → ℝ) (c : γ → 𝓞 F) z τ M,
    solution_size_constraints den num g (G y) (1 / (g + 2) ^ G y) J c z τ M → (∀ i, ring_hom_from_pq c (z ∘ .inl) (ρ i) = 0) →
    (∀ a < len, 0 ≤ γ' a ∧ (γ' a + 1 / g) * J ≤ mean_log_abs_norm (z (.inl (u a)))) →
    ¬ ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* witt_vector_over_Zp p), g < p → IsUnit (s M) →
      step_condition p n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) (fun i => specialize (s ∘ c) (ρ i)) u τ γ'
        g len

def sum_map_id_inl {γ ι φ μ : Type} (j : μ) : Option γ ⊕ independent_pair_structure ι φ → Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) :=
  Sum.map id (Sum.map id fun w => (j, w))

def multi_family_witt_condition : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
  [Nonempty μ] (𝒜 : multivariate_polynomial_data_witt_vector_valuation_filtration_3 γ ι ζ φ μ κ) (n k len g : ℕ) (fg_implies_finite_span : ℕ → μ) (den cof : μ → _) (num : μ → _)
  (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ), 0 < n →
  (∀ j, cone_lift_structure (𝒜.exp_linear_map j) (n * k) 0 (den j) (cof j) (num j)) → n + k + card φ + card μ ≤ g → 𝒜.size_bound_class g →
  (∀ j, bounded_height_number_field_conditions g (den j) ∧ bounded_height_number_field_conditions g (cof j) ∧ ∀ l, bounded_height_number_field_conditions g (num j l)) →
  (∀ (R : Type) [CommRing R] c' x (c : γ → R) (t : ι → R), (∀ a, c' (some a) = c' none * c a) →
    (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
    ∀ i, ring_hom_from_pq c' x (ρ' i) = (c' none * x (.inl none)) ^ g * ring_hom_from_pq c t (𝒜.ρ i)) →
  ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → witt_vector_over_Zp p) (c : γ → witt_vector_over_Zp p), (∀ a, c' (some a) = c' none * c a) →
    𝒜.witt_vector_condition_witt_vector_construction p n k len fg_implies_finite_span c → ∀ (τ : _ ⊕ μ × coordinate_dependence ζ φ → ℝ) (s s' : μ → ℝ), (∀ j, 0 ≤ s j ∧ ∀ f,
      τ (.inl (.inr (j, .inl (f, 1)))) ≤ s j ∧ τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' j ∧
        ∀ i, τ (.inr (j, some (f, true, i))) ≤ s j) → ∀ k' ≥ G g,
    step_condition p n (specialize c' (∏ j, rename (sum_map_id_inl j) (den j)))
      (fun l => specialize c' (rename (sum_map_id_inl l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (sum_map_id_inl j) (den j)))
      (fun i => specialize c' (ρ' i)) (fun a => .inr (fg_implies_finite_span a, .inr 0)) τ
      (fun a => τ (.inl (.inr (fg_implies_finite_span a, .inr 1))) + s' (fg_implies_finite_span a) + (n * k : ℕ) * s (fg_implies_finite_span a)) k' len

def number_field_height_bound_witt_vector_valuation_filtration_3 : Prop := ∀ (γ ι ζ φ μ κ : Type) [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [Fintype κ]
  [Nonempty μ] (𝒜 : multivariate_polynomial_data_witt_vector_valuation_filtration_3 γ ι ζ φ μ κ) (n len y g : ℕ) (fg_implies_finite_span : ℕ → μ), 0 < n →
  n + len + card ι + card κ + card μ * (card φ + 1) * (card ζ + 1) ≤ y → y ≤ g → card γ ≤ g → 𝒜.size_bound_class g →
  (∀ (p : ℕ) [Fact p.Prime], g < p → ∀ c, 𝒜.witt_vector_condition_witt_vector_construction p n g len fg_implies_finite_span c) →
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (a : μ → InfinitePlace F → φ)
    (b : μ → FinitePlace F → φ), (g + 2) ^ G y * (field_jacobian_criterion_main.conductor_sum c + height_bound_threshold (G y) F) ≤ J → (∀ l, ht (t l) ≤ g * J) →
    ring_hom_from_pq c t 𝒜.D ≠ 0 → (∀ j f, ring_hom_from_pq c t (𝒜.β j f) ≠ 0) → (∀ i, ring_hom_from_pq c t (𝒜.ρ i) = 0) →
    (∀ j (w : InfinitePlace F) i, w (ring_hom_from_pq c t (𝒜.z j (a j w) i) / ring_hom_from_pq c t 𝒜.D) ≤ 1) →
    (∀ j (w : FinitePlace F) i, w (ring_hom_from_pq c t (𝒜.z j (b j w) i) / ring_hom_from_pq c t 𝒜.D) ≤ 1) →
    ¬ ∀ i < len, finrank ℚ F * J ≤
      logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => ring_hom_from_pq c t (𝒜.β (fg_implies_finite_span i) f) / ring_hom_from_pq c t 𝒜.D) (a (fg_implies_finite_span i)) (b (fg_implies_finite_span i))

def witt_polynomial_evaluation : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → poly_eval_specialization
def weight_filtration_arithmetic_bounds : Prop := combined_conclusion_height_bound_roth_theorem → abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → poly_eval_specialization → degree_bound_transfer_witt_vector_valuation_filtration_3
def implication_growth_bound : Prop := degree_function_properties → growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → field_jacobian_criterion_main.prop_main_bound_statement (step_three 0 1) →
  field_jacobian_criterion_main.main_persistence_hypothesis fun y => (y + 2) ^ (6 * 10 ^ 18)
def implication_number_field_reduction_bound : Prop := degree_function_properties → growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → approximate_inverse_element → primcodable_structure.matrix_word_data.specialization_height_bound_teichmuller_lift_construction (step_three 0 1) →
  (field_jacobian_criterion_main.main_persistence_hypothesis fun y => (y + 2) ^ (6 * 10 ^ 18)) → degree_bound_transfer_witt_vector_valuation_filtration_3 → number_field_reduction fun y => (y + 2) ^ (2 * 10 ^ 19)
def implication_multi_family_bound : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → graded_valuation_witt_vectors.evaluation_extension_property_graded_valuation_witt_vectors → multi_family_witt_condition fun g => (g + 2) ^ 20
def implication_height_bound_final : Prop := degree_function_properties → growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → height_discriminant_bounds → primcodable_structure.polynomial_l1_norm_height →
  uniform_filtration_lift_structure.existence_of_numerator_denominator_decomposition (step_three 0 1) → primcodable_structure.matrix_word_data.degree_one_factorization_existence (step_three 0 1) → height_bound_from_witness (step_three 0 1) →
  (multi_family_witt_condition fun g => (g + 2) ^ 20) → (number_field_reduction fun y => (y + 2) ^ (2 * 10 ^ 19)) →
  number_field_height_bound_witt_vector_valuation_filtration_3 fun y => (y + 2) ^ 10 ^ 20

end bounded_height_framework_2.witt_vector_valuation_filtration
