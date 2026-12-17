module
public import Proofs.multivar_poly_vanishing
public import Proofs.witt_vector_polynomials_5

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.is_fixed (witt_mv_polynomial pull hypotheses)

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type}

def def_witt_eval_poly (f : MvPolynomial ι ℤ) : WittVector p (witt_mv_polynomial K 2 ι) := aeval (teichm_ller_lift p (fun _ : ι => 2) K) f

def def_witt_coeff_power (f : MvPolynomial ι ℤ) : witt_mv_polynomial K 2 ι := (def_witt_eval_poly p K f).coeff 0 ^ p

def def_span_submodule (ρ : κ → MvPolynomial ι ℤ) (b : ℕ) : Submodule K (witt_mv_polynomial K 2 ι) :=
  Submodule.span K {a | ∃ i, ∃ j < 2, a = (def_witt_eval_poly p K (ρ i)).coeff j} * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b

def def_shifted_submodule (ρ : κ → MvPolynomial ι ℤ) (b : ℕ) : Submodule K (witt_mv_polynomial K 2 ι) :=
  evaluation_submodule_bounded_height_framework p K 2 b (fun i => def_witt_eval_poly p K (ρ i)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b

structure structure_operator_properties (ρ : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ) (t : ℕ)
    (𝒯 : witt_mv_polynomial K 2 ι →ₗ[K] witt_mv_polynomial K 2 ι) : Prop where
  degree : ∀ (τ : ι → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ,
    𝒯 A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ + t * t₀)
  commutes_with_t : ∀ h A, 𝒯 (def_witt_coeff_power p K h * A) = def_witt_coeff_power p K h * 𝒯 A
  value : ∀ x : tree_truncation_data p ι K, good_point_with_nonzero_eval (Set.range ρ) Δ x → ∀ A,
    ev K _ x (𝒯 A) = (aeval x Δ).coeff 0 ^ (2 * p) * ev K _ x A
  null : ∀ b, ∀ A ∈ def_span_submodule p K ρ b, 𝒯 A ∈ def_shifted_submodule p K ρ (b + t)
end Defs

def def_approximation_property_ball_containment_transcendence {ι κ : Type} [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ) (c : ℕ) : Prop :=
  ∀ N : ℕ, ∃ η : ι → MvPolynomial (ι ⊕ Option κ) ℤ,
    (∀ l, ∀ m ∈ (η l).support, 1 ≤ ∑ i, m (.inr (some i)) ∧ m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)) ∧
      ∑ l', m (.inl l') ≤ c * ∑ i, m (.inr (some i))) ∧
    ∀ i, aeval (fun l => X (.inl l) + η l) (ρ i) - (rename .inl (ρ i) - X (.inr (some i))) ∈
      Ideal.span (Set.range fun i : κ => (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ)) ^ N ⊔
        Ideal.span {X (.inr none) * rename .inl Δ - 1}

def coeff_truncation_and_eval_property : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] [CharP K p] (f : MvPolynomial ι ℤ),
  (∀ (c : ℕ) (τ : ι → ℝ) (t : ℝ), f.totalDegree ≤ c → 0 ≤ t → (∀ l, τ l ≤ t) →
    (def_witt_eval_poly p K f).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (c * t / p) ∧ (def_witt_eval_poly p K f).coeff 1 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (c * t)) ∧
  def_witt_coeff_power p K f = map_stab p _ K (map (Int.castRingHom K) f) ∧
  ∀ (S : Type) [CommRing S] [Algebra K S] (x : tree_truncation_data p ι S), ∀ j < 2,
    ev K _ x ((def_witt_eval_poly p K f).coeff j) = (aeval x f).coeff j

def simple_zero_ideal_membership : Prop := ∀ (K β : Type) [Field K] [IsAlgClosed K] [Fintype β] (ν : β → Polynomial K)
  (h : MvPolynomial β K), (∀ b, ν b ≠ 0) →
  (∀ x : β → K, (∀ b, (ν b).eval (x b) = 0 ∧ (Polynomial.derivative (ν b)).eval (x b) ≠ 0) → eval x h = 0) →
    (∏ b, Polynomial.aeval (X b) (Polynomial.derivative (ν b))) ^ 2 * h ∈
      Ideal.span (Set.range fun b => (Polynomial.aeval (X b) (ν b) : MvPolynomial β K))

def degree_bound_ideal_membership : Prop := ∀ (K β : Type) [Field K] [Fintype β] (ν : β → Polynomial K) (r : MvPolynomial β K),
  r ∈ Ideal.span (Set.range fun b => (Polynomial.aeval (X b) (ν b) : MvPolynomial β K)) →
    (∀ b, r.degreeOf b < (ν b).natDegree) → r = 0

def witness_existence_for_discriminant : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
  (Δ : MvPolynomial ι ℤ) (c : ℕ), def_approximation_property_ball_containment_transcendence ρ Δ c → (∀ i, (ρ i).totalDegree ≤ c) → Δ.totalDegree ≤ c →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], p ≠ 2 → (def_witt_eval_poly p K Δ).coeff 0 ≠ 0 →
    ∃ 𝒯, structure_operator_properties p K ρ Δ (9 * c + 2) 𝒯

variable (G : ℕ → ℕ)

def diagonal_lift_relation_property : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : decomposition_data_ball_containment_transcendence ι) (g : ℕ), 𝒟.field_extension_data g →
  def_approximation_property_ball_containment_transcendence 𝒟.rel 𝒟.derivative_product (G g) ∧ (∀ l, bounded_height_number_field_structure (G g) (𝒟.rel l)) ∧ bounded_height_number_field_structure (G g) 𝒟.derivative_product ∧ bounded_height_number_field_structure (G g) 𝒟.lead

def approximation_mod_relations : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : decomposition_data_ball_containment_transcendence ι) (g : ℕ), 𝒟.field_extension_data g →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) K 1 g,
    ∃ A' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) K 1 (G g), (∀ l ∉ 𝒟.T, A'.degreeOf ⟨(l, 1), Nat.one_lt_two⟩ = 0) ∧
      def_witt_coeff_power p K 𝒟.derivative_product ^ g * A - A' ∈ def_span_submodule p K 𝒟.rel (G g)

def weighted_homogenization_evaluation : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : decomposition_data_ball_containment_transcendence ι) (g : ℕ), 𝒟.field_extension_data g →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) K 1 g,
    ∃ r : witt_mv_polynomial K 2 ι, (∀ l : {l // l ∉ 𝒟.T}, r.degreeOf ⟨(l.1, 0), Nat.two_pos⟩ < (𝒟.ν l).natDegree) ∧
      def_witt_coeff_power p K 𝒟.lead ^ g * A - r ∈
        Submodule.span K (Set.range fun l => (def_witt_eval_poly p K (𝒟.rel l)).coeff 0) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (G g)

def rigidity_property : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : decomposition_data_ball_containment_transcendence ι) (g : ℕ), 𝒟.field_extension_data g →
  ∃ e ≤ G g, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
    ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) K 1 g, (∀ x : tree_truncation_data p ι K, good_point_with_nonzero_eval (Set.range 𝒟.rel) 𝒟.E x → ev K _ x A = 0) →
      def_witt_coeff_power p K 𝒟.E ^ e * A ∈ def_span_submodule p K 𝒟.rel (G g)

def conditional_aeval_evaluation : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : decomposition_data_ball_containment_transcendence ι) (g : ℕ), 𝒟.field_extension_data g →
  ∃ t ≤ G g, ∀ a : ℕ, ∃ e k : ℕ, e + k ≤ G (g + a) ∧
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p], p ≠ 2 →
    ∀ (u : ι) (τ : ι → ℝ) (t₀ γ : ℝ) (P R : witt_mv_polynomial K 2 ι) (x₀ : tree_truncation_data p ι K), (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ → P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 g → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 g →
      (∀ x : tree_truncation_data p ι K, good_point_with_nonzero_eval (Set.range 𝒟.rel) 𝒟.E x → ev K _ x P = (x u).coeff 0 ^ p * ev K _ x R) →
      good_point_with_nonzero_eval (Set.range 𝒟.rel) 𝒟.E x₀ → ev K _ x₀ P ≠ 0 →
      ∃ Y B : witt_mv_polynomial K 2 ι, Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (a * γ + t * t₀) ∧ Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧
        def_witt_coeff_power p K 𝒟.E ^ e * (Y - def_witt_coeff_power p K (X u) ^ a * B) ∈ def_shifted_submodule p K 𝒟.rel k ∧ ev K _ x₀ Y ≠ 0

def witt_vector_system_def {ι κ : Type} (ρ : κ → MvPolynomial ι ℤ) (E : MvPolynomial ι ℤ) (u : ι) (a e : ℕ) :
    κ ⊕ Fin 2 → MvPolynomial (ι ⊕ Fin 3) ℤ := Sum.elim (fun i => rename .inl (ρ i))
  ![X (.inr 1) - X (.inr 0) * rename .inl E, X (.inr 2) - X (.inl u) ^ a * X (.inr 1) ^ e]

def product_nullstellensatz_bound : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (E : MvPolynomial ι ℤ)
  (u : ι) (d a e k g : ℕ), d + a + e + k ≤ g → E.totalDegree ≤ g → ∀ k' ≥ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (τ : ι ⊕ Fin 3 → ℝ) (γ' : ℝ) (γ : ℕ → ℝ)
    (Y B : Fin d → witt_mv_polynomial K 2 ι), (∀ i, Y i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (τ ∘ .inl) γ' ∧ Y i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧ B i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧
      def_witt_coeff_power p K E ^ e * (Y i - def_witt_coeff_power p K (X u) ^ a * B i) ∈ def_shifted_submodule p K ρ k) →
    d * (γ' + e * τ (.inr 1)) ≤ γ 0 →
    ∏ i, map_stab p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) (Y i) ∈
      null (ι := (ι ⊕ Fin 3) × Fin d) (κ := (κ ⊕ Fin 2) × Fin d) (φ := Unit) p K 2 k'
        (fun q => aeval (fun l => teichm_ller_lift p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (l, q.2)) (witt_vector_system_def ρ E u a e q.1))
        (fun q => τ q.1) γ (fun _ _ => (∏ i, map_stab p _ K (X (.inr 2, i))) ^ 1) 1

def lift_preserves_relation_property_ball_containment_transcendence_3 : Prop := ∀ G G', Lift G G' → diagonal_lift_relation_property G'
def implies_coeff_truncation_to_witness : Prop := coeff_truncation_and_eval_property → witness_existence_for_discriminant
def implies_coeff_truncation_to_approximation : Prop := coeff_truncation_and_eval_property → ∀ G G', Lift G G' → diagonal_lift_relation_property G → approximation_mod_relations G'
def weighted_homogeneous_substitution : Prop := coeff_truncation_and_eval_property → division_with_coefficient_bound → ∀ G G', Lift G G' → diagonal_lift_relation_property G → weighted_homogenization_evaluation G'
def cond_a_implies_b_f : Prop := coeff_truncation_and_eval_property → hensel_lift_witt_vector_ball_containment_transcendence → simple_zero_ideal_membership → degree_bound_ideal_membership → ∀ G G', Lift G G' →
  diagonal_lift_relation_property G → approximation_mod_relations G → weighted_homogenization_evaluation G → rigidity_property G'
def nullity_monotonicity : Prop := coeff_truncation_and_eval_property → witness_existence_for_discriminant → ∀ G G', Lift G G' → diagonal_lift_relation_property G → rigidity_property G → conditional_aeval_evaluation G'
def lift_implies_target_property_ball_containment_transcendence_3 : Prop := hypotheses → coeff_truncation_and_eval_property → ∀ G G', Lift G G' → product_nullstellensatz_bound G'

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
