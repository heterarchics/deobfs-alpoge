import Proofs.height_bound_assembly
import Proofs.valuation_polynomial_eliminability

noncomputable section
namespace bounded_height_framework.independent_pair_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds V
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)

def witt_vector_coefficient_evaluation {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (β : WittVector p S)
    (R : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n) (z : tree_truncation_data p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ z R

def bounded_coefficient_condition_witt_vector_approximation_framework {γ σ ν ζ φ : Type} (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c →
    ∃ (m : ℕ) (A : Fin m → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (R : Fin m → φ → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n)
      (h : MvPolynomial σ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ (∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ ∀ f, R i f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k) ∧
      ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (σ ⊕ ν) S) (Θ : WittVector p S)
        (β : φ → WittVector p S) (Z : φ → tree_truncation_data p ζ S), let c' := fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)
        (ring_hom_from_pq c' x 𝒜.D).coeff 0 ≠ 0 → poly_eval_via_split_hom c' x Θ 𝒜.W = 0 →
        (∀ f i, ring_hom_from_pq c' x 𝒜.D * Z f i = poly_eval_via_split_hom c' x Θ (𝒜.z f i)) →
        (∀ f, ring_hom_from_pq c' x 𝒜.D * β f = poly_eval_via_split_hom c' x Θ (𝒜.β f)) →
        ∃ q : Fin m → S, (∀ i f, q i = witt_vector_coefficient_evaluation (β f) (R i f) (Z f)) ∧
          ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (map_stab p (fun _ : σ => n) _ h) =
            ∑ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (A i) * q i

def degree_bounded_implication (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.unramified_condition I → bounded_coefficient_condition_witt_vector_approximation_framework 𝒜 I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.main_height_bound_statement_witt_vector_valuation_filtration_2 I d e δ C
def unit_degree_conjecture : Prop := uniform_finiteness_condition → degree_bounded_implication (· = 1)
def unit_to_trivial_degree : Prop := degree_bounded_implication (· = 1) → degree_bounded_implication fun _ => True

def evaluation_vanishing_transfer : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)), implicit_function_property 𝓜 I →
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (Q : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Φ => n), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c →
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] T Θ (v : tree_truncation_data p Φ S),
      graded_valuation_witt_vectors.is_common_zero_point 𝓜 (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T Θ v → ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v Q = 0) →
    ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] T Θ (v : tree_truncation_data p Φ S),
      graded_valuation_witt_vectors.is_common_zero_point 𝓜 (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T Θ v → ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v Q = 0

def bounded_height_witt_vector_condition {γ Φ B ψ ζ : Type} {s : ℕ} (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (β : ψ → Φ) (z : ψ → ζ → Option Φ)
    (p : ℕ) [Fact p.Prime] (n k : ℕ) (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) : Prop :=
  ∃ (m : ℕ) (R : Fin m → ψ → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n), (∀ i f, R i f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] T Θ (v : tree_truncation_data p Φ S),
      graded_valuation_witt_vectors.is_common_zero_point 𝓜 (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T Θ v →
      ∃ q : Fin m → S, (∀ i f, q i = witt_vector_coefficient_evaluation (v (β f)) (R i f) fun j => (z f j).elim 0 v) ∧
        (Function.Injective (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T) → q ≠ 0)

def galois_trace_valuation : Prop := ∀ (γ Φ B ψ ζ : Type) [Fintype Φ] [Fintype ψ] [Nonempty ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) (β : ψ → Φ) (z : ψ → ζ → Option Φ) (n : ℕ),
  implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I → 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → bounded_height_witt_vector_condition 𝓜 β z p n k c →
      ∃ (m : ℕ) (A : Fin m → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n) (R : Fin m → ψ × Φ → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ ⊕ Option Φ => n)
        (h : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e ∧ ∀ f, R i f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e) ∧
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] T Θ (v : tree_truncation_data p Φ S),
          graded_valuation_witt_vectors.is_common_zero_point 𝓜 (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T Θ v →
          ∃ q : Fin m → S, (∀ i f, q i = witt_vector_coefficient_evaluation (v (β f.1) ^ a * v f.2 ^ D') (R i f)
              (Sum.elim (fun j => (z f.1 j).elim 0 v) fun o => o.elim 1 v * v (𝓜.inv f.2))) ∧
            ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (map_stab p (fun _ : Fin s => n) _ h) = ∑ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (A i) * q i
def main_implication_chain_prop_witt_vector_approximation_framework : Prop :=
  evaluation_vanishing_transfer → graded_valuation_witt_vectors.perturbation_existence_property_graded_valuation_witt_vectors → graded_valuation_witt_vectors.evaluation_extension_property_graded_valuation_witt_vectors → graded_valuation_witt_vectors.polynomial_decomposition_property_graded_valuation_witt_vectors → galois_trace_valuation

def ring_level_auxiliary_polynomial_condition (X : transcendence_data_diophantine_approximation_framework_2) {ψ ζ : Type} (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ) : Prop :=
  ∃ (S G : Finset X.K), (∀ y ∈ S, y ∈ X.κ) ∧ ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : X.K → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
    ∃ (m : ℕ) (R : Fin m → ψ → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n), (∀ i f, R i f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω] (A : Subring X.K) (χ : A →+* WittVector p Ω)
        (hβ : ∀ f, β f ∈ A) (hz : ∀ f j, z f j ∈ A) (hT : ∀ i, X.T i ∈ A), (∀ y ∈ G, y ∈ A) →
        (∀ y ∈ S, ∃ hy : y ∈ A, χ ⟨y, hy⟩ = WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω) (c y)) →
        ∃ q : Fin m → Ω, (∀ i f, q i = witt_vector_coefficient_evaluation (χ ⟨β f, hβ f⟩) (R i f) fun j => χ ⟨z f j, hz f j⟩) ∧
          (Function.Injective (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin X.s => n) fun i => χ ⟨X.T i, hT i⟩) → q ≠ 0)

def archimedean_height_bound_statement : Prop := ∀ (X : transcendence_data_diophantine_approximation_framework_2) (ψ ζ : Type) [Fintype ψ] [Fintype ζ] (β : ψ → X.K) (z : ψ → ζ → X.K)
  (n k : ℕ), 0 < n → (∀ f, β f ≠ 0) → ring_level_auxiliary_polynomial_condition X β z n k →
    ∃ S G : Finset X.K, (∀ y ∈ S, y ∈ X.κ) ∧ ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ e : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (E : Type) [Field E] [NumberField E], finrank ℚ E = d → ∀ (y : pointed_stalk_hom X.K E) (J : ℝ) (a : InfinitePlace E → ψ)
        (b : FinitePlace E → ψ), (∀ g ∈ G, g ∈ y.A) → 1 + Real.log |(discr E : ℝ)| ≤ ρ * J →
        (∀ g ∈ S, ht (y.val g) ≤ ρ * J) → (∀ g ∈ G, ht (y.val g) ≤ C * J) →
        (∀ (w : FinitePlace E) j, w (y.val (z (b w) j)) ≤ 1) → (∀ (w : InfinitePlace E) j, w (y.val (z (a w) j)) ≤ 1) →
        δ * J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => y.val (β f)) a b → height_bound_exists_diophantine_approximation_framework_2 e (r * J) fun i => y.val (X.T i)
def universal_ring_construction_statement : Prop := ∀ (X : transcendence_data_diophantine_approximation_framework_2) (γ : Type) (c : γ → X.K) (G : Finset X.K), 0 < X.s →
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ X.s Φ Unit) (ϑ : X.K)
    (v : Φ → X.K) (A : Subring X.K) (hc : ∀ j, c j ∈ A) (boolean_component_weight : ∀ f, v f ∈ A),
    implicit_function_property 𝓜 (integral_over_ideal.bounded_coeff_set c) ∧ nondegeneracy_property 𝓜 (integral_over_ideal.bounded_coeff_set c) ∧ graded_valuation_witt_vectors.is_common_zero_point 𝓜 c X.T ϑ v ∧
    (∀ g ∈ G, g = 0 ∨ ∃ f, v f = g) ∧
    ∀ (S : Type) [CommRing S] (c' : γ → S) T Θ (v' : Φ → S), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (integral_over_ideal.bounded_coeff_set c) c' →
      graded_valuation_witt_vectors.is_common_zero_point 𝓜 c' T Θ v' → ∃ χ : A →+* S, (∀ j, χ ⟨c j, hc j⟩ = c' j) ∧ ∀ f, χ ⟨v f, boolean_component_weight f⟩ = v' f
def main_theorem_hypothesis_chain_witt_vector_approximation_framework : Prop :=
  universal_ring_construction_statement → galois_trace_valuation → height_bound_assembly.height_bound_by_places_height_bound_assembly_2 → (degree_bounded_implication fun _ => True) → archimedean_height_bound_statement

end bounded_height_framework.independent_pair_structure
