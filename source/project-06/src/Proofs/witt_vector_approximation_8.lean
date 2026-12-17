import Proofs.witt_vector_approximation_6
import Proofs.witt_filtration_axioms
import Proofs.height_bound_algebraic_independence
import Proofs.squarefree_root_height_bound

noncomputable section
namespace bounded_height_framework.independent_pair_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds V
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

def approximation_data_existence {γ σ ν ζ φ : Type} (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c →
    ∃ (m : ℕ) (Q A : Fin m → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (R : Fin m → φ → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n)
      (h : MvPolynomial σ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ map_stab p _ _ h = ∑ i, A i * Q i ∧
      ∀ i f, R i f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ 𝒜.monic_homogeneous_degree_condition p n c f (Q i) (R i f)

def height_bound_condition_witt_vector_approximation_framework {γ σ ν ζ φ : Type} (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e B : ℕ) (δ C : ℝ)
    (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop := ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → good F →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C * J → ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → ring_hom_from_pq c t 𝒜.D ≠ 0 → poly_eval_via_split_hom c t ϑ 𝒜.W = 0 → (∀ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (poly_eval_via_split_hom c t ϑ (𝒜.z (b w) i) / ring_hom_from_pq c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (poly_eval_via_split_hom c t ϑ (𝒜.z (a v) i) / ring_hom_from_pq c t 𝒜.D) ≤ 1) →
      δ * J + B * Real.log |(discr F : ℝ)| ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) a b →
      height_bound_exists_diophantine_approximation_framework_2 e (r * J) fun l => t (.inl l)

def uniform_height_bound_witt_vector_approximation_framework (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d : ℕ), 0 < n → 0 < k → approximation_data_existence 𝒜 I n k e p₀ →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, height_bound_condition_witt_vector_approximation_framework 𝒜 I d e (n ^ 3 * k) δ C good

def special_prime_degree_condition (F : Type) [Field F] [NumberField F] : Prop :=
  ∃ (m j : ℕ) (ζ : F), m.Prime ∧ IsPrimitiveRoot ζ m ∧ finrank ℚ F = j * (m - 1) ∧ j ^ 2 < m
def conditional_uniform_bound_implication : Prop := height_bound_squarefree_roots.field_extension_height_bound_height_bound_squarefree_roots → uniform_height_bound_witt_vector_approximation_framework special_prime_degree_condition → uniform_height_bound_witt_vector_approximation_framework fun _ _ _ => True

structure reduction_problem_data (E F : Type) [Field E] [Field F] [Algebra E F] (d : ℕ) {φ ζ : Type} (z : φ → ζ → F) where
  θ : F
  ε : φ → F
  g : Fin d → E
  a : φ × Option ζ → Fin d → E
  root : θ ^ d + ∑ j, g j • θ ^ (j : ℕ) = 0
  unit_ratio_nonvanishing : IntermediateField.adjoin E {θ} = ⊤
  variable_inclusion_map_substitution_polynomial_construction : ∀ f o, o.elim 1 (z f) * ε f = ∑ j, a (f, o) j • θ ^ (j : ℕ)

namespace reduction_problem_data
variable {E F : Type} [Field E] [Field F] [Algebra E F] {d : ℕ} {φ ζ : Type} [Fintype φ] {z : φ → ζ → F}
  (κ : reduction_problem_data E F d z)
def action_2 (β : φ → F) (N : ℕ) : F := ∑ f, κ.ε f ^ N / β f
def derivative_of_minimal_polynomial : F := d * κ.θ ^ (d - 1) + ∑ j, κ.g j • ((j : ℕ) * κ.θ ^ ((j : ℕ) - 1))
def power_param (β : φ → F) (N M : ℕ) : E := (Algebra.norm E (κ.action_2 β N) * Algebra.norm E κ.derivative_of_minimal_polynomial ^ M)⁻¹
def sub_fin_succ : Fin d ⊕ (φ × Option ζ) × Fin d → E := Sum.elim κ.g fun q => κ.a q.1 q.2
end reduction_problem_data

def Witt_vector_unit_divisibility : Prop := ∀ n d : ℕ, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g a : Fin d → η) (θ : WittVector p S),
    θ ^ d + ∑ j, x (g j) * θ ^ (j : ℕ) = 0 →
    let u := ((d : WittVector p S) * θ ^ (d - 1) + ∑ j, x (g j) * ((j : ℕ) * θ ^ ((j : ℕ) - 1))).coeff 0
    IsUnit u → ∀ j < n, u ^ (n * j * p ^ j) * (∑ i, x (a i) * θ ^ (i : ℕ)).coeff j ∈
      auxiliary_decomposition_data_height_bound_specialization.witt_filter_submodule p K n (fun o : Option η => o.elim (WittVector.teichmuller p (θ.coeff 0)) x) (c * (p : ℝ) ^ (j + 1) / p ^ n)

def polynomial_evaluation_factorization : Prop := ∀ n d k : ℕ, 0 < n → ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], d < p → ∀ (η : Type) [Fintype η]
  (R : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : η => n), R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → ∃ R' : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin d ⊕ η × Fin d => n,
    R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k' ∧ ∀ (Ω : Type) [Field Ω] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω] (θ : Fin d → WittVector p Ω)
      (a : η × Fin d → WittVector p Ω),
      let g := ∏ s, (Polynomial.X - Polynomial.C (θ s))
      ∏ s, witt_vector_coefficient_evaluation ((Polynomial.derivative g).eval (θ s) ^ (n ^ 2 * k)) R (fun l => ∑ j, a (l, j) * θ s ^ (j : ℕ)) =
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (Sum.elim (fun j : Fin d => g.coeff j) a) R'
def witt_filtration_setup_implication : Prop := auxiliary_decomposition_data_height_bound_specialization.witt_filtration_axioms_witt_vector_valuation_filtration_2 → auxiliary_decomposition_data_height_bound_specialization.splitting_field_filtration → Witt_vector_unit_divisibility → polynomial_evaluation_factorization

def minpoly_factorization_property : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (θ : L) (H : Finset L),
  IntermediateField.adjoin K {θ} = ⊤ → ∃ G : Finset K, ∀ A : Subring K, (∀ y ∈ G, y ∈ A) →
    ∃ (g : Polynomial A) (A' : Subring L) (hθ : θ ∈ A') (hA : ∀ y : A, algebraMap K L y ∈ A'),
      g.map A.subtype = minpoly K θ ∧ (∀ y ∈ H, y ∈ A') ∧ ∀ (S : Type) [CommRing S] (χ : A →+* S) (θ' : S),
        g.eval₂ χ θ' = 0 → ∃ χ' : A' →+* S, χ' ⟨θ, hθ⟩ = θ' ∧ ∀ y : A, χ' ⟨_, hA y⟩ = χ y

def algebraic_independence_transfer_witt_vector_approximation_framework : Prop := ∀ (X : transcendence_data_diophantine_approximation_framework_2) (L μ : Type) [Field L] [Algebra X.K L] [FiniteDimensional X.K L]
  [Fintype μ] (y : μ → L),
  (∀ h : μ → L, (∀ i, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (h i) = 0) → ∑ i, h i * y i = 0 → h = 0) →
    ∃ (S : Finset X.K) (H : Finset L), (∀ s ∈ S, s ∈ X.κ) ∧ ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
      (z : pointed_stalk_hom L Ω), (∀ g ∈ H, g ∈ z.A) → (∀ s ∈ S, z.val (algebraMap _ L s) ∈ Set.range (algebraMap k Ω)) →
      AlgebraicIndependent k (fun i => z.val (algebraMap _ L (X.T i))) → LinearIndependent k fun i => z.val (y i)

def schwarz_mahler_type_bound_witt_vector_approximation_framework : Prop := ∀ (γ σ ν ζ φ ψ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  [Fintype ψ] (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d : ℕ) (X : transcendence_data_diophantine_approximation_framework_2) (L : Type)
  [Field L] [Algebra X.K L] (c : γ → X.K) (t : σ ⊕ ν → L) (ϑ : L), 0 < n → 0 < d → approximation_data_existence 𝒜 I n k e p₀ →
    finrank X.K L = d → (∀ g, c g ∈ X.κ) → ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c →
    let c' := fun g => algebraMap X.K L (c g)
    let β := fun f => poly_eval_via_split_hom c' t ϑ (𝒜.β f) / ring_hom_from_pq c' t 𝒜.D
    poly_eval_via_split_hom c' t ϑ 𝒜.W = 0 → ring_hom_from_pq c' t 𝒜.D ≠ 0 → (∀ f, β f ≠ 0) →
    (∀ H : MvPolynomial σ L, H.totalDegree ≤ e →
      (∀ α, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (H.coeff α) = 0) →
      eval (fun l => t (.inl l)) H = 0 → H = 0) →
    ∀ κ : ψ → reduction_problem_data X.K L d fun f i => poly_eval_via_split_hom c' t ϑ (𝒜.z f i) / ring_hom_from_pq c' t 𝒜.D, (∀ j, (κ j).action_2 β (n * k) ≠ 0) →
      ∃ k', ring_level_auxiliary_polynomial_condition X (fun j => (κ j).power_param β (n * k) (n ^ 3 * k)) (fun j => (κ j).sub_fin_succ) n k'
def main_hypothesis_bundle_implication_witt_vector_approximation_framework : Prop :=
  graded_valuation_witt_vectors.evaluation_extension_property_graded_valuation_witt_vectors → auxiliary_decomposition_data_height_bound_specialization.hensel_lift_witt_vectors_2 → polynomial_evaluation_factorization → minpoly_factorization_property → algebraic_independence_transfer_witt_vector_approximation_framework → schwarz_mahler_type_bound_witt_vector_approximation_framework

def approximation_by_ring_integers : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L → (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤ L + C * (1 + Real.log |(discr F : ℝ)|)

def generator_mod_prime : Prop := ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  (𝔭 : Ideal (𝓞 E)), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭 →
    ∃ θ : 𝓞 F, (Algebra.adjoin (𝓞 E) {θ}).toSubmodule ⊔ 𝔭 • ⊤ = ⊤

def height_bound_specialization : Prop := ∀ (φ ζ : Type) [Fintype φ] [Fintype ζ] (d₀ N M : ℕ) (C : ℝ), 0 < N → ∃ C' : ℝ,
  ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrank ℚ F = d₀ →
    (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭) → 1 ≤ J → Real.log |(discr F : ℝ)| ≤ C * J →
    (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (w : InfinitePlace F) i, w (z (a w) i) ≤ 1) →
    ∃ (κ : Fin 3 → reduction_problem_data E F (finrank E F) z) (b' : FinitePlace E → Fin 3),
      (∀ j, (κ j).action_2 β N ≠ 0 ∧ ht (κ j).θ ≤ C' * J ∧ ∀ f, ht ((κ j).ε f) ≤ C' * J) ∧
      (∀ (v : FinitePlace E) i, v ((κ (b' v)).sub_fin_succ i) ≤ 1) ∧ (∀ (v : InfinitePlace E) i, v ((κ 0).sub_fin_succ i) ≤ 1) ∧
      logarithmic_height_sum_diophantine_approximation_framework_2 β a b - M * Real.log |(discr F : ℝ)| - C' ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun j => (κ j).power_param β N M) (fun _ => 0) b'
def height_bound_to_roth : Prop := approximation_by_ring_integers → generator_mod_prime → height_bound_specialization

def height_bound_property_variable_type_construction : Prop := ∀ d₀ : ℕ, ∃ C : ℝ, ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F], finrank ℚ F = d₀ →
    (∀ (θ : F) (a : Fin (finrank E F) → E), IntermediateField.adjoin E {θ} = ⊤ →
      ∀ j, ht (a j) ≤ C * (1 + ht θ + ht (∑ i, a i • θ ^ (i : ℕ)))) ∧
    ∀ (s : Set E) (L : ℝ), 0 ≤ L → IntermediateField.adjoin ℚ s = ⊤ → (∀ y ∈ s, ht y ≤ L) →
      Real.log |(discr E : ℝ)| ≤ C * (1 + L)

def nonexistence_of_good_approximation : Prop := ∀ (γ τ : Type) [Fintype γ] [Fintype τ]
  (full_setup_structure : ℝ → ∀ (E : Type) [Field E] [NumberField E], ℝ → (γ → E) → (τ → E) → Prop),
  (∀ ρ ρ', ρ ≤ ρ' → ∀ (E : Type) [Field E] [NumberField E] J c y, full_setup_structure ρ E J c y → full_setup_structure ρ' E J c y) →
  (∀ (γ' : Type) [Fintype γ'] (X : transcendence_data_diophantine_approximation_framework_2) (c : γ ⊕ γ' → X.K) (y : τ → X.K) (T₀ : Fin X.s → τ),
    X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = y ∘ T₀ →
    IntermediateField.adjoin ℚ (Set.range (Sum.elim c y)) = ⊤ → ∃ (G : Finset X.K) (e : ℕ), ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (E : Type) [Field E] [NumberField E] (J : ℝ) (z : pointed_stalk_hom X.K E), (∀ g ∈ G, g ∈ z.A) →
        (∀ j, ht (z.val (c j)) ≤ ρ * J) → full_setup_structure ρ E J (fun j => z.val (c (.inl j))) (fun l => z.val (y l)) →
        height_bound_exists_diophantine_approximation_framework_2 e (η * J) fun i => z.val (X.T i)) →
  ∃ ρ > (0 : ℝ), ∀ (E : Type) [Field E] [NumberField E] (J : ℝ) (c : γ → E) (y : τ → E), 0 ≤ J →
    (∀ j, ht (c j) ≤ ρ * J) → ¬ full_setup_structure ρ E J c y
def main_result_hypotheses_implication : Prop :=
  dual_exists → height_bound_algebraic_independence.specialization_extension_height_bound_algebraic_independence_3 → height_bound_algebraic_independence.algebraicity_preservation → height_bound_algebraic_independence.algebraic_dependence_transfer_height_bound_algebraic_independence → nonexistence_of_good_approximation

def final_conclusion_assembly : Prop := archimedean_height_bound_statement → schwarz_mahler_type_bound_witt_vector_approximation_framework → minpoly_factorization_property → height_bound_specialization → height_bound_property_variable_type_construction → nonexistence_of_good_approximation →
  height_bound_algebraic_independence.adjoin_height_bound → uniform_height_bound_witt_vector_approximation_framework special_prime_degree_condition

end bounded_height_framework.independent_pair_structure
