module
public import Proofs.transcendence_wronskian_heights
public import Proofs.valuation_rigidity_spectrum

@[expose] public section

noncomputable section
namespace bounded_height_framework.V
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)

def ring_hom_from_pq {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def poly_eval_via_split_hom {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S := a.eval₂ (ring_hom_from_pq c x) Θ

def ideal_vanishes_at_point_diophantine_approximation_framework_2_2 {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) : Prop := ∀ g ∈ I, aeval c g = 0

def height_bound_exists_diophantine_approximation_framework_2 {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧ eval t H = 0

def logarithmic_height_sum_diophantine_approximation_framework_2 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

structure auxiliary_decomposition_data_height_bound_specialization (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace auxiliary_decomposition_data_height_bound_specialization
variable {γ σ ν ζ φ : Type} (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ)

def minimal_polynomial_condition_valuation_derivation_framework (I : Ideal (MvPolynomial γ ℤ)) : Prop := ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S),
  ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → ring_hom_from_pq c x 𝒜.D ≠ 0 → poly_eval_via_split_hom c x Θ 𝒜.W = 0 → poly_eval_via_split_hom c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def witt_vector_height_bounds (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (f : φ)
    (Q₀ : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (σ ⊕ ν) S) (Θ β : WittVector p S)
    (Z : main_hypothesis_structure_valuation_geometric_conditions_2 p ζ S), let c' := fun g => WittVector.map (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)
    (ring_hom_from_pq c' x 𝒜.D).coeff 0 ≠ 0 → poly_eval_via_split_hom c' x Θ 𝒜.W = 0 →
    (∀ i, ring_hom_from_pq c' x 𝒜.D * Z i = poly_eval_via_split_hom c' x Θ (𝒜.z f i)) → ring_hom_from_pq c' x 𝒜.D * β = poly_eval_via_split_hom c' x Θ (𝒜.β f) →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ Z R

def decomposition_existence_witt_vector_valuation_filtration_2 (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c →
    ∃ (m : ℕ) (Q A : Fin m → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : σ => n) (R : Fin m → φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n)
      (h : MvPolynomial σ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ map_stab p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ ∀ f, R i f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ 𝒜.witt_vector_height_bounds p n c f (Q i) (R i f)

def main_height_bound_statement_witt_vector_valuation_filtration_2 (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C : ℝ) : Prop := ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → ring_hom_from_pq c t 𝒜.D ≠ 0 → poly_eval_via_split_hom c t ϑ 𝒜.W = 0 → (∀ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (poly_eval_via_split_hom c t ϑ (𝒜.z (b w) i) / ring_hom_from_pq c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (poly_eval_via_split_hom c t ϑ (𝒜.z (a v) i) / ring_hom_from_pq c t 𝒜.D) ≤ 1) →
      δ * J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) a b →
      height_bound_exists_diophantine_approximation_framework_2 e (r * J) fun l => t (.inl l)
end auxiliary_decomposition_data_height_bound_specialization

def uniform_bound_property_diophantine_approximation_framework_2 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.minimal_polynomial_condition_valuation_derivation_framework I → 𝒜.decomposition_existence_witt_vector_valuation_filtration_2 I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.main_height_bound_statement_witt_vector_valuation_filtration_2 I d e δ C

def implicit_function_property {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c →
    IsUnit (ring_hom_from_pq c T 𝓜.dl) → poly_eval_via_split_hom c T Θ 𝓜.W = 0 → (∀ f, ring_hom_from_pq c T 𝓜.dl * v f = poly_eval_via_split_hom c T Θ (𝓜.el f)) →
    IsUnit (poly_eval_via_split_hom c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.lattice_elem_from_scalars 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, ring_hom_from_pq c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * ring_hom_from_pq c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * ring_hom_from_pq c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.lattice_elem_from_scalars β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.lattice_elem_from_scalars (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def nondegeneracy_property {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_structure_system_frame γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c →
    IsUnit (ring_hom_from_pq c T 𝓜.dl) → poly_eval_via_split_hom c T Θ 𝓜.W = 0 → (∀ f, ring_hom_from_pq c T 𝓜.dl * v f = poly_eval_via_split_hom c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * ring_hom_from_pq c T 𝓜.dl = 1 ∧ v e * poly_eval_via_split_hom c T Θ (Polynomial.derivative 𝓜.W) = 1

def diophantine_approximation_property_diophantine_approximation_framework_2_3 (𝒟 : Set ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : auxiliary_structure_system_frame γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          ring_hom_from_pq c t 𝓜.dl ≠ 0 → poly_eval_via_split_hom c t ϑ 𝓜.W = 0 → (∀ f, ring_hom_from_pq c t 𝓜.dl * v f = poly_eval_via_split_hom c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤ height_sum_diophantine_approximation_framework_2_2 (fun β => (v (𝓜.lattice_elem_from_scalars β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            height_bound_exists_diophantine_approximation_framework_2 e (r * J) t

def base_case_preserves_bounded_complexity_framework : Prop := uniform_finiteness_condition → uniform_bound_property_diophantine_approximation_framework_2 (· = 1)
def trivial_predicate_implication : Prop := uniform_bound_property_diophantine_approximation_framework_2 (· = 1) → uniform_bound_property_diophantine_approximation_framework_2 fun _ => True
def trivial_to_diophantine_implication : Prop := (uniform_bound_property_diophantine_approximation_framework_2 fun _ => True) → diophantine_approximation_property_diophantine_approximation_framework_2_3 Set.univ
def diophantine_to_covering_implication : Prop := ∀ 𝒟, diophantine_approximation_property_diophantine_approximation_framework_2_3 𝒟 → matrix_word_data 𝒟

theorem main_theorem_diophantine_approximation_framework_2 (bounded_degree_polynomial_representation_height_integrality_etal : base_case_preserves_bounded_complexity_framework) (cover : trivial_predicate_implication) (model : trivial_to_diophantine_implication) (field : diophantine_to_covering_implication) :
    all_degree_approximation := fun bound_with_fin_indices => field _ (model (cover (bounded_degree_polynomial_representation_height_integrality_etal bound_with_fin_indices)))

theorem secondary_theorem_diophantine_approximation_framework_2 (h : pointwise_linear_growth_bound) : uniform_linear_growth_bound := fun P m k N f hf d ε hε =>
  let ⟨U, hU⟩ := h P m k N f hf ε hε
  let ⟨C, hC⟩ := hU d
  ⟨U, C, hC⟩

end bounded_height_framework.V
