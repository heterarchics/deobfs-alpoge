import Proofs.norm_compatible_places
import Proofs.empty_module_3
import Proofs.derivation_extension_bounds

noncomputable section
namespace bounded_height_framework.independent_pair_structure.bounded_model_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Height Module diophantine_approximation_height_bounds V V.height_bound_assembly V.algebraic_independence_bounding V.algebraic_independence_bounding.Field V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)
open Fintype (card)
variable (G : ℕ → ℕ)

def bounded_degree_witt_vector_property (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.unramified_condition I →
    bounded_coefficient_condition_witt_vector_approximation_framework 𝒜 I n k e → n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g → is_good_parameter g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ main_estimate_condition 𝒜 I d e δ C r ρ

def main_existence_property_height_bounds_and_ax_schwarz_zilber : Prop := ∀ (γ Φ B ψ ζ : Type) [Fintype γ] [Fintype Φ] [Fintype B] [Fintype ψ] [Nonempty ψ] [Fintype ζ] (s : ℕ)
  (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) (β : ψ → Φ) (z : ψ → ζ → Option Φ) (n g : ℕ),
  implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I → system_size_bound g 𝓜 → 0 < n →
  ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → bounded_height_witt_vector_condition 𝓜 β z p n k c →
      ∃ (m : ℕ) (A : Fin m → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n) (R : Fin m → ψ × Φ → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ ⊕ Option Φ => n)
        (h : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e ∧ ∀ f, R i f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 e) ∧
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] T Θ (v : tree_truncation_data p Φ S),
          graded_valuation_witt_vectors.is_common_zero_point 𝓜 (fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)) T Θ v →
          ∃ q : Fin m → S, (∀ i f, q i = witt_vector_coefficient_evaluation (v (β f.1) ^ a * v f.2 ^ D') (R i f)
              (Sum.elim (fun j => (z f.1 j).elim 0 v) fun o => o.elim 1 v * v (𝓜.inv f.2))) ∧
            ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (map_stab p (fun _ : Fin s => n) _ h) = ∑ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (A i) * q i

def specialization_property_height_bounds_and_ax_schwarz_zilber : Prop := ∀ (g : ℕ) (X : transcendence_data_diophantine_approximation_framework_2) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (𝒢 : Finset X.K), field_extension_data g X y c w → bounded_family_operations g y 𝒢 → 0 < X.s →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ X.s Φ Unit) (ϑ : X.K) (v : Φ → X.K) (A : Subring X.K) (hc : ∀ j, c j ∈ A)
      (boolean_component_weight : ∀ f, v f ∈ A), system_size_bound (G g) 𝓜 ∧ bounded_dependence_with_constant (G g) y ϑ ∧ (∀ f, bounded_dependence_with_constant (G g) y (v f)) ∧
      implicit_function_property 𝓜 (integral_over_ideal.bounded_coeff_set c) ∧ nondegeneracy_property 𝓜 (integral_over_ideal.bounded_coeff_set c) ∧ graded_valuation_witt_vectors.is_common_zero_point 𝓜 c X.T ϑ v ∧
      (∀ x ∈ 𝒢, x = 0 ∨ ∃ f, v f = x) ∧
      ∀ (S : Type) [CommRing S] (c' : γ → S) T Θ (v' : Φ → S), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (integral_over_ideal.bounded_coeff_set c) c' →
        graded_valuation_witt_vectors.is_common_zero_point 𝓜 c' T Θ v' → ∃ χ : A →+* S, (∀ j, χ ⟨c j, hc j⟩ = c' j) ∧ ∀ f, χ ⟨v f, boolean_component_weight f⟩ = v' f

def nonvanishing_witt_property (X : transcendence_data_diophantine_approximation_framework_2) (S 𝒢 : Finset X.K) {ψ ζ : Type} (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ) : Prop :=
  (∀ y ∈ S, y ∈ X.κ) ∧ ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : X.K → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
    ∃ (m : ℕ) (R : Fin m → ψ → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ => n), (∀ i f, R i f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω] (A : Subring X.K) (χ : A →+* WittVector p Ω)
        (hβ : ∀ f, β f ∈ A) (hz : ∀ f j, z f j ∈ A) (hT : ∀ i, X.T i ∈ A), (∀ y ∈ 𝒢, y ∈ A) →
        (∀ y ∈ S, ∃ hy : y ∈ A, χ ⟨y, hy⟩ = WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω) (c y)) →
        ∃ q : Fin m → Ω, (∀ i f, q i = witt_vector_coefficient_evaluation (χ ⟨β f, hβ f⟩) (R i f) fun j => χ ⟨z f j, hz f j⟩) ∧
          (Function.Injective (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin X.s => n) fun i => χ ⟨X.T i, hT i⟩) → q ≠ 0)

def height_bound_property_height_bounds_and_ax_schwarz_zilber : Prop := ∀ (g : ℕ) (X : transcendence_data_diophantine_approximation_framework_2) (τ γ ι ψ ζ : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  [Fintype ψ] [Fintype ζ] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (β : ψ → X.K) (z : ψ → ζ → X.K) (n k : ℕ)
  (S 𝒢 : Finset X.K), field_extension_data g X y c w → n + k + card ψ + card ζ ≤ g → bounded_family_operations g y S → bounded_family_operations g y 𝒢 →
    (∀ f, β f ≠ 0 ∧ bounded_dependence_with_constant g y (β f) ∧ ∀ j, bounded_dependence_with_constant g y (z f j)) → 0 < n → nonvanishing_witt_property X S 𝒢 β z n k →
    ∃ 𝒢' : Finset X.K, bounded_family_operations (G g) y 𝒢' ∧ ∀ (E : Type) [Field E] [NumberField E] (g₁ g₂ : ℕ) (δ C r : ℝ),
      g + finrank ℚ E ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ → g₁ ≤ g₂ → 1 ≤ g₂ * r → ∀ (x : pointed_stalk_hom X.K E) (J : ℝ)
        (a : InfinitePlace E → ψ) (b : FinitePlace E → ψ), (∀ f ∈ 𝒢', f ∈ x.A) →
        G g₂ * (1 + Real.log |(discr E : ℝ)|) ≤ J → (∀ j, G g₂ * ht (x.val (c j)) ≤ J) → (∀ l, ht (x.val (w l)) ≤ C * J) →
        (∀ (v : FinitePlace E) j, v (x.val (z (b v) j)) ≤ 1) → (∀ (v : InfinitePlace E) j, v (x.val (z (a v) j)) ≤ 1) →
        δ * J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => x.val (β f)) a b → height_bound_exists_diophantine_approximation_framework_2 (G g₁) (r * J) fun i => x.val (X.T i)

def teichmuller_coefficient_bound : Prop := ∀ n d : ℕ, ∃ c ≤ G (n + d), ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g a : Fin d → η) (θ : WittVector p S),
    θ ^ d + ∑ j, x (g j) * θ ^ (j : ℕ) = 0 →
    let u := ((d : WittVector p S) * θ ^ (d - 1) + ∑ j, x (g j) * ((j : ℕ) * θ ^ ((j : ℕ) - 1))).coeff 0
    IsUnit u → ∀ j < n, u ^ (n * j * p ^ j) * (∑ i, x (a i) * θ ^ (i : ℕ)).coeff j ∈
      auxiliary_decomposition_data_height_bound_specialization.witt_filter_submodule p K n (fun o : Option η => o.elim (WittVector.teichmuller p (θ.coeff 0)) x) (c * (p : ℝ) ^ (j + 1) / p ^ n)

def polynomial_factorization_bound_height_bounds_and_ax_schwarz_zilber : Prop := ∀ n d k : ℕ, 0 < n → ∃ k' ≤ G (n + d + k), ∀ (p : ℕ) [Fact p.Prime], d < p → ∀ (η : Type) [Fintype η]
  (R : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : η => n), R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k → ∃ R' : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin d ⊕ η × Fin d => n,
    R' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k' ∧ ∀ (Ω : Type) [Field Ω] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω] (θ : Fin d → WittVector p Ω)
      (a : η × Fin d → WittVector p Ω),
      let g := ∏ s, (Polynomial.X - Polynomial.C (θ s))
      ∏ s, witt_vector_coefficient_evaluation ((Polynomial.derivative g).eval (θ s) ^ (n ^ 2 * k)) R (fun l => ∑ j, a (l, j) * θ s ^ (j : ℕ)) =
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (Sum.elim (fun j : Fin d => g.coeff j) a) R'

def coefficient_arithmetic_closure_under_minpoly : Prop := ∀ (g : ℕ) (X : transcendence_data_diophantine_approximation_framework_2) (τ γ ι L : Type) [Fintype τ] [Fintype γ] [Fintype ι] [Field L]
  [Algebra X.K L] [FiniteDimensional X.K L] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (θ : L), field_extension_data g X y c w →
    finrank X.K L ≤ g → IntermediateField.adjoin X.K {θ} = ⊤ → bounded_dependence_with_constant g (algebraMap X.K L ∘ y) θ →
    ∀ a : Fin (finrank X.K L) → X.K, bounded_dependence_with_constant g (algebraMap X.K L ∘ y) (∑ j, a j • θ ^ (j : ℕ)) →
      ∀ j, bounded_dependence_with_constant (G g) y (a j)

def schanuel_linear_independence_dichotomy : Prop := ∀ (g : ℕ) (X : transcendence_data_diophantine_approximation_framework_2) (τ γ ι L μ : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  [Field L] [Algebra X.K L] [FiniteDimensional X.K L] [Fintype μ] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (x : μ → L),
  field_extension_data g X y c w → card μ ≤ g → (∀ i, bounded_dependence_with_constant g (algebraMap X.K L ∘ y) (x i)) →
    (∃ (h : μ → L) (i₀ : μ), h i₀ = 1 ∧ ∑ i, h i * x i = 0 ∧ ∀ i, bounded_dependence_with_constant (G g) (algebraMap X.K L ∘ y) (h i) ∧
      ∃ q : Polynomial X.κ, q.Monic ∧ q.natDegree ≤ G g ∧ (∀ j, bounded_dependence_with_constant (G g) y (q.coeff j : X.K)) ∧
        (q.map X.κ.subtype).aeval (h i) = 0) ∨
    (∀ h : μ → L, (∀ i, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (h i) = 0) → ∑ i, h i * x i = 0 → h = 0) ∧
    ∃ H : Finset L, bounded_family_operations (G g) (algebraMap X.K L ∘ y) H ∧ ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
      (z : pointed_stalk_hom L Ω), (∀ f ∈ H, f ∈ z.A) → (∀ j, z.val (algebraMap _ L (c j)) ∈ Set.range (algebraMap k Ω)) →
      AlgebraicIndependent k (fun i => z.val (algebraMap _ L (X.T i))) → LinearIndependent k fun i => z.val (x i)

def ax_schwarz_zilber_main_statement : Prop := ∀ (γ σ ν ζ φ ψ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  [Fintype ψ] (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d g : ℕ) (X : transcendence_data_diophantine_approximation_framework_2) (L : Type)
  [Field L] [Algebra X.K L] (c : γ → X.K) (t : σ ⊕ ν → L) (ϑ : L)
  (τ γ' ι : Type) [Fintype τ] [Fintype γ'] [Fintype ι] (y : τ → X.K) (c₀ : γ' → X.K) (w : ι → X.K), field_extension_data g X y c₀ w →
    n + k + e + p₀ + d + card γ + card σ + card ν + card ζ + card φ + card ψ ≤ g → is_good_parameter g 𝒜 →
    (∀ j, bounded_dependence_with_constant g y (c j)) → (∀ l, bounded_dependence_with_constant g (algebraMap X.K L ∘ y) (t l)) → bounded_dependence_with_constant g (algebraMap X.K L ∘ y) ϑ →
    0 < n → 0 < d → 𝒜.unramified_condition I → approximation_data_existence 𝒜 I n k e p₀ →
    finrank X.K L = d → (∀ g, c g ∈ X.κ) → ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c →
    let c' := fun g => algebraMap X.K L (c g)
    let β := fun f => poly_eval_via_split_hom c' t ϑ (𝒜.β f) / ring_hom_from_pq c' t 𝒜.D
    poly_eval_via_split_hom c' t ϑ 𝒜.W = 0 → ring_hom_from_pq c' t 𝒜.D ≠ 0 → (∀ f, β f ≠ 0) →
    (∀ H : MvPolynomial σ L, H.totalDegree ≤ e →
      (∀ α, ∃ q : Polynomial X.κ, q ≠ 0 ∧ (q.map X.κ.subtype).aeval (H.coeff α) = 0) →
      eval (fun l => t (.inl l)) H = 0 → H = 0) →
    ∀ κ : ψ → reduction_problem_data X.K L d fun f i => poly_eval_via_split_hom c' t ϑ (𝒜.z f i) / ring_hom_from_pq c' t 𝒜.D, (∀ j, (κ j).action_2 β (n * k) ≠ 0) →
      (∀ j i, bounded_dependence_with_constant g y ((κ j).sub_fin_succ i)) → ∃ k' ≤ G g, ∃ S 𝒢, bounded_family_operations (G g) y S ∧ bounded_family_operations (G g) y 𝒢 ∧
        nonvanishing_witt_property X S 𝒢 (fun j => (κ j).power_param β (n * k) (n ^ 3 * k)) (fun j => (κ j).sub_fin_succ) n k'

def number_field_approximation_bound_height_bounds_and_ax_schwarz_zilber : Prop := ∀ d : ℕ, ∃ C ≤ (G d : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L → (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤ L + C * (1 + Real.log |(discr F : ℝ)|)

def relative_ax_schwarz_descent : Prop := ∀ (φ ζ : Type) [Fintype φ] [Fintype ζ] (d₀ N M g : ℕ) (C : ℝ), 0 < N →
  card φ + card ζ + d₀ + N + M ≤ g → C ≤ g → ∃ C' ≤ (G g : ℝ),
  ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrank ℚ F = d₀ →
    (∀ 𝔭 : Ideal (𝓞 E), 𝔭.IsMaximal → finrank E F ^ 2 < Ideal.absNorm 𝔭) → 1 ≤ J → Real.log |(discr F : ℝ)| ≤ C * J →
    (∀ f i, ht (z f i) ≤ C * J) → (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (w : InfinitePlace F) i, w (z (a w) i) ≤ 1) →
    ∃ (κ : Fin 3 → reduction_problem_data E F (finrank E F) z) (b' : FinitePlace E → Fin 3),
      (∀ j, (κ j).action_2 β N ≠ 0 ∧ ht (κ j).θ ≤ C' * J ∧ ∀ f, ht ((κ j).ε f) ≤ C' * J) ∧
      (∀ (v : FinitePlace E) i, v ((κ (b' v)).sub_fin_succ i) ≤ 1) ∧ (∀ (v : InfinitePlace E) i, v ((κ 0).sub_fin_succ i) ≤ 1) ∧
      logarithmic_height_sum_diophantine_approximation_framework_2 β a b - M * Real.log |(discr F : ℝ)| - C' ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun j => (κ j).power_param β N M) (fun _ => 0) b'

def primitive_element_height_bound_height_bounds_and_ax_schwarz_zilber : Prop := ∀ d₀ : ℕ, ∃ C ≤ (G d₀ : ℝ), ∀ (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F], finrank ℚ F = d₀ →
    (∀ (θ : F) (a : Fin (finrank E F) → E), IntermediateField.adjoin E {θ} = ⊤ →
      ∀ j, ht (a j) ≤ C * (1 + ht θ + ht (∑ i, a i • θ ^ (i : ℕ)))) ∧
    ∀ (s : Set E) (L : ℝ), 0 ≤ L → IntermediateField.adjoin ℚ s = ⊤ → (∀ y ∈ s, ht y ≤ L) →
      Real.log |(discr E : ℝ)| ≤ C * (1 + L)

def height_descent_on_schemes : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : galois_descent_data_galois_descent_heights σ)
  (c : S.γ → F) (t : σ → F), card σ ≤ g → S.size_bound_class g → S.tale_point_data c t →
  (has_small_degree_annihilator g (S.image_of_e_as_finset c t) → ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.size_bound_class (G g) ∧ S'.tale_point_data c' t ∧
    Set.range c' = Set.range c ∧ (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (height_bound_exists_diophantine_approximation_framework_2 g r fun i : S.T => t i) → ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.size_bound_class (G g) ∧ S'.tale_point_data c' t ∧
    (∀ j, ∃ j', c' j' = c j) ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def step_down_property : Prop := ∀ G G', level_relation 2 G G' → height_descent_on_schemes G → ∀ (g₀ : ℕ) (γ τ E : Type) [Fintype γ] [Fintype τ]
  [Field E] [NumberField E] (J : ℝ) (c : γ → E) (y : τ → E), card γ + card τ ≤ g₀ → (∀ j, G' g₀ * ht (c j) ≤ J) → 0 ≤ J →
    ¬ ∀ (g g' : ℕ) (r : ℝ) (S : galois_descent_data_galois_descent_heights τ) (c' : S.γ → E), g₀ ≤ g → g ≤ g' → G g' ≤ G' g₀ → 1 ≤ g' * r → S.size_bound_class g →
      S.tale_point_data c' y → (∀ j, ∃ j', c' j' = c j) → (∀ j', G g' * ht (c' j') ≤ J) →
      has_small_degree_annihilator (G g) (S.image_of_e_as_finset c' y) ∨ height_bound_exists_diophantine_approximation_framework_2 (G g) (r * J) fun i : S.T => y i

def ax_schwarz_zilber_conclusion {γ σ ν ζ φ : Type} (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e B : ℕ) (δ C r ρ : ℝ)
    (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → good F →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C * J → ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → ring_hom_from_pq c t 𝒜.D ≠ 0 → poly_eval_via_split_hom c t ϑ 𝒜.W = 0 → (∀ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (poly_eval_via_split_hom c t ϑ (𝒜.z (b w) i) / ring_hom_from_pq c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (poly_eval_via_split_hom c t ϑ (𝒜.z (a v) i) / ring_hom_from_pq c t 𝒜.D) ≤ 1) →
      δ * J + B * Real.log |(discr F : ℝ)| ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) a b →
      height_bound_exists_diophantine_approximation_framework_2 e (r * J) fun l => t (.inl l)

def ideal_generated_by_bounded_polynomials (g : ℕ) {γ : Type} (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ s : Set (MvPolynomial γ ℤ), (∀ f ∈ s, main_estimates_and_descent g f) ∧ I = Ideal.span s

def ax_schwarz_zilber_existence (good : ∀ (F : Type) [Field F] [NumberField F], Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e p₀ d g : ℕ) (δ C r : ℝ), 0 < n → 0 < k → 𝒜.unramified_condition I →
    approximation_data_existence 𝒜 I n k e p₀ → n + k + e + p₀ + d + card γ + card σ + card ν + card ζ + card φ ≤ g → is_good_parameter g 𝒜 → ideal_generated_by_bounded_polynomials g I →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ ax_schwarz_zilber_conclusion 𝒜 I d e (n ^ 3 * k) δ C r ρ good

def lift_preserves_triviality : Prop := ∀ G G', Lift G G' → integral_witt_transfer_k G → existence_of_numerator_denominator_decomposition G → degree_one_factorization_existence G →
  specialization_height_bound_teichmuller_lift_construction G → height_bound_from_witness G → bounded_degree_witt_vector_property G' (· = 1)
def lift_preserves_universal_triviality : Prop := ∀ G G', Lift G G' → teichmuller_lift_property_teichmuller_lift_construction G → exists_integer_polynomial_satisfying_two_properties G → algebra_extension_with_polynomial G →
  bounded_degree_witt_vector_property G (· = 1) → bounded_degree_witt_vector_property G' fun _ => True
def lift_preserves_property_2 : Prop := ∀ G G', Lift G G' → teichmuller_lift_property_teichmuller_lift_construction G → perturbation_approximation_property_teichmuller_lift_construction G → polynomial_decomposition_bound G →
  main_existence_property_height_bounds_and_ax_schwarz_zilber G'
def lift_preserves_property : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → field_minimal_polynomial G → specialization_property_height_bounds_and_ax_schwarz_zilber G'
def lift_preserves_property_4 : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → field_height_bound_field_extension_transfer G → specialization_property_height_bounds_and_ax_schwarz_zilber G →
  main_existence_property_height_bounds_and_ax_schwarz_zilber G → (bounded_degree_witt_vector_property G fun _ => True) → height_bound_property_height_bounds_and_ax_schwarz_zilber G'
def lift_preserves_eight_properties : Prop := ∀ G G', level_relation 1 G G' → approximate_divisibility G → size_bound_class.entropy_admissibility G → field_derivation_closure G →
  teichmuller_coefficient_bound G' ∧ polynomial_factorization_bound_height_bounds_and_ax_schwarz_zilber G' ∧ coefficient_arithmetic_closure_under_minpoly G' ∧ schanuel_linear_independence_dichotomy G' ∧ number_field_approximation_bound_height_bounds_and_ax_schwarz_zilber G' ∧ relative_ax_schwarz_descent G' ∧
    primitive_element_height_bound_height_bounds_and_ax_schwarz_zilber G' ∧ height_descent_on_schemes G'
def lift_preserves_property_height_bounds_and_ax_schwarz_zilber : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → polynomial_factorization_bound_height_bounds_and_ax_schwarz_zilber G → coefficient_arithmetic_closure_under_minpoly G →
  schanuel_linear_independence_dichotomy G → ax_schwarz_zilber_main_statement G'
def lift_preserves_relation_under_hypothesis : Prop := step_down_property → ∀ G G', level_relation 3 G G' → size_bound_class.entropy_admissibility G →
  V.height_bound_framework_2.transcendence_height_bounds.polynomial_root_preservation G → field_specialization_transfer G → field_nonvanishing_polynomial G →
  field_height_bound_field_extension_transfer G → height_bound_from_witness G → height_bound_property_height_bounds_and_ax_schwarz_zilber G → ax_schwarz_zilber_main_statement G → coefficient_arithmetic_closure_under_minpoly G →
  schanuel_linear_independence_dichotomy G → relative_ax_schwarz_descent G → primitive_element_height_bound_height_bounds_and_ax_schwarz_zilber G → lift_chain_structure G height_descent_on_schemes → ax_schwarz_zilber_existence G' special_prime_degree_condition
def lift_preserves_trivial_relation : Prop := ∀ G G', Lift G G' → ax_schwarz_zilber_existence G special_prime_degree_condition → ax_schwarz_zilber_existence G' fun _ _ _ => True

end bounded_height_framework.independent_pair_structure.bounded_model_framework
