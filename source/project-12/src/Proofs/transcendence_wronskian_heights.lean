module
public import Proofs.diophantine_approx_bound_2
public import Proofs.diophantine_height_bounds_2
public import Proofs.height_data_rules

@[expose] public section

noncomputable section
namespace bounded_height_framework.V
open NumberField Height Module diophantine_approximation_height_bounds

def wronskian_determinant_diophantine_approximation_framework_2_2 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) :
    K := (Matrix.of fun a i => d a (u i) / u i).det

structure valuation_data_diophantine_approximation_framework_2 (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def valuation_data_diophantine_approximation_framework_2.val {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

open Classical in
def height_sum_diophantine_approximation_framework_2_2 {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)

structure transcendence_data_diophantine_approximation_framework_2 : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  κ : IntermediateField ℚ K
  fg_condition : κ.FG
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] transcendence_data_diophantine_approximation_framework_2.field transcendence_data_diophantine_approximation_framework_2.charZero

def uniform_finiteness_condition : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ J₀ Q : ℕ, number_field_smoothness d ι κ n s k J₀ Q

def dual_derivations_exist_diophantine_approximation_framework_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
  IsTranscendenceBasis κ T →
    ∃ D : Fin s → Derivation ℚ K K, (∀ i, ∀ x ∈ κ, D i x = 0) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0

def gamma_sequence_quadratic_weight : Prop := ∀ (X : transcendence_data_diophantine_approximation_framework_2) (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (shift_deriv : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), (∀ a i, u a i ≠ 0) →
  (∀ a, wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a) ≠ 0) →
    ∃ (ψ : X.K) (S G : Finset X.K) (N : ℕ), (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ ψ ∈ G ∧
      ∀ (F : Type) [Field F] (z : valuation_data_diophantine_approximation_framework_2 X.K F), (∀ g ∈ G, g ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ S, w (z.val c) ≤ μ) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)))) ≤ N * μ * w (z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)))) ≤ μ * w (z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ι ∘ u a ∘ e))))

def matrix_word_data (𝒟 : Set ℕ) : Prop := ∀ (X : transcendence_data_diophantine_approximation_framework_2), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ d ∈ 𝒟, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : valuation_data_diophantine_approximation_framework_2 X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J ≤ height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ c * J) ∧
            MvPolynomial.eval (fun i => z.val (X.T i)) H = 0

def height_upper_bound_property_diophantine_approximation_framework_2 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.determinant_ratio (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : valuation_data_diophantine_approximation_framework_2 P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|)

def roth_type_property (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.decomposition_property m k (f i)) →
  ∀ ε > 0, ∃ U : P.FinitelyGeneratedSubalgebra f, ∀ d ∈ 𝒟, ∃ C : ℝ, P.height_bound_property m k U d ε fun L => C * (1 + L)

def singleton_degree_approximation : Prop := uniform_finiteness_condition → ∀ d, matrix_word_data {d}
def all_degree_approximation : Prop := uniform_finiteness_condition → matrix_word_data Set.univ
def iterated_growth_contradiction : Prop := dual_derivations_exist_diophantine_approximation_framework_2 → gamma_sequence_quadratic_weight → ∀ 𝒟, matrix_word_data 𝒟 → height_upper_bound_property_diophantine_approximation_framework_2 𝒟 fun C L => C * (1 + L)
def height_bound_to_roth : Prop := ∀ 𝒟, (height_upper_bound_property_diophantine_approximation_framework_2 𝒟 fun C L => C * (1 + L)) → roth_type_property 𝒟
def single_degree_to_roth : Prop := (∀ d, height_upper_bound_property_diophantine_approximation_framework_2 {d} fun C L => L + C) → affine_slope_growth_bound_diophantine_approximation_height_bounds
def final_implication_diophantine_approximation_framework_2 : Prop := uniform_linear_growth_bound → algebraic_independent_lower_bound
def prop_implication_a_diophantine_approximation_framework_2 : Prop := uniform_linear_growth_bound → homogeneous_polynomial_height_bound_conjecture
def conjecture_C_diophantine_approximation_framework_2 : Prop := algebraic_independent_lower_bound → nondivisible_polynomial_existence
def arith_definability_transfer : Prop := (uniform_linear_growth_bound → bounded_height_for_all_epsilon) ∧ (affine_slope_growth_bound_diophantine_approximation_height_bounds → uniform_height_bound_exists_diophantine_approximation_height_bounds)

theorem conclude_diophantine_approximation_framework_2_2 (bound_with_fin_indices : uniform_finiteness_condition) (dual : dual_derivations_exist_diophantine_approximation_framework_2) (contraction : gamma_sequence_quadratic_weight) (gate : singleton_degree_approximation)
    (no_nontrivial_conic_square_solution : iterated_growth_contradiction) (sigma_type_weight_level_sets : height_bound_to_roth) : uniform_linear_growth_bound := fun P m k N f hf d ε hε =>
  let ⟨U, hU⟩ := sigma_type_weight_level_sets _ (no_nontrivial_conic_square_solution dual contraction _ (gate bound_with_fin_indices d)) P m k N f hf ε hε
  let ⟨C, hC⟩ := hU d rfl
  ⟨U, C, hC⟩

theorem conclude_diophantine_approximation_framework_2_3 (bound_with_fin_indices : uniform_finiteness_condition) (dual : dual_derivations_exist_diophantine_approximation_framework_2) (contraction : gamma_sequence_quadratic_weight) (gate : all_degree_approximation)
    (no_nontrivial_conic_square_solution : iterated_growth_contradiction) (sigma_type_weight_level_sets : height_bound_to_roth) : pointwise_linear_growth_bound := fun P m k N f hf ε hε =>
  let ⟨U, hU⟩ := sigma_type_weight_level_sets _ (no_nontrivial_conic_square_solution dual contraction _ (gate bound_with_fin_indices)) P m k N f hf ε hε
  ⟨U, fun d => hU d trivial⟩

end bounded_height_framework.V
