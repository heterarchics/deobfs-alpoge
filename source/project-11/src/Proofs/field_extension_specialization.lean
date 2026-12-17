import Proofs.derivation_wronskian
import Proofs.bounded_system_height
import Proofs.valuation_integral_transfer
import Proofs.auxiliary_height_bound

noncomputable section

namespace multivariate_polynomial_homogeneous.height_bound_main.Field

open _root_.diophantine_approximation_height_bounds NumberField Height MvPolynomial Module
open Fintype (card)
open multivariate_polynomial_homogeneous.recursive_system_structure (polynomial_coefficient_vanishing_integral_over_ideal ideal_of_evaluation_map)

structure field_extension_data_structure (g : ℕ) (X : differential_algebra_data) {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = bounded_height_framework.V.algebraic_independence_bounding.gen c
  top : bounded_height_framework.V.algebraic_independence_bounding.gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g y (c j)) ∧ (∀ l, bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g y (w l)) ∧
    ∀ i, bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g y (X.T i)

def _root_.bounded_height_framework.V.algebraic_independence_bounding.Field.bounded_size_set_field (g : ℕ) {τ K : Type} [Field K] (y : τ → K) (S : Finset K) : Prop :=
  S.card ≤ g ∧ ∀ x ∈ S, bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g y x

variable (G : ℕ → ℕ)

def cramer_derivation_jacobian : Prop :=
  ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (x : ι → F), bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K),
      bounded_height_framework.V.algebraic_independence_bounding.gen w = ⊤ ∧ bounded_height_framework.V.algebraic_independence_bounding.zero_preserving_map w x ∧ (∀ i ∉ T, aeval w (ρ i) = 0) ∧
        AlgebraicIndependent ℚ fun t : T => w t

def specialization_transfer : Prop :=
  ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (w : ι → K) (x : ι → F), bounded_height_framework.V.algebraic_independence_bounding.zero_preserving_map w x → (∀ i ∉ T, aeval w (ρ i) = 0) →
      bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T ρ x → bounded_height_framework.V.algebraic_independence_bounding.jacobian_nondegeneracy_algebraic_independence_bounding T ρ w

def _root_.bounded_height_framework.V.algebraic_independence_bounding.Field.implicit_function_field_construction : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    [CharZero F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : algebraic_system σ) (x : σ ⊕ ν → F)
    (v : σ → σ ⊕ ν → F) (c : S.γ → F),
    card (σ ⊕ ν) ≤ g → (∀ i, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent g (ρ i)) → S.system_height_bounded g →
        bounded_height_framework.V.algebraic_independence_bounding.trivial_square_zero_spec ρ x v →
        S.system_solution_condition c (x ∘ .inl) →
      ∃ (X : differential_algebra_data) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T),
        (∀ i, X.T i = x' (.inl (T i))) ∧
          field_extension_data_structure (G g) X (S.combined_coefficient_map_height_bound_main_2 c' (x' ∘ .inl)) c' x' ∧
          bounded_height_framework.V.algebraic_independence_bounding.zero_preserving_map (Sum.elim c' x') (Sum.elim c x) ∧ ∀ i, aeval x' (ρ i) = 0

def jacobian_criterion_derivations : Prop :=
  ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K] [CharZero K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K), bounded_height_framework.V.algebraic_independence_bounding.gen x = ⊤ →
      (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
        AlgebraicIndependent ℚ (x ∘ .inl) →
          ∃ shift_deriv : Basis σ K (Derivation ℚ K K), bounded_height_framework.V.algebraic_independence_bounding.trivial_square_zero_spec ρ x fun s l => shift_deriv s (x l)

def _root_.bounded_height_framework.V.algebraic_independence_bounding.Field.good_polynomial_nonvanishing : Prop :=
  ∀ (E : bounded_height_framework.V.algebraic_independence_bounding.alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (𝒢 : Finset E.K),
    E.good_tuple_structure_truncated_gauge_approximation g w → bounded_height_framework.V.algebraic_independence_bounding.gen w = ⊤ → bounded_height_framework.V.algebraic_independence_bounding.Field.bounded_size_set_field g E.y 𝒢 →
      ∃ h : MvPolynomial ι ℤ, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent (G g) h ∧ aeval w h ≠ 0 ∧
      ∀ (F : Type) [Field F] (w' : ι → F), bounded_height_framework.V.algebraic_independence_bounding.zero_preserving_map w w' → aeval w' h ≠ 0 →
        ∃ z : bounded_height_framework.V.ring_hom_extension_data E.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l

def height_bound_for_specializations : Prop :=
  ∀ (E : bounded_height_framework.V.algebraic_independence_bounding.alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (S : Finset E.K),
    E.good_tuple_structure_truncated_gauge_approximation g w → bounded_height_framework.V.algebraic_independence_bounding.Field.bounded_size_set_field g E.y S → (∀ f ∈ S, f ∈ bounded_height_framework.V.algebraic_independence_bounding.gen w) → ∃ 𝒢 : Finset E.K,
        bounded_height_framework.V.algebraic_independence_bounding.Field.bounded_size_set_field (G g) E.y 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : bounded_height_framework.V.ring_hom_extension_data E.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
        ∀ f ∈ S, ht (z.val f) ≤ G g * (1 + ∑ l, ht (z.val (w l)))

def derivation_preserves_goodness : Prop :=
  ∀ (g : ℕ) (X : differential_algebra_data) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (D : Derivation ℚ X.K X.K),
      field_extension_data_structure g X y c w →
      (∀ j, bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g y (D (c j))) → (∀ i, bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g y (D (X.T i))) →
        ∀ x, bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g y x → bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant (G g) y (D x)

def existence_separable_polynomial_field : Prop :=
  ∀ (g : ℕ) (X : differential_algebra_data) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), field_extension_data_structure g X y c w →
      ∃ (ϑ : X.K) (W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant (G g) y ϑ ∧
        bounded_height_framework.V.algebraic_independence_bounding.bounded_univariate_poly_of_mv (G g) W ∧ W.Monic ∧ polynomial_eval_via_hom c X.T ϑ W = 0 ∧
        polynomial_eval_via_hom c X.T ϑ (Polynomial.derivative W) ≠ 0 ∧
        polynomial_coefficient_vanishing_integral_over_ideal c X.T ϑ W ∧
        ∀ g' ≥ g, ∀ x : X.K, bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g' y x → ∃ q a,
          bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent (G g') q ∧ bounded_height_framework.V.algebraic_independence_bounding.bounded_univariate_poly_of_mv (G g') a ∧
          mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c X.T q ≠ 0 ∧ mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c X.T q * x = polynomial_eval_via_hom c X.T ϑ a

def discriminant_derivative_relation : Prop :=
  ∀ (g : ℕ) (X : differential_algebra_data) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), field_extension_data_structure g X y c w →
      ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
        (∀ i, bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g y (η i) ∧ bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g y (η' i)) →
        determinant_ratio X.D η ≠ 0 → determinant_ratio X.D η' ≠ 0 → (∀ i ≠ i₀, η' i = η i) →
          ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent (G g) P ∧
            mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (fun o => o.elim (η' i₀) η) P = 0 ∧
            mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
            mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
            determinant_ratio X.D η' * η' i₀ * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c
                (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
              -(determinant_ratio X.D η * η i₀ *
                mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def reduction_tree_existence : Prop :=
  ∀ (X : differential_algebra_data), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β, determinant_ratio X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K)
      (root : B') (par : B' → B') (rk : B' → ℕ) (pos : B' → Fin X.s),
      card B' ≤ 1 + (X.s + 1) * card B ∧ (∀ β i, η β i = X.T i ∨ ∃ β' i', η β i = ξ β' i') ∧
        η root = X.T ∧ determinant_ratio X.D X.T * ∏ i, X.T i = 1 ∧
        (∀ β, determinant_ratio X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
        (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
        ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def matrix_factorization_existence_field : Prop :=
  ∀ (g : ℕ) (X : differential_algebra_data) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), field_extension_data_structure g X y c w → 0 < X.s →
    ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K), card B ≤ g →
      (∀ β i, bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g y (ξ β i)) → (∀ β, determinant_ratio X.D (ξ β) ≠ 0) →
        ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : number_field_height_closure.recursive_system_structure γ X.s Φ B')
          (ϑ : X.K) (v : Φ → X.K), height_bounded_system (G g) 𝓜 ∧ bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant (G g) y ϑ ∧
          (∀ f, bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant (G g) y (v f)) ∧ root_system_properties_multivariate_polynomial_homogeneous 𝓜 (ideal_of_evaluation_map c) ∧
          existence_of_special_elements_multivariate_polynomial_homogeneous 𝓜 (ideal_of_evaluation_map c) ∧ mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c X.T 𝓜.dl ≠ 0 ∧
          polynomial_eval_via_hom c X.T ϑ 𝓜.W = 0 ∧
          (∀ f, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c X.T 𝓜.dl * v f = polynomial_eval_via_hom c X.T ϑ (𝓜.el f)) ∧
          (∀ β', v (𝓜.lattice_elem_from_scalars β') * determinant_ratio X.D (v ∘ 𝓜.fr β') = 1) ∧
          ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def lattice_counting_bound_field : Prop :=
  ∀ (g : ℕ) (X : differential_algebra_data) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), field_extension_data_structure g X y c w → 0 < X.s →
    ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K), card B ≤ g →
      (∀ β i, bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g y (ξ β i)) → (∀ β, determinant_ratio X.D (ξ β) ≠ 0) →
        ∃ 𝒢 : Finset X.K, bounded_height_framework.V.algebraic_independence_bounding.Field.bounded_size_set_field (G g) y 𝒢 ∧
          ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ →
          C ≤ g₁ → ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ),
            g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r → ∀ (z : bounded_height_framework.V.ring_hom_extension_data X.K F) (J : ℝ),
              (∀ f ∈ 𝒢, f ∈ z.A) →
              G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g₂ * ht (z.val (c j)) ≤ J) →
              (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
                δ * finrank ℚ F * J ≤
                  bounded_height_framework.V.weighted_log_height
                      (fun β => z.val (determinant_ratio X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
                  multivariate_polynomial_homogeneous.small_height_root_exists (G g₁) (r * J) fun i => z.val (X.T i)

def transcendence_basis_jacobian : Prop :=
  ∀ (X : differential_algebra_data) (γ : Type) [Fintype γ] (c : γ → X.K), X.κ = bounded_height_framework.V.algebraic_independence_bounding.gen c →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (shift_deriv : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∃ (k m : ℕ) (e : Fin k ⊕ Fin X.s ≃ Fin n)
        (δ : Fin k → Derivation ℚ X.K X.K) (ψ : X.K) (j : Fin m → γ), ψ ≠ 0 ∧
        IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T) ∧
        (∀ a, derivation_logarithmic_matrix.derivation_stable_on_subfield X.κ (δ a) ∧ (∀ i, δ a (X.T i) = 0) ∧
          ∀ b, δ a (c (j b)) = 0 ∨ δ a (c (j b)) = 1) ∧
        ∀ u : Fin n → K₀,
          derivation_logarithmic_matrix.determinant_ratio (Sum.elim δ X.D) (ι ∘ u ∘ e) = ψ * ι (derivation_logarithmic_matrix.determinant_ratio shift_deriv u)

def integral_element_height_bound_field : Prop :=
  ∀ (E : bounded_height_framework.V.algebraic_independence_bounding.alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K)
    (ρ : E.K), E.good_tuple_structure_truncated_gauge_approximation g c → E.good_tuple_structure_truncated_gauge_approximation g y → bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g E.y ρ →
      IsIntegral (Algebra.adjoin (bounded_height_framework.V.algebraic_independence_bounding.gen c) (Set.range y)) ρ →
        ∃ S : Finset E.K, bounded_height_framework.V.algebraic_independence_bounding.Field.bounded_size_set_field (G g) E.y S ∧ (∀ a ∈ S, a ∈ bounded_height_framework.V.algebraic_independence_bounding.gen c) ∧
          ∀ (F : Type) [Field F] (z : bounded_height_framework.V.ring_hom_extension_data E.K F), (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) →
            ρ ∈ z.A → ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ a ∈ S, w (z.val a) ≤ μ) →
              (∀ i, w (z.val (y i)) ≤ 1) →
                w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ)

def jacobian_height_bound : Prop :=
  ∀ (g : ℕ) (X : differential_algebra_data) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
    (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), field_extension_data_structure g X y c w →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (shift_deriv : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
        (∀ a i, bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g y (ι (u a i))) →
        (∀ a, determinant_ratio shift_deriv (u a) ≠ 0 ∧ bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g y (ι (determinant_ratio shift_deriv (u a)))) →
          ∃ (ψ : X.K) (S 𝒢 : Finset X.K), bounded_height_framework.V.algebraic_independence_bounding.Field.bounded_size_set_field (G g) y 𝒢 ∧
            (∀ a ∈ S, a ∈ X.κ) ∧ S ⊆ 𝒢 ∧
            ∀ (F : Type) [Field F] (z : bounded_height_framework.V.ring_hom_extension_data X.K F), (∀ f ∈ 𝒢, f ∈ z.A) → z.val ψ ≠ 0 ∧
              ∀ (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m → (∀ a ∈ S, w (z.val a) ≤ m) →
                ∀ a, ∃ e : Fin X.s → Fin n, z.val (determinant_ratio X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
                  w (z.val ψ * z.val (ι (determinant_ratio shift_deriv (u a)))) ≤
                    G g * m * w (z.val (determinant_ratio X.D (ι ∘ u a ∘ e))) ∧
                  (IsNonarchimedean w →
                    w (z.val ψ * z.val (ι (determinant_ratio shift_deriv (u a)))) ≤
                      m * w (z.val (determinant_ratio X.D (ι ∘ u a ∘ e))))

def jacobian_lattice_counting : Prop :=
  ∀ (g : ℕ) (X : differential_algebra_data) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
    (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), field_extension_data_structure g X y c w →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (shift_deriv : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
        (∀ a i, bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g y (ι (u a i))) →
        (∀ a, determinant_ratio shift_deriv (u a) ≠ 0 ∧ bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g y (ι (determinant_ratio shift_deriv (u a)))) →
          ∃ 𝒢 : Finset X.K, bounded_height_framework.V.algebraic_independence_bounding.Field.bounded_size_set_field (G g) y 𝒢 ∧
            ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' →
              1 ≤ g' * r → ∀ (z : bounded_height_framework.V.ring_hom_extension_data X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
                G g' * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
                (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b,
                  finrank ℚ F * J ≤ (g + 1) * bounded_height_framework.V.weighted_log_height
                      (fun β => z.val (ι (determinant_ratio shift_deriv (u β))))
                    (fun β i => z.val (ι (u β i))) a b →
                    multivariate_polynomial_homogeneous.small_height_root_exists (G g) (r * J) fun i => z.val (X.T i)

end multivariate_polynomial_homogeneous.height_bound_main.Field
