module
public import Proofs.algebraic_independence_bounding_2
public import Proofs.valuation_polynomial_eliminability
public import Proofs.height_bound_algebraic_independence
public import Proofs.dual_derivations_transcendence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.integral_over_ideal
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open Fintype (card)

structure field_extension_data (g : ℕ) (X : transcendence_data_diophantine_approximation_framework_2) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, bounded_dependence_with_constant g y (c j)) ∧ (∀ l, bounded_dependence_with_constant g y (w l)) ∧ ∀ i, bounded_dependence_with_constant g y (X.T i)

def bounded_family_operations (g : ℕ) {τ K : Type} [Field K] (y : τ → K) (S : Finset K) : Prop := S.card ≤ g ∧ ∀ x ∈ S, bounded_dependence_with_constant g y x

variable (G : ℕ → ℕ)

def cramer_derivation_jacobian : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (x : ι → F), jacobian_nondegeneracy_algebraic_independence_bounding T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K), gen w = ⊤ ∧ structure_equivalence_under_substitution w x ∧
    (∀ i ∉ T, aeval w (ρ i) = 0) ∧ AlgebraicIndependent ℚ fun t : T => w t

def jacobian_determinant_nonvanishing : Prop := ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (w : ι → K) (x : ι → F), structure_equivalence_under_substitution w x → (∀ i ∉ T, aeval w (ρ i) = 0) → jacobian_nondegeneracy_algebraic_independence_bounding T ρ x → jacobian_nondegeneracy_algebraic_independence_bounding T ρ w

def field_specialization_transfer : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F] [CharZero F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : galois_descent_data_galois_descent_heights σ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F),
    card (σ ⊕ ν) ≤ g → (∀ i, main_estimates_and_descent g (ρ i)) → S.size_bound_class g → trivial_square_zero_spec ρ x v → S.extended_graph_type c (x ∘ .inl) →
    ∃ (X : transcendence_data_diophantine_approximation_framework_2) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T), (∀ i, X.T i = x' (.inl (T i))) ∧
      field_extension_data (G g) X (S.combined_evaluation_algebraic_independence_bounding c' (x' ∘ .inl)) c' x' ∧ structure_equivalence_under_substitution (Sum.elim c' x') (Sum.elim c x) ∧
      ∀ i, aeval x' (ρ i) = 0

def field_jacobian_criterion : Prop := ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
  [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K), gen x = ⊤ → (∀ i, aeval x (ρ i) = 0) →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 → AlgebraicIndependent ℚ (x ∘ .inl) →
    ∃ shift_deriv : Basis σ K (Derivation ℚ K K), trivial_square_zero_spec ρ x fun s l => shift_deriv s (x l)

def field_nonvanishing_polynomial : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (𝒢 : Finset E.K), E.good_tuple_structure_truncated_gauge_approximation g w →
  gen w = ⊤ → bounded_family_operations g E.y 𝒢 → ∃ h : MvPolynomial ι ℤ, main_estimates_and_descent (G g) h ∧ aeval w h ≠ 0 ∧
    ∀ (F : Type) [Field F] (w' : ι → F), structure_equivalence_under_substitution w w' → aeval w' h ≠ 0 →
      ∃ z : valuation_data_diophantine_approximation_framework_2 E.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l

def field_height_bound_field_extension_transfer : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (S : Finset E.K),
  E.good_tuple_structure_truncated_gauge_approximation g w → bounded_family_operations g E.y S → (∀ f ∈ S, f ∈ gen w) → ∃ 𝒢 : Finset E.K, bounded_family_operations (G g) E.y 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 E.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      ∀ f ∈ S, ht (z.val f) ≤ G g * (1 + ∑ l, ht (z.val (w l)))

def field_derivation_closure : Prop := ∀ (g : ℕ) (X : transcendence_data_diophantine_approximation_framework_2) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K)
  (c : γ → X.K) (w : ι → X.K) (D : Derivation ℚ X.K X.K), field_extension_data g X y c w → (∀ j, bounded_dependence_with_constant g y (D (c j))) →
  (∀ i, bounded_dependence_with_constant g y (D (X.T i))) → ∀ x, bounded_dependence_with_constant g y x → bounded_dependence_with_constant (G g) y (D x)

def field_minimal_polynomial : Prop := ∀ (g : ℕ) (X : transcendence_data_diophantine_approximation_framework_2) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), field_extension_data g X y c w →
    ∃ (ϑ : X.K) (W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), bounded_dependence_with_constant (G g) y ϑ ∧ poly_of_mv_poly_bounded_bounded_model_framework (G g) W ∧ W.Monic ∧
      poly_eval_via_split_hom c X.T ϑ W = 0 ∧ poly_eval_via_split_hom c X.T ϑ (Polynomial.derivative W) ≠ 0 ∧ separable_polynomial_condition c X.T ϑ W ∧
      ∀ g' ≥ g, ∀ x : X.K, bounded_dependence_with_constant g' y x → ∃ q a, main_estimates_and_descent (G g') q ∧ poly_of_mv_poly_bounded_bounded_model_framework (G g') a ∧ ring_hom_from_pq c X.T q ≠ 0 ∧
        ring_hom_from_pq c X.T q * x = poly_eval_via_split_hom c X.T ϑ a

def field_discriminant_relation : Prop := ∀ (g : ℕ) (X : transcendence_data_diophantine_approximation_framework_2) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), field_extension_data g X y c w → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    (∀ i, bounded_dependence_with_constant g y (η i) ∧ bounded_dependence_with_constant g y (η' i)) → wronskian_determinant_diophantine_approximation_framework_2_2 X.D η ≠ 0 → wronskian_determinant_diophantine_approximation_framework_2_2 X.D η' ≠ 0 →
    (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, main_estimates_and_descent (G g) P ∧
      ring_hom_from_pq c (fun o => o.elim (η' i₀) η) P = 0 ∧
      ring_hom_from_pq c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      ring_hom_from_pq c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      wronskian_determinant_diophantine_approximation_framework_2_2 X.D η' * η' i₀ * ring_hom_from_pq c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(wronskian_determinant_diophantine_approximation_framework_2_2 X.D η * η i₀ * ring_hom_from_pq c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def field_basis_decomposition : Prop := ∀ (X : transcendence_data_diophantine_approximation_framework_2), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), card B' ≤ 1 + (X.s + 1) * card B ∧
      (∀ β i, η β i = X.T i ∨ ∃ β' i', η β i = ξ β' i') ∧ η root = X.T ∧ wronskian_determinant_diophantine_approximation_framework_2_2 X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def field_matrix_structure : Prop := ∀ (g : ℕ) (X : transcendence_data_diophantine_approximation_framework_2) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), field_extension_data g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, bounded_dependence_with_constant g y (ξ β i)) → (∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) ≠ 0) →
    ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : auxiliary_structure_system_frame γ X.s Φ B') (ϑ : X.K) (v : Φ → X.K),
      model_bounded_at_level (G g) 𝓜 ∧ bounded_dependence_with_constant (G g) y ϑ ∧ (∀ f, bounded_dependence_with_constant (G g) y (v f)) ∧
      implicit_function_property 𝓜 (ideal_of_evaluation_map c) ∧ nondegeneracy_property 𝓜 (ideal_of_evaluation_map c) ∧
      ring_hom_from_pq c X.T 𝓜.dl ≠ 0 ∧ poly_eval_via_split_hom c X.T ϑ 𝓜.W = 0 ∧
      (∀ f, ring_hom_from_pq c X.T 𝓜.dl * v f = poly_eval_via_split_hom c X.T ϑ (𝓜.el f)) ∧
      (∀ β', v (𝓜.lattice_elem_from_scalars β') * wronskian_determinant_diophantine_approximation_framework_2_2 X.D (v ∘ 𝓜.fr β') = 1) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def field_diophantine_bound : Prop := ∀ (g : ℕ) (X : transcendence_data_diophantine_approximation_framework_2) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), field_extension_data g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, bounded_dependence_with_constant g y (ξ β i)) → (∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) ≠ 0) →
    ∃ 𝒢 : Finset X.K, bounded_family_operations (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : valuation_data_diophantine_approximation_framework_2 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          height_bound_exists_diophantine_approximation_framework_2 (G g₁) (r * J) fun i => z.val (X.T i)

def field_transcendence_basis : Prop := ∀ (X : transcendence_data_diophantine_approximation_framework_2) (γ : Type) [Fintype γ] (c : γ → X.K), X.κ = gen c →
  ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ)
  (shift_deriv : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ →
  ∃ (k m : ℕ) (e : Fin k ⊕ Fin X.s ≃ Fin n) (δ : Fin k → Derivation ℚ X.K X.K) (ψ : X.K) (j : Fin m → γ), ψ ≠ 0 ∧
    IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T) ∧ (∀ a, derivation_logarithmic_matrix.derivation_stable_on_subfield X.κ (δ a) ∧ (∀ i, δ a (X.T i) = 0) ∧
      ∀ b, δ a (c (j b)) = 0 ∨ δ a (c (j b)) = 1) ∧
    ∀ u : Fin n → K₀, derivation_logarithmic_matrix.determinant_ratio (Sum.elim δ X.D) (ι ∘ u ∘ e) = ψ * ι (derivation_logarithmic_matrix.determinant_ratio shift_deriv u)

def field_integral_bound : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K)
  (ρ : E.K), E.good_tuple_structure_truncated_gauge_approximation g c → E.good_tuple_structure_truncated_gauge_approximation g y → bounded_dependence_with_constant g E.y ρ → IsIntegral (Algebra.adjoin (gen c) (Set.range y)) ρ →
  ∃ S : Finset E.K, bounded_family_operations (G g) E.y S ∧ (∀ a ∈ S, a ∈ gen c) ∧ ∀ (F : Type) [Field F] (z : valuation_data_diophantine_approximation_framework_2 E.K F),
    (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) → ρ ∈ z.A → ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ →
    (∀ a ∈ S, w (z.val a) ≤ μ) → (∀ i, w (z.val (y i)) ≤ 1) →
      w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ)

def field_derivative_bound : Prop := ∀ (g : ℕ) (X : transcendence_data_diophantine_approximation_framework_2) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), field_extension_data g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (shift_deriv : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, bounded_dependence_with_constant g y (ι (u a i))) → (∀ a, wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a) ≠ 0 ∧ bounded_dependence_with_constant g y (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)))) →
    ∃ (ψ : X.K) (S 𝒢 : Finset X.K), bounded_family_operations (G g) y 𝒢 ∧ (∀ a ∈ S, a ∈ X.κ) ∧ S ⊆ 𝒢 ∧
      ∀ (F : Type) [Field F] (z : valuation_data_diophantine_approximation_framework_2 X.K F), (∀ f ∈ 𝒢, f ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m → (∀ a ∈ S, w (z.val a) ≤ m) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)))) ≤ G g * m * w (z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)))) ≤ m * w (z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ι ∘ u a ∘ e))))

def field_wronskian_bound : Prop := ∀ (g : ℕ) (X : transcendence_data_diophantine_approximation_framework_2) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), field_extension_data g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (shift_deriv : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, bounded_dependence_with_constant g y (ι (u a i))) → (∀ a, wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a) ≠ 0 ∧ bounded_dependence_with_constant g y (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)))) →
    ∃ 𝒢 : Finset X.K, bounded_family_operations (G g) y 𝒢 ∧ ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ),
      g + finrank ℚ F ≤ g' → 1 ≤ g' * r → ∀ (z : valuation_data_diophantine_approximation_framework_2 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
        (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b, finrank ℚ F * J ≤ (g + 1) *
          height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u β)))) (fun β i => z.val (ι (u β i))) a b →
          height_bound_exists_diophantine_approximation_framework_2 (G g) (r * J) fun i => z.val (X.T i)

def field_lift_preservation : Prop := dual_derivations_exist_diophantine_approximation_framework_2 → cramer_derivation_jacobian → jacobian_determinant_nonvanishing → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G →
  field_specialization_transfer G'
def field_jacobian_from_base : Prop := dual_derivations_exist_diophantine_approximation_framework_2 → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → field_jacobian_criterion
def valuation_growth_extension : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → field_nonvanishing_polynomial G'
def growth_bound_valuation_helpers : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → height_bound_from_witness G → field_height_bound_field_extension_transfer G'
def transcendence_basis_growth_transfer : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → field_derivation_closure G'
def polynomial_ball_containment : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → field_minimal_polynomial G'
def derivation_wronskian_growth : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → field_discriminant_relation G'
def field_permutation_to_basis : Prop := matrix_permutation_nonsingular_polynomial_eliminability_3 → field_basis_decomposition
def growth_bound_polynomial : Prop := ideal_preservation_property → valuation_transfer_property_polynomial_eliminability → valuation_structure_transfer_polynomial_eliminability_3 → field_basis_decomposition →
  ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → field_derivation_closure G → field_minimal_polynomial G → field_discriminant_relation G → field_matrix_structure G'
def field_prop_lift_preserves_field_extension_transfer_7 : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → field_matrix_structure G → main_bounding_property G → field_diophantine_bound G'
def field_prop_implication_to : Prop := derivation_logarithmic_matrix.existence_dual_derivations → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → field_transcendence_basis
def valuation_ring_hom_properties_2 : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → field_integral_bound G'
def field_prop_combined_lift_preservation_2 : Prop := field_transcendence_basis → derivation_logarithmic_matrix.integrality_from_wronskian_ratio → derivation_logarithmic_matrix.wronskian_nonvanishing_projection → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 →
  ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → field_derivation_closure G → field_integral_bound G → field_derivative_bound G'
def field_prop_lift_preserves_field_extension_transfer_9 : Prop := height_bound_algebraic_independence.height_comparison_inequality_height_bound_algebraic_independence → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → field_height_bound_field_extension_transfer G →
  field_derivative_bound G → field_diophantine_bound G → field_wronskian_bound G'
def field_prop_lift_preserves_field_extension_transfer_10 : Prop := field_jacobian_criterion → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → unique_witness_height_bound G → field_specialization_transfer G →
  field_nonvanishing_polynomial G → field_wronskian_bound G → elimination_bound_property G'

end bounded_height_framework.V.algebraic_independence_bounding.Field
