module
public import Proofs.height_bound_auxiliary

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.adelic_transcendence_setup

def alg_indep_from_pair (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    alg_indep_data_algebraic_independence_bounding where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

structure field_extension_data (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (g₁ m k : ℕ) {t N : ℕ} (u : Fin t → P.K)
    (f : Fin N → P.K) : Prop where
  card : P.n + P.M + 2 * t + t ^ P.n + 2 ≤ g₁
  coord : ∀ b, bounded_dependence_with_constant g₁ (P.x ∘ T) (P.x b) ∧ bounded_dependence_with_constant g₁ (P.x ∘ T) (P.x b)⁻¹
  ratio : ∀ i b, bounded_dependence_with_constant g₁ (P.x ∘ T) (P.x i / P.x b)
  unit : ∀ l, bounded_dependence_with_constant g₁ (P.x ∘ T) (u l) ∧ bounded_dependence_with_constant g₁ (P.x ∘ T) (u l)⁻¹
  jac : ∀ I I' : Fin P.n → Fin t, bounded_dependence_with_constant g₁ (P.x ∘ T) (P.determinant_ratio (u ∘ I)) ∧
    bounded_dependence_with_constant g₁ (P.x ∘ T) (P.determinant_ratio (u ∘ I))⁻¹ ∧
    bounded_dependence_with_constant g₁ (P.x ∘ T) (P.determinant_ratio (u ∘ I') / P.determinant_ratio (u ∘ I))
  form : ∀ j b, bounded_dependence_with_constant g₁ (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) ∧
    bounded_dependence_with_constant g₁ (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹
  sec : ∀ i, bounded_dependence_with_constant g₁ (P.x ∘ T) (f i) ∧ bounded_dependence_with_constant g₁ (P.x ∘ T) (f i)⁻¹
  quot : ∀ (I : Fin P.n → Fin t) b i,
    bounded_dependence_with_constant g₁ (P.x ∘ T) (P.x b ^ k * P.determinant_ratio (u ∘ I) ^ m / f i)

end bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound
