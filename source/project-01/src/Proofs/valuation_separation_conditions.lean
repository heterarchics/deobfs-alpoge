module
public import Proofs.smooth_adelic_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open Module Polynomial IntermediateField
open scoped NNReal ENNReal

abbrev dual_algebraic_closure_Q : Type := AlgebraicClosure ℚ

structure ultrametric_data where
  v : Valuation dual_algebraic_closure_Q ℝ≥0
  p : ℕ
  prime : p.Prime
  lt : v p < 1

section Base
variable (L : Type) {F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

def eval_2 (φ : F) (x : Fin g → F) : ⋀[F]^g Ω[F⁄L] :=
  φ • exteriorPower.ιMulti F g fun i => KaehlerDifferential.D L F (x i)

def dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 (x : Fin g → F) : Prop := AlgebraicIndependent L x ∧ FiniteDimensional (adjoin L (Set.range x)) F

def dual_integral_valuation_separable_condition (v : Valuation F ℝ≥0) (y : F) : Prop := IsIntegral L y ∧ L⟮y⟯ = ⊤ ∧
  (∀ i, v (algebraMap L F ((minpoly L y).coeff i)) ≤ 1) ∧ v (aeval y (derivative (minpoly L y))) = 1

variable {L}
def kahler_metric_condition (u : Valuation L ℝ≥0) (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop :=
  ∀ P : MvPolynomial (Fin g) L, v (MvPolynomial.aeval T P) = P.support.sup fun d => u (P.coeff d)

def dual_separation_condition (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop := ∀ x, v x ≤ 1 → ∃ q : F[X],
  (∀ i, q.coeff i ∈ Subfield.closure (Set.range T) ∧ v (q.coeff i) ≤ 1) ∧ v (q.eval x) < 1 ∧
    v (q.derivative.eval x) = 1
end Base

variable {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {g : ℕ}

structure dual_place_compatibility (s : ultrametric_data) (v : Valuation F ℝ≥0) : Prop where
  const : ∀ c, v (algebraMap dual_algebraic_closure_Q F c) = s.v c
  level : ∀ S : Finset F, ∃ (K : Subfield F) (π : dual_algebraic_closure_Q), (S : Set F) ⊆ K ∧ algebraMap dual_algebraic_closure_Q F π ∈ K ∧ π ≠ 0 ∧
    s.v π < 1 ∧ ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n

structure matrix_submodule_retraction (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop where
  basis : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T
  mem : ∀ i, v (T i) ≤ 1
  span : ∀ f, v f ≤ 1 → ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧
    KaehlerDifferential.D dual_algebraic_closure_Q F f = ∑ i, a i • KaehlerDifferential.D dual_algebraic_closure_Q F (T i)

structure dual_structure_full (s : ultrametric_data) (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop where
  place : dual_place_compatibility s v
  frame : matrix_submodule_retraction v T
  gauss_norm : kahler_metric_condition s.v v T
  separating_polynomial_def : dual_separation_condition v T
  etale : ∃ y, dual_integral_valuation_separable_condition (adjoin dual_algebraic_closure_Q (Set.range T)) v y

def dual_form_representable (s : ultrametric_data) (v : Valuation F ℝ≥0) (ω : ⋀[F]^g Ω[F⁄dual_algebraic_closure_Q]) (t : ℝ≥0) : Prop :=
  dual_place_compatibility s v ∧ ∃ T ψ, matrix_submodule_retraction v T ∧ ω = eval_2 dual_algebraic_closure_Q ψ T ∧ v ψ = t

def dual_supremum_level (s : ultrametric_data) (φ : F) (x : Fin g → F) : ℝ≥0∞ :=
  ⨆ (v : Valuation F ℝ≥0) (t : ℝ≥0) (_ : dual_form_representable s v (eval_2 dual_algebraic_closure_Q φ x) t), t

def dual_algebra_compatibility {F₁ F₂ : Type} [Field F₁] [Field F₂] [Algebra dual_algebraic_closure_Q F₁] [Algebra dual_algebraic_closure_Q F₂] (i₁ : F₁ →ₐ[dual_algebraic_closure_Q] F)
    (i₂ : F₂ →ₐ[dual_algebraic_closure_Q] F) : Prop := commuting_square_compatible (algebraMap dual_algebraic_closure_Q F₂) (algebraMap dual_algebraic_closure_Q F₁) (i₂ : F₂ →+* F) (i₁ : F₁ →+* F)

def dual_independent_adjoin {J : Type} {E : J → Type} [∀ j, Field (E j)] [∀ j, Algebra dual_algebraic_closure_Q (E j)] (i : ∀ j, E j →ₐ[dual_algebraic_closure_Q] F) :
    Prop := ∀ j (n : ℕ) (x : Fin n → E j), LinearIndependent dual_algebraic_closure_Q x →
      LinearIndependent (adjoin dual_algebraic_closure_Q (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j'))) (i j ∘ x)

def dual_universal_property_single (P : ∀ (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F], ultrametric_data → Valuation F ℝ≥0 → Prop) : Prop :=
  ∀ (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F] s v, P F s v

def dual_universal_property_pair (P : ∀ (E F : Type) [Field E] [Field F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q F] [Algebra E F]
    [IsScalarTower dual_algebraic_closure_Q E F], Prop) : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q F] [Algebra E F] [IsScalarTower dual_algebraic_closure_Q E F], P E F

def dual_wronskian_transfer_dual_space_heights_3 : Prop := ∀ (L F L' F' : Type) [Field L] [Field F] [Algebra L F] [Field L'] [Field F'] [Algebra L' F']
  [CharZero L] (a : L →+* L') (ψ : F →+* F') (g n : ℕ) (φ : Fin n → F) (x : Fin n → Fin g → F),
  ψ.comp (algebraMap L F) = (algebraMap L' F').comp a →
    (∑ j, eval_2 L (φ j) (x j) = 0 → ∑ j, eval_2 L' (ψ (φ j)) (ψ ∘ x j) = 0) ∧
    ((letI := a.toAlgebra; Algebra.IsAlgebraic L L') → (∃ T : Fin g → F, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L T) →
      ∑ j, eval_2 L' (ψ (φ j)) (ψ ∘ x j) = 0 → ∑ j, eval_2 L (φ j) (x j) = 0)

def dual_kaehler_jacobian_transcendence : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] [CharZero L] (g : ℕ) (T : Fin g → F),
  (∀ (φ : F) (f : Fin g → F) (a : Matrix (Fin g) (Fin g) F), (∀ i, KaehlerDifferential.D L F (f i) =
    ∑ j, a i j • KaehlerDifferential.D L F (T j)) → eval_2 L φ f = eval_2 L (φ * a.det) T) ∧
  (AlgebraicIndependent L T ↔ eval_2 L 1 T ≠ 0) ∧
  (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L T → (∀ ω : ⋀[F]^g Ω[F⁄L], ∃! ψ, ω = eval_2 L ψ T) ∧
    (∀ T' : Fin g → F, AlgebraicIndependent L T' → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L T') ∧
    ∃ D : Fin g → Derivation L F F, ∀ f, KaehlerDifferential.D L F f = ∑ j, D j f • KaehlerDifferential.D L F (T j))

def dual_kaehler_differential_transfer : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra dual_algebraic_closure_Q (E j)]
  (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F] (i : ∀ j, E j →ₐ[dual_algebraic_closure_Q] F) (g G : ℕ) (e : Fin G ≃ J × Fin g)
  (φ ψ : ∀ j, E j) (x f : ∀ j, Fin g → E j), (∀ j, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q (x j)) →
  (∀ j, eval_2 dual_algebraic_closure_Q (φ j) (x j) = eval_2 dual_algebraic_closure_Q (ψ j) (f j)) →
    eval_2 dual_algebraic_closure_Q (∏ j, i j (φ j)) (fun n => i _ (x (e n).1 (e n).2)) =
      eval_2 dual_algebraic_closure_Q (∏ j, i j (ψ j)) fun n => i _ (f (e n).1 (e n).2)

def valuation_extension_algebraic : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] [Algebra.IsAlgebraic E F]
  (u : Valuation E ℝ≥0), ∃ v : Valuation F ℝ≥0, ∀ x, v (algebraMap E F x) = u x

def dual_valuation_subring_extension : Prop := ∀ (K L E F : Type) [Field K] [Field L] [Field E] [Field F] (a : K →+* L) (b : K →+* E)
  (c : L →+* F) (ψ : E →+* F) (u : Valuation L ℝ≥0) (w : Valuation E ℝ≥0), commuting_square_compatible a b c ψ →
  (letI := a.toAlgebra; Algebra.IsAlgebraic K L) → (∀ x, u (a x) = w (b x)) →
    ∃ v : Valuation F ℝ≥0, (∀ x, v (c x) = u x) ∧ ∀ x, v (ψ x) = w x

def gauss_norm_2 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] (g : ℕ) (T : Fin g → F)
  (u : Valuation E ℝ≥0), AlgebraicIndependent E T → adjoin E (Set.range T) = ⊤ → ∃ v, kahler_metric_condition u v T

def dual_valuation_prime_power_structure : Prop := ∀ s : ultrametric_data, dual_place_compatibility s s.v ∧
  (∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1) ∧
  (∀ t : ℝ≥0, t < 1 → ∃ c, t < s.v c ∧ s.v c < 1) ∧
  ∀ (l : ℕ) (ζ : dual_algebraic_closure_Q), l.Prime → IsPrimitiveRoot ζ l → s.v (ζ - 1) ^ (l - 1) = s.v l ∧ (l ≠ s.p → s.v l = 1)

def valuation_algebra_compat : Prop := dual_universal_property_pair fun E F _ _ _ _ _ _ => ∀ (g : ℕ) (T : Fin g → F) s (u : Valuation E ℝ≥0)
  (v : Valuation F ℝ≥0), dual_place_compatibility s u → adjoin E (Set.range T) = ⊤ → kahler_metric_condition u v T → dual_place_compatibility s v ∧
    ∀ x, v x ≤ 1 → ∃ a b : MvPolynomial (Fin g) E, (∀ d, u (a.coeff d) ≤ 1 ∧ u (b.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T b) = 1 ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a

def dual_extension_simple : Prop := dual_universal_property_pair fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (y : F),
  dual_place_compatibility s (v.comap (algebraMap E F)) → dual_integral_valuation_separable_condition E v y → dual_place_compatibility s v ∧
    ∀ x, v x ≤ 1 → ∃ a b : E[X], (∀ i, v (algebraMap E F (a.coeff i)) ≤ 1 ∧ v (algebraMap E F (b.coeff i)) ≤ 1) ∧
      v (aeval y b) = 1 ∧ x * aeval y b = aeval y a

def derivation_unit_ball : Prop := (dual_universal_property_pair fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (y : F) (g : ℕ) (T : Fin g → E),
  dual_place_compatibility s (v.comap (algebraMap E F)) → dual_integral_valuation_separable_condition E v y → matrix_submodule_retraction (v.comap (algebraMap E F)) T →
    matrix_submodule_retraction v (algebraMap E F ∘ T)) ∧ dual_universal_property_single fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
      adjoin dual_algebraic_closure_Q (Set.range T) = ⊤ → kahler_metric_condition s.v v T → matrix_submodule_retraction v T

def dual_derivations_frobenius : Prop := dual_universal_property_single fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  dual_place_compatibility s v → matrix_submodule_retraction v T → kahler_metric_condition s.v v T

def valuation_residue_field : Prop := dual_universal_property_single fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T → kahler_metric_condition s.v v T → ∃ T' : Fin g → F, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T' ∧ kahler_metric_condition s.v v T' ∧ dual_separation_condition v T'

def separation_and_approximation : Prop := dual_universal_property_single fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  dual_place_compatibility s v → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T → dual_separation_condition v T → ∃ y, dual_integral_valuation_separable_condition (adjoin dual_algebraic_closure_Q (Set.range T)) v y

def dual_differential_bound : Prop := dual_universal_property_single fun F _ _ s v => ∀ g : ℕ,
  (∀ T : Fin g → F, dual_place_compatibility s v → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T → kahler_metric_condition s.v v T → ∃ T' : Fin g → F, dual_structure_full s v T') ∧
  ∀ (ω : ⋀[F]^g Ω[F⁄dual_algebraic_closure_Q]) t, dual_form_representable s v ω t → (∃ T ψ, dual_structure_full s v T ∧ ω = eval_2 dual_algebraic_closure_Q ψ T ∧ v ψ = t) ∧
    ∀ (f : Fin g → F) φ, (∀ i, v (f i) ≤ 1) → ω = eval_2 dual_algebraic_closure_Q φ f → t ≤ v φ

def dual_approximation : Prop := dual_universal_property_single fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (S : Finset F) (c : dual_algebraic_closure_Q),
  dual_structure_full s v T → (∀ r ∈ S, v r ≤ 1) → c ≠ 0 → s.v c < 1 → ∃ (v' : Valuation F ℝ≥0) (t : Fin g → dual_algebraic_closure_Q),
    dual_place_compatibility s v' ∧ matrix_submodule_retraction v' (fun i => (T i - algebraMap dual_algebraic_closure_Q F (t i)) / algebraMap dual_algebraic_closure_Q F c) ∧
      ∀ r ∈ S, ∃ a, s.v a ≤ 1 ∧ v' (r - algebraMap dual_algebraic_closure_Q F a) ≤ s.v c

def dense_data_structure : Prop := dual_universal_property_single fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (f : F) (ζ : dual_algebraic_closure_Q) (R : ℝ≥0),
  dual_place_compatibility s v → dual_separation_condition v T → v f = 1 → IsPrimitiveRoot ζ s.p → s.v (ζ - 1) ^ s.p < R → ∃ h, v h = 1 ∧
    (v (f / h ^ s.p - 1) ≤ R ∨ ∃ (c : dual_algebraic_closure_Q) (u : F), s.v (ζ - 1) < s.v c ∧ s.v c ≤ 1 ∧ v u ≤ 1 ∧
      f / h ^ s.p = 1 + algebraMap dual_algebraic_closure_Q F c ^ s.p * u ∧ ∀ t, 1 ≤ v (u - t ^ s.p))

def residue_field_derivations : Prop := dual_universal_property_single fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (u : F), dual_structure_full s v T →
  v u ≤ 1 → (∀ t, 1 ≤ v (u - t ^ s.p)) → ∃ i, matrix_submodule_retraction v (Function.update T i u)

def pth_power_valuation : Prop := dual_universal_property_pair fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (g : ℕ) (T : Fin g → E) (i : Fin g)
  (z : F) (ζ c : dual_algebraic_closure_Q) (σ : F ≃ₐ[E] F), finrank E F = s.p → dual_place_compatibility s (v.comap (algebraMap E F)) →
  matrix_submodule_retraction (v.comap (algebraMap E F)) T → (∀ t : E, 1 ≤ v (algebraMap E F (T i - t ^ s.p))) → IsPrimitiveRoot ζ s.p →
  s.v (ζ - 1) < s.v c → s.v c ≤ 1 → v z = 1 → z ^ s.p = 1 + algebraMap dual_algebraic_closure_Q F c ^ s.p * algebraMap E F (T i) →
  σ z = algebraMap dual_algebraic_closure_Q F ζ * z → dual_place_compatibility s v ∧
    matrix_submodule_retraction v (Function.update (algebraMap E F ∘ T) i ((z - 1) / algebraMap dual_algebraic_closure_Q F c)) ∧
    ∀ x, v (σ x - x) * s.v c ≤ s.v (ζ - 1) * v x

def Lift : Prop := dual_universal_property_pair fun E F _ _ _ _ _ _ => ∀ s (l g : ℕ) (φ : E) (x : Fin g → E) (σ : F ≃ₐ[E] F) (t : ℝ≥0),
  l.Prime → finrank E F = l → σ ≠ 1 → t < dual_supremum_level s φ x → ∃ (v : Valuation F ℝ≥0) (t' ρ : ℝ≥0),
    dual_form_representable s v (eval_2 dual_algebraic_closure_Q (algebraMap E F φ) (algebraMap E F ∘ x)) t' ∧ t * ρ ^ (l - 1) ≤ t' ∧
      s.v l ≤ ρ ^ (l - 1) ∧ (ρ = 1 ∨ ρ < 1 ∧ ∀ y, v (σ y - y) ≤ ρ * v y)

def dual_valuation_properties : Prop := ∀ (F₁ F₂ F : Type) [Field F₁] [Field F₂] [Field F] [Algebra dual_algebraic_closure_Q F₁] [Algebra dual_algebraic_closure_Q F₂]
  [Algebra dual_algebraic_closure_Q F] (i₁ : F₁ →ₐ[dual_algebraic_closure_Q] F) (i₂ : F₂ →ₐ[dual_algebraic_closure_Q] F) s (v₁ : Valuation F₁ ℝ≥0) (v₂ : Valuation F₂ ℝ≥0) (g : ℕ)
  (T : Fin g → F₂), dual_algebra_compatibility i₁ i₂ → dual_place_compatibility s v₁ → dual_structure_full s v₂ T → ∃ v : Valuation F ℝ≥0, dual_place_compatibility s v ∧
    (∀ x, v (i₁ x) = v₁ x) ∧ (∀ x, v (i₂ x) = v₂ x) ∧ ∀ x, v x ≤ 1 →
      ∃ a ∈ Subring.closure (i₁ '' {y | v₁ y ≤ 1} ∪ i₂ '' {y | v₂ y ≤ 1}),
      ∃ b ∈ Subring.closure (i₁ '' {y | v₁ y ≤ 1} ∪ i₂ '' {y | v₂ y ≤ 1}), v b = 1 ∧ x * b = a

def dual_monotonicity : Prop := dual_universal_property_pair fun E F _ _ _ _ _ _ => ∀ (s : ultrametric_data) (l g : ℕ) (φ : E) (x : Fin g → E)
  (σ : F ≃ₐ[E] F), l.Prime → finrank E F = l → σ ≠ 1 →
    s.v l * dual_supremum_level s φ x ≤ dual_supremum_level s (algebraMap E F φ) (algebraMap E F ∘ x)

def dual_product_monotonicity : Prop := dual_universal_property_pair fun E₁ F₁ _ _ _ _ _ _ => dual_universal_property_pair fun E₂ F₂ _ _ _ _ _ _ =>
  ∀ (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F] (i₁ : F₁ →ₐ[dual_algebraic_closure_Q] F) (i₂ : F₂ →ₐ[dual_algebraic_closure_Q] F) (s : ultrametric_data) (l g : ℕ) (φ₁ : E₁)
  (x₁ : Fin g → E₁) (φ₂ : E₂) (x₂ : Fin g → E₂) (σ₁ : F₁ ≃ₐ[E₁] F₁) (σ₂ : F₂ ≃ₐ[E₂] F₂) (σ τ : F ≃ₐ[dual_algebraic_closure_Q] F) (y : F)
  (ζ : dual_algebraic_closure_Q), l.Prime → finrank E₁ F₁ = l → finrank E₂ F₂ = l → dual_algebra_compatibility i₁ i₂ → (∀ a, σ (i₁ a) = i₁ (σ₁ a)) →
  (∀ a, σ (i₂ a) = i₂ a) → (∀ a, τ (i₁ a) = i₁ a) → (∀ a, τ (i₂ a) = i₂ (σ₂ a)) → y ≠ 0 → IsPrimitiveRoot ζ l →
  σ (τ y) * y = algebraMap dual_algebraic_closure_Q F ζ * (σ y * τ y) → s.v l * (dual_supremum_level s φ₁ x₁ * dual_supremum_level s φ₂ x₂) ≤
    dual_supremum_level s (algebraMap E₁ F₁ φ₁) (algebraMap E₁ F₁ ∘ x₁) * dual_supremum_level s (algebraMap E₂ F₂ φ₂) (algebraMap E₂ F₂ ∘ x₂)

def valuation_subring_residue_2 : Prop := dual_universal_property_pair fun E F _ _ _ _ _ _ => ∀ (s : ultrametric_data) (v : Valuation F ℝ≥0) (g G : ℕ) (x : Fin g → E)
  (T : Fin G → F), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q x → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T → kahler_metric_condition s.v v T →
    ∃ T' : Fin g → E, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T' ∧ kahler_metric_condition s.v (v.comap (algebraMap E F)) T'

def dual_product_inequality : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra dual_algebraic_closure_Q (E j)]
  (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F] (i : ∀ j, E j →ₐ[dual_algebraic_closure_Q] F) (g G : ℕ) (e : Fin G ≃ J × Fin g) (s : ultrametric_data)
  (φ : ∀ j, E j) (x : ∀ j, Fin g → E j), (∀ j, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q (x j)) →
    dual_supremum_level s (∏ j, i j (φ j)) (fun n => i _ (x (e n).1 (e n).2)) ≤ ∏ j, dual_supremum_level s (φ j) (x j)

def isometry_and_asymptotics : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q F] (s : ultrametric_data) (g : ℕ) (φ : E)
  (x : Fin g → E), (∀ c : dual_algebraic_closure_Q, c ≠ 0 → dual_supremum_level s (algebraMap dual_algebraic_closure_Q E c * φ) x = s.v c * dual_supremum_level s φ x) ∧
    ∀ j : E ≃ₐ[dual_algebraic_closure_Q] F, dual_supremum_level s (j φ) (j ∘ x) = dual_supremum_level s φ x

end bounded_height_framework_2.gaussian_theta_transformations.Dual
