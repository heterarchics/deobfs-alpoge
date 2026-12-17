import Mathlib

set_option autoImplicit false
noncomputable section
namespace analytic_galois_covering.approx_def
open Filter Topology Metric MvPolynomial

abbrev E (n : ℕ) := Fin n → ℂ
variable {n : ℕ}
def diagonal_exp_weight (w : Fin n → ℝ) (t : ℝ) (z : E n) : E n := fun i => Real.exp (t * w i) * z i
def weight_data (w : Fin n → ℝ) (a : ℝ) (h : E n → E n) : Prop :=
  ∀ i, ∃ P : MvPolynomial (Fin n) ℂ, P.IsWeightedHomogeneous w (w i + a) ∧ ∀ z, h z i = eval z P
structure box_coordinate_data (w : Fin n → ℝ) (A : E n ≃ E n) : Prop where
  pos : ∀ i, 0 < w i
  wt : weight_data w 0 A ∧ weight_data w 0 A.symm
  sub : ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ (k : ℤ) z, ‖z‖ ≤ 1 → ‖diagonal_exp_weight w (-k) ((A ^ k : Equiv.Perm _) z)‖ ≤ C * Real.exp (ε * |(k : ℝ)|)
def bounded_analytic_subsequence : Prop := ∀ n m (U : Set (E n)) (f : ℕ → E n → E m) (C : ℝ), IsOpen U → (∀ k, DifferentiableOn ℂ (f k) U ∧
  ∀ z ∈ U, ‖f k z‖ ≤ C) → ∃ (φ : ℕ → ℕ) (g : E n → E m), StrictMono φ ∧ AnalyticOnNhd ℂ g U ∧
    TendstoLocallyUniformlyOn (f ∘ φ) g atTop U ∧ TendstoLocallyUniformlyOn (fun k => fderiv ℂ (f (φ k))) (fderiv ℂ g) atTop U
def number_field_data : Prop := ∀ n (Φ : E n → E n) (L : E n ≃L[ℂ] E n), AnalyticAt ℂ Φ 0 → Φ 0 = 0 → fderiv ℂ Φ 0 = L → ‖(L : E n →L[ℂ] E n)‖ < 1 →
  ∃ (w : _) (A : E n ≃ E n) (H : E n → E n) (M : E n ≃L[ℂ] E n), box_coordinate_data w A ∧ AnalyticAt ℂ H 0 ∧ H 0 = 0 ∧ fderiv ℂ H 0 = M ∧
    ∀ᶠ z in 𝓝 0, A (H (Φ z)) = H z
def good_matrix_predicate {X : Type} (U : Set (E n)) (G : E n → X) (ξ : E n → E n) : Prop := DifferentiableOn ℂ ξ U ∧
  ∀ (γ : ℝ → E n) (a b : ℝ), (∀ t ∈ Set.Icc a b, γ t ∈ U ∧ HasDerivAt γ (ξ (γ t)) t) → a ≤ b → G (γ a) = G (γ b)
def first_integral_characterization : Prop := ∀ n (X : Type) [MetricSpace X] (U : Set (E n)) (G : E n → X), IsOpen U → ContinuousOn G U →
  (∀ ξ, DifferentiableOn ℂ ξ U → ∀ z ∈ U, ∃ φ : ℂ × E n → E n, AnalyticAt ℂ φ (0, z) ∧
    ∀ᶠ p : ℂ × E n in 𝓝 (0, z), φ (0, p.2) = p.2 ∧ HasDerivAt (fun t => φ (t, p.2)) (ξ (φ p)) p.1) ∧
  (∀ (k : ℕ → E n → E n) (a : ℕ → ℝ) ξ, DifferentiableOn ℂ ξ U → (∀ i, 0 < a i) → Tendsto a atTop (𝓝 0) →
    (∀ i, ∀ z ∈ U, k i z ∈ U → G (k i z) = G z) → TendstoLocallyUniformlyOn (fun i z => (a i)⁻¹ • (k i z - z)) ξ atTop U →
      good_matrix_predicate U G ξ) ∧
  (∀ ξ η (c : ℝ), good_matrix_predicate U G ξ → good_matrix_predicate U G η → good_matrix_predicate U G (ξ + c • η) ∧ good_matrix_predicate U G (VectorField.lieBracket ℂ ξ η)) ∧
  ∀ (ξ : ℕ → E n → E n) η, (∀ i, good_matrix_predicate U G (ξ i)) → TendstoLocallyUniformlyOn ξ η atTop U → good_matrix_predicate U G η
def normal_form_approximation : Prop := ∀ n (w : Fin n → ℝ) A (𝒢 : ℝ → Submodule ℝ (E n → E n)), box_coordinate_data w A →
  (∀ r > 0, (∀ ξ ∈ 𝒢 r, DifferentiableOn ℂ ξ (ball 0 r) ∧ ∀ r' (k : ℤ), Set.MapsTo (A ^ k : Equiv.Perm _) (ball 0 r') (ball 0 r) →
    (fun z => fderiv ℂ (A ^ (-k) : Equiv.Perm _) ((A ^ k : Equiv.Perm _) z) (ξ ((A ^ k : Equiv.Perm _) z))) ∈ 𝒢 r') ∧
    ∀ (ξ : ℕ → E n → E n) η, (∀ i, ξ i ∈ 𝒢 r) → TendstoUniformlyOn ξ η atTop (ball 0 r) → η ∈ 𝒢 r) →
  ∀ r > 0, ∀ ξ ∈ 𝒢 r, ∀ N : ℕ, ∃ (s : Finset ℝ) (η : ℝ → E n → E n), (∀ a, weight_data w a (η a) ∧ ∀ r' > 0, η a ∈ 𝒢 r') ∧
    (ξ - ∑ a ∈ s, η a) =O[𝓝 0] fun z => ‖z‖ ^ N
def triple_bracket_vanishing_analytic_galois_covering : Prop := ∀ (L : Type) [LieRing L] [LieAlgebra ℝ L] (g : ℝ → Submodule ℝ L) (B : ℝ → LinearMap.BilinForm ℝ L) (w : ℝ),
  0 < w → (∀ a b, ∀ x ∈ g a, ∀ y ∈ g b, ⁅x, y⁆ ∈ g (a + b)) → (∃ a₀, ∀ a < a₀, g a = ⊥) → (∀ a, 0 < a → a < w → g a = ⊥) →
  (∀ a < 0, FiniteDimensional ℝ (g a) ∧ (B a).IsSymm ∧ ∀ x ∈ g a, (x ≠ 0 → 0 < B a x x) ∧ ∀ k ∈ g 0, B a ⁅k, x⁆ x = 0) →
  ∀ ζ ∈ g w, ∀ x ∈ g (-w), ∀ a < 0, ∀ y ∈ g a, ⁅⁅ζ, x⁆, y⁆ = 0
def bound_sum_involving_T6 (w : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := .of fun i j => if w i = w j then g i j else 0
def group_contraction_structure : Prop := ∀ n (w : Fin n → ℝ) (G : Subgroup (GL (Fin n) ℂ)) (A : GL (Fin n) ℂ), bound_sum_involving_T6 w A.1 = A.1 → (∀ g, g ∈ G ↔ A * g * A⁻¹ ∈ G) →
  (∀ g ∈ G, (∀ i j, g.1 i j ≠ 0 → w i ≤ w j) ∧ bound_sum_involving_T6 w g.1 ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
    Tendsto (fun k : ℕ => (A⁻¹ ^ k * g * A ^ k).1 - bound_sum_involving_T6 w (A⁻¹ ^ k * g * A ^ k).1) atTop (𝓝 0) ∧
    ∀ g' ∈ G, ∀ᶠ x in 𝓝 (1 : GL (Fin n) ℂ), x ∈ Subgroup.closure {g, g'} → x = 1) →
  ∃ (S : Set (GL (Fin n) ℂ)) (T : Finset (GL (Fin n) ℂ)) (V : Submodule ℂ (E n)), S ⊆ G ∧ (∀ g ∈ G, ∃ t ∈ T, t⁻¹ * g ∈ S) ∧
    (∀ g ∈ insert A S, ∀ v ∈ V, g.1.mulVec v ∈ V) ∧ (∀ v ∈ V, (∀ g ∈ G, g.1.mulVec v = v) → v = 0) ∧
    ∀ g ∈ S, ∀ v, ((g.1 - 1) ^ n).mulVec v ∈ V

end analytic_galois_covering.approx_def
