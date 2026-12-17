import Mathlib

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.K
open MeasureTheory Filter Topology Metric Set
open scoped ComplexOrder ContDiff NNReal ENNReal
open Function (Injective Bijective update)

section feasible_set_def
variable {κ : Type} [Fintype κ] [DecidableEq κ]
def d_plus (u : (κ → ℂ) → ℂ) (a : κ) (z : κ → ℂ) : ℂ :=
  (fderiv ℝ u z (Pi.single a 1) - Complex.I * fderiv ℝ u z (Pi.single a Complex.I)) / 2
def tag_of (u : (κ → ℂ) → ℝ) (z : κ → ℂ) : Matrix κ κ ℂ := fun a b => d_plus (fun y => star (d_plus (fun x => (u x : ℂ)) b y)) a z
def matrix_patch (H : κ → Matrix κ κ ℂ) : ℝ := (2 / Real.pi) ^ Fintype.card κ *
  (∑ σ : Equiv.Perm κ, ∑ τ : Equiv.Perm κ, ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ i, H i (σ i) (τ i)).re
def integrand (u : κ → (κ → ℂ) → ℝ) (z : κ → ℂ) : ℝ := matrix_patch fun i => tag_of (u i) z
def sublevel_set (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) : Prop := ContDiffOn ℝ ∞ u U ∧ ∀ z ∈ U, (tag_of u z).PosSemidef
def ring_hom_approx (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) (w : ℕ → (κ → ℂ) → ℝ) : Prop := (∀ l, sublevel_set U (w l)) ∧ TendstoLocallyUniformlyOn w u atTop U
def is_approximable_by_strictly_psh (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) : Prop := ∃ w, ring_hom_approx U u w
def height_realization_at_t (U : Set (κ → ℂ)) (h : (κ → ℂ) → ℝ) : Prop := sublevel_set U h ∧ sublevel_set U (-h)
def compact_support_smooth {X : Type} [TopologicalSpace X] (U : Set X) (χ : X → ℝ) : Prop := Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U
def iterated_deriv_bound {X : Type} [TopologicalSpace X] [MeasurableSpace X] (U : Set X) (m : Measure X) : Prop :=
  m Uᶜ = 0 ∧ ∀ K ⊆ U, IsCompact K → m K < ⊤
def weak_convergence_of_measures_matrix_cocycle_lyapunov {X I : Type} [TopologicalSpace X] [MeasurableSpace X] (U : Set X) (F : Filter I) (m : I → Measure X) (m' : Measure X) : Prop :=
  ∀ χ, compact_support_smooth U χ → Tendsto (fun i => ∫ z, χ z ∂m i) F (𝓝 (∫ z, χ z ∂m'))
def epsilon_measure_existence (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) (m : Measure (κ → ℂ)) : Prop := iterated_deriv_bound U m ∧
  ∀ w : κ → ℕ → (κ → ℂ) → ℝ, (∀ i, ring_hom_approx U (u i) (w i)) → ∀ χ, compact_support_smooth U χ →
    Tendsto (fun l => ∫ z, χ z * integrand (w · l) z) atTop (𝓝 (∫ z, χ z ∂m))
def upper_half_digit (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) : Measure (κ → ℂ) := Classical.epsilon (epsilon_measure_existence U u)
def density_condition_good_points_density (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) : Prop := IsOpen U ∧ ∀ i, is_approximable_by_strictly_psh U (u i)
def c_smul_formula {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2
def linear_form_shift {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := Real.log (c_smul_formula z) / 2
def to_finsupp_monomial_lemmas {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := Real.log (1 + c_smul_formula z) / 2
def analytic_map_into_set {ι : Type} [Fintype ι] (D : Set (κ → ℂ)) (γ : (κ → ℂ) → ι → ℂ) (M : Set (ι → ℂ)) : Prop :=
  IsOpen D ∧ AnalyticOnNhd ℂ γ D ∧ MapsTo γ D M
def rank_in_subset {ι : Type} [Fintype ι] (γ : (κ → ℂ) → ι → ℂ) (z : κ → ℂ) : ℕ := Module.finrank ℂ (LinearMap.range (fderiv ℂ γ z).toLinearMap)
end feasible_set_def
def holds_free_lattice_evaluation (P : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Prop) : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ], P κ

def matrix_function_axioms : Prop := holds_free_lattice_evaluation fun κ _ _ => ∀ H : κ → Matrix κ κ ℂ, (∀ σ : Equiv.Perm κ, matrix_patch (H ∘ σ) = matrix_patch H) ∧ ((∀ i, (H i).PosSemidef) → 0 ≤ matrix_patch H) ∧
  (∀ A : Matrix κ κ ℂ, matrix_patch (fun i => A * H i * A.conjTranspose) = ‖A.det‖ ^ 2 * matrix_patch H) ∧
  (∀ i A (c : ℝ), matrix_patch (update H i (H i + (c : ℂ) • A)) = matrix_patch H + c * matrix_patch (update H i A)) ∧
  ∀ (s : Finset κ) (W : Submodule ℂ (κ → ℂ)), (∀ i, (H i).PosSemidef) → (∀ i ∈ s, ∀ v ∈ W, Matrix.vecMul v (H i) = 0) →
    (Fintype.card κ < Module.finrank ℂ W + s.card → matrix_patch H = 0) ∧ ((∀ i ∉ s, (H i).PosDef) → (∀ i ∈ s, ∀ v, Matrix.vecMul v (H i) = 0 → v ∈ W) →
      Module.finrank ℂ W + s.card ≤ Fintype.card κ → 0 < matrix_patch H)
def composition_property_transfer : Prop := holds_free_lattice_evaluation fun κ _ _ => holds_free_lattice_evaluation fun ι _ _ => ∀ (D : Set (κ → ℂ)) (U : Set (ι → ℂ)) γ u, IsOpen U → analytic_map_into_set D γ U →
  (ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ (u ∘ γ) D ∧ ∀ z ∈ D, ∀ A : Matrix κ ι ℂ, (∀ a i, A a i = fderiv ℂ γ z (Pi.single a 1) i) →
    tag_of (u ∘ γ) z = A * tag_of u (γ z) * A.conjTranspose) ∧ (sublevel_set U u → sublevel_set D (u ∘ γ)) ∧ (is_approximable_by_strictly_psh U u → is_approximable_by_strictly_psh D (u ∘ γ))
def function_properties_suite : Prop := holds_free_lattice_evaluation fun κ _ _ => (∀ z : κ → ℂ, tag_of c_smul_formula z = 1 ∧ (tag_of to_finsupp_monomial_lemmas z).PosDef) ∧ sublevel_set {z : κ → ℂ | z ≠ 0} linear_form_shift ∧ sublevel_set (univ : Set (κ → ℂ)) (c_smul_formula - to_finsupp_monomial_lemmas) ∧
  (∀ z : κ → ℂ, z ≠ 0 → ∀ v, Matrix.vecMul v (tag_of linear_form_shift z) = 0 ↔ v ∈ ℂ ∙ z) ∧ ∀ U : Set (κ → ℂ), IsOpen U →
  (∀ p : (κ → ℂ) → ℂ, AnalyticOnNhd ℂ p U → height_realization_at_t U (fun z => (p z).re) ∧ ((∀ z ∈ U, p z ≠ 0) → height_realization_at_t U fun z => Real.log ‖p z‖)) ∧
  ∀ u v, sublevel_set U u → sublevel_set U v → (∀ c ≥ (0 : ℝ), sublevel_set U (u + c • v)) ∧ ∀ ε > (0 : ℝ), sublevel_set U fun z => ε * Real.log (Real.exp (u z / ε) + Real.exp (v z / ε))
def valuation_bound_under_galois : Prop := holds_free_lattice_evaluation fun κ _ _ => ∀ (A : Type) [CommRing A] [Algebra ℂ A] (D : κ ⊕ κ → Derivation ℂ A A) (J : Ideal A) (φ : A →+ ℂ),
  (∀ c c' x, D c (D c' x) = D c' (D c x)) → (∀ c, ∀ x ∈ J, D c x ∈ J ∧ φ (D c x) = 0) →
    let max_valuation := fun u : κ → A => ∑ σ : Equiv.Perm κ, ∑ τ : Equiv.Perm κ, ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ j, D (.inl (σ j)) (D (.inr (τ j)) (u j))
    ∀ a ∈ J, ∀ u i, φ (a * max_valuation u) = φ (u i * max_valuation (update u i a))
def smooth_function_integral_update_identity : Prop := holds_free_lattice_evaluation fun κ _ _ => ∀ (U : Set (κ → ℂ)) a (u : κ → (κ → ℂ) → ℝ) i, IsOpen U → compact_support_smooth U a → ContDiff ℝ ∞ a →
  (∀ j, ContDiffOn ℝ ∞ (u j) U) → ∫ z, a z * integrand u z = ∫ z, u i z * integrand (update u i a) z
def compact_support_kernel_integral_bound : Prop := holds_free_lattice_evaluation fun κ _ _ => ∀ U K : Set (κ → ℂ), IsOpen U → IsCompact K → K ⊆ U → ∃ (K' : Set (κ → ℂ)) (C : ℝ), IsCompact K' ∧ K' ⊆ U ∧ K ⊆ interior K' ∧
  ∀ (u : κ → (κ → ℂ) → ℝ) (M : κ → ℝ), (∀ i, sublevel_set (interior K') (u i) ∧ ∀ z ∈ interior K', |u i z| ≤ M i) → ∫ z in K, integrand u z ≤ C * ∏ i, M i
def bounded_N_property : Prop := holds_free_lattice_evaluation fun κ _ _ => ∀ (U : Set (κ → ℂ)) χ, IsOpen U → compact_support_smooth U χ → ContDiff ℝ ∞ χ → ∃ (K' : Set (κ → ℂ)) (C : ℝ), IsCompact K' ∧ K' ⊆ U ∧
  tsupport χ ⊆ interior K' ∧ ∀ (u u' : κ → (κ → ℂ) → ℝ) (M δ : ℝ), 0 ≤ M → 0 ≤ δ → (∀ i, sublevel_set (interior K') (u i) ∧ sublevel_set (interior K') (u' i) ∧
    ∀ z ∈ interior K', |u i z| ≤ M ∧ |u' i z| ≤ M ∧ (¬ (χ =ᶠ[𝓝 z] fun _ => χ z) → |u i z - u' i z| ≤ δ)) →
      |(∫ z, χ z * integrand u z) - ∫ z, χ z * integrand u' z| ≤ C * δ * (1 + M) ^ Fintype.card κ
def is_regular_zero : Prop := holds_free_lattice_evaluation fun κ _ _ => ∀ U : Set (κ → ℂ), IsOpen U → (∀ m m', iterated_deriv_bound U m → iterated_deriv_bound U m' →
    (∀ χ, compact_support_smooth U χ → ContDiff ℝ ∞ χ → 0 ≤ χ → ∫ z, χ z ∂m ≤ ∫ z, χ z ∂m') → m ≤ m') ∧
  ∀ m : ℕ → Measure (κ → ℂ), (∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ l in atTop, m l K ≤ C) →
    ((∀ χ, compact_support_smooth U χ → ContDiff ℝ ∞ χ → CauchySeq fun l => ∫ z, χ z ∂m l) → ∃ m', iterated_deriv_bound U m' ∧ weak_convergence_of_measures_matrix_cocycle_lyapunov U atTop m m') ∧
    ∀ m', iterated_deriv_bound U m' → weak_convergence_of_measures_matrix_cocycle_lyapunov U atTop m m' → (∀ O ⊆ U, IsOpen O → m' O ≤ liminf (m · O) atTop) ∧ ∀ K ⊆ U, IsCompact K → limsup (m · K) atTop ≤ m' K
def canonical_measure_existence_and_properties : Prop := holds_free_lattice_evaluation fun κ _ _ => ∀ (U : Set (κ → ℂ)) u, density_condition_good_points_density U u → epsilon_measure_existence U u (upper_half_digit U u) ∧ (∀ m, epsilon_measure_existence U u m → m = upper_half_digit U u) ∧
  (∀ V u', IsOpen V → V ⊆ U → (∀ i, height_realization_at_t V (u' i - u i)) → density_condition_good_points_density V u' ∧ upper_half_digit V u' = (upper_half_digit U u).restrict V) ∧
  (∀ σ : Equiv.Perm κ, upper_half_digit U (u ∘ σ) = upper_half_digit U u) ∧ ((∀ i, sublevel_set U (u i)) → upper_half_digit U u = (volume.restrict U).withDensity fun z => .ofReal (integrand u z)) ∧
  ∀ i v (c c' : ℝ≥0), is_approximable_by_strictly_psh U v → upper_half_digit U (update u i ((c : ℝ) • u i + (c' : ℝ) • v)) = c • upper_half_digit U u + c' • upper_half_digit U (update u i v)
def canonical_measure_continuity_and_bound : Prop := holds_free_lattice_evaluation fun κ _ _ => (∀ (U : ℕ → Set (κ → ℂ)) (u : ℕ → κ → (κ → ℂ) → ℝ) U' u', (∀ l, density_condition_good_points_density (U l) (u l)) → density_condition_good_points_density U' u' → (∀ K ⊆ U', IsCompact K → (∀ᶠ l in atTop, K ⊆ U l) ∧
    ∀ i, TendstoUniformlyOn (u · i) (u' i) atTop K) → weak_convergence_of_measures_matrix_cocycle_lyapunov U' atTop (fun l => upper_half_digit (U l) (u l)) (upper_half_digit U' u')) ∧
  ∀ U K : Set (κ → ℂ), IsOpen U → IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ u (M : κ → ℝ), density_condition_good_points_density U u → (∀ i, ∀ z ∈ U, |u i z| ≤ M i) → (upper_half_digit U u).real K ≤ C * ∏ i, M i
def rational_pullback_bounds_axioms : Prop := holds_free_lattice_evaluation fun κ _ _ => holds_free_lattice_evaluation fun ι _ _ => ∀ (D : Set (κ → ℂ)) (U : Set (ι → ℂ)) γ, IsOpen U → analytic_map_into_set D γ U →
  (∀ (e : κ ≃ ι) u, density_condition_good_points_density U u → InjOn γ D → (∀ z ∈ D, Injective (fderiv ℂ γ z)) → ∀ A ⊆ D, MeasurableSet A → upper_half_digit D (fun i => u (e i) ∘ γ) A = upper_half_digit U u (γ '' A)) ∧
  ∀ (s : Finset κ) u, density_condition_good_points_density D u → (∀ z ∈ D, rank_in_subset γ z < s.card) → (∀ i ∈ s, ∃ v, is_approximable_by_strictly_psh U v ∧ u i = v ∘ γ) → upper_half_digit D u = 0
def canonical_measure_zero_on_analytic_variety : Prop := holds_free_lattice_evaluation fun κ _ _ => ∀ (U : Set (κ → ℂ)) u (p : (κ → ℂ) → ℂ), density_condition_good_points_density U u → AnalyticOnNhd ℂ p U → (∀ z ∈ U, ∃ᶠ y in 𝓝 z, p y ≠ 0) →
  upper_half_digit U u {z | p z = 0} = 0
def block_matrix_determinant_multiplicativity : Prop := holds_free_lattice_evaluation fun κ _ _ => holds_free_lattice_evaluation fun ι _ _ => ∀ (H : κ → Matrix κ κ ℂ) (G : ι → Matrix (κ ⊕ ι) (κ ⊕ ι) ℂ), (∀ a, (H a).IsHermitian) →
  matrix_patch (Sum.elim (fun a => Matrix.fromBlocks (H a) 0 0 0) G) = matrix_patch H * matrix_patch fun i => (G i).toBlocks₂₂
def canonical_measure_fubini : Prop := holds_free_lattice_evaluation fun κ _ _ => holds_free_lattice_evaluation fun ι _ _ => ∀ (U : Set (κ → ℂ)) (D : Set (κ ⊕ ι → ℂ)) v (u : ι → (κ ⊕ ι → ℂ) → ℝ), density_condition_good_points_density U v → IsOpen D →
  MapsTo (· ∘ Sum.inl) D U → (∀ i, is_approximable_by_strictly_psh D (u i)) → ∀ g : (κ ⊕ ι → ℂ) → ℝ≥0∞, Measurable g →
    ∫⁻ z, g z ∂upper_half_digit D (Sum.elim (fun a z => v a (z ∘ Sum.inl)) u) =
      ∫⁻ y, ∫⁻ x, g (Sum.elim y x) ∂upper_half_digit {x | Sum.elim y x ∈ D} (fun i x => u i (Sum.elim y x)) ∂upper_half_digit U v
def gaussian_kernel_properties : Prop := holds_free_lattice_evaluation fun κ _ _ => (∃ c > (0 : ℝ), ∀ z : κ → ℂ, integrand (fun _ => to_finsupp_monomial_lemmas) z = c / (1 + c_smul_formula z) ^ (Fintype.card κ + 1) ∧
    integrand (fun i z => ‖z i‖ ^ 2) z = (2 / Real.pi) ^ Fintype.card κ) ∧
  IsProbabilityMeasure (upper_half_digit (univ : Set (κ → ℂ)) fun _ => to_finsupp_monomial_lemmas) ∧ ∫⁻ z, .ofReal (∑ i, |Real.log ‖z i‖|) ∂upper_half_digit (univ : Set (κ → ℂ)) (fun _ => to_finsupp_monomial_lemmas) ≠ ⊤
def canonical_measure_linear_compatibility : Prop := holds_free_lattice_evaluation fun κ _ _ => holds_free_lattice_evaluation fun ι _ _ => ∀ c : (ι → ℕ) → ℝ≥0, ∀ φ : κ → ι, ∃ c' : ℝ≥0, ∀ (U : Set (κ → ℂ)) (v : ι → (κ → ℂ) → ℝ) (m : Measure (κ → ℂ)),
  IsOpen U → (∀ j, is_approximable_by_strictly_psh U (v j)) → (∀ s : ι → ℕ, upper_half_digit U (fun _ => ∑ j, ((s j + 1 : ℕ) : ℝ) • v j) = c s • m) → upper_half_digit U (v ∘ φ) = c' • m

end analytic_box_measure_dynamics.K
