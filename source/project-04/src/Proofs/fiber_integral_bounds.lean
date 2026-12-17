import Proofs.subharmonic_viscosity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace bounded_height_framework.height_bound_conjectures_2
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

structure structure_with_polynomial_data (X : Type) (n : ℕ) where
  Ω : Set X
  p : X → complex_vector_main_multivariable_approximation n
  Δ : MvPolynomial (Fin n) ℂ

def dim {X : Type} (A : Set (X → ℂ)) : ℕ := Module.finrank ℂ (Submodule.span ℂ A)

def le_sq_bound {X ι : Type} [Fintype ι] (W : ι → X → ℂ) (x : X) : ℝ := squared_norm_sum_main_multivariable_approximation fun i => W i x

namespace structure_with_polynomial_data
variable {X X' : Type} {n : ℕ} (U : structure_with_polynomial_data X n)

def fiber_of_p (ξ : complex_vector_main_multivariable_approximation n) : Set X := U.Ω ∩ U.p ⁻¹' {ξ}

def max_fiber_cardinality : ℕ := ⨆ ξ, (U.fiber_of_p ξ).ncard

def α (x : X) : ℝ := Real.log (1 + squared_norm_sum_main_multivariable_approximation (U.p x))

def top_val (g : X → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ ξ, ∑' x : U.fiber_of_p ξ, g x

def Le (φ ψ : X → ℝ) : Prop := ∃ C, ∀ x ∈ U.Ω, φ x ≤ ψ x + C

def pull (π : X' → X) : structure_with_polynomial_data X' n := ⟨π ⁻¹' U.Ω, U.p ∘ π, U.Δ⟩

def integrand {ι : Type} [Fintype ι] (g : ι → X → ℂ) (c : ℝ) (m : ℕ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (le_sq_bound g x) ^ (-c) * ENNReal.ofReal ((1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ m)⁻¹

def slice (U : structure_with_polynomial_data X (n + 1)) (a : complex_vector_main_multivariable_approximation (n + 1)) : structure_with_polynomial_data X n where
  Ω := {x ∈ U.Ω | U.p x 0 = a 0 + ∑ i : Fin n, a i.succ * U.p x i.succ}
  p x := Fin.tail (U.p x)
  Δ := MvPolynomial.aeval (Fin.cons (MvPolynomial.C (a 0) + ∑ i : Fin n, MvPolynomial.C (a i.succ) * MvPolynomial.X i)
    MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) U.Δ

def line_chart (U : structure_with_polynomial_data X (n + 1)) (L : complex_vector_main_multivariable_approximation (n + 1) × complex_vector_main_multivariable_approximation (n + 1)) : structure_with_polynomial_data X 1 where
  Ω := {x ∈ U.Ω | U.p x = L.1 + U.p x (Fin.last n) • L.2}
  p x _ := U.p x (Fin.last n)
  Δ := MvPolynomial.aeval (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) U.Δ

def log_asymptotic_bound (C : structure_with_polynomial_data X 1) (φ : X → ℝ) (δ : ℝ) : Prop := ∃ (a : ℂ →₀ ℝ) (c : ℝ), ∀ s : complex_vector_main_multivariable_approximation 1,
  MvPolynomial.eval s C.Δ ≠ 0 → s 0 ∉ a.support → |∑ᶠ x ∈ C.fiber_of_p s, φ x -
    (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + squared_norm_sum_main_multivariable_approximation s)| ≤ c

def quotient_index (C : structure_with_polynomial_data X 1) (φ : X → ℝ) : ℝ := sSup {δ | C.log_asymptotic_bound φ δ}

variable [TopologicalSpace X] [TopologicalSpace X']

def valid_branch_chart : Prop := U.Δ ≠ 0 ∧ (∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) ∧
  IsCoveringMapOn (U.Ω.domRestrict U.p) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} ∧ ∀ ξ, (U.fiber_of_p ξ).Finite

def connected_branch_chart : Prop := U.valid_branch_chart ∧ IsConnected U.Ω

def degree_d_covering (π : X' → X) (d : ℕ) : Prop := IsCoveringMapOn π U.Ω ∧ ∀ x ∈ U.Ω, (π ⁻¹' {x}).encard = d

def local_section (O : Set (complex_vector_main_multivariable_approximation n)) (σ : complex_vector_main_multivariable_approximation n → X) : Prop :=
  IsOpen O ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ

def holomorphic_on_chart (f : X → ℂ) : Prop := ∀ O σ, U.local_section O σ → DifferentiableOn ℂ (f ∘ σ) O

def polynomial_growth_holomorphic (f : X → ℂ) : Prop := U.holomorphic_on_chart f ∧ ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
  ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (a * (U.Δ.totalDegree + 1))

def degree_submodule (w : X → ℝ≥0∞) : Set (X → ℂ) :=
  {f | U.holomorphic_on_chart f ∧ (∀ x ∉ U.Ω, f x = 0) ∧ U.top_val (fun x => ‖f x‖ₑ ^ 2 * w x) < ⊤}

def adjoin_element_reduction_mod_p (φ : X → ℝ) : Set (X → ℂ) := U.degree_submodule fun x => ENNReal.ofReal (Real.exp (-φ x))

def cauchy_bounded_distance (φ : X → ℝ) : Set (X → ℂ) :=
  {f | U.holomorphic_on_chart f ∧ (∀ x ∉ U.Ω, f x = 0) ∧ ∃ C : ℝ, ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)}

def vertical_independent (B : X → ℝ) : Prop := ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, U.polynomial_growth_holomorphic (W i)) ∧
  ∀ x ∈ U.Ω, 0 < le_sq_bound W x ∧ B x = Real.log (le_sq_bound W x)

def is_difference_of_basis_elements (φ : X → ℝ) : Prop := ∃ B B', U.vertical_independent B ∧ U.vertical_independent B' ∧ φ = B - B'

def HasGoodLimit (φ : X → ℝ) : Prop := φ ∈ Submodule.span ℝ {B | U.vertical_independent B}

def algebraic_independence_bounding (β : X → ℝ) : Prop := ∃ k : ℕ, 0 < k ∧ ∃ h ∈ U.cauchy_bounded_distance ((k : ℝ) • β), h ≠ 0

def atom_2 (φ : X → ℝ) : ℝ := ⨅ ε : Ioi (0 : ℝ),
  limsup (fun s : ℝ => (n.factorial * dim (U.adjoin_element_reduction_mod_p (s • (φ + (ε : ℝ) • U.α))) : ℝ) / s ^ n) atTop

def graded_automorphism (V : structure_with_polynomial_data X n) (J : X → ℂ) : Prop := V.valid_branch_chart ∧ V.Ω.Nonempty ∧
  (∃ h, U.polynomial_growth_holomorphic h ∧ V.Ω = {x ∈ U.Ω | h x ≠ 0} ∧ ∀ i, ∃ f, U.polynomial_growth_holomorphic f ∧ ∀ x ∈ V.Ω, V.p x i * h x = f x) ∧
  (∀ f, U.polynomial_growth_holomorphic f → V.polynomial_growth_holomorphic f) ∧ V.polynomial_growth_holomorphic J ∧ (∀ x ∈ V.Ω, J x ≠ 0) ∧
  ∀ O σ, U.local_section O σ → ∀ ξ ∈ O, σ ξ ∈ V.Ω → (fderiv ℂ (V.p ∘ σ) ξ).det = J (σ ξ)

def defect_of_curve (C : structure_with_polynomial_data X 1) : ℤ := dim (C.adjoin_element_reduction_mod_p C.α) - C.max_fiber_cardinality

end structure_with_polynomial_data

def random_matrix_product_filter : (n : ℕ) → Filter (complex_vector_main_multivariable_approximation (n + 1) × complex_vector_main_multivariable_approximation (n + 1))
  | 0 => pure (0, 1)
  | n + 1 => (ae (volume : Measure (complex_vector_main_multivariable_approximation (n + 2)))).bind fun a => (random_matrix_product_filter n).map fun L =>
      (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2)

structure covering_space_data (d : ℕ) : Type 1 where
  E : Type
  [top : TopologicalSpace E]
  q : E → complex_vector_main_multivariable_approximation d
  deg : ℕ
  deg_pos : 0 < deg
  covering : IsCoveringMapOn q {y | Function.Injective y}
  card : ∀ y, Function.Injective y → (q ⁻¹' {y}).encard = deg

attribute [instance] covering_space_data.top

variable {X X' : Type} {n d : ℕ}

abbrev covering_space_data.Over (E : covering_space_data d) (y : X → complex_vector_main_multivariable_approximation d) : Type := {z : X × E.E // y z.1 = E.q z.2}

def covering_space_data.proj (E : covering_space_data d) (y : X → complex_vector_main_multivariable_approximation d) (z : E.Over y) : X := z.1.1

variable [TopologicalSpace X] [TopologicalSpace X']

def structure_with_polynomial_data.is_admissible_tuple (U : structure_with_polynomial_data X n) (y : X → complex_vector_main_multivariable_approximation (d + 2)) : Prop := Continuous y ∧
  (∀ x, Function.Injective (y x) ∧ y x 0 = 0 ∧ y x 1 = 1) ∧ ∀ i, U.polynomial_growth_holomorphic fun x => y x i

def admits_covering_lift (y : X → complex_vector_main_multivariable_approximation d) (π : X' → X) : Prop := ∃ (E : covering_space_data d) (ι : X' → E.E), Continuous ι ∧
  (∀ z, E.q (ι z) = y (π z)) ∧ Function.Injective fun z => (π z, ι z)

def teichmuller_product (y : X → complex_vector_main_multivariable_approximation d) (x : X) : ℝ := Real.log (squared_norm_sum_main_multivariable_approximation (y x))

def root_element (y : X → complex_vector_main_multivariable_approximation d) (x : X) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, (teichmuller_product y x - Real.log (‖y x i - y x j‖ ^ 2))

end bounded_height_framework.height_bound_conjectures_2
