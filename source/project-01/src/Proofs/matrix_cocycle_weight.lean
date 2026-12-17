import Mathlib

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type} [MeasurableSpace Y]
abbrev real_matrix (ι : Type) := Matrix ι ι ℝ
instance : MeasurableSpace (real_matrix ι) := borel _
instance : BorelSpace (real_matrix ι) := ⟨rfl⟩
def matrix_entries_are_polynomials_of_bounded_degree (w : ι → ℝ) (A : real_matrix ι) : Prop := IsUnit A ∧ ∀ i j, A i j ≠ 0 → w i = w j
def ge_pow_two (w : ι → ℝ) (X : real_matrix ι) : Prop := ∀ i j, X i j ≠ 0 → w j < w i
def diagonal_exp_weight (w : ι → ℝ) (t : ℝ) : real_matrix ι := Matrix.diagonal fun i => Real.exp (t * w i)
def matrix_cocycle (T : Y → Y) (A : Y → real_matrix ι) : ℕ → Y → real_matrix ι
  | 0, _ => 1
  | n + 1, y => A (T^[n] y) * matrix_cocycle T A n y
def height_bound_algebraic_independence (P : Measure Y) (T : Y → Y) (w : ι → ℝ) (A : Y → real_matrix ι) : Prop :=
  Measurable A ∧ (∀ᵐ y ∂P, matrix_entries_are_polynomials_of_bounded_degree w (A y)) ∧ ∀ ε > (0 : ℝ), ∃ C : Y → ℝ, Measurable C ∧ ∀ᵐ y ∂P, ∀ n : ℕ,
    ‖diagonal_exp_weight w (-n) * matrix_cocycle T A n y‖ + ‖(matrix_cocycle T A n y)⁻¹ * diagonal_exp_weight w n‖ ≤ C y * C (T^[n] y) * Real.exp (ε * n)
def log_norm_integrable (P : Measure Y) (A : Y → real_matrix ι) : Prop := Integrable (fun y => Real.log (1 + ‖A y‖ + ‖(A y)⁻¹‖)) P
def measurable_submodule_family {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Y → Submodule ℝ F) : Prop := ∀ c, Measurable fun y => infDist c (v y : Set F)

def main_invariance_theorem : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y)
  (w : ι → ℝ) (A : Y → real_matrix ι) (v : Y → Submodule ℝ (ι → ℝ)), MeasurePreserving T P P → height_bound_algebraic_independence P T w A → measurable_submodule_family v →
    (∀ᵐ y ∂P, v (T y) ≤ (v y).map (A y).mulVecLin) → ∀ᵐ y ∂P, (v y).map (A y).mulVecLin = v (T y) ∧ ∀ t, (v y).map (diagonal_exp_weight w t).mulVecLin = v y
def compact_image_approximation : Prop := ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (P : Measure Y) [IsFiniteMeasure P] (F : Y → ℕ → ℝ) (G : Set Y),
  Measurable F → (∀ᵐ y ∂P, y ∈ G) → ∀ η > (0 : ENNReal), ∃ K ⊆ G, MeasurableSet K ∧ P Kᶜ ≤ η ∧ IsCompact (F '' K)
def subgroup_is_special : Prop := ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (Y : Type) [MeasurableSpace Y]
  (f : ℕ → Y → F →ₗ[ℝ] ℝ), (∀ i c, Measurable fun y => f i y c) → measurable_submodule_family fun y => ⨅ i, LinearMap.ker (f i y)
def zilber_pink_proof : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y)
  (w : ι → ℝ) (A : Y → real_matrix ι), Ergodic T P → height_bound_algebraic_independence P T w A →
    (Integrable (fun y => Real.log (1 + ‖A y‖)) P ∨ Integrable (fun y => Real.log (1 + ‖(A y)⁻¹‖)) P) → log_norm_integrable P A

def integer_matrix_cocycle (T : Y ≃ᵐ Y) (A : Y → real_matrix ι) : ℤ → Y → real_matrix ι
  | .ofNat n, y => matrix_cocycle T A n y
  | .negSucc n, y => (matrix_cocycle T A (n + 1) (T.symm^[n + 1] y))⁻¹
def integer_iterate (T : Y ≃ᵐ Y) : ℤ → Y → Y
  | .ofNat n => T^[n]
  | .negSucc n => T.symm^[n + 1]
def graded_submodule_family (T : Y ≃ᵐ Y) (A : Y → real_matrix ι) (χ : ℝ) (y : Y) (v : ι → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℤ, ‖(integer_matrix_cocycle T A n y).mulVec v‖ ≤ C * Real.exp (χ * n + ε * |(n : ℝ)|)
def epsilon_function_data (P : Measure Y) (T : Y ≃ᵐ Y) (A : Y → real_matrix ι) : Prop := Ergodic T P ∧ Measurable A ∧ (∀ y, IsUnit (A y)) ∧ log_norm_integrable P A
def weight_data_structure_analytic_structural_axioms (P : Measure Y) (T : Y ≃ᵐ Y) (A : Y → real_matrix ι) (w : ι → ℝ) (Z : Y → real_matrix ι) : Prop :=
  Measurable Z ∧ ∀ᵐ y ∂P, IsUnit (Z y) ∧ matrix_entries_are_polynomials_of_bounded_degree w ((Z (T y))⁻¹ * A y * Z y) ∧ ∀ i, graded_submodule_family T A (w i) y fun j => Z y j i
def Sub (P : Measure Y) (T : Y → Y) (a : ℕ → Y → ℝ) (χ : ℝ) : Prop := (∀ n, Measurable (a n) ∧ Integrable (a n) P) ∧ (∀ y, a 0 y = 0) ∧
  (∀ k n y, a (k + n) y ≤ a k y + a n (T^[k] y)) ∧ Tendsto (fun n : ℕ => (∫ y, a n y ∂P) / n) atTop (𝓝 χ)
def main_multiplicative_ergodic_theorem : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → real_matrix ι), epsilon_function_data P T A → ∃ w Z, weight_data_structure_analytic_structural_axioms P T A w Z
def hull_expansion_property : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (T : Y ≃ᵐ Y) (A : Y → real_matrix ι), (∀ y, IsUnit (A y)) →
  (∀ k n y, integer_iterate T (k + n) y = integer_iterate T n (integer_iterate T k y) ∧ integer_matrix_cocycle T A (k + n) y = integer_matrix_cocycle T A n (integer_iterate T k y) * integer_matrix_cocycle T A k y ∧ IsUnit (integer_matrix_cocycle T A n y)) ∧
  (Measurable A → ∀ n, Measurable (integer_matrix_cocycle T A n) ∧ Measurable fun y => (A y)⁻¹)
def birkhoff_ergodic_theorem : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) (f : Y → ℝ), Ergodic T P → Measurable f →
  Integrable f P → ∀ᵐ y ∂P, Tendsto (fun n : ℕ => birkhoffSum T f n y / n) atTop (𝓝 (∫ y, f y ∂P))
def sublinear_coboundary_bound : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (f : Y → ℝ), Ergodic T P → Measurable f →
  Integrable (fun y => f (T y) - f y) P → ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℤ, |f (integer_iterate T n y)| ≤ C + ε * |(n : ℝ)|
def subadditive_upper_bound : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) a χ, Ergodic T P → Sub P T a χ →
  ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℕ, a n y ≤ C + (χ + ε) * n
def subadditive_max_achieved : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) a χ, MeasurePreserving T P P → Sub P T a χ →
  0 < χ → P {y | ∃ᶠ n in atTop, ∀ k ≤ n, a (n - k) (T^[k] y) ≤ a n y} ≠ 0
def projector_existence : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ p : Submodule ℝ (ι → ℝ) → real_matrix ι,
  (∀ v, (p v).transpose = p v ∧ p v * p v = p v ∧ LinearMap.range (p v).mulVecLin = v ∧ (p v).trace = Module.finrank ℝ v) ∧
  (∀ (Y : Type) [MeasurableSpace Y] (v : Y → Submodule ℝ (ι → ℝ)), measurable_submodule_family v ↔ Measurable fun y => p (v y)) ∧
  ∃ c : ℝ, ∀ (g : real_matrix ι) v v', IsUnit g → ‖p (v.map g.mulVecLin) - p (v'.map g.mulVecLin)‖ ≤ c * ‖g‖ * ‖g⁻¹‖ * ‖p v - p v'‖
def summable_implies_measurable_submodule : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (B : ℕ → Y → real_matrix ι) (v : Y → Submodule ℝ (ι → ℝ)),
  (∀ k, Measurable (B k)) → (∀ y u, u ∈ v y ↔ Summable fun k => ‖(B k y).mulVec u‖ ^ 2) → measurable_submodule_family v
def lyapunov_spectrum_existence : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
  (T : Y ≃ᵐ Y) (A : Y → real_matrix ι), epsilon_function_data P T A → ∃ (χ : ℝ) (k : ℕ) (v : Y → Submodule ℝ (ι → ℝ)), 0 < k ∧ measurable_submodule_family v ∧ ∀ᵐ y ∂P, Module.finrank ℝ (v y) = k ∧
    (v y).map (A y).mulVecLin = v (T y) ∧ (∀ u ∈ v y, graded_submodule_family T A χ y u) ∧ ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℕ, ‖(integer_matrix_cocycle T A (-n) y)⁻¹‖ ≤ C * Real.exp ((χ + ε) * n)
def reduction_exists : Prop := ∀ (k l : ℕ) (Y : Type) [MeasurableSpace Y] (v : Y → Submodule ℝ (Fin k ⊕ Fin l → ℝ)), measurable_submodule_family v →
  ∃ (M : Y → real_matrix (Fin k ⊕ Fin l)) (c : ℝ), Measurable M ∧ ∀ y, IsUnit (M y) ∧ ‖M y‖ + ‖(M y)⁻¹‖ ≤ c ∧
    (Module.finrank ℝ (v y) = k → ∀ u, (M y).mulVec u ∈ v y ↔ ∀ i, u (.inr i) = 0)
def polynomial_step_bound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → real_matrix ι) (χ : ℝ), epsilon_function_data P T A → (∀ᵐ y ∂P, ∀ u, graded_submodule_family T A χ y u) →
    ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ k n : ℤ, ‖integer_matrix_cocycle T A n (integer_iterate T k y)‖ ≤ C * Real.exp (χ * n + ε * (|(n : ℝ)| + |(k : ℝ)|))
def block_matrix_cocycle_extension : Prop := ∀ (k l : ℕ) (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (A : Y → real_matrix (Fin k ⊕ Fin l))
  (χ : ℝ) w Z, epsilon_function_data P T A → (∀ y, (A y).toBlocks₂₁ = 0) → epsilon_function_data P T (fun y => (A y).toBlocks₁₁) → epsilon_function_data P T (fun y => (A y).toBlocks₂₂) →
    (∀ᵐ y ∂P, ∀ u, graded_submodule_family T (fun y => (A y).toBlocks₁₁) χ y u) → weight_data_structure_analytic_structural_axioms P T (fun y => (A y).toBlocks₂₂) w Z → (∀ i, w i ≤ χ) →
    ∃ Z', weight_data_structure_analytic_structural_axioms P T A (Sum.elim (fun _ => χ) w) Z'
def main_multiplicative_ergodic_theorem_definition : Prop := hull_expansion_property → lyapunov_spectrum_existence → reduction_exists → block_matrix_cocycle_extension → main_multiplicative_ergodic_theorem
def unit_cocycle_eigenvalue_characterization : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → real_matrix ι) w Z, MeasurePreserving T P P → Measurable A → (∀ y, IsUnit (A y)) → weight_data_structure_analytic_structural_axioms P T A w Z →
    height_bound_algebraic_independence P T w (fun y => (Z (T y))⁻¹ * A y * Z y) ∧ ∀ᵐ y ∂P, ∀ χ u, graded_submodule_family T A χ y ((Z y).mulVec u) ↔ ∀ i, u i ≠ 0 → w i = χ

end analytic_box_measure_dynamics.G
