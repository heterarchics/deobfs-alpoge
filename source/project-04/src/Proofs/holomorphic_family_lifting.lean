import Proofs.bounded_cocycle_existence
import Proofs.subharmonic_viscosity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

def complex_laplacian_of_log_norm_sq (w : ℂ → ℝ) (t : ℂ) : ℝ := fderiv ℝ (fderiv ℝ w) t 1 1 + fderiv ℝ (fderiv ℝ w) t I I

def antisymmetric_derivative_pairing (a : ℂ → ℂ →L[ℝ] ℝ) (t : ℂ) : ℝ := fderiv ℝ a t 1 I - fderiv ℝ a t I 1

variable {ι : Type}

def cone_fibration_structure (O : Set ℂ) (f : ι → ℂ → ℂ) : Prop := IsOpen O ∧ (∀ i, DifferentiableOn ℂ (f i) O) ∧
  ∀ t ∈ O, ∃ M : ℝ, ∀ᶠ w in 𝓝 t, ∀ A : Finset ι, ∑ i ∈ A, ‖f i w‖ ^ 2 ≤ M

def sum_of_squared_norms (f : ι → ℂ → ℂ) (t : ℂ) : ℝ := ∑' i, ‖f i t‖ ^ 2

def normalized_squared_norm (f : ι → ℂ → ℂ) (t : ℂ) (i : ι) : ℝ := ‖f i t‖ ^ 2 / sum_of_squared_norms f t

def step_mean (κ : ι → ℝ) (p : ℂ → ι → ℝ) (t : ℂ) : ℝ := ∑' i, κ i * p t i

def bilinear_form_derivative (o : ι → ι → ℝ) (p : ℂ → ι → ℝ) (t : ℂ) : ℂ →L[ℝ] ℝ := fderiv ℝ (fun w => ∑' i, ∑' j, o i j * p t i * p w j) t

def holomorphic_lifting_property_order_weight_and_properties_3 : Prop := ∀ (ι : Type) (O : Set ℂ) (f : ι → ℂ → ℂ), cone_fibration_structure O f →
  ∃ Φ : ℂ → lp (fun _ : ι => ℂ) 2, DifferentiableOn ℂ Φ O ∧ ∀ t ∈ O, (∀ i, Φ t i = f i t) ∧ ‖Φ t‖ ^ 2 = sum_of_squared_norms f t

def log_norm_laplacian_identity_order_weight_and_properties_2 : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (Φ : ℂ → H) (t : ℂ),
  AnalyticAt ℂ Φ t → Φ t ≠ 0 → ContDiffAt ℝ 2 (fun w => Real.log (‖Φ w‖ ^ 2)) t ∧
    complex_laplacian_of_log_norm_sq (fun w => Real.log (‖Φ w‖ ^ 2)) t * ‖Φ t‖ ^ 2 =
      4 * ‖deriv Φ t - (inner ℂ (Φ t) (deriv Φ t) / (‖Φ t‖ ^ 2 : ℝ)) • Φ t‖ ^ 2

def order_condition_log_sum : Prop := ∀ (ι : Type) (O : Set ℂ) (f : ι → ℂ → ℂ), cone_fibration_structure O f → (∀ t ∈ O, ∃ i, f i t ≠ 0) →
  ContDiffOn ℝ 2 (fun t => Real.log (sum_of_squared_norms f t)) O ∧ ∃ P : ℂ → lp (fun _ : ι => ℝ) 1, ContDiffOn ℝ 2 P O ∧ ∀ t ∈ O,
    (∀ i, P t i = normalized_squared_norm f t i) ∧ HasSum (normalized_squared_norm f t) 1 ∧ ∀ A : Finset ι,
      (∑ i ∈ A, ‖(⟨fderiv ℝ P t 1 i, fderiv ℝ P t I i⟩ : ℂ)‖) ^ 2 ≤ complex_laplacian_of_log_norm_sq (fun t => Real.log (sum_of_squared_norms f t)) t

def bounded_bilinear_sum_bound : Prop := ∀ (ι : Type) (o : ι → ι → ℝ) (v : ι → ℂ) (M l : ℝ), (∀ i j, |o i j| ≤ M) →
  negative_type_condition o → (∀ A : Finset ι, (∑ i ∈ A, ‖v i‖) ^ 2 ≤ l) → HasSum v 0 →
    4 * Real.pi * |∑' i, ∑' j, o i j * (v i).re * (v j).im| ≤ l

def order_condition_full : Prop := ∀ (ι : Type) (O : Set ℂ) (f : ι → ℂ → ℂ), cone_fibration_structure O f → (∀ t ∈ O, ∃ i, f i t ≠ 0) →
  ContDiffOn ℝ 2 (fun t => Real.log (sum_of_squared_norms f t)) O ∧ (∀ t ∈ O, HasSum (normalized_squared_norm f t) 1) ∧
  (∀ (κ : ι → ℝ) (M : ℝ), (∀ i, |κ i| ≤ M) → ContDiffOn ℝ 2 (step_mean κ (normalized_squared_norm f)) O) ∧
  ∀ o : ι → ι → ℝ, (∀ i j, |o i j| ≤ 1) → ContDiffOn ℝ 1 (bilinear_form_derivative o (normalized_squared_norm f)) O ∧ ∀ t ∈ O,
    ‖bilinear_form_derivative o (normalized_squared_norm f) t‖ ^ 2 ≤ complex_laplacian_of_log_norm_sq (fun t => Real.log (sum_of_squared_norms f t)) t ∧
    (∀ (κ : ι → ℝ) (M : ℝ), (∀ i, |κ i| ≤ M) →
      bilinear_form_derivative (fun i j => o i j + κ j - κ i) (normalized_squared_norm f) t = bilinear_form_derivative o (normalized_squared_norm f) t + fderiv ℝ (step_mean κ (normalized_squared_norm f)) t) ∧
    ((∀ i j, o i j = -o j i) → negative_type_condition o →
      2 * Real.pi * |antisymmetric_derivative_pairing (bilinear_form_derivative o (normalized_squared_norm f)) t| ≤ complex_laplacian_of_log_norm_sq (fun t => Real.log (sum_of_squared_norms f t)) t)

def circle_map_with_pole (β : Option ℂ) (r θ : ℝ) : ℂ := β.elim (circleMap 0 r θ)⁻¹ fun b => circleMap b r θ

def circle_integral_of_form (Φ : ℂ → ℂ → ℝ) (β : Option ℂ) (r : ℝ) : ℝ := ∫ θ in (0 : ℝ)..2 * Real.pi, Φ (circle_map_with_pole β r θ) (deriv (circle_map_with_pole β r) θ)

def residue_integral_formula : Prop := ∀ (S : Finset ℂ) (a : ℂ → ℂ →L[ℝ] ℝ) (r : Option ℂ → ℝ), ContDiffOn ℝ 1 a (↑S)ᶜ → (∀ β, 0 < r β) →
  (∀ b ∈ S, ‖b‖ + r b < (r none)⁻¹ ∧ ∀ b' ∈ S, b' ≠ b → r b + r b' < ‖b' - b‖) →
    IntegrableOn (antisymmetric_derivative_pairing a) (ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) ∧
    ∫ t in ball 0 (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), antisymmetric_derivative_pairing a t = -∑ β ∈ S.insertNone, circle_integral_of_form (fun t => a t) β (r β)

def log_growth_lower_bound : Prop := ∀ (S : Finset ℂ) (w : ℂ → ℝ) (β : Option ℂ) (α C ε : ℝ), ContDiffOn ℝ 1 w (↑S)ᶜ → 0 < ε →
  (∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, w (circle_map_with_pole β r θ) ≤ 2 * α * Real.log r + C) →
    ∃ᶠ r in 𝓝[>] (0 : ℝ), 4 * Real.pi * α - ε ≤ circle_integral_of_form (fun t v => fderiv ℝ w t (-I * v)) β r

def subharmonic_log_bound (S : Finset ℂ) (w : ℂ → ℝ) (δ : ℝ) : Prop := ContDiffOn ℝ 2 w (↑S)ᶜ ∧ (∀ t ∉ S, 0 ≤ complex_laplacian_of_log_norm_sq w t) ∧
  ∃ (a : ℂ → ℝ) (C : ℝ), ∀ t ∉ S, w t ≤ ∑ b ∈ S, a b * Real.log (‖t - b‖ ^ 2) + δ * Real.log (1 + ‖t‖ ^ 2) + C

def weight_sum_upper_bound : Prop := ∀ (S : Finset ℂ) (w : ℂ → ℝ) (δ : ℝ), subharmonic_log_bound S w δ →
  IntegrableOn (complex_laplacian_of_log_norm_sq w) (↑S)ᶜ ∧ ∫ t in (↑S)ᶜ, complex_laplacian_of_log_norm_sq w t ≤ 4 * Real.pi * δ

def circle_integral_vanishing : Prop := ∀ (S : Finset ℂ) (m : ℂ → ℝ) (β : Option ℂ) (ε : ℝ), ContinuousOn m (↑S)ᶜ → (∀ t ∉ S, 0 ≤ m t) →
  IntegrableOn m (↑S)ᶜ → 0 < ε → ∃ᶠ r in 𝓝[>] (0 : ℝ), circle_integral_of_form (fun t v => √(m t) * ‖v‖) β r ≤ ε

def sum_of_masses_bound : Prop := ∀ (S : Finset ℂ) (w : ℂ → ℝ) (a : ℂ → ℂ →L[ℝ] ℝ) (m : Option ℂ → ℝ) (δ K : ℝ), subharmonic_log_bound S w δ →
  ContDiffOn ℝ 1 a (↑S)ᶜ → (∀ t ∉ S, 2 * Real.pi * |antisymmetric_derivative_pairing a t| ≤ complex_laplacian_of_log_norm_sq w t) → (∀ β ∈ S.insertNone, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |circle_integral_of_form (fun t => a t) β r - m β| ≤ K * circle_integral_of_form (fun t v => √(complex_laplacian_of_log_norm_sq w t) * ‖v‖) β r) →
    |∑ β ∈ S.insertNone, m β| ≤ 2 * δ

def zero_set_finiteness : Prop := ∀ (Q : Polynomial ℂ) (N : ℂ → ℝ) (m k : ℕ) (C : ℝ), Q ≠ 0 → ContinuousOn N {t | Q.eval t ≠ 0} →
  (∀ t, Q.eval t ≠ 0 → ‖Q.eval t‖ ^ m * N t ^ 2 ≤ C * (1 + ‖t‖ ^ 2) ^ k ∧
    (∃ h : ℂ → ℂ, AnalyticAt ℂ h t ∧ ‖h t‖ = N t ∧ ∀ᶠ w in 𝓝 t, ‖h w‖ ≤ N w) ∧
    (N t = 0 → ∃ M, ∀ᶠ w in 𝓝 t, N w ≤ M * ‖w - t‖)) →
  (∃ t, Q.eval t ≠ 0 ∧ N t ≠ 0) → {t | Q.eval t ≠ 0 ∧ N t = 0}.Finite

def smooth_partition_of_unity_order_weight_and_properties_2 : Prop := ∀ (ι : Type) (O : ι → Set ℂ), (∀ i, IsOpen (O i)) → ∃ χ : ι → ℂ → ℝ, ∀ t ∈ ⋃ i, O i,
  (∀ i, ContDiffAt ℝ 2 (χ i) t) ∧ ∃ A : Finset ι, (∀ i ∈ A, t ∈ O i) ∧
    ∀ᶠ w in 𝓝 t, ∑ i ∈ A, χ i w = 1 ∧ ∀ i ∉ A, χ i w = 0

def differentiable_limit_theorem : Prop := ∀ (n : ℕ) (O : Set (complex_vector_main_multivariable_approximation n)) (l : Filter ℕ) (f : ℕ → complex_vector_main_multivariable_approximation n → ℂ) (g : complex_vector_main_multivariable_approximation n → ℂ), l.NeBot →
  IsOpen O → (∀ j, DifferentiableOn ℂ (f j) O) → (∀ y ∈ O, ∃ s > 0, ∃ b, ∀ᶠ j in l, ∀ z ∈ ball y s, ‖f j z‖ ≤ b) →
  (∀ y ∈ O, Tendsto (fun j => f j y) l (𝓝 (g y))) → DifferentiableOn ℂ g O ∧ TendstoLocallyUniformlyOn f g l O

def finite_dim_eval_bound : Prop := ∀ (Y : Type) [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] (A : Set Y)
  (V : Submodule ℂ (Y → ℂ)), Module.Finite ℂ V → V ≠ ⊥ → μ Aᶜ = 0 → (∀ f ∈ V, MemLp f 2 μ ∧ (f =ᵐ[μ] 0 → f = 0)) →
    ∃ f ∈ V, ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ ≤ 1 ∧ ∃ y ∈ A, (Module.finrank ℂ V : ℝ) ≤ μ.real univ * ‖f y‖ ^ 2

end bounded_height_framework.height_bound_conjectures_2.Order
