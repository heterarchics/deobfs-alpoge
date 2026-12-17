module
public import Proofs.transcendence_error_bounds_2
public import Proofs.diophantine_roth_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_height_bound_framework
open diophantine_approximation_height_bounds NumberField MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.distance_completeness bounded_height_framework.transcendence_degree_height_bounds

def height_bound_framework_transcendence_height_bound_framework (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (n N : ℕ) (Φ : MvPolynomial (Option (Fin (n + 2))) ℤ),
    let Ψ : MvPolynomial (Fin (n + 2)) k := aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ
    IntermediateField.adjoin ℚ {θ} = ⊤ → θ ≠ 0 → (has_small_degree_annihilator g fun _ : Unit => θ) → main_estimates_and_descent g Φ → 0 < n → n + 2 < N →
      Ψ.IsHomogeneous N → (∀ x : Fin (n + 2) → AlgebraicClosure k, (∀ i, aeval x (pderiv i Ψ) = 0) → x = 0) →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (n + 2) → F), aeval x Ψ = 0 → x 0 ≠ 0 →
        (has_small_degree_annihilator (e g (finrank ℚ F)) fun l : Fin n => x l.succ.castSucc / x 0) ∨
          Height.logHeight x / finrank ℚ F ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def height_bound_instance_poly6 : Prop :=
  height_bound_framework_transcendence_height_bound_framework (fun g _ => functor_natural_number_computation ((g + 2) ^ 6)) fun g d L => error_bound_formula (functor_natural_number_computation ((g + 2) ^ 6)) d L

def height_bound_instance_linear : Prop := height_bound_framework_transcendence_height_bound_framework (fun g => shifted_bound_function_algebraic_independence_bounding functor_natural_number_computation ((g + 2) ^ 6)) fun g d L =>
  functor_natural_number_computation ((g + 2) ^ 6) * (L / d) + functor_natural_number_computation ((g + 2) ^ 6 + d)

def parametric_height_bound_multivariable (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (q s : ℕ) (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (K D A : V.divisor_data)
    (φ : V.K) (κ h a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.size_bound_class g →
    K.good_kahler_form (φ • smooth_proper_scheme_over_field.max_minors_matrix 𝒜.τ) → bounded_dependence_with_constant g 𝒜.τ φ → (∀ i, 𝒜.divisor_condition_divisor_valuation_covering_data g K i (κ i)) →
    D.stalk_condition_at_closed_points → (∀ i, 𝒜.divisor_condition_divisor_valuation_covering_data g D i (h i)) →
    A.auxiliary_sequence_condition m σ → m ≤ g → (∀ l, bounded_dependence_with_constant g 𝒜.τ (σ l)) → (∀ i, 𝒜.divisor_condition_divisor_valuation_covering_data g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    has_small_degree_annihilator (e g j (finrank ℚ F)) (P.extend_eval_to_K ∘ 𝒜.τ) ∨
    ∀ (c : theory_with_continuous_lub F → Fin (q + 1)) (S : Finset (theory_with_continuous_lub F)), (∀ w, 𝒜.norm_dominance P w (c w)) →
      (∑ᶠ w : theory_with_continuous_lub F, -Real.log (w.norm (P.extend_eval_to_K (κ (c w))))) +
          (∑ᶠ w : theory_with_continuous_lub F, -Real.log (w.norm (P.extend_eval_to_K (h (c w))))) ≤
        (∑ᶠ (w : theory_with_continuous_lub F) (_ : w ∉ S), min (-Real.log (w.norm (P.extend_eval_to_K (h (c w))))) w.local_height_weight) + ∑ w ∈ S, w.local_height_weight +
          1 / (j + 1) * (∑ᶠ w : theory_with_continuous_lub F, -Real.log (w.norm (P.extend_eval_to_K (a (c w))))) +
            err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def height_bound_multivariable_instance_transcendence_height_bound_framework_2 : Prop :=
  parametric_height_bound_multivariable (fun g j d => tower_degree_parameter (g + d) j) fun g j d L => L + tower_degree_parameter (g + d) j

def height_bound_multivariable_instance_v2 : Prop := diophantine_approximation_bound_height_bound_roth_theorem (fun g j _ => tower_degree_parameter g j) fun g j d L =>
  tower_degree_parameter g j * (d * (1 + Real.log d) ^ tower_degree_parameter g j + L)

def height_bound_multivariable_instance_v3 : Prop := parametric_height_bound_multivariable (fun g j _ => tower_degree_parameter g j) fun g j d L =>
  tower_degree_parameter g j * (d * (1 + Real.log d) ^ tower_degree_parameter g j + L)

end bounded_height_framework.transcendence_height_bound_framework
