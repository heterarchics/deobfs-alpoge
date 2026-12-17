import Mathlib
import Proofs.analytic_cover_properties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.B

open scoped NNReal ENNReal Topology
open Filter

noncomputable section

def monomial_product_monomial_span_quadratic_relation {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A) (α : σ →₀ ℕ) : A :=
  ∏ i, x i ^ α i

def wt {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) : ℝ≥0∞ :=
  ∏ i, (ρ i : ℝ≥0∞) ^ α i

def weighted_norm_sum {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) : ℝ≥0∞ :=
  ∑' α : σ →₀ ℕ, (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α

def convergent_at_weight {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : Set (MvPowerSeries σ ℂ) :=
  {f | weighted_norm_sum ρ f < ⊤}

def positive_weight {σ : Type} (ρ : σ → ℝ≥0) : Prop := ∀ i, 0 < ρ i

def everywhere_convergent (σ : Type) [Fintype σ] : Set (MvPowerSeries σ ℂ) :=
  {f | ∃ ρ : σ → ℝ≥0, positive_weight ρ ∧ weighted_norm_sum ρ f < ⊤}

def eval_general {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] (y : σ → A)
    (f : MvPowerSeries σ ℂ) : A :=
  ∑' α : σ →₀ ℕ, MvPowerSeries.coeff α f • monomial_product_monomial_span_quadratic_relation y α

def ev {σ : Type} [Fintype σ] (f : MvPowerSeries σ ℂ) (x : σ → ℂ) : ℂ := eval_general x f

def sum_finsupp_equiv {Λ X : Type} (γ : Λ →₀ ℕ) (β : X →₀ ℕ) : Λ ⊕ X →₀ ℕ :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm (γ, β)

def slice {Λ X : Type} (f : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) : MvPowerSeries Λ ℂ :=
  fun γ => MvPowerSeries.coeff (sum_finsupp_equiv γ β) f

open Classical in
def embed_no_x_vars {Λ X : Type} (a : MvPowerSeries Λ ℂ) : MvPowerSeries (Λ ⊕ X) ℂ :=
  fun γ => if (Finsupp.sumFinsuppEquivProdFinsupp γ).2 = 0 then
    MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp γ).1 a else 0

def monomial_from_finsupp {Λ X : Type} (β : X →₀ ℕ) : MvPowerSeries (Λ ⊕ X) ℂ :=
  MvPowerSeries.monomial (sum_finsupp_equiv 0 β) 1

open Classical in
def trunc_lt {σ : Type} [Fintype σ] (S : Finset σ) (n : ℕ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries σ ℂ :=
  fun α => if (∑ i ∈ S, α i) < n ∧ ∀ i, i ∉ S → α i = 0 then MvPowerSeries.coeff α f else 0

def option_elim_map_power_series_weighted_norm_framework {Y : Type} (s : ℂ) (y : Y → ℂ) : Option Y → ℂ := fun o => Option.elim o s y

def extract_third_component_finsupp {Y R structure_admissible_data : Type} (γ : Y ⊕ (R ⊕ structure_admissible_data) →₀ ℕ) : structure_admissible_data →₀ ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp γ).2).2

def belongs_to_ideal_generated_by {σ : Type} [Fintype σ] {J : Type} [Fintype J] (a : J → MvPowerSeries σ ℂ)
    (f : MvPowerSeries σ ℂ) : Prop :=
  ∃ h : J → MvPowerSeries σ ℂ, (∀ j, h j ∈ everywhere_convergent σ) ∧ f = ∑ j, h j * a j

def twisted_discriminant {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] (h : (D → ℂ) → (R → ℂ))
    (x : D → ℂ) : Matrix R D ℂ :=
  LinearMap.toMatrix' ((fderiv ℂ h x : (D → ℂ) →L[ℂ] (R → ℂ)) : (D → ℂ) →ₗ[ℂ] (R → ℂ))

def prime_avoidance_ideal_set {V : Type} (eisenstein_lambert_series : Finset V) (G : V → MvPolynomial V ℂ) :
    Set (Ideal (MvPolynomial V ℂ)) :=
  {𝔭 | 𝔭.IsPrime ∧ (∀ j, j ∉ eisenstein_lambert_series → G j ∈ 𝔭) ∧
    ∀ f ∈ MvPolynomial.supported ℂ (eisenstein_lambert_series : Set V), f ∈ 𝔭 → f = 0}

def norm_is_seminorm : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ) (c : ℂ),
    weighted_norm_sum ρ (f + g) ≤ weighted_norm_sum ρ f + weighted_norm_sum ρ g ∧
      weighted_norm_sum ρ (c • f) = (‖c‖₊ : ℝ≥0∞) * weighted_norm_sum ρ f ∧ weighted_norm_sum ρ 1 = 1

def norm_is_submultiplicative : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ),
    weighted_norm_sum ρ (f * g) ≤ weighted_norm_sum ρ f * weighted_norm_sum ρ g

def span_membership_from_ode : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ ρ' : σ → ℝ≥0), (∀ i, ρ i ≤ ρ' i) →
    ∀ f : MvPowerSeries σ ℂ, weighted_norm_sum ρ f ≤ weighted_norm_sum ρ' f

def norm_completeness_condition : Prop :=
  ∀ (σ : Type) [Fintype σ] (ρ : σ → ℝ≥0), positive_weight ρ → ∀ F : ℕ → MvPowerSeries σ ℂ,
    ∑' k, weighted_norm_sum ρ (F k) < ⊤ → ∃ f : MvPowerSeries σ ℂ,
      (∀ α, HasSum (fun k => MvPowerSeries.coeff α (F k)) (MvPowerSeries.coeff α f)) ∧
        weighted_norm_sum ρ f ≤ ∑' k, weighted_norm_sum ρ (F k)

def evaluation_is_algebra_homomorphism : Prop :=
  ∀ (σ : Type) [Fintype σ] (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    ‖(1 : A)‖ ≤ 1 → ∀ (ρ : σ → ℝ≥0) (y : σ → A), (∀ i, ‖y i‖ ≤ (ρ i : ℝ)) →
      ∀ f ∈ convergent_at_weight ρ, ∀ g ∈ convergent_at_weight ρ,
        HasSum (fun α => MvPowerSeries.coeff α f • monomial_product_monomial_span_quadratic_relation y α) (eval_general y f) ∧
          ‖eval_general y f‖ ≤ (weighted_norm_sum ρ f).toReal ∧ eval_general y (f + g) = eval_general y f + eval_general y g ∧
          eval_general y (f * g) = eval_general y f * eval_general y g ∧ eval_general y (1 : MvPowerSeries σ ℂ) = 1 ∧
          ∀ c : ℂ, eval_general y (c • f) = c • eval_general y f

def analytic_at_zero_iff_power_series_power_series_weighted_norm_framework : Prop :=
  ∀ (σ : Type) [Fintype σ] (Φ : (σ → ℂ) → ℂ),
    AnalyticAt ℂ Φ 0 ↔ ∃ f ∈ everywhere_convergent σ, Φ =ᶠ[𝓝 0] ev f

def evaluation_injective_on_unit : Prop :=
  ∀ f ∈ everywhere_convergent Unit, ∀ g ∈ everywhere_convergent Unit, ev f =ᶠ[𝓝 0] ev g → f = g

def analytic_derivative_vanishing : Prop :=
  ∀ (σ : Type) [Fintype σ] (S : Finset σ) (ρ r₁ r₂ : ℝ≥0) (n : ℕ) (f : MvPowerSeries σ ℂ)
    (x : σ → ℂ), 0 < ρ → r₁ ≤ ρ → r₂ ≤ ρ → weighted_norm_sum (fun _ => ρ) f < ⊤ →
    (∀ i ∈ S, ‖x i‖ ≤ (r₁ : ℝ)) → (∀ i, i ∉ S → ‖x i‖ ≤ (r₂ : ℝ)) →
    ‖ev (f - trunc_lt S n f) x‖ ≤
      (weighted_norm_sum (fun _ => ρ) f).toReal * (((r₁ : ℝ) / ρ) ^ n + (r₂ : ℝ) / ρ)

def norm_slice_decomposition : Prop :=
  ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (h_obtain_5 : Λ → ℝ≥0) (rho_inr : X → ℝ≥0)
    (f : MvPowerSeries (Λ ⊕ X) ℂ),
    weighted_norm_sum (Sum.elim h_obtain_5 rho_inr) f = ∑' β : X →₀ ℕ, weighted_norm_sum h_obtain_5 (slice f β) * wt rho_inr β

def injective_reindexing_weight_bound_power_series_weighted_norm_framework : Prop :=
  ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (ρ : σ → ℝ≥0) (ρ' : τ → ℝ≥0)
    (e : (σ →₀ ℕ) → (τ →₀ ℕ)), Function.Injective e → (∀ α, wt ρ' (e α) ≤ wt ρ α) →
    ∀ (f : MvPowerSeries σ ℂ) (g : MvPowerSeries τ ℂ),
      (∀ α, MvPowerSeries.coeff (e α) g = MvPowerSeries.coeff α f) →
      (∀ β, β ∉ Set.range e → MvPowerSeries.coeff β g = 0) → weighted_norm_sum ρ' g ≤ weighted_norm_sum ρ f

def equiv_reindex_power_series {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries σ ℂ) : MvPowerSeries τ ℂ :=
  fun β => MvPowerSeries.coeff (Finsupp.equivMapDomain e.symm β) f

def slice_evaluation_and_reindex_laws : Prop :=
  (∀ (Λ X : Type) [Fintype Λ] [Fintype X] (h_obtain_5 : Λ → ℝ≥0) (rho_inr : X → ℝ≥0)
      (f : MvPowerSeries (Λ ⊕ X) ℂ), weighted_norm_sum (Sum.elim h_obtain_5 rho_inr) f < ⊤ →
      ∀ (lam : Λ → ℂ) (x : X → ℂ), (∀ i, ‖lam i‖ ≤ (h_obtain_5 i : ℝ)) → (∀ i, ‖x i‖ ≤ (rho_inr i : ℝ)) →
        HasSum (fun β : X →₀ ℕ => ev (slice f β) lam * monomial_product_monomial_span_quadratic_relation x β) (ev f (Sum.elim lam x))) ∧
  (∀ (Λ X : Type) [Fintype Λ] [Fintype X] (a : MvPowerSeries Λ ℂ) (lam : Λ → ℂ) (x : X → ℂ),
      ev (embed_no_x_vars (X := X) a) (Sum.elim lam x) = ev a lam) ∧
  (∀ (σ τ : Type) [Fintype σ] [Fintype τ] (e : σ ≃ τ) (f : MvPowerSeries σ ℂ) (y : τ → ℂ),
      ev (equiv_reindex_power_series e f) y = ev f (fun i => y (e i)))

def galois_sum_bound_prop : Prop :=
  ∀ (σ J : Type) [Fintype σ] [Fintype J] (ρ : σ → ℝ≥0), positive_weight ρ →
    ∀ (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ), (∀ j, weighted_norm_sum ρ (u j) ≤ wt ρ (α j) / 2) →
    ∀ f ∈ convergent_at_weight ρ, ∃ (h : J → MvPowerSeries σ ℂ) (r : MvPowerSeries σ ℂ),
      f = ∑ j, h j * (MvPowerSeries.monomial (α j) 1 + u j) + r ∧
        ∑ j, weighted_norm_sum ρ (h j) * wt ρ (α j) ≤ 2 * weighted_norm_sum ρ f ∧
        ∀ β, MvPowerSeries.coeff β r ≠ 0 → ∀ j, ¬ α j ≤ β

def leading_monomial_dominance : Prop :=
  ∀ (σ : Type) [Fintype σ] (ω : σ → ℕ), (∀ i, 0 < ω i) →
    ∀ (g : MvPowerSeries σ ℂ) (α₀ : σ →₀ ℕ), g ∈ everywhere_convergent σ → MvPowerSeries.coeff α₀ g = 1 →
    (∀ α, α ≠ α₀ → MvPowerSeries.coeff α g ≠ 0 → ∑ i, ω i * α₀ i < ∑ i, ω i * α i) →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ≥0),
      weighted_norm_sum (fun i => θ ^ ω i) (g - MvPowerSeries.monomial α₀ 1) ≤ wt (fun i => θ ^ ω i) α₀ / 2

def division_by_prepared_polynomial : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : MvPowerSeries (Option Y) ℂ) (μ : ℕ), P ∈ everywhere_convergent (Option Y) →
    (∀ k < μ, MvPowerSeries.coeff (Finsupp.single none k) P = 0) →
    MvPowerSeries.coeff (Finsupp.single none μ) P ≠ 0 →
    ∀ f ∈ everywhere_convergent (Option Y), ∃ h ∈ everywhere_convergent (Option Y),
      ∀ α : Option Y →₀ ℕ, μ ≤ α none → MvPowerSeries.coeff α (f - h * P) = 0

def analytic_nonvanishing_restriction : Prop :=
  ∀ (Y : Type) [Fintype Y] (f : (Option Y → ℂ) → ℂ), AnalyticAt ℂ f 0 → ¬ (f =ᶠ[𝓝 0] 0) →
    ∃ c : Y → ℤ, ¬ ((fun s : ℂ => f (option_elim_map_power_series_weighted_norm_framework s (fun i => s * (c i : ℂ)))) =ᶠ[𝓝 0] 0)

def uniform_ideal_membership_bound_power_series_weighted_norm_framework : Prop :=
  ∀ (σ K : Type) [Fintype σ] [Fintype K] (J : K → Type) [∀ k, Fintype (J k)]
    (a : ∀ k, J k → MvPowerSeries σ ℂ), (∀ k j, a k j ∈ everywhere_convergent σ) →
    ∀ ε : ℝ≥0, 0 < ε → ∃ ρ : σ → ℝ≥0, positive_weight ρ ∧ (∀ i, ρ i < ε) ∧ ∃ C : ℝ≥0,
      ∀ k, ∀ f ∈ convergent_at_weight ρ, belongs_to_ideal_generated_by (a k) f →
        ∃ h : J k → MvPowerSeries σ ℂ, f = ∑ j, h j * a k j ∧
          ∀ j, weighted_norm_sum ρ (h j) ≤ (C : ℝ≥0∞) * weighted_norm_sum ρ f

def finite_ideal_generation : Prop :=
  ∀ (σ : Type) [Fintype σ] (S : Set (MvPowerSeries σ ℂ)), S ⊆ everywhere_convergent σ →
    ∃ F : Finset (MvPowerSeries σ ℂ), (↑F : Set (MvPowerSeries σ ℂ)) ⊆ S ∧
      ∀ f ∈ S, belongs_to_ideal_generated_by (fun x : F => (x : MvPowerSeries σ ℂ)) f

def p_adic_quotient_completion : Prop :=
  ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (Φ : MvPowerSeries (Λ ⊕ X) ℂ), Φ ∈ everywhere_convergent (Λ ⊕ X) →
    ∃ (A : Finset (X →₀ ℕ)) (U : (X →₀ ℕ) → MvPowerSeries (Λ ⊕ X) ℂ),
      (∀ β ∈ A, slice Φ β ≠ 0) ∧ (∀ β ∈ A, U β ∈ everywhere_convergent (Λ ⊕ X) ∧ slice (U β) 0 = 1) ∧
        Φ = ∑ β ∈ A, embed_no_x_vars (slice Φ β) * monomial_from_finsupp β * U β

def gl_valuation_lift : Prop :=
  ∀ (Y structure_admissible_data : Type) [Fintype Y] [Fintype structure_admissible_data] (ℓ : ℕ)
    (lt : (structure_admissible_data →₀ ℕ) → (structure_admissible_data →₀ ℕ) → Prop), IsStrictTotalOrder (structure_admissible_data →₀ ℕ) lt →
    (∀ a b c, lt a b → lt (a + c) (b + c)) → (∀ b, b ≠ 0 → lt 0 b) →
    ∀ κ : structure_admissible_data → Fin ℓ → ℚ,
    ∃ (r : ℕ) (β β' : Fin r → structure_admissible_data →₀ ℕ),
      (∀ i, lt (β' i) (β i) ∧ ideal_geometry_conjectures.F.entropy_bound_function κ (β i) = ideal_geometry_conjectures.F.entropy_bound_function κ (β' i)) ∧
      ∀ Φ ∈ everywhere_convergent (Y ⊕ structure_admissible_data), ∃ h_obtain_6 ∈ everywhere_convergent (Y ⊕ (Fin r ⊕ structure_admissible_data)),
        (∀ γ γ' : Y ⊕ (Fin r ⊕ structure_admissible_data) →₀ ℕ, MvPowerSeries.coeff γ h_obtain_6 ≠ 0 →
          MvPowerSeries.coeff γ' h_obtain_6 ≠ 0 → ideal_geometry_conjectures.F.entropy_bound_function κ (extract_third_component_finsupp γ) = ideal_geometry_conjectures.F.entropy_bound_function κ (extract_third_component_finsupp γ') →
          extract_third_component_finsupp γ = extract_third_component_finsupp γ') ∧
        ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ C : ℕ, ∀ (y : Y → ℂ) (lam : Fin r → ℂ) (ν : structure_admissible_data → ℂ),
          (∀ i, ‖y i‖ < (ρ : ℝ)) → (∀ j, ‖ν j‖ < (ρ : ℝ)) → (∀ i, ‖lam i‖ ≤ (ρ : ℝ) ^ C) →
          (∀ i, monomial_product_monomial_span_quadratic_relation ν (β i) = lam i * monomial_product_monomial_span_quadratic_relation ν (β' i)) →
          ev h_obtain_6 (Sum.elim y (Sum.elim lam ν)) = ev Φ (Sum.elim y ν)

def rank_deficient_analytic_curve : Prop :=
  ∀ (D R : Type) [Fintype D] [Fintype R] [DecidableEq D] (h : (D → ℂ) → (R → ℂ)),
    ContDiffAt ℂ 1 h 0 →
    (∀ (k : ℕ) (e₁ : Fin k → R) (e₂ : Fin k → D), ((twisted_discriminant h 0).submatrix e₁ e₂).det = 0 →
      ∀ᶠ x in 𝓝 0, ((twisted_discriminant h x).submatrix e₁ e₂).det = 0) →
    (twisted_discriminant h 0).rank < Fintype.card D →
    ∃ γ : ℂ → (D → ℂ), γ 0 = 0 ∧ AnalyticAt ℂ γ 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), h (γ w) = h 0

def zero_set_finiteness_bound_power_series_weighted_norm_framework : Prop :=
  ∀ (V : Type) [Fintype V] (eisenstein_lambert_series : Finset V) (δ : ℕ) (G : V → MvPolynomial V ℂ),
    (∀ j, j ∉ eisenstein_lambert_series → G j ≠ 0 ∧ G j ∈ MvPolynomial.supported ℂ (insert j (↑eisenstein_lambert_series : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ) →
    (prime_avoidance_ideal_set eisenstein_lambert_series G).Finite ∧ (prime_avoidance_ideal_set eisenstein_lambert_series G).ncard ≤ δ ^ (Fintype.card V - eisenstein_lambert_series.card)

def gl_final_implication : Prop :=
  norm_is_seminorm → norm_is_submultiplicative → span_membership_from_ode → norm_completeness_condition → evaluation_is_algebra_homomorphism → analytic_at_zero_iff_power_series_power_series_weighted_norm_framework → evaluation_injective_on_unit → analytic_derivative_vanishing → norm_slice_decomposition → injective_reindexing_weight_bound_power_series_weighted_norm_framework → slice_evaluation_and_reindex_laws → galois_sum_bound_prop → leading_monomial_dominance → division_by_prepared_polynomial → uniform_ideal_membership_bound_power_series_weighted_norm_framework → finite_ideal_generation →
    p_adic_quotient_completion → gl_valuation_lift → rank_deficient_analytic_curve → zero_set_finiteness_bound_power_series_weighted_norm_framework →
      ideal_geometry_conjectures.F.weierstrass_preparation_analytic_properties_cover_refinement ∧ ideal_geometry_conjectures.F.analytic_division_monomial ∧ ideal_geometry_conjectures.F.analytic_approximation_bound_analytic_properties_cover_refinement ∧ ideal_geometry_conjectures.F.analytic_curve_selection ∧ zero_set_finiteness_bound_power_series_weighted_norm_framework

theorem weighted_norm_zero_power_series_weighted_norm_framework {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : weighted_norm_sum ρ 0 = 0 := by
  simp [weighted_norm_sum]

theorem trivial_degree_condition (V : Type) [Fintype V] (δ : ℕ) (G : V → MvPolynomial V ℂ) :
    ∀ j, j ∉ (Finset.univ : Finset V) → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑(Finset.univ : Finset V) : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ :=
  fun j hj => absurd (Finset.mem_univ j) hj

theorem trivial_order_on_empty_finsupp_nat :
    IsStrictTotalOrder (Empty →₀ ℕ) (fun _ _ => False) ∧
      (∀ a b c : Empty →₀ ℕ, False → (fun _ _ => False) (a + c) (b + c)) ∧
      ∀ b : Empty →₀ ℕ, b ≠ 0 → False :=
  ⟨{ trichotomous := fun a b _ _ => Subsingleton.elim a b,
     irrefl := fun _ h => h, trans := fun _ _ _ h _ => h },
   fun _ _ _ h => h, fun _ hb => hb (Subsingleton.elim _ _)⟩

end

end ideal_geometry_conjectures.B
