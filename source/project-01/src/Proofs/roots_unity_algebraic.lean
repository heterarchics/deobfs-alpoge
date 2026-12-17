import Proofs.analytic_height_inequality
import Proofs.integral_dependence_eval

namespace multivariable_power_series_bounds

open matrix_quadratic_forms_2

private theorem is_sum_of_finite_order_roots.extension_is_algebraic {n : ℕ} {z : ℂ} (h : is_sum_of_finite_order_roots n z) : IsAlgebraic ℚ z := by
  obtain ⟨l, -, hl, rfl⟩ := h
  refine (IsIntegral.multiset_sum fun ζ hζ => ?_).isAlgebraic
  obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hl ζ hζ)
  exact IsIntegral.of_pow hk (e ▸ isIntegral_one)

theorem System.form_degree_k_nonvanishing {σ ι S κ : Type} [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ}
    (X : System σ ι S B) {y : κ → ι} {f : ι} {l : κ} (hκ : Fintype.card κ ≤ B) (hy : X.injectivity_condition y)
    (hl : X.valuation_dominance_condition_main_multivariable_approximation y (y l)) (kernel_nonzero : ∃ p ∈ X.span_set, p (y l) ≠ 0) {C : ℝ}
    (bound : ∀ s, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖) :
    algebraic_dependence_over_set X.span_set (fun p => p ∘ y) fun p => p f := by
  obtain ⟨p₀, hp₀, h₀⟩ := kernel_nonzero
  obtain ⟨G, h₁, h₂, h₃⟩ := homogeneous_polynomial_vanishing_on_cone (τ := Option σ) (E := ℂ × (σ → ℂ))
    (T := X.subset_cone_is_cone y f) (by simp [add_comm]) (r := complexity_bound_B B) (C := C) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.local_analytic_section_existence_System X.analytic_on_h_congruence hy hl) (o := some l) ⟨_, ⟨p₀, hp₀, rfl⟩, h₀⟩
    (System.closure_membership_nonvanishing X.analytic_on_h_congruence (some l) hl) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩
      obtain ⟨s', index_map_x, neg_varpi_le_xi, d, -, e⟩ := X.reduce s ξ hξ
      rw [e, smul_smul]
      change ‖(c * d) • X.value s' index_map_x f‖ ≤ C * ‖(c * d) • (X.value s' index_map_x ∘ y)‖
      rw [norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound s' index_map_x neg_varpi_le_xi) (norm_nonneg _))
    (System.zero_set_closed_on_analytic_system X.analytic_on_h_congruence) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := existence_nonzero_homogeneous_vanishing_polynomial_multivariable_power_series_bounds σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  obtain ⟨Q, k₁, k₂, k₃, k₄⟩ := X.system_homogeneous_poly_nonvanishing_coeff ⟨p₀, hp₀⟩ (fun o : Option κ => o.elim f y)
    (by simpa using hκ) (P := G) h₁ (fun p hp => h₃ _ ⟨p, hp, rfl⟩) (e := Finsupp.single none (complexity_bound_B B)) h₂
  refine algebraic_dependence_over_set.root_of_unity_scaling k₁ k₂ (fun d => (k₃ d).extension_is_algebraic) fun p hp => ?_
  refine Eq.trans (congrArg (fun x => MvPolynomial.eval x Q) (funext fun o => ?_)) (k₄ p hp)
  cases o <;> rfl

end multivariable_power_series_bounds
