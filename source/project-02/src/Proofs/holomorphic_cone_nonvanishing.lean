import Proofs.cone_decomposition_fundamental
import Proofs.cone_system_products

namespace bounded_height_framework.height_bound_conjectures_2.Cone

open Set

variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma nonzero_intersection (hs : covering_basic_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart)
    (hc : IsPreconnected U.Ω) {f g : X → ℂ} (hf : U.monodromy_around_circle f) (hg : U.monodromy_around_circle g)
    (rational_in_zmultiples_implies_zero : ∃ x ∈ U.Ω, f x ≠ 0) (hg0 : ∃ x ∈ U.Ω, g x ≠ 0) :
    ∃ x ∈ U.Ω, f x ≠ 0 ∧ g x ≠ 0 := by
  obtain ⟨-, -, -, -, -, hcont, fiber_product_construction, -⟩ := hs n X U hU
  obtain ⟨x, hx, hgx⟩ := hg0
  obtain ⟨V, hV, prime_spec⟩ := continuousOn_iff'.1 (hcont g hg) {0}ᶜ isOpen_compl_singleton
  have hxV : x ∈ V := ((prime_spec ▸ (⟨hgx, hx⟩ : x ∈ g ⁻¹' {0}ᶜ ∩ U.Ω)) : x ∈ V ∩ U.Ω).1
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 ((fiber_product_construction hc f hf rational_in_zmultiples_implies_zero).1 hx) V hV hxV
  have hyg : y ∈ g ⁻¹' {0}ᶜ ∩ U.Ω := prime_spec ▸ ⟨hyV, hy.1⟩
  exact ⟨y, hy.1, hy.2, hyg.1⟩

private lemma analytic_on_mul {U : structure_with_polynomial_data X n} {f g : X → ℂ} (hf : U.monodromy_around_circle f) (hg : U.monodromy_around_circle g) : U.monodromy_around_circle (f * g) :=
  fun O σ h => (hf O σ h).mul (hg O σ h)

private lemma holomorphic_pow {U : structure_with_polynomial_data X n} {f : X → ℂ} (hf : U.monodromy_around_circle f) (m : ℕ) : U.monodromy_around_circle (f ^ m) :=
  fun O σ h => (hf O σ h).pow m

theorem cone_main_result_sum_condition : cone_sum_condition := by
  intro G n e a b X _ U φ φ' B hU hφ hφ' hB hE
  obtain ⟨C₀, hC₀⟩ := hB
  set q : ℕ := (a + b + 1) * e + 1 with hq
  have zero_character_bounded_denominator : (0 : ℝ) < q := by positivity
  obtain ⟨k₁, hk₁, h₁, ⟨h_phi_lower, h_twisted_steps_2, C₁, hC₁⟩, nonzero_condition⟩ := hφ (1 / q) (by positivity)
  obtain ⟨k₂, hk₂, h₂, ⟨witness_component, h_scalar_commutes, C₂, hC₂⟩, h_psi_ne_zero⟩ := hφ' (1 / q) (by positivity)
  obtain ⟨k₃, hk₃, h₃, ⟨witness_eq, he_witness, C₃, nd_coeff_result⟩, he_remainder⟩ := hE
  set p₁ := a * k₂ * k₃ * q
  set p₂ := b * k₁ * k₃ * q
  set p₃ := k₁ * k₂ * (a + b + 1)
  have hp₃ : p₃ ≠ 0 := by positivity
  have hnz : ∀ {f : X → ℂ}, U.monodromy_around_circle f → (∀ x ∉ U.Ω, f x = 0) → f ≠ 0 → ∃ x ∈ U.Ω, f x ≠ 0 := by
    intro f _ hoff kernel_nonzero
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact kernel_nonzero (funext fun x => by by_cases hx : x ∈ U.Ω <;> simp [hcon, hoff, hx])
  have h_left_ne_zero := hnz h_phi_lower h_twisted_steps_2 nonzero_condition
  have right_ne_zero := hnz witness_component h_scalar_commutes h_psi_ne_zero
  have h_nonzero_5 := hnz witness_eq he_witness he_remainder
  have hc := hU.2.isPreconnected
  obtain ⟨x₁, hx₁, h₁x, h₂x⟩ := nonzero_intersection G.f_is_additive.lintegral_tsum_ite_eq_change_of_vars hU.1 hc h_phi_lower witness_component h_left_ne_zero right_ne_zero
  obtain ⟨x, hx, h_nonzero_tsum, h₃x⟩ := nonzero_intersection G.f_is_additive.lintegral_tsum_ite_eq_change_of_vars hU.1 hc
    (analytic_on_mul (holomorphic_pow h_phi_lower p₁) (holomorphic_pow witness_component p₂)) witness_eq
    ⟨x₁, hx₁, by simp [h₁x, h₂x]⟩ h_nonzero_5
  refine ⟨k₁ * k₂ * k₃ * q, by positivity, h₁ ^ p₁ * h₂ ^ p₂ * h₃ ^ p₃,
    ⟨analytic_on_mul (analytic_on_mul (holomorphic_pow h_phi_lower p₁) (holomorphic_pow witness_component p₂)) (holomorphic_pow witness_eq p₃), fun y hy => ?_,
      max C₁ 0 ^ p₁ * max C₂ 0 ^ p₂ * max C₃ 0 ^ p₃ * Real.exp (k₁ * k₂ * k₃ * C₀), fun y hy => ?_⟩,
    fun h0 => ?_⟩
  · simp [he_witness y hy, hp₃]
  · have hα : 0 ≤ U.α y := by
      unfold structure_with_polynomial_data.α main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation
      exact Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))
    have eval_ne_zero : 0 ≤ B y + C₀ := by simpa using hC₀ y hy
    have step : ∀ {C t : ℝ} {f : X → ℂ}, ‖f y‖ ^ 2 ≤ C * Real.exp t → ∀ m : ℕ,
        ‖f y ^ m‖ ^ 2 ≤ max C 0 ^ m * Real.exp (m * t) := by
      intro C t f hf m
      rw [norm_pow, ← pow_mul, pow_mul', Real.exp_nat_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (hf.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) m
    have e₁ := step (hC₁ y hy) p₁
    have e₂ := step (hC₂ y hy) p₂
    have e₃ := step (nd_coeff_result y hy) p₃
    simp only [Pi.mul_apply, Pi.pow_apply, norm_mul, mul_pow] at e₁ e₂ e₃ ⊢
    have key : (p₁ : ℝ) * ((k₁ : ℝ) • (φ + (1 / (q : ℝ)) • U.α)) y +
        (p₂ : ℝ) * ((k₂ : ℝ) • (φ' + (1 / (q : ℝ)) • U.α)) y + (p₃ : ℝ) * ((k₃ : ℝ) • ((e : ℝ) • B - U.α)) y ≤
          ↑k₁ * ↑k₂ * ↑k₃ * C₀ + (((k₁ * k₂ * k₃ * q : ℕ) : ℝ) • ((a : ℝ) • φ + (b : ℝ) • φ' + B)) y := by
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      rw [← sub_nonneg]
      have hd : ↑k₁ * ↑k₂ * ↑k₃ * C₀ + ↑(k₁ * k₂ * k₃ * q) * (↑a * φ y + ↑b * φ' y + B y) -
          (↑p₁ * (↑k₁ * (φ y + 1 / ↑q * U.α y)) + ↑p₂ * (↑k₂ * (φ' y + 1 / ↑q * U.α y)) +
            ↑p₃ * (↑k₃ * (↑e * B y - U.α y))) = ↑k₁ * ↑k₂ * ↑k₃ * ((B y + C₀) + U.α y) := by
        simp only [p₁, p₂, p₃, hq]
        push_cast
        field_simp
        ring
      rw [hd]
      positivity
    have exp_nilpotent_intertiner := Real.exp_le_exp.2 key
    clear_value p₁ p₂ p₃ q
    rw [Real.exp_add, Real.exp_add, Real.exp_add] at exp_nilpotent_intertiner
    have hM := mul_le_mul_of_nonneg_left exp_nilpotent_intertiner
      (by positivity : (0 : ℝ) ≤ max C₁ 0 ^ p₁ * max C₂ 0 ^ p₂ * max C₃ 0 ^ p₃)
    refine (mul_le_mul (mul_le_mul e₁ e₂ (by positivity) (by positivity)) e₃ (by positivity)
      (by positivity)).trans ?_
    linear_combination hM
  · have := congrFun h0 x
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at this h_nonzero_tsum
    exact mul_ne_zero h_nonzero_tsum (pow_ne_zero _ h₃x) this

end bounded_height_framework.height_bound_conjectures_2.Cone
