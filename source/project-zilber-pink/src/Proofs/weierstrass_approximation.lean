import Mathlib
import Proofs.weierstrass_basis_product

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.weight_ideal_weierstrass_approximation

open MvPowerSeries elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_lattice_differentiation

noncomputable section

theorem B_bound {l : ℂ} (Λ : lattice_relation_data l) (J : Finset (Fin 4)) (N w : ℕ) {m : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ] (Φ : ι → hermitian_complex_structure →+* MvPowerSeries (Fin m) ℂ)
    (hΦ : ∀ x (c : ℂ) q, Φ x (c • q) = c • Φ x q)
    (h_separation_4 : ∀ x, ∀ i ∈ J, Φ x (x_var_high i ^ 2 - Polynomial.aeval (a2_2 i) (Λ.A_factorial_bound i)) = 0)
    (μ : κ → Fin m →₀ ℕ) (hμ : Function.Injective μ) (conditional_weight_sq : Fin m → ℕ)
    (h_weight_lt : ∀ ν, Finsupp.weight conditional_weight_sq (μ ν) < w)
    (cone_satisfaction : ∀ t : ι → MvPowerSeries (Fin m) ℂ, ∃ q ∈ saturation_set J N, ∀ x, t x - Φ x q ∈ tensor_rank conditional_weight_sq w) :
    Fintype.card ι * Fintype.card κ ≤ (N + 1) ^ J.card := by
  classical
  let Ψ : hermitian_complex_structure →ₗ[ℂ] (ι × κ → ℂ) :=
    { toFun := fun q p => coeff (μ p.2) (Φ p.1 q)
      map_add' := fun a b => by
        funext p
        simp [map_add]
      map_smul' := fun c q => by
        funext p
        simp [hΦ] }
  have hΨ : ∀ q, ∀ i ∈ J, Ψ (q * (x_var_high i ^ 2 - Polynomial.aeval (a2_2 i) (Λ.A_factorial_bound i))) = 0 := by
    intro q i hi
    funext p
    show coeff (μ p.2) (Φ p.1 _) = 0
    rw [map_mul, h_separation_4 p.1 i hi, mul_zero, map_zero]
  have h_transcendental_cond : ∀ q ∈ saturation_set J N, Ψ q ∈ Submodule.span ℂ (Set.range fun n => Ψ (truncated_composition_in_kernel J N n)) := by
    intro q hq
    have hle : Submodule.map Ψ (saturation_set J N) ≤ Submodule.span ℂ (Set.range fun n => Ψ (truncated_composition_in_kernel J N n)) := by
      rw [saturation_set, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, b, h, rfl⟩, rfl⟩
      exact reduce Λ J N Ψ hΨ a b h
    exact hle (Submodule.mem_map_of_mem hq)
  have htop : Submodule.span ℂ (Set.range fun n => Ψ (truncated_composition_in_kernel J N n)) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    obtain ⟨q, hq, hqt⟩ := cone_satisfaction fun x => ∑ ν, v (x, ν) • monomial (μ ν) (1 : ℂ)
    have boolean_component_weight : Ψ q = v := by
      funext p
      obtain ⟨x, weight_bound_mul⟩ := p
      have h1 := hqt x (μ weight_bound_mul) (h_weight_lt weight_bound_mul)
      rw [map_sub, sub_eq_zero] at h1
      show coeff (μ weight_bound_mul) (Φ x q) = v (x, weight_bound_mul)
      rw [← h1, map_sum, Finset.sum_eq_single weight_bound_mul]
      · rw [coeff_smul, coeff_monomial_same, mul_one]
      · intro ν _ hν
        rw [coeff_smul, coeff_monomial, if_neg (fun h => hν (hμ h).symm), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [← boolean_component_weight]
    exact h_transcendental_cond q hq
  have := span_finrank_bound_weight_ideal_weierstrass_approximation J N Ψ
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at this
  exact this

variable {l : ℂ} (Λ : lattice_relation_data l) {m : ℕ}

def lift_preserves_property_probabilistic_independence_bounds (u : Fin m → Fin 4 → ℂ) (p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (J : Finset (Fin 4))
    (N : ℕ) (conditional_weight_sq : Fin m → ℕ) (W : ℕ) (t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) : Prop :=
  ∃ q ∈ saturation_set J N, ∀ γ ∈ Γ, t γ - epsilon_lift Λ u (p1 + γ) q ∈ tensor_rank conditional_weight_sq W

section good_function_structure_probabilistic_independence_bounds

variable (u : Fin m → Fin 4 → ℂ) (p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (J : Finset (Fin 4))
  (N : ℕ) (conditional_weight_sq : Fin m → ℕ) (W : ℕ)

theorem approximation_property_additive (t1 t2 : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h1 : lift_preserves_property_probabilistic_independence_bounds Λ u p1 Γ J N conditional_weight_sq W t1) (h2 : lift_preserves_property_probabilistic_independence_bounds Λ u p1 Γ J N conditional_weight_sq W t2) :
    lift_preserves_property_probabilistic_independence_bounds Λ u p1 Γ J N conditional_weight_sq W (t1 + t2) := by
  obtain ⟨q_bracket_bound, integral_valued_implies_bounded_denominator, e1⟩ := h1
  obtain ⟨pm_identity, norm_inv_two_rat_le_one, e2⟩ := h2
  refine ⟨q_bracket_bound + pm_identity, Submodule.add_mem _ integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one, fun γ hγ => ?_⟩
  rw [Pi.add_apply, map_add, show ∀ a b c d : MvPowerSeries (Fin m) ℂ,
    a + b - (c + d) = (a - c) + (b - d) from fun a b c d => by ring]
  exact Ideal.add_mem _ (e1 γ hγ) (e2 γ hγ)

theorem G_well_defined_at_zero : lift_preserves_property_probabilistic_independence_bounds Λ u p1 Γ J N conditional_weight_sq W 0 :=
  ⟨0, Submodule.zero_mem _, fun γ _ => by rw [map_zero, sub_zero]; exact Submodule.zero_mem _⟩

theorem approximation_property_finite_sum {α : Type} (s : Finset α) (t : α → (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h : ∀ a ∈ s, lift_preserves_property_probabilistic_independence_bounds Λ u p1 Γ J N conditional_weight_sq W (t a)) : lift_preserves_property_probabilistic_independence_bounds Λ u p1 Γ J N conditional_weight_sq W (∑ a ∈ s, t a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G_well_defined_at_zero Λ u p1 Γ J N conditional_weight_sq W
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact approximation_property_additive Λ u p1 Γ J N conditional_weight_sq W _ _ (h x (Finset.mem_insert_self x s))
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem root_system_agreement (t t' : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h : lift_preserves_property_probabilistic_independence_bounds Λ u p1 Γ J N conditional_weight_sq W t') (he : ∀ γ ∈ Γ, t γ = t' γ) : lift_preserves_property_probabilistic_independence_bounds Λ u p1 Γ J N conditional_weight_sq W t := by
  obtain ⟨q, hq, e⟩ := h
  exact ⟨q, hq, fun γ hγ => by rw [he γ hγ]; exact e γ hγ⟩

end good_function_structure_probabilistic_independence_bounds

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.weight_ideal_weierstrass_approximation

