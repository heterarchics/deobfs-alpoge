import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.dedekind_zeta_functional_eq
import Proofs.gamma_log_expression
import Proofs.artin_l_function_characters
import Proofs.hecke_lseries_bounds
import Proofs.dedekind_zeta_ideal_counts
import Proofs.gamma_discriminant
import Proofs.critical_zero_half_plane
import Proofs.dirichlet_l_dedekind_zeta
import Proofs.nonvanishing_artin_l_function
import Proofs.l_function_log_derivative
import Proofs.entire_function_growth_2
import Proofs.dirichlet_series_scaling
import Proofs.l_function_product_formula

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField IsDedekindDomain NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

open scoped Classical in
theorem existence_of_factorization_with_conductor (hFE : dedekind_functional_equation) (h_valuation_elem : dedekind_zeta_rh) (hhk : Hecke_functional_equation_and_growth)
    (add_order_eq_n_2 : Hecke_L_growth_bound) (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a) :
    ∃ (F : (Gal(L/K) →* ℂˣ) → ℂ → ℂ) (a b : (Gal(L/K) →* ℂˣ) → ℕ),
      (∀ ψ ∈ all_characters_finset K L, Core.core_conditions (F ψ) (choose_artin_l_function hr ψ).ideal_power_sum_complex
        (if ψ = 1 then 1 else 0) (a ψ) (b ψ) (if ψ = 1 then |(discr L : ℝ)| else 1)) ∧
      (∀ ψ, a ψ + b ψ = Module.finrank ℚ K) ∧
      Core.functional_equation_symmetry (fun s => ∏ ψ ∈ all_characters_finset K L, F ψ s) := by
  classical
  have hex : ∀ ψ : Gal(L/K) →* ℂˣ, ψ ≠ 1 → ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
      ∀ s : ℂ, 1 < s.re → F s = (choose_artin_l_function hr ψ).GammaFactors s * (choose_artin_l_function hr ψ).LSeries_2 s :=
    fun ψ hψ => exists_differentiable_function_growth_bound hhk add_order_eq_n_2 _ (nontrivial_character_not_vanishing_artin_l_function_frobenius hr hab hψ)
  let solve_linear_system : ℂ → ℂ := fun s =>
    spectrum_fiber_properties.dedekind_zeta_function hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2)
  let G : (Gal(L/K) →* ℂˣ) → ℂ → ℂ := fun ψ => if h : ψ = 1 then solve_linear_system else (hex ψ h).choose
  have wronskian_valuation_bounds : G 1 = solve_linear_system := by simp [G]
  have h_comp_kronecker : ∀ ψ (h : ψ ≠ 1), G ψ = (hex ψ h).choose := fun ψ h => by simp [G, h]
  have H_product_rule : ∀ s, ∏ ψ ∈ all_characters_finset K L, G ψ s = spectrum_fiber_properties.dedekind_zeta_function hFE L s :=
    l_function_product_formula hFE hr hab G wronskian_valuation_bounds (fun ψ h => by
      rw [h_comp_kronecker ψ h]; exact ⟨(hex ψ h).choose_spec.1, (hex ψ h).choose_spec.2.2⟩)
  have hrank : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hcard : ∀ c : HeckeCharacter K, c.real_infinite_places.card ≤ nrRealPlaces K := fun c =>
    (Finset.card_le_univ _).trans_eq rfl
  refine ⟨G, fun ψ => if ψ = 1 then nrRealPlaces K + nrComplexPlaces K else
      nrRealPlaces K - (choose_artin_l_function hr ψ).real_infinite_places.card + nrComplexPlaces K,
    fun ψ => if ψ = 1 then nrComplexPlaces K else
      (choose_artin_l_function hr ψ).real_infinite_places.card + nrComplexPlaces K, ?_, ?_, ?_⟩
  · intro ψ hψ
    by_cases h : ψ = 1
    · subst h
      simp only [ite_true]
      rw [wronskian_valuation_bounds]
      have hc : (choose_artin_l_function hr (1 : Gal(L/K) →* ℂˣ)).ideal_power_sum_complex =
          fun n => (spectrum_fiber_properties.ideal_power_sum_real K n : ℂ) := funext (dirichlet_character_trivial_on_naturals hr)
      rw [hc]
      exact dirichlet_series_discriminant_ratio h_valuation_elem hFE add_order_eq_n_2 K L
    · simp only [h, ite_false]
      rw [h_comp_kronecker ψ h]
      obtain ⟨hd, h_base_change_2, heq⟩ := (hex ψ h).choose_spec
      refine ⟨hd, h_base_change_2, ?_, le_refl 1, ?_, ?_⟩
      · intro s hs
        have h0 : spectrum_fiber_properties.dedekind_zeta_function hFE L s = 0 := by
          rw [← H_product_rule s]
          exact Finset.prod_eq_zero hψ (by rw [h_comp_kronecker ψ h]; exact hs)
        exact spectrum_fiber_properties.critical_zero_real_part_one_half h_valuation_elem hFE L h0
      · intro n
        have h1 := HeckeCharacter.coeff_norm_le_hecke_character_lseries (choose_artin_l_function hr ψ) n
        have h2 := spectrum_fiber_properties.le_finrank_vonMangoldt (K := K) n
        have hsum : nrRealPlaces K - (choose_artin_l_function hr ψ).real_infinite_places.card + nrComplexPlaces K +
            ((choose_artin_l_function hr ψ).real_infinite_places.card + nrComplexPlaces K) = Module.finrank ℚ K := by
          have := hcard (choose_artin_l_function hr ψ); omega
        rw [hsum]
        exact h1.trans h2
      · intro s hs
        have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
        have homogeneous_form_eval_diophantine_approximation_main_2 : (hex ψ h).choose =ᶠ[nhds s]
            fun z => (choose_artin_l_function hr ψ).GammaFactors z * (choose_artin_l_function hr ψ).LSeries_2 z :=
          Filter.eventually_of_mem (hopen.mem_nhds hs) (fun z hz => heq z hz)
        have hl : logDeriv (hex ψ h).choose s =
            logDeriv (fun z => (choose_artin_l_function hr ψ).GammaFactors z * (choose_artin_l_function hr ψ).LSeries_2 z) s := by
          simp only [logDeriv_apply, homogeneous_form_eval_diophantine_approximation_main_2.deriv_eq, homogeneous_form_eval_diophantine_approximation_main_2.eq_of_nhds]
        rw [hl]
        exact log_derivative_of_completed_L_function (choose_artin_l_function hr ψ) hs
  · intro ψ
    by_cases h : ψ = 1
    · simp only [h, ite_true]; omega
    · simp only [h, ite_false]
      have := hcard (choose_artin_l_function hr ψ); omega
  · intro s
    simp only [H_product_rule]
    exact spectrum_fiber_properties.core_property_holds_dedekind_zeta_ideal_counts hFE L s

end

end artin_l_function_frobenius
end invariant_function_structure
