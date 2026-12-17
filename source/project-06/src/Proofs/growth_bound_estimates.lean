module
public import Proofs.dual_step_valuation_dichotomy
import Proofs.height_growth_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness
  bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_valuation_framework
open bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor (pair_with_basis property_monotone_degree_transcendence_basis_existence_3_3 field_val_agrees_with_phi valuation_val_mul valuation_val_aeval log_height_minimality
  log_discriminant_nonneg_height_bound_growth_estimates)

namespace error_bound_with_log_factor

theorem grow_bound_iterated {g s : ℕ} {G : ℕ → ℕ} (hG : admissible_growth (g + 1) G) (hs : G^[(2 * G (G g) + 1) * G g] g ≤ s) :
    G^[(g + 1) * G g] g ≤ s ∧ G (G g) ≤ s := by
  have h1 := hG.c_plus_8_le_C g
  have h2 := hG.c_plus_8_le_C (G g)
  refine ⟨(hG.iterate_monotone_field_jacobian_criterion_main (Nat.mul_le_mul_right _ (by omega)) le_rfl).trans hs, ?_⟩
  have h3 : G^[2] g ≤ G^[(2 * G (G g) + 1) * G g] g :=
    hG.iterate_monotone_field_jacobian_criterion_main ((show 2 ≤ G g by omega).trans (Nat.le_mul_of_pos_left _ (by omega))) le_rfl
  exact h3.trans hs

end error_bound_with_log_factor

theorem growth_bound_with_log_error : transcendence_degree_height_bounds.error_bound_with_log_factor := by
  intro hS s N e err hC h_sum_bound_2 all_evals_vanish g P T m k r f p q hB hF _ hq F _ _ y hy
  obtain ⟨G, hG, h_weighted_homog_sum, hHG, -, hs⟩ := hC g
  obtain ⟨hsj, hss⟩ := error_bound_with_log_factor.grow_bound_iterated hG hs
  have filter_eval_clear_denominator : m ≤ g := by have := hB.2.1; omega
  have l_pos := log_discriminant_nonneg_height_bound_growth_estimates F
  have h_e_eq_zero := h_sum_bound_2 g (finrank ℚ F) _ l_pos
  have valuation_bound_submodule_2 : 0 ≤ Real.log ((N g : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have nonvanishing_log_representation : (4 * m + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) ≤ (4 * g + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by have : (m : ℝ) ≤ g := (by exact_mod_cast filter_eval_clear_denominator); linarith) valuation_bound_submodule_2
  have tau_eval_bound : (0 : ℝ) ≤ m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) h_e_eq_zero) (Nat.cast_nonneg _)
  by_cases hf : f = 0
  · right
    have house_zero_eq_zero_house_function_and_theta_polynomials : (fun i => aeval y (p i)) = 0 := funext fun i => hy _ (by rw [← hq i, hf, Pi.zero_apply, mul_zero])
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, logHeight_zero, zero_div]
    have h1 := derivation_vanishing_height_bounds.pair_quantity_nonnegativity P y
    have h2 : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) :=
      mul_nonneg (by positivity) (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg _))
    have h3 : (0 : ℝ) ≤ m * P.height_from_valuations y := mul_nonneg (Nat.cast_nonneg _) h1
    have h4 : (0 : ℝ) ≤ (4 * g + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) := mul_nonneg (by positivity) valuation_bound_submodule_2
    beta_reduce
    linarith
  rcases Dual.dual_main_dichotomy hS all_evals_vanish hB hF F y hy with hE | ⟨b, δ, z, hδ, hT, hD, hB', hF', hzy, hz⟩
  · exact Or.inl hE
  right
  subst hzy
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf
  have hf₀ : f i₀ / δ ^ m ≠ 0 := div_ne_zero hi₀ (pow_ne_zero _ hδ)
  have hf' : (fun i => f i / δ ^ m) ≠ 0 := fun h => hf₀ (congrFun h i₀)
  have hH : logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F ≤ m * P.height_from_valuations (z.val ∘ P.x) +
      (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
        (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) + 1) :=
    hHG g g (s g) (N g) _ (pair_with_basis P b) T m k r _ hT hB' hD hF' hf' hsj F z hz
  have hA := (h_weighted_homog_sum g (pair_with_basis P b) T m k r _ hT hB' hD).1
  have hgs : g ≤ s g := le_trans (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 2 g) hss
  have hxA : ∀ c, P.x c ∈ z.A := fun c => hz.lifted_polynomial _ (property_monotone_degree_transcendence_basis_existence_3_3 hgs (hB.1.2.2.1 c))
  have hmem : ∀ i, f i / δ ^ m ∈ z.A :=
    fun i => hz.lifted_polynomial _ (property_monotone_degree_transcendence_basis_existence_3_3 ((hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 _).trans hss) (hA i))
  have hw : (z.val ∘ fun i => f i / δ ^ m) ≠ 0 := by
    intro h0
    have h1 := hG.valuation_nonzero_on_units_height_bound_algebraic_independence_2 hB.1.2.1 hss hz.lifted_polynomial (hA i₀) hf₀
    have h2 : z.val (f i₀ / δ ^ m) = 0 := congrFun h0 i₀
    rw [h2, zero_mul] at h1
    exact zero_ne_one h1
  have hp : logHeight (fun i => aeval (z.val ∘ P.x) (p i)) ≤ logHeight (z.val ∘ fun i => f i / δ ^ m) := by
    refine log_height_minimality hw fun i j => ?_
    have hK : aeval P.x (p i) * (f j / δ ^ m) = aeval P.x (p j) * (f i / δ ^ m) := by
      rw [← hq i, ← hq j]
      ring
    have hi := valuation_val_aeval z P.x hxA (p i)
    have hj := valuation_val_aeval z P.x hxA (p j)
    simp only [Function.comp_apply]
    rw [show (fun c => z.val (P.x c)) = z.val ∘ P.x from rfl] at hi hj
    rw [← hi.2, ← hj.2, ← valuation_val_mul z hi.1 (hmem j), ← valuation_val_mul z hj.1 (hmem i), hK]
  have hp' := div_le_div_of_nonneg_right hp (Nat.cast_nonneg (finrank ℚ F))
  beta_reduce
  linarith

end bounded_height_framework.transcendence_degree_height_bounds
