module
public import Proofs.algebraic_height_bounds_lift
public import Proofs.shifted_sequence_properties
public import Proofs.height_bound_tower_estimates

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField Module diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

def subadditive_shift_property (G : ℕ → ℕ) : Prop := height_bound_with_subsets G fun g d => G (g + d)

def height_separation_bound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L) (A : Finset (Fin N)),
    N ≤ g → (∀ a, ht (e a) ≤ g) → Set.InjOn e A → ∀ x : L, (∀ a ∈ A, x ≠ e a) →
      ((A.card : ℝ) - 1) * ht x ≤ mordell_heights_and_laurent_derivatives.normalized_log_height_height_bounds_special_sets (pair_decomposition_height_bounds.inverse_shift_map A e x) + G g

def lift_implies_height_bound : Prop := ∀ G G', Lift G G' → log_height_sum_bound_algebraic_height_bounds_2 → height_separation_bound G'

def lift_preserves_pair_height_bound : Prop :=
  ∀ G G', Lift G G' → log_height_sum_bound_algebraic_height_bounds_2 → finite_exceptional_set_for_heights_algebraic_height_bounds_2_3 → height_bounded_minpoly_integer_lift G → height_separation_bound G →
    subadditive_shift_property G → pair_height_bound_property G'

def exists_noncollinear_g_config : Prop := ∃ g S p, noncollinear_g_config g S p

theorem eval_vanishes_monotone {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : bounded_algebraic_dependence e t)
    (he : e ≤ e') : bounded_algebraic_dependence e' t := by
  obtain ⟨H, h₀, hb, boolean_component_weight⟩ := h
  exact ⟨H, h₀, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, boolean_component_weight⟩

theorem bounded_sum_implies_growth_condition {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : height_bound_with_subsets B C)
    {G : ℕ → ℕ} (hG : ∀ b, four_arg_sum_bound (fun e _ d _ => B e + C e d) b ≤ G b) : subadditive_shift_property G := by
  intro g N k m P I hN hP hB S hS L _ _ e x hz hf hx
  refine (h g N k m P I hN hP hB S hS L e x hz hf hx).imp (fun h₁ => eval_vanishes_monotone h₁ ?_)
    fun h₂ => h₂.trans ?_
  · exact (Nat.le_add_right _ _).trans ((term_le_bound (fun e _ d _ => B e + C e d) le_rfl le_rfl
      le_rfl le_rfl).trans (hG g))
  · have h₃ := (Nat.le_add_left _ _).trans ((term_le_bound (fun e _ d _ => B e + C e d)
      (Nat.le_add_right g (finrank ℚ L)) le_rfl (Nat.le_add_left _ g) le_rfl).trans (hG _))
    have h₄ : 0 ≤ Real.log |(discr L : ℝ)| := by
      rw [← Int.cast_abs]
      exact Real.log_intCast_nonneg _
    gcongr

theorem sum_function_satisfies_property (height_bounds_hypothesis : height_rational_characterization_algebraic_height_bounds_2_2) (finite_exceptional : finite_exceptional_set_for_heights_algebraic_height_bounds_2_3)
    (lift_height_bound : lift_implies_height_bounded_minpoly) (h_height_bounded_sub : lift_implies_height_bounded_substitution)
    (lift_preserves_prop : lift_preserves_multivariate_property) (h_log_coeff_bound : log_height_sum_bound_algebraic_height_bounds_2)
    (h_lift_height_bound : lift_implies_height_bound) (h_lift_pair_height : lift_preserves_pair_height_bound)
    (lift_height_bound_3 : lift_preserves_height_bound_algebraic_height_bounds_2_3)
    (lift_preserves_height_2 : lift_preserves_galois_height_property) (h_descent_bounds : lift_preserves_quadratic_descent_algebraic_height_bounds_2_2)
    (h_lift_preserves_2 : lift_preserves_main_property)
    {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : height_bound_with_subsets B C) :
    rational_distance_bounded_algebraic_dependence (iterated_bound_from_four_arg_function fun e _ d _ => B e + C e d) := by
  have hG := four_arg_sum_is fun e _ d _ => B e + C e d
  have l₀ := lift_monotone_in_index hG (by norm_num : 0 < 1)
  have l₁ := lift_monotone_in_index hG (by norm_num : 1 < 2)
  have l₂ := lift_monotone_in_index hG (by norm_num : 2 < 3)
  have a₂ := h_lift_pair_height _ _ l₁ h_log_coeff_bound finite_exceptional (lift_height_bound _ _ l₀)
    (h_lift_height_bound _ _ l₀ h_log_coeff_bound)
    (bounded_sum_implies_growth_condition h (element_le_sum_abs hG 1))
  exact h_lift_preserves_2 _ _ (lift_monotone_in_index hG (by norm_num : 3 < 12)) height_bounds_hypothesis
    (lift_preserves_height_2 _ _ l₂ a₂ (lift_height_bound_3 _ _ l₁ finite_exceptional))
    (h_descent_bounds _ _ l₂ height_bounds_hypothesis (h_height_bounded_sub _ _ l₁)
      (lift_preserves_prop _ _ l₁))

end valuation_height_bounds_4.algebraic_height_bounds
