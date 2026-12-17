module
public import Proofs.elliptic_period_torsion
public import Proofs.abc_lfunction_chain

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open scoped Classical in
def height_bound_prop_valuation_height_bounds_5 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) → ∀ m : ℕ, 5 ≤ m →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
      (r k : ℕ) (B : ℝ), elliptic_cusp_form_setup W L f → analytic_continuation_of_lseries (W.baseChange ℚ).LFunction G →
      derivative_bound_case f G r B → ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (torsion_cardinality (W.baseChange ℚ) : ℝ) ^ 2 ≤
          3 * (quadratic_bound_valuation_height_bounds_5 (K 49) : ℝ) ^ 2 * (4 / 3) ^ (k * k) *
            (2 / inverse_combined_bound (K 49)) ^ k * B *
            height_bound_expression_valuation_height_bounds_5 (1 / ((m : ℝ) + 1)) (K m) (curve_radical_bound W) *
            real_archimedean_height_factor (W.map (Int.castRingHom ℝ)) * height_pairing_determinant (W.baseChange ℚ) P ∧
        ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
          Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
            naive_height_limit (W.baseChange ℚ) (Q i) ≤
              (4 / 3) ^ (k * k) * (2 / inverse_combined_bound (K 49)) ^ (k - 1) * height_pairing_determinant (W.baseChange ℚ) P

def diophantine_approximation_via_K_growth : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, abc_inequality (1 / ((n : ℝ) + 1)) (K n)) →
    canonical_height_lower_bound_valuation_height_bounds_5_3 (inverse_combined_bound (K 49) / 2) (quadratic_bound_valuation_height_bounds_5 (K 49))

theorem height_bound_from_hall_conjecture (h_mod_condition : rank_and_height_bound) (h_intro_var_30 : prop_height_lower_bound_from_hall)
    (intro_hyp_2 : prop_torsion_subgroup_bounded_from_hall) (hInt : abc_inequality_implies_abc_variant) (h_bound_10 : abc_implies_hall_with_radical) :
    height_bound_prop_valuation_height_bounds_5 := by
  intro K hK m hm W L M f G r k B hD hG hB P hP
  have hS := abc_inequality_implies_hall_conjecture_at_fifty hInt h_bound_10 hK
  obtain ⟨hc, hL⟩ := h_intro_var_30 _ hS
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have epsilon_minus_one_mem : 1 / ((m : ℝ) + 1) < 1 / 5 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  exact h_mod_condition _ _ _ _ (by positivity) epsilon_minus_one_mem (abc_inequality_implies_K_at_least_one (hK m)) (hK m) hc hL (intro_hyp_2 _ hS)
    W L M f G r k B hD hG hB P hP

theorem diophantine_approx_from_height_bound (h_bound_28 : height_bound_implies_canonical_height_bound_valuation_height_bounds_5_2) (h_intro_var_30 : prop_height_lower_bound_from_hall)
    (intro_hyp_2 : prop_torsion_subgroup_bounded_from_hall) (hInt : abc_inequality_implies_abc_variant) (h_bound_10 : abc_implies_hall_with_radical) :
    diophantine_approximation_via_K_growth := by
  intro K hK
  have hS := abc_inequality_implies_hall_conjecture_at_fifty hInt h_bound_10 hK
  obtain ⟨hc, hL⟩ := h_intro_var_30 _ hS
  exact h_bound_28 _ _ hc hL (intro_hyp_2 _ hS)

end valuation_height_bounds_4
