import Proofs.height_approximation_bounds
import Proofs.height_presentation_bounds

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open Module NumberField

theorem loc_finite_support {N : ℕ} (c : Fin N → ℝ) : ∃ b, ∀ i, c i ≤ b :=
  (Set.finite_range c).bddAbove.imp fun _ h i => h ⟨i, rfl⟩

theorem opaque_combinator_assembly_yields_height_uniqueness (all : distance_completeness) (cmp : height_comparison_between_forms) (split : pair_extension_existence) : height_function_uniqueness := by
  classical
  intro γ n hn hyp
  obtain ⟨N, Φ, hΦ⟩ := all γ (n - 1) (by omega)
  choose! i w hw using hΦ
  have deg : ∀ (Ψ : presentation_data_field_extension_valuation) (F : Type) [Field F] [NumberField F] (P : Pair F) v,
      Ψ.height_ratio_via_pullback Ψ.s Ψ.r Ψ.k (n - 1) P v → P.frame_degree = n - 1 := by
    rintro Ψ F _ _ P v ⟨E, _, _, _, σ, -⟩
    exact ((split F P E).1 _ σ).symm
  have main : bounded_height_by_presentation γ n (fun F _ _ P => w F P) := fun Ψ => by
    choose c hc using fun j => cmp (Φ j) Ψ γ (n - 1) (by omega)
    choose c' hc' using fun j => cmp Ψ (Φ j) γ (n - 1) (by omega)
    obtain ⟨b, hb⟩ := loc_finite_support c
    obtain ⟨b', hb'⟩ := loc_finite_support c'
    refine ⟨max b b', fun F _ _ P v gen frame_derivative_formula => ?_⟩
    have e := deg Ψ F P v frame_derivative_formula
    have h₁ := hc _ F P _ v gen (hw F P gen e) frame_derivative_formula
    have h₂ := hc' _ F P v _ gen frame_derivative_formula (hw F P gen e)
    exact abs_le.2 ⟨by linarith [hb' (i F P gen e), le_max_right b b'],
      by linarith [hb (i F P gen e), le_max_left b b']⟩
  refine ⟨_, main, fun h' => ⟨fun H => ?_, fun ⟨c, hc⟩ Ψ => ?_⟩⟩
  · choose c hc using fun j => H (Φ j)
    obtain ⟨b, hb⟩ := loc_finite_support c
    exact ⟨b, fun F _ _ P gen e => (hc _ F P _ gen (hw F P gen e)).trans (hb _)⟩
  · obtain ⟨c', hc'⟩ := main Ψ
    exact ⟨c + c', fun F _ _ P v gen frame_derivative_formula => (abs_sub_le _ _ _).trans
      (add_le_add (hc F P gen (deg Ψ F P v frame_derivative_formula)) (hc' F P v gen frame_derivative_formula))⟩

theorem growth_bound_yields_error_function_height_bound {G : ℕ → ℕ} (all : distance_completeness) (weil_function_preserved : additive_error_bound) (affine_ratio_map : height_upper_bound_with_growth G) :
    height_bound_with_error_function_field_extension_valuation G := by
  intro γ n hn hyp h H
  obtain ⟨N, Φ, hΦ⟩ := all γ (n - 1) (by omega)
  choose c hc using fun j => H (Φ j)
  choose c' hc' using fun j => weil_function_preserved γ (n - 1) (by omega) (Φ j).togeometric_setup_structure _ _ _ _ _ (Φ j).composition_is_well_behaved (Φ j).pos
    (Φ j).presentation
  obtain ⟨b, hb⟩ := loc_finite_support c
  obtain ⟨b', hb'⟩ := loc_finite_support c'
  refine ⟨b + b', fun s F _ _ deg le P gen e => ?_⟩
  obtain ⟨j, w, hw⟩ := hΦ F P gen e
  have h₁ := (abs_le.1 (hc j F P w gen hw)).2
  have h₂ := hc' j F P w gen hw _ (affine_ratio_map s F P deg (by omega))
  linarith [hb j, hb' j]

theorem Pair.pair_component_nonneg {F : Type} [Field F] [NumberField F] (P : Pair F) : 0 ≤ P.arithmetic_invariant := by
  refine div_nonneg (add_nonneg (finsum_nonneg fun l => finsum_nonneg fun _ => Real.log_natCast_nonneg _) ?_)
    (Nat.cast_nonneg _)
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg _

theorem error_function_bound_implies_asymptotic_height_bound {G : ℕ → ℕ} (H : height_bound_with_error_function_field_extension_valuation G) : height_asymptotic_bound_field_extension_valuation_3 := by
  intro γ n r hn _ hyp ε hε h hh
  obtain ⟨c, hc⟩ := H γ n hn hyp h hh
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨G (t + r + γ + n) + c, fun F _ _ deg P gen e => ?_⟩
  have h₁ := hc (t + r + γ + n) F (by omega) (by omega) P gen e
  have h₂ : 1 / (((t + r + γ + n : ℕ) : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) := by
    gcongr
    omega
  nlinarith [P.pair_component_nonneg]

theorem cmp_split_implies_height_predicate_implication (cmp : height_comparison_between_forms) (split : pair_extension_existence) : height_predicate_implication := by
  rintro γ n hn hyp h ⟨Φ, ν, ν', s, r, k, c, composition_is_well_behaved, -, pos, algebra_presentation_from_quadratic, all⟩ Ψ
  obtain ⟨c₁, h₁⟩ := cmp ⟨Φ, ν, ν', s, r, k, composition_is_well_behaved, pos, algebra_presentation_from_quadratic⟩ Ψ γ (n - 1) (by omega)
  obtain ⟨c₂, h₂⟩ := cmp Ψ ⟨Φ, ν, ν', s, r, k, composition_is_well_behaved, pos, algebra_presentation_from_quadratic⟩ γ (n - 1) (by omega)
  refine ⟨c + max c₁ c₂, fun F _ _ P v gen frame_derivative_formula => ?_⟩
  have e : P.frame_degree = n - 1 := by
    obtain ⟨E, _, _, _, σ, -⟩ := frame_derivative_formula
    exact ((split F P E).1 _ σ).symm
  obtain ⟨w, hw, of_target⟩ := all F P gen e
  have := abs_le.1 of_target
  exact abs_le.2 ⟨by linarith [h₂ F P v w gen frame_derivative_formula hw, le_max_right c₁ c₂],
    by linarith [h₁ F P w v gen hw frame_derivative_formula, le_max_left c₁ c₂]⟩

end bounded_height_framework.smooth_proper_integral_curve
