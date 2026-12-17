module
public import Proofs.dual_step_valuation_dichotomy
import Proofs.height_growth_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness
  bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_valuation_framework
open bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor (pair_with_basis property_monotone_degree_transcendence_basis_existence_3_3 pair_bound_monotone field_val_agrees_with_phi log_discriminant_nonneg_height_bound_growth_estimates)

namespace lift_preserves_counting_bounds_height_bound_counting_lift_3

theorem iterate_bound_lower_estimate {g s : ℕ} {G : ℕ → ℕ} (hG : admissible_growth (g + 1) G) (hs : G^[(2 * G (G g) + 1) * G g] g ≤ s) :
    2 * G (G g) * (4 * g + 2) ≤ s := by
  have h1 := hG.c_plus_8_le_C g
  have h2 := hG.c_plus_8_le_C (G g)
  have hx : G (G g) ≤ g + 1 + G^[2] g := Nat.le_add_left _ _
  have hy : 4 * g + 2 ≤ g + 1 + G^[2] g := by
    change 4 * g + 2 ≤ g + 1 + G (G g)
    omega
  have h3 := hG.iterate_bound_sum_product hx hy
  have h4 : G^[2 + 1] g ≤ G^[(2 * G (G g) + 1) * G g] g :=
    hG.iterate_monotone_field_jacobian_criterion_main ((show 2 + 1 ≤ G g by omega).trans (Nat.le_mul_of_pos_left _ (by omega))) le_rfl
  have h5 : 2 * G (G g) * (4 * g + 2) ≤ 4 * (G (G g) * (4 * g + 2) + G (G g) + (4 * g + 2) + 1) := by
    nlinarith [Nat.zero_le (G (G g) * g)]
  exact h5.trans (h3.trans (h4.trans hs))

end lift_preserves_counting_bounds_height_bound_counting_lift_3

theorem main_result_83 : transcendence_degree_height_bounds.lift_preserves_counting_bounds_height_bound_counting_lift_3 := by
  intro hS s N e err hC h_sum_bound_2 all_evals_vanish g P T m f hB hQ hind F _ _ y hy
  obtain ⟨G, hG, h_weighted_homog_sum, hHG, h_smooth_number_bound, hs⟩ := hC g
  have hK := lift_preserves_counting_bounds_height_bound_counting_lift_3.iterate_bound_lower_estimate hG hs
  have filter_eval_clear_denominator : m ≤ g := by have := hB.2.1; omega
  rcases Dual.dual_main_dichotomy hS all_evals_vanish hB hQ F y hy with hE | ⟨b, δ, z, hδ, hT, hD, hB', hF', hzy, hz⟩
  · exact Or.inl hE
  right
  subst hzy
  have hA := (h_weighted_homog_sum g (pair_with_basis P b) T m 0 _ _ hT hB' hD).1
  have h_q_2 : G (G g) ≤ s g := le_trans (by nlinarith) hK
  have h_g_dominates : g ≤ G g := by have := hG.c_plus_8_le_C g; omega
  have aeval_injective_2 : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / δ ^ m / (f 0 / δ ^ m) := by
    simpa only [div_div_div_cancel_right₀ (pow_ne_zero m hδ)] using hind
  have h_eval_formulas : logHeight (z.val ∘ P.x) ≤
      G (G g) * (finrank ℚ F + logHeight (z.val ∘ fun i => f i / δ ^ m)) :=
    h_smooth_number_bound (G g) (pair_with_basis P b) T (fun i => f i / δ ^ m) hT (pair_bound_monotone h_g_dominates hB.1) hA aeval_injective_2 F z
      (fun x hx => hz.lifted_polynomial x (property_monotone_degree_transcendence_basis_existence_3_3 h_q_2 hx))
  have l_pos := log_discriminant_nonneg_height_bound_growth_estimates F
  have h_e_eq_zero := h_sum_bound_2 g (finrank ℚ F) _ l_pos
  have valuation_bound_submodule_2 : 0 ≤ Real.log ((N g : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have moller_character_formula : (0 : ℝ) < finrank ℚ F := by linarith
  have ht := derivation_vanishing_height_bounds.pair_quantity_nonnegativity P (z.val ∘ P.x)
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ logHeight (z.val ∘ P.x) / finrank ℚ F := div_nonneg (logHeight_nonneg _) moller_character_formula.le
  have disc_formula : 0 ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F := div_nonneg h_e_eq_zero moller_character_formula.le
  have ceiling_quotient_formula : (2 * G (G g) * m : ℝ) ≤ s g := by exact_mod_cast (show 2 * G (G g) * m ≤ s g by nlinarith)
  have degree_formula_local_embedding_approximation : (4 * G (G g) : ℝ) ≤ s g := by exact_mod_cast (show 4 * G (G g) ≤ s g by nlinarith)
  have unit_shift_lemma : (2 * G (G g) * (4 * m + 2) : ℝ) ≤ s g := by
    exact_mod_cast (show 2 * G (G g) * (4 * m + 2) ≤ s g by nlinarith)
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ s g := Nat.cast_nonneg _
  have key : logHeight (z.val ∘ P.x) / finrank ℚ F ≤ 2 * G (G g) * (1 + m * P.height_from_valuations (z.val ∘ P.x) +
      (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) +
        1)) := by
    have e1 : logHeight (z.val ∘ P.x) / finrank ℚ F ≤
        G (G g) + G (G g) * (logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F) := by
      rw [div_le_iff₀ moller_character_formula]
      calc logHeight (z.val ∘ P.x) ≤ _ := h_eval_formulas
        _ = (G (G g) + G (G g) * (logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F)) * finrank ℚ F := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ moller_character_formula.ne']
          ring
    by_cases h0 : (fun i => f i / δ ^ m) = 0
    · have cons_le_sum_pairs : z.val 0 = 0 := by
        rw [field_val_agrees_with_phi z z.A.zero_mem]
        exact map_zero z.φ
      have hX : (z.val ∘ fun i => f i / δ ^ m) = 0 := by
        funext i
        change z.val (f i / δ ^ m) = 0
        rw [show f i / δ ^ m = 0 from congrFun h0 i, cons_le_sum_pairs]
      rw [hX, logHeight_zero, zero_div, mul_zero, add_zero] at e1
      have c1 : 0 ≤ (m : ℝ) * P.height_from_valuations (z.val ∘ P.x) := mul_nonneg (Nat.cast_nonneg _) ht
      have c2 : 0 ≤ (m : ℝ) * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) h_e_eq_zero) moller_character_formula.le
      have matrix_divisibility_implies_subspace_preservation : 0 ≤ (4 * m + 2 : ℝ) * Real.log ((N g : ℕ) : ℝ) := mul_nonneg (by positivity) valuation_bound_submodule_2
      nlinarith
    have hH : logHeight (z.val ∘ fun i => f i / δ ^ m) / finrank ℚ F ≤ m * P.height_from_valuations (z.val ∘ P.x) +
        (((0 : ℕ) : ℝ) + 1 / (((2 * G (G g) : ℕ) : ℝ) + 1)) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
          (m * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F +
            (4 * m + 2) * Real.log ((N g : ℕ) : ℝ) + 1) :=
      hHG g (2 * G (G g)) (s g) (N g) _ (pair_with_basis P b) T m 0 _ _ hT hB' hD hF' h0 hs F z hz
    push_cast at hH
    have h_chart_def : (G (G g) : ℝ) * (0 + 1 / (2 * G (G g) + 1)) ≤ 1 / 2 := by
      rw [zero_add, mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have e2 := mul_le_mul_of_nonneg_left hH h_poly_coeff_nonneg
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_right h_chart_def height_bound_with_discriminant_height_and_lattice_definitions
    nlinarith
  beta_reduce
  have f1 := mul_le_mul_of_nonneg_right ceiling_quotient_formula ht
  have f2 := mul_le_mul_of_nonneg_right unit_shift_lemma valuation_bound_submodule_2
  have parametric_hypotheses_imply_cardinality_bound : (2 * G (G g) * m : ℝ) * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) ≤
      s g * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) := mul_le_mul_of_nonneg_right ceiling_quotient_formula disc_formula
  have pair_four_eq_and : (m : ℝ) * err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F =
      m * (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F) := mul_div_assoc _ _ _
  rw [pair_four_eq_and] at key
  nlinarith

end bounded_height_framework.transcendence_degree_height_bounds
