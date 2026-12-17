module
public import Proofs.iterated_growth_bound
public import Proofs.degree_monotonicity
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.derivation_valuation_main
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_counting_lift.polynomial_height_finiteness

namespace height_bound_implication_chain

variable {G L G' : ℕ → ℕ}

theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F} (ht : bounded_algebraic_dependence e t) :
    bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

theorem lift_dominates_identity (hG : Lift G G') (g : ℕ) : g ≤ G g := (hG.1.lower_tail_sup g).le

theorem lift_pointwise_bound_lift_growth_bounds (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (g : ℕ) : L (G g) ≤ G' g :=
  hG.le (i := 2) ((hL _).trans le_rfl) (by norm_num)

theorem lift_shifted_bound (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (g d : ℕ) : L (G g + d) ≤ G' (g + d) := by
  have h₁ : G g ≤ G^[1] (g + d) := hG.1.1 (Nat.le_add_right g d)
  have h₂ : d ≤ G^[1] (g + d) := (Nat.le_add_left d g).trans (hG.1.le_iterate_self 1 _)
  exact hG.le (i := 3) ((hL _).trans (hG.1.iterate_bound_apply_g (hG.1.c_plus_8_le_C h₁ h₂))) (by norm_num)

theorem pair_quadratic_form_nonneg (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.defect_sum y := by
  unfold Pair.defect_sum
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem log_discriminant_nonneg_lift_growth_bounds (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem coeff_bound_via_house (k : ℕ) {g g' : ℕ} (h : g ≤ g') {x : ℝ} (hx : 0 ≤ x) :
    ((k : ℝ) + 1 / (g' + 1)) * x ≤ (k + 1 / (g + 1)) * x := by
  have : (1 : ℝ) / (g' + 1) ≤ 1 / (g + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  exact mul_le_mul_of_nonneg_right (by linarith) hx

theorem lift_preserves_property_7 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : pair_sequence_bound G) (hV : height_bound_G_variant L) :
    bivariate_bound_specialization_1 G' := by
  intro g P T m k N f p q hfb nonvanishing_log_representation hp hq F _ _ y hy
  have hg := lift_dominates_identity hG g
  rcases hV (G g) P T m k N f p q (pair_degree_monotone hg hfb) (hF g P T m k N f hfb.1 nonvanishing_log_representation)
    (fun i => poly_degree_monotone_algebraic_independence_bounding hg (hp i)) hq F y hy with hE | hI
  · exact Or.inl (eval_vanishes_monotone (lift_pointwise_bound_lift_growth_bounds hG hL g) hE)
  · refine Or.inr (hI.trans ?_)
    have hc := coeff_bound_via_house k hg (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg (finrank ℚ F)))
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast lift_shifted_bound hG hL g _
    have hΛ := log_discriminant_nonneg_lift_growth_bounds F
    have hm := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    simp only at hm ⊢
    linarith

theorem lift_preserves_property (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : pair_sequence_bound G) (hV : height_bound_mL_over_d_variant L) :
    bivariate_bound_specialization_2 G' := by
  intro g P T m k N f p q hfb nonvanishing_log_representation hp hq F _ _ y hy
  have hg := lift_dominates_identity hG g
  rcases hV (G g) P T m k N f p q (pair_degree_monotone hg hfb) (hF g P T m k N f hfb.1 nonvanishing_log_representation)
    (fun i => poly_degree_monotone_algebraic_independence_bounding hg (hp i)) hq F y hy with hE | hI
  · exact Or.inl (eval_vanishes_monotone (lift_shifted_bound hG hL g _) hE)
  · refine Or.inr (hI.trans ?_)
    have hc := coeff_bound_via_house k hg (div_nonneg (logHeight_nonneg y) (Nat.cast_nonneg (finrank ℚ F)))
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast lift_shifted_bound hG hL g _
    simp only at hI ⊢
    linarith

theorem lift_preserves_property_4 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : pair_sequence_bound G) (hV : counting_bound_product_form L) :
    multiplicative_bound_property_derivation_valuation_main G' := by
  intro g P T m f hfb nonvanishing_log_representation hind F _ _ y hy
  have hg := lift_dominates_identity hG g
  rcases hV (G g) P T m f (pair_degree_monotone hg hfb) (hF g P T m 0 _ f hfb.1 nonvanishing_log_representation) hind F y hy with hE | hI
  · exact Or.inl (eval_vanishes_monotone (lift_pointwise_bound_lift_growth_bounds hG hL g) hE)
  · refine Or.inr (hI.trans ?_)
    have hA : (L (G g) : ℝ) ≤ G' g := by exact_mod_cast lift_pointwise_bound_lift_growth_bounds hG hL g
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast lift_shifted_bound hG hL g _
    have hΛ := log_discriminant_nonneg_lift_growth_bounds F
    have ht := mul_le_mul_of_nonneg_right hA (pair_quadratic_form_nonneg P y)
    have hm := mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    simp only at hm ⊢
    linarith

theorem lift_preserves_property_2 (hG : Lift G G') (hL : ∀ b, L b ≤ G b) (hF : pair_sequence_bound G) (hV : counting_bound_ratio_form L) :
    additive_ratio_bound_property G' := by
  intro g P T m f hfb nonvanishing_log_representation hind F _ _ y hy
  have hg := lift_dominates_identity hG g
  rcases hV (G g) P T m f (pair_degree_monotone hg hfb) (hF g P T m 0 _ f hfb.1 nonvanishing_log_representation) hind F y hy with hE | hI
  · exact Or.inl (eval_vanishes_monotone (lift_shifted_bound hG hL g _) hE)
  · refine Or.inr (hI.trans ?_)
    have hA : (L (G g) : ℝ) ≤ G' g := by exact_mod_cast lift_pointwise_bound_lift_growth_bounds hG hL g
    have he : (L (G g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast lift_shifted_bound hG hL g _
    have hd : 0 ≤ Real.log |(discr F : ℝ)| / finrank ℚ F := div_nonneg (log_discriminant_nonneg_lift_growth_bounds F) (Nat.cast_nonneg _)
    have ht := mul_le_mul_of_nonneg_right hA (pair_quadratic_form_nonneg P y)
    have hm := mul_le_mul_of_nonneg_right hA hd
    simp only at hI ⊢
    linarith

end height_bound_implication_chain

theorem dominated_function_property_transfer_derivation_valuation_main_2 : dominated_function_property_transfer_derivation_valuation_main_3 := fun _ _ _ hG hL hF =>
  ⟨height_bound_implication_chain.lift_preserves_property_7 hG hL hF, height_bound_implication_chain.lift_preserves_property hG hL hF, height_bound_implication_chain.lift_preserves_property_4 hG hL hF,
    height_bound_implication_chain.lift_preserves_property_2 hG hL hF⟩

end bounded_height_framework.derivation_valuation_main
