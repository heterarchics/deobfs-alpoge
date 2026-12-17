module
public import Proofs.frame_cardinality_bounds
public import Proofs.finsum_log_bound_split

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.frames_log_sum_bounds
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem sum_of_logs_bound (hPL : norm_axioms) (hG : good_function_structure_probabilistic_independence_bounds G) (hS : size_bound_class.entropy_admissibility G) (hC : finite_coefficients_bound G)
    (hP : pair_good_condition g P T) (hD : height_bound_implication_chain.pair_orthogonality_condition P T) {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom P.K F)
    (hz : exponent_bound_membership (G^[7] (g + 1)) (P.x ∘ T) z) (R : ℝ)
    (hR : ∀ (a : InfinitePlace F → frames g P T) (b : FinitePlace F → frames g P T),
      height_sum_diophantine_approximation_framework_2_2 (fun u : frames g P T => z.val (P.determinant_ratio u)) (fun u i => z.val ((u : Fin P.n → P.K) i)) a b ≤ R)
    (ℓ : surjective_valuation_structure F → ℝ) (hℓ : ℓ.support.Finite)
    (h : ∀ w : surjective_valuation_structure F, ∃ u : Fin P.n → P.K, (∀ i, bounded_dependence_with_constant g (P.x ∘ T) (u i)) ∧ P.determinant_ratio u ≠ 0 ∧
      ℓ w ≤ Real.log (w.norm (z.val (P.determinant_ratio u))) - cone_relative_height w (z.val ∘ u) + Real.log (w.bound (factorial_as_pos_nat_cone_fundamental_theory g))) :
    ∑ᶠ w, ℓ w ≤ R + 2 * finrank ℚ F * Real.log (g.factorial : ℝ) := by
  have : Finite (frames g P T) := (frames_finite_and_bounded hG hC hP).1.to_subtype
  choose c hc using h
  let c' : surjective_valuation_structure F → frames g P T := fun w => ⟨c w, (hc w).1, (hc w).2.1⟩
  have complex_sign_to_zmod2 := fun β : frames g P T => frame_nonvanishing_and_transformed_nonzero hG hS hP hD β.2 z hz
  have key := log_sum_bound_number_field hPL (fun u : frames g P T => z.val (P.determinant_ratio u))
    (fun u i => z.val ((u : Fin P.n → P.K) i)) (fun β => (complex_sign_to_zmod2 β).2) (fun β i => (complex_sign_to_zmod2 β).1 i) c'
    (factorial_as_pos_nat_cone_fundamental_theory g) ℓ hℓ (fun w => (hc w).2.2)
  have hsum := hR (fun v => c' (.inl v)) (fun v => c' (.inr v))
  have hcast : (((factorial_as_pos_nat_cone_fundamental_theory g : ℕ+) : ℕ) : ℝ) = (g.factorial : ℝ) := rfl
  rw [hcast] at key
  linarith

end bounded_height_framework.distance_completeness.frames_log_sum_bounds
