import Proofs.polynomial_height_bounds_2

noncomputable section
namespace bounded_height_framework_2.additive_point_functor.polynomial_height_and_nat_abs_sum
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework_2.V.primcodable_structure
open bounded_height_framework_2.V.bounded_height_number_field_conditions (homogenize_mvpolynomial homogenize_is_homogeneous_height_bounds_valuations homogenize_eval_recovers_original
  mul_height_bound_by_coeff_sum)
open Fintype (card)

section measure_minkowski_constructions

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem prod_pick_value {τ : Type} [Fintype τ] [DecidableEq τ] (w : τ → F) (i : τ) :
    ∏ l, (![w l, 1] : Fin 2 → F) (if l = i then 0 else 1) = w i := by
  rw [Finset.prod_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
  simp

theorem option_logheight_bound {τ : Type} [Fintype τ] (w : τ → F) :
    logHeight (fun o : Option τ => o.elim 1 w) ≤ ∑ l, logHeight₁ (w l) := by
  classical
  have hx : ∀ l : τ, (![w l, 1] : Fin 2 → F) ≠ 0 := fun l h => by
    simpa using congrFun h 1
  have hy : (fun o : Option τ => o.elim 1 w) =
      (fun I : τ → Fin 2 => ∏ l, (![w l, 1] : Fin 2 → F) (I l)) ∘
        fun o l => if some l = o then 0 else 1 := by
    funext o
    cases o with
    | none => simp
    | some i =>
      simp only [Function.comp_apply, Option.elim_some, Option.some.injEq]
      exact (prod_pick_value w i).symm
  calc logHeight (fun o : Option τ => o.elim 1 w)
      = logHeight ((fun I : τ → Fin 2 => ∏ l, (![w l, 1] : Fin 2 → F) (I l)) ∘
          fun o l => if some l = o then 0 else 1) := by rw [← hy]
    _ ≤ logHeight (fun I : τ → Fin 2 => ∏ l, (![w l, 1] : Fin 2 → F) (I l)) :=
        logHeight_comp_le _ _
    _ = ∑ l, logHeight (![w l, 1] : Fin 2 → F) := logHeight_fun_prod_eq hx
    _ = ∑ l, logHeight₁ (w l) := by simp [logHeight₁_eq_logHeight]

theorem quotient_logheight_bound {τ : Type} [Fintype τ] (w : τ → F) {g : ℕ}
    {a b : MvPolynomial τ ℤ} (ha : bounded_height_number_field_conditions g a) (hb : bounded_height_number_field_conditions g b) {u : F} (hbw : aeval w b ≠ 0)
    (hu : aeval w b * u = aeval w a) :
    logHeight₁ u ≤ g * ∑ l, logHeight₁ (w l) + finrank ℚ F * (g * Real.log 2) := by
  classical
  have hu' : u = aeval w a / aeval w b := eq_div_of_mul_eq hbw (by rw [mul_comm]; exact hu)
  rw [hu', logHeight₁_div_eq_logHeight]
  set h : Fin 2 → MvPolynomial (Option τ) ℤ := ![homogenize_mvpolynomial g a, homogenize_mvpolynomial g b]
  have total_coeff_degree : ∀ P : MvPolynomial τ ℤ, bounded_height_number_field_conditions g P → ∀ s ∈ P.support, s.degree ≤ g :=
    fun P hP s hs => (le_totalDegree hs).trans hP.1
  have hp : ∀ j, (map (Int.castRingHom F) (h j)).IsHomogeneous g := by
    intro j
    fin_cases j
    · exact (homogenize_is_homogeneous_height_bounds_valuations (total_coeff_degree a ha)).map _
    · exact (homogenize_is_homogeneous_height_bounds_valuations (total_coeff_degree b hb)).map _
  have key := logHeight_eval_le hp (fun o : Option τ => o.elim 1 w)
  have complex_sign_to_zmod2 : (fun j => eval (fun o : Option τ => o.elim 1 w) (map (Int.castRingHom F) (h j))) =
      ![aeval w a, aeval w b] := by
    funext j
    fin_cases j
    · simp [h, eval_map, homogenize_eval_recovers_original, aeval_def, algebraMap_int_eq]
    · simp [h, eval_map, homogenize_eval_recovers_original, aeval_def, algebraMap_int_eq]
  rw [complex_sign_to_zmod2] at key
  have hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ 2 ^ g := by
    intro j
    fin_cases j
    · exact coeff_sum_bound_2_pow_height ha
    · exact coeff_sum_bound_2_pow_height hb
  have hB := mul_height_bound_by_coeff_sum (F := F) h (one_le_pow₀ one_le_two) hsum
  have nonvanishing_log_representation : Real.log (max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1) ≤
      finrank ℚ F * (g * Real.log 2) := by
    calc _ ≤ Real.log (((2 : ℝ) ^ g) ^ finrank ℚ F) := Real.log_le_log (by positivity) hB
      _ = finrank ℚ F * (g * Real.log 2) := by rw [Real.log_pow, Real.log_pow]
  have hy := option_logheight_bound w
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith [mul_le_mul_of_nonneg_left hy hg]

end measure_minkowski_constructions

end bounded_height_framework_2.additive_point_functor.polynomial_height_and_nat_abs_sum
