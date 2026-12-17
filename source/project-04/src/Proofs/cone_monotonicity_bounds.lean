import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial NumberField Height Module Real bounded_height_framework.V.algebraic_independence_bounding reduction_axioms adelic_structure

private theorem eval_vanishes_monotone {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : bounded_algebraic_dependence e t) : bounded_algebraic_dependence e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem evaluation_divisibility_monotone {g g' : ℕ} {ι K : Type} [CommRing K] {y : ι → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  eval_vanishes_monotone h hx

private theorem cone_vanishing_at_smaller_exponent {n : ℕ} {X : transcendence_cone_data n} {E : Type} [Field E] {z : ring_hom_data X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.good_hypothesis z e') : X.good_hypothesis z e :=
  fun f hf => hz f (evaluation_divisibility_monotone h hf)

private theorem growth_function_lower_bound_cone_fundamental_theory_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + b + 2 ≤ G b ∧ b * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

private theorem valuation_one_cone_fundamental_theory {K F : Type} [Field K] [Field F] (z : ring_hom_data K F) : z.val 1 = 1 := by
  unfold ring_hom_data.val
  split_ifs with h
  · exact z.φ.map_one
  · exact absurd z.A.one_mem h

private theorem norm_preserves_one {E : Type} [Field E] [NumberField E] (w : surjective_valuation_structure E) : w.norm 1 = 1 := by
  cases w <;> simp [surjective_valuation_structure.norm]

private theorem bound_monotone_in_exponent_cone_fundamental_theory (hP : norm_axioms) {E : Type} [Field E] [NumberField E] (w : surjective_valuation_structure E)
    {a b : ℕ} (h : a ≤ b) : log (w.bound (factorial_as_pos_nat_cone_fundamental_theory a)) ≤ log (w.bound (factorial_as_pos_nat_cone_fundamental_theory b)) := by
  have hk : 0 < b.factorial / a.factorial := Nat.div_pos (Nat.factorial_le h) a.factorial_pos
  have he : factorial_as_pos_nat_cone_fundamental_theory b = factorial_as_pos_nat_cone_fundamental_theory a * ⟨_, hk⟩ := by
    apply PNat.eq
    simp only [PNat.mk_coe, factorial_as_pos_nat_cone_fundamental_theory]
    exact (Nat.mul_div_cancel' (Nat.factorial_dvd_factorial h)).symm
  obtain ⟨h1, hm, -⟩ := (hP E).2.1 w (factorial_as_pos_nat_cone_fundamental_theory a) ⟨_, hk⟩
  obtain ⟨h2, -⟩ := (hP E).2.1 w ⟨_, hk⟩ 1
  rw [he, hm]
  apply Real.log_le_log (by linarith)
  nlinarith

theorem cone_lift_preserves_another_property_cone_fundamental_theory_3 : cone_lift_preserves_another_property_cone_fundamental_theory_2 := by
  intro hP h_remainder_22 G G' hL hV theta_in_nonunits hF s n X E _ _ z hS hd hz ℓ hℓ hfr
  have hG := hL.1
  obtain ⟨d, y, T, hinj, hy0, hy1, hgen, hyT, primitive_recursive_primitive_recursive_approximation_3⟩ := (h_remainder_22 n X).2 s hS
  set lifted_point_value := finrank ℚ E with d_le_e
  set s₀ := (s + 1) * G (2 * s + 2) with hs₀
  have hb := growth_function_lower_bound_cone_fundamental_theory_3 hG
  have box_power : 2 * s + 2 ≤ G s := by have := hb s; omega
  have box_scalar_multiple : G (2 * s + 2) ≤ G (G s) := hG.1 box_power
  have hAB : G s ≤ G (G s) := by have := hb (G s); omega
  have hBC : G (G s) ≤ G (G (G s)) := by have := hb (G (G s)); omega
  have card_le_two_pow_threshold : s₀ ≤ G (G (G s)) :=
    (Nat.mul_le_mul (show s + 1 ≤ G (G s) by omega) box_scalar_multiple).trans (hb (G (G s))).2
  have complex_expression_le_bound : s₀ + lifted_point_value ≤ G (G (G (G s))) := by have := hb (G (G (G s))); omega
  have bound_le_two_pow_threshold : G (s₀ + lifted_point_value) ≤ G (G (G (G (G s)))) := hG.1 complex_expression_le_bound
  have poly_struct_invariance : G (G (s₀ + lifted_point_value)) ≤ G^[6] s := hG.1 bound_le_two_pow_threshold
  have lifted_point_bound : lifted_point_value + G (s₀ + lifted_point_value) ≤ G^[6] s := by
    change _ ≤ G (G (G (G (G (G s)))))
    have := hb s; have := hb (G (G (G s))); have := hb (G (G (G (G s)))); have := hb (G (G (G (G (G s))))); omega
  have reduction_coordinate_height_dichotomy : G^[6] s ≤ G' s :=
    (hG.1.monotone_iterate_of_le_map (by have := hb s; omega) (by norm_num : 6 ≤ 99)).trans (hL.2 s)
  have h_iterate_bound_7 : G (s₀ + lifted_point_value) ≤ G^[6] s := by have := hb (G (G (G (G (G s))))); change _ ≤ G _; omega
  have padic_valuation_prop : G (2 * s + 2) ≤ G^[6] s := by
    have := hb (G (G (G (G (G s))))); have := hb (G (G (G (G s)))); have := hb (G (G (G s)))
    change _ ≤ G _; omega
  have norm_pos_2 : 2 * s + 2 < G (2 * s + 2) := by have := hb (2 * s + 2); omega
  have hss : 2 * s + 2 ≤ s₀ := by
    have : G (2 * s + 2) ≤ s₀ := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
    omega
  have coordinate_satisfies_H : X.good_hypothesis z (G (s₀ + lifted_point_value)) := cone_vanishing_at_smaller_exponent (h_iterate_bound_7.trans reduction_coordinate_height_dichotomy) hz
  have hz2 : X.good_hypothesis z (G (G (s₀ + lifted_point_value))) := cone_vanishing_at_smaller_exponent (poly_struct_invariance.trans reduction_coordinate_height_dichotomy) hz
  have hz3 : X.good_hypothesis z (G (2 * s + 2)) := cone_vanishing_at_smaller_exponent (padic_valuation_prop.trans reduction_coordinate_height_dichotomy) hz
  let x : Fin (d + 1) → X.K := fun b => y b.succ
  have hx0 : x 0 = 1 := by simp [x, ← hy1, Fin.succ_zero_eq_one]
  have coord_ne_zero : ∀ b, x b ≠ 0 := fun b h => Fin.succ_ne_zero b (hinj (h.trans hy0.symm))
  have h_psi_in_gen : gen x = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => rw [hy0]; exact zero_mem _
    | succ b => exact IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩
  have hτ : ∀ l, ∃ b, x b = X.τ l := by
    intro l
    have hT : T l ≠ 0 := by
      intro h
      apply hS.1.ne_zero l
      rw [← hyT]
      simp [h, hy0]
    exact ⟨(T l).pred hT, by simp [x, ← hyT]⟩
  have hxF : X.good_tuple_structure_truncated_gauge_approximation s₀ x := ⟨by have := primitive_recursive_primitive_recursive_approximation_3.1; omega, fun b => evaluation_divisibility_monotone hss (primitive_recursive_primitive_recursive_approximation_3.2 b.succ)⟩
  have hn : n ≤ G (s₀ + lifted_point_value) := by have := hS.2.1; have := hb (s₀ + lifted_point_value); omega
  have log_bound := (hF s₀ n d X x hx0 coord_ne_zero h_psi_in_gen hτ hxF E z coordinate_satisfies_H).resolve_left (hV _ n X E z hn hz2).1 ℓ hℓ
    (fun w => by
      obtain ⟨u, ⟨hu1, hu2⟩, hw⟩ := hfr w
      exact ⟨u, ⟨fun l => evaluation_divisibility_monotone (by omega) (hu1 l), hu2⟩,
        hw.trans (by linarith [bound_monotone_in_exponent_cone_fundamental_theory hP w (show s ≤ s₀ by omega)])⟩)
  obtain ⟨c, h_card_bound_32, c_witness_2, hc⟩ := theta_in_nonunits (2 * s + 2) n X E z (by have := hS.2.1; omega) hz3
  have hx1 : (z.val ∘ x) ≠ 0 := fun h => by
    have := congrFun h 0
    simp [hx0, valuation_one_cone_fundamental_theory] at this
  have log_height_bound : ∀ w : surjective_valuation_structure E, 0 ≤ log (⨆ i, w.norm ((z.val ∘ x) i)) ∧
      log (⨆ i, w.norm ((z.val ∘ x) i)) ≤ c w := by
    intro w
    have h1 : 1 ≤ ⨆ i, w.norm ((z.val ∘ x) i) := by
      have h0 : w.norm ((z.val ∘ x) 0) = 1 := by simp [hx0, valuation_one_cone_fundamental_theory, norm_preserves_one]
      exact h0 ▸ le_ciSup (f := fun i => w.norm ((z.val ∘ x) i)) (Set.finite_range _).bddAbove 0
    refine ⟨Real.log_nonneg h1, ?_⟩
    rw [Real.log_le_iff_le_exp (by linarith)]
    refine ciSup_le fun i => ?_
    rcases ((hP E).1 w ((z.val ∘ x) i) 0).2.2.1.eq_or_lt with h0 | hpos
    · rw [← h0]; exact (Real.exp_pos _).le
    · rw [← Real.log_le_iff_le_exp hpos]
      exact (hc w).2 _ (primitive_recursive_primitive_recursive_approximation_3.2 i.succ)
  have l_le_l_plus_kq : logHeight (z.val ∘ x) ≤ ∑ᶠ w, c w := by
    rw [(hP E).2.2.2.2 (Fin (d + 1)) (z.val ∘ x) hx1]
    refine finsum_le_finsum (h_card_bound_32.subset fun w hw => ?_) h_card_bound_32 fun w => (log_height_bound w).2
    simp only [Function.mem_support] at hw ⊢
    intro h_aeval_eq_submodule
    exact hw (le_antisymm (h_aeval_eq_submodule ▸ (log_height_bound w).2) (log_height_bound w).1)
  have finsum_nonneg_2 : 0 ≤ ∑ᶠ w, c w := finsum_nonneg fun w => (hc w).1
  have h_extra_59 : (0 : ℝ) < G (2 * s + 2) := by exact_mod_cast (Nat.zero_lt_of_lt norm_pos_2)
  have hdr : (lifted_point_value : ℝ) ≤ s := by exact_mod_cast hd
  have h_derivative_extension : 0 ≤ (lifted_point_value : ℝ) + X.log_height_with_one z := by
    by_contra hneg
    have hneg := not_le.mp hneg
    have : (G (2 * s + 2) : ℝ) * (lifted_point_value + X.log_height_with_one z) < 0 := mul_neg_of_pos_of_neg h_extra_59 hneg
    linarith
  have h_s_eq_z : ((s₀ : ℕ) : ℝ) = (s + 1) * G (2 * s + 2) := by simp [hs₀]
  have v_le_bound_expr : 1 / ((s₀ : ℝ) + 1) * logHeight (z.val ∘ x) ≤ X.log_height_with_one z / (s + 1) + lifted_point_value := by
    have hpos : (0 : ℝ) < (s + 1) * G (2 * s + 2) := by positivity
    calc 1 / ((s₀ : ℝ) + 1) * logHeight (z.val ∘ x)
        ≤ 1 / ((s₀ : ℝ) + 1) * (G (2 * s + 2) * (lifted_point_value + X.log_height_with_one z)) := by
          apply mul_le_mul_of_nonneg_left (l_le_l_plus_kq.trans c_witness_2) (by positivity)
      _ ≤ 1 / ((s + 1) * G (2 * s + 2)) * (G (2 * s + 2) * (lifted_point_value + X.log_height_with_one z)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [h_s_eq_z]
          exact one_div_le_one_div_of_le hpos (by linarith)
      _ = (lifted_point_value + X.log_height_with_one z) / (s + 1) := by field_simp
      _ ≤ X.log_height_with_one z / (s + 1) + lifted_point_value := by
          rw [add_div, add_comm]
          have : (lifted_point_value : ℝ) / (s + 1) ≤ lifted_point_value :=
            div_le_self (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
          linarith
  have hconst : (lifted_point_value : ℝ) + G (s₀ + lifted_point_value) ≤ G' s := by exact_mod_cast lifted_point_bound.trans reduction_coordinate_height_dichotomy
  linarith
