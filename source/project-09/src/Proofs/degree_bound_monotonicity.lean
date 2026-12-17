module
public import Proofs.height_bound_conjecture

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.height_bound_specialization
open Fintype (card)

namespace degree_approximation_height_bounds

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : main_estimates_and_descent g p) :
    main_estimates_and_descent g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem eval_vanishes_monotone {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R} (h : e ≤ e')
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  eval_vanishes_monotone h hx

theorem approx_monotone_in_bound_v2 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, poly_degree_monotone_algebraic_independence_bounding h ha, poly_degree_monotone_algebraic_independence_bounding h hb, h0, he⟩

theorem pair_bound_monotone {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : pair_good_condition g P T) : pair_good_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => evaluation_divisibility_monotone h (hP.2.2.1 b), fun j => poly_degree_monotone_algebraic_independence_bounding h (hP.2.2.2 j)⟩

section Bounds
variable {G : ℕ → ℕ}

theorem grows_at_least_b_plus_two (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => (Nat.le_add_right x 2).trans (grows_at_least_b_plus_two hG x)) c _

theorem iterate_grows_monotone (hG : good_function_structure_probabilistic_independence_bounds G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem iterate_bound_apply_g (hG : good_function_structure_probabilistic_independence_bounds G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem iterate_bound_sum_product (hG : good_function_structure_probabilistic_independence_bounds G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set c := G^[i] b
  have hc : c * c + 2 * c ≤ G c := by
    have h2 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 c
    nlinarith
  exact ⟨by nlinarith, by nlinarith [Nat.mul_le_mul hx hy]⟩

end Bounds

section Points
variable {K F : Type} [Field K] [Field F]

theorem val_agrees_with_phi_height_bound_roth_theorem_2 (z : valuation_data_diophantine_approximation_framework_2 K F) {a : K} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ :=
  by
  simp [valuation_data_diophantine_approximation_framework_2.val, h]

theorem valuation_val_mul (z : valuation_data_diophantine_approximation_framework_2 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z ha, val_agrees_with_phi_height_bound_roth_theorem_2 z hb, val_agrees_with_phi_height_bound_roth_theorem_2 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

theorem val_respects_aeval {ι : Type} (z : valuation_data_diophantine_approximation_framework_2 K F) (w : ι → K) (hw : ∀ l, w l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (fun l => z.val (w l)) p := by
  set w' : ι → z.A := fun l => ⟨w l, hw l⟩
  have h1 : aeval w p = (aeval w' p : z.A) :=
    (MvPolynomial.comp_aeval_apply w' z.A.subtype.toIntAlgHom p).symm
  have h2 : z.φ (aeval w' p) = aeval (fun l => z.val (w l)) p := by
    rw [show z.φ (aeval w' p) = z.φ.toIntAlgHom (aeval w' p) from rfl, MvPolynomial.comp_aeval_apply w' z.φ.toIntAlgHom p]
    congr 2
    funext l
    exact (val_agrees_with_phi_height_bound_roth_theorem_2 z (hw l)).symm
  refine ⟨h1 ▸ (aeval w' p).2, ?_⟩
  rw [h1, val_agrees_with_phi_height_bound_roth_theorem_2 z (aeval w' p).2]
  exact h2

end Points

theorem log_height_minimality {F ι : Type} [Field F] [AdmissibleAbsValues F] [Finite ι] {v w : ι → F}
    (hw : w ≠ 0) (hvw : ∀ i j, v i * w j = v j * w i) : logHeight v ≤ logHeight w := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  have hi : w i₀ ≠ 0 := hi₀
  have boolean_component_weight : v = (v i₀ / w i₀) • w := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← hvw i i₀, mul_div_assoc, div_self hi, mul_one]
  by_cases hc : v i₀ / w i₀ = 0
  · rw [boolean_component_weight, hc, zero_smul, logHeight_zero]
    exact logHeight_nonneg w
  · rw [boolean_component_weight, logHeight_smul_eq_logHeight w hc]

theorem log_discriminant_nonneg_field_lift_inequalities (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem height_bound_inequality_1 {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hL : 0 ≤ L) (hR : 0 < R)
    (hE : 0 ≤ E) (hpf : hp ≤ hf) (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (formally_smooth_4 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + E * (1 + L))) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L) := by
  have moller_character_formula : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have nonvanishing_log_representation : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h2 : (m : ℝ) * (E * (1 + L)) + (m + 2) * d * Real.log R ≤ C * (1 + L) * d := by
    have hA : (m : ℝ) * (E * (1 + L)) ≤ m * E * (1 + L) * d := by
      have : 0 ≤ (m : ℝ) * E * (1 + L) := by positivity
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * (1 + L) * d := by
      have r_nonneg : (0 : ℝ) ≤ R := by positivity
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ m + 2) r_nonneg) (mul_nonneg hL moller_character_formula.le)]
    have hC' : ((m : ℝ) * E + (m + 2) * R) * (1 + L) * d ≤ C * (1 + L) * d := by
      apply mul_le_mul_of_nonneg_right _ moller_character_formula.le
      exact mul_le_mul_of_nonneg_right hC (by linarith)
    nlinarith
  rw [div_le_iff₀ moller_character_formula]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L)) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + C * (1 + L) * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

section Bounds
variable {G G' : ℕ → ℕ}

theorem lift_growth_properties (hL : Lift G G') (g : ℕ) :
    G (G g) ≤ G' g ∧ G (G (G g + G (G g))) ≤ G' g ∧
      (∀ m R eval_composed_with_w_nonzero, m ≤ g → R ≤ G g → m * G (G g + eval_composed_with_w_nonzero) + (m + 2) * R ≤ G' (g + eval_composed_with_w_nonzero)) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + 1 := by
  have hG := hL.1
  have top : ∀ i b, i ≤ 99 → G^[i] b ≤ G' b := fun i b hi => (iterate_monotone_teichmuller_lift_construction_3 hG hi b).trans (hL.2 b)
  refine ⟨top 2 g (by norm_num), ?_, ?_, ?_⟩
  · have h1 : G g ≤ G^[2] g := iterate_monotone_teichmuller_lift_construction_3 hG (i := 1) (j := 2) (by norm_num) g
    have h2 : G g + G (G g) ≤ G^[3] g := (iterate_bound_sum_product hG h1 le_rfl).1
    exact (iterate_bound_apply_g hG (iterate_bound_apply_g hG h2)).trans (top 5 g (by norm_num))
  · intro m R eval_composed_with_w_nonzero hm hR
    set b := g + eval_composed_with_w_nonzero
    have hg : g ≤ G^[0] b := Nat.le_add_right g eval_composed_with_w_nonzero
    have hdn : eval_composed_with_w_nonzero ≤ G^[1] b := (Nat.le_add_left eval_composed_with_w_nonzero g).trans (iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le 1) b)
    have h_thousand_le : G g ≤ G^[1] b := iterate_bound_apply_g hG hg
    have h2 : G g + eval_composed_with_w_nonzero ≤ G^[2] b := (iterate_bound_sum_product hG h_thousand_le hdn).1
    have h3 : G (G g + eval_composed_with_w_nonzero) ≤ G^[3] b := iterate_bound_apply_g hG h2
    have m_ge_three : m ≤ G^[3] b := (hm.trans hg).trans (iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le 3) b)
    have h4 : m * G (G g + eval_composed_with_w_nonzero) ≤ G^[4] b := (iterate_bound_sum_product hG m_ge_three h3).2
    have exponential_inverse_for_level_two : m + 2 ≤ G^[1] b := (Nat.add_le_add_right (hm.trans hg) 2).trans (grows_at_least_b_plus_two hG b)
    have h5 : (m + 2) * R ≤ G^[4] b :=
      (iterate_bound_sum_product hG exponential_inverse_for_level_two (hR.trans h_thousand_le)).2.trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) b)
    exact (iterate_bound_sum_product hG h4 h5).1.trans (top 5 b (by norm_num))
  · intro m hm
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    nlinarith

end Bounds

theorem main_height_upper_bound {G' : ℕ → ℕ} (h_param_6 : bad_place_height_formula) {g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : zero_preserving_map P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.height_from_valuations y + (k + 1 / (g + 1) : ℝ) *
      (logHeight y / finrank ℚ F) + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  have house_zero_eq_zero_house_function_and_theta_polynomials : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, logHeight_zero, zero_div]
  have := (h_param_6 P F y).2.1
  have := logHeight_nonneg y
  have := log_discriminant_nonneg_field_lift_inequalities F
  positivity

end degree_approximation_height_bounds

end bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
