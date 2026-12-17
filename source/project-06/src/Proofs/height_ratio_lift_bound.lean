import Proofs.height_bound_statements
import Proofs.degree_approximation_monotone

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.height_bound_specialization
open bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain.cover_height_bound_statement
open Fintype (card)

namespace height_ratio_growth_bounds

theorem height_ratio_bound_height_ratio_growth_bounds {m k g g₁ R : ℕ} {hp hf H S FS d E T : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hR : 0 < R)
    (hpf : hp ≤ hf) (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (formally_smooth : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + d * E)) (hm : m * (g + 1) ≤ g₁ + 1)
    (hT : m * E + (m + 2) * R ≤ T) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T := by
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
  have h2 : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
    mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
  have h3 : ((m : ℝ) * E + (m + 2) * R) * d ≤ T * d := mul_le_mul_of_nonneg_right hT moller_character_formula.le
  rw [div_le_iff₀ moller_character_formula]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + T * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem linear_bound_tower_growth_height_inequalities (hT : properties_algebraic_number_theory_minkowski) (F : Type) [Field F] [NumberField F] {m R a b : ℕ}
    (h : 2 * (m * a + (m + 2) * R) ≤ b) :
    (m : ℝ) * height_error_bound a F + (m + 2) * R ≤ height_error_bound b F := by
  obtain ⟨-, hmono, independent_on_Z, -, hmul⟩ := hT F
  set s := m * a + (m + 2) * R
  have h1 : (m : ℝ) * height_error_bound a F ≤ height_error_bound s F :=
    (hmul a m).trans (hmono _ _ (Nat.le_add_right _ _))
  have h2 : ((m : ℝ) + 2) * R ≤ height_error_bound s F := by
    have := independent_on_Z ((m + 2) * R)
    push_cast at this
    exact this.trans (hmono _ s (Nat.le_add_left _ (m * a)))
  have h3 : ((2 : ℕ) : ℝ) * height_error_bound s F ≤ height_error_bound b F := (hmul s 2).trans (hmono _ _ h)
  push_cast at h3
  linarith

theorem lift_growth_inequality_height_ratio_growth_bounds {G G' : ℕ → ℕ} (hL : Lift G G') {g m R : ℕ} (hm : m ≤ g) (hR : R ≤ G g) :
    2 * (m * G (G g) + (m + 2) * R) ≤ G' g := by
  have hG := hL.1
  have hg : g ≤ G^[0] g := le_rfl
  have h_thousand_le : G g ≤ G^[1] g := iterate_bound_apply_g hG hg
  have h_iterate_monotone : G (G g) ≤ G^[2] g := iterate_bound_apply_g hG h_thousand_le
  have exponential_inverse_for_level_two : m ≤ G^[2] g := hm.trans (iterate_monotone_field_jacobian_criterion_main hG (Nat.zero_le 2) g)
  have h3 : m * G (G g) ≤ G^[3] g := (iterate_bound_sum_product hG exponential_inverse_for_level_two h_iterate_monotone).2
  have hm1 : m + 2 ≤ G^[1] g := (Nat.add_le_add_right hm 2).trans (g_lower_bound_linear hG g)
  have h2 : (m + 2) * R ≤ G^[3] g :=
    (iterate_bound_sum_product hG hm1 (hR.trans h_thousand_le)).2.trans (iterate_monotone_field_jacobian_criterion_main hG (by norm_num) g)
  have h4 := (iterate_bound_sum_product hG h3 h2).1
  have h5 := (iterate_bound_sum_product hG h4 h4).1
  rw [Nat.two_mul]
  exact h5.trans ((iterate_monotone_field_jacobian_criterion_main hG (by norm_num : 5 ≤ 99) g).trans (hL.2 g))

theorem log_height_bound_for_evaluated_polynomials (hT : properties_algebraic_number_theory_minkowski) (h_param_6 : bad_place_height_formula) {B g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : zero_preserving_map P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.height_from_valuations y + (k + 1 / (g + 1) : ℝ) *
      (logHeight y / finrank ℚ F) + height_error_bound B F := by
  have house_zero_eq_zero_house_function_and_theta_polynomials : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, logHeight_zero, zero_div]
  have := (h_param_6 P F y).2.1
  have := logHeight_nonneg y
  have : (0 : ℝ) ≤ height_error_bound B F := (Nat.cast_nonneg B).trans ((hT F).2.2.1 B)
  positivity

end height_ratio_growth_bounds

open height_ratio_growth_bounds in
theorem main_result_as : height_ratio_growth_bounds := by
  classical
  intro hT h_intro_8 h_param_6 G G' hL intro_hypothesis_2 h_approx_update h_analytic_solution h_intro_var_15 g P T m k N f 𝒞 p q h_dual_derivations theta_in_nonunits hCB _ hpq F _ _ y hy
  have hG := hL.1
  obtain ⟨hb1, hb2, -, h_vanishing_lift⟩ := lift_growth_properties hL g
  by_cases hf : f = 0
  · exact Or.inr (log_height_bound_for_evaluated_polynomials hT h_param_6 hf hpq F y hy)
  obtain ⟨n, R, u, map_step_bound, hnR, kernel_decomp_witness, h_bound_63, hR, hu, left_kernel_of_one_minus_eps, h_extra_11⟩ := h_analytic_solution g P T m k N f 𝒞 hf theta_in_nonunits h_dual_derivations hCB
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (g_lower_bound_linear hG g)
  obtain ⟨pair_bound_result, pair_bound_result_3, pair_bound_result_2⟩ := h_intro_var_15 (G g) P T (Fin n) u (pair_bound_monotone hg₁ theta_in_nonunits) h_dual_derivations
    (by rw [Fintype.card_fin]; omega) (fun β i => approx_monotone_in_bound_v2 hg₁ (hu β i)) left_kernel_of_one_minus_eps
  let E : alg_indep_data_algebraic_independence_bounding := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := theta_in_nonunits.2.1 }
  have h_iso : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (g_lower_bound_linear hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (theta_in_nonunits.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := theta_in_nonunits.1; have := g_lower_bound_linear hG g; omega
  have bounded_submodule_family : E.good_tuple_structure_truncated_gauge_approximation (G g + G (G g)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => property_monotone_degree_transcendence_basis_existence_3_3 (by omega) (theta_in_nonunits.2.2.1 l)⟩
  have h_extra_23 : bounded_family_operations (G g + G (G g)) E.y (map_step_bound ∪ pair_bound_result) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add kernel_decomp_witness.1 pair_bound_result_3.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact property_monotone_degree_transcendence_basis_existence_3_3 (by omega) (kernel_decomp_witness.2 a ha)
    · exact property_monotone_degree_transcendence_basis_existence_3_3 (by omega) (pair_bound_result_3.2 a ha)
  obtain ⟨h, card_bound_9, height_bound_with_discriminant_height_and_lattice_definitions, term_vhhiuy⟩ := h_approx_update E _ (Fin (P.M + 1)) P.x (map_step_bound ∪ pair_bound_result) bounded_submodule_family P.adjoin_eq_top h_extra_23
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, h_alg_indep_apply, sum_nonneg_2, h_coeff_degree_2⟩ := intro_hypothesis_2.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => property_monotone_degree_transcendence_basis_existence_3_3 ((hg₁.trans h_iso).trans ((Nat.le_add_left _ _).trans
        ((Nat.le_add_right _ 2).trans (g_lower_bound_linear hG _)))) (theta_in_nonunits.2.2.1 l)) card_bound_9 height_bound_with_discriminant_height_and_lattice_definitions
    exact Or.inl ⟨H, h_alg_indep_apply, integrality_degree_monotone_polynomial_homogenization_lift hb2 sum_nonneg_2, h_coeff_degree_2 F y hy hyh⟩
  obtain ⟨z, h_z_mem, hzx⟩ := term_vhhiuy F y hy hyh
  have complex_sign_to_zmod2 : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases pair_bound_result_2 F z (fun a ha => h_z_mem a (Finset.mem_union_right _ ha)) with hE | formally_smooth
  · refine Or.inl (eval_vanishes_monotone hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, j_eq_inv_mul, u_ne_zero_2, h_cond, indicator_threshold_function, hb_result_3, h_log_le_2⟩ := h_extra_11 F z (fun a ha => h_z_mem a (Finset.mem_union_left _ ha))
  rw [complex_sign_to_zmod2] at h_log_le_2 h_cond
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := h_intro_8 F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ indicator_threshold_function hb_result_3 hR hfz hy0 j_eq_inv_mul u_ne_zero_2
    ((h_param_6 P F y).2.2 h_cond) h_log_le_2
  have hmem : ∀ i, f i ∈ z.A := fun i => h_z_mem _ (Finset.mem_union_left _ (h_bound_63 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine log_height_minimality hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hpq i, ← hpq j]
      ring
    have hi := valuation_val_aeval z P.x hxA (p i)
    have hj := valuation_val_aeval z P.x hxA (p j)
    rw [complex_sign_to_zmod2] at hi hj
    rw [← hi.2, ← hj.2, ← valuation_val_mul z hi.1 (hmem j), ← valuation_val_mul z hj.1 (hmem i), hK]
  have height_sum : ∑ l : Fin m, height_sum_diophantine_approximation_framework_2_2 (fun a => z.val (P.determinant_ratio (u a))) (fun a i => z.val (u a i)) (indicator_threshold_function l)
      (hb_result_3 l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y + finrank ℚ F * height_error_bound (G (G g)) F) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _ fun l _ => formally_smooth (indicator_threshold_function l) (hb_result_3 l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, complex_sign_to_zmod2] at this
    exact_mod_cast this
  have filter_eval_clear_denominator : m ≤ g := by have := hCB.1; omega
  rw [(h_param_6 P F y).1]
  exact height_ratio_bound_height_ratio_growth_bounds (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) hR hpf hS height_sum
    (by exact_mod_cast h_vanishing_lift m filter_eval_clear_denominator) (linear_bound_tower_growth_height_inequalities hT F (lift_growth_inequality_height_ratio_growth_bounds hL filter_eval_clear_denominator (by omega)))

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
