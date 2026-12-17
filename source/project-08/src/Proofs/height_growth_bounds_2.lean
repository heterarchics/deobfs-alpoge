module
public import Proofs.minpoly_height_transfer
public import Proofs.degree_approximation_monotone

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.weighted_family
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle bounded_height_framework.V.height_bound_specialization
open bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle.degree_approximation_height_bounds
open Fintype (card)

namespace height_growth_bounds_3

theorem log_bound_inequality_heights_valuations_kahler {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hR : 0 < R)
    (hE : 0 ≤ E) (hpf : hp ≤ hf) (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (formally_smooth : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + L + E)) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d + L / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C := by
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
  have r_nonneg : (0 : ℝ) ≤ R := by positivity
  have h2 : (m : ℝ) * E + (m + 2) * d * Real.log R ≤ C * d := by
    have hA : (m : ℝ) * E ≤ m * E * d := by
      have : 0 ≤ (m : ℝ) * E := by positivity
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * d := by
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
      linarith
    have hC' : ((m : ℝ) * E + (m + 2) * R) * d ≤ C * d := mul_le_mul_of_nonneg_right hC moller_character_formula.le
    nlinarith
  rw [div_le_iff₀ moller_character_formula]
  have e1 : (m * (S / d + L / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C) * d =
      m * S + m * L + k * H + (1 / (g + 1) : ℝ) * H + C * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem lift_growth_properties {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    G (G g) ≤ G' g ∧ G (G (G g + G (G g))) ≤ G' g ∧
      (∀ m R, m ≤ g → R ≤ G g → m * G (G g) + (m + 2) * R ≤ G' g) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + 1 := by
  obtain ⟨hb1, hb2, -, h_vanishing_lift⟩ := degree_approximation_height_bounds.lift_growth_properties hL g
  have hG := hL.1
  refine ⟨hb1, hb2, fun m R hm hR => ?_, h_vanishing_lift⟩
  have hg : g ≤ G^[0] g := le_rfl
  have h_thousand_le : G g ≤ G^[1] g := iterate_bound_apply_g hG hg
  have h2 : G (G g) ≤ G^[2] g := iterate_bound_apply_g hG h_thousand_le
  have exponential_inverse_for_level_two : m ≤ G^[2] g := hm.trans (iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le 2) g)
  have h3 : m * G (G g) ≤ G^[3] g := (growing_function_bounds hG exponential_inverse_for_level_two h2).2
  have hm1 : m + 2 ≤ G^[1] g := (Nat.add_le_add_right hm 2).trans (frame_growth_lower_bound hG g)
  have h4 : (m + 2) * R ≤ G^[3] g :=
    (growing_function_bounds hG hm1 (hR.trans h_thousand_le)).2.trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g)
  exact (growing_function_bounds hG h3 h4).1.trans ((iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num : 4 ≤ 99) g).trans (hL.2 g))

theorem main_height_upper_bound {G' : ℕ → ℕ} (h_param_7 : bad_place_height_formula) {g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : val_in_adjoin P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * (P.defect_sum y + Real.log |(discr F : ℝ)| / finrank ℚ F) +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + G' g := by
  have house_zero_eq_zero_house_function_and_theta_polynomials : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, logHeight_zero, zero_div]
  have := (h_param_7 P F y).2.1
  have := logHeight_nonneg y
  have := discriminant_log_nonneg_valuation_height_bounds_5 F
  positivity

end height_growth_bounds_3

open height_growth_bounds_3 in
theorem lift_implies_pair_log_height_bound_height_bounds_transfer_3 : lift_implies_property_d_height_bounds_transfer := by
  classical
  intro h_intro_9 h_param_7 G G' hL intro_hypothesis_2 h_approx_update h_analytic_solution h_intro_var_23 g P T m k N f 𝒞 p q h_dual_derivations theta_in_nonunits hCB _ hpq F _ _ total_coeff_degree y hy
  have hG := hL.1
  obtain ⟨hb1, hb2, h_growth_bound_11, h_vanishing_lift⟩ := height_growth_bounds_3.lift_growth_properties hL g
  by_cases hf : f = 0
  · exact Or.inr (height_growth_bounds_3.main_height_upper_bound h_param_7 hf hpq F y hy)
  obtain ⟨n, R, u, map_step_bound, hnR, kernel_decomp_witness, h_bound_64, hR, hu, left_kernel_of_one_minus_eps, h_extra_11⟩ := h_analytic_solution g P T m k N f 𝒞 hf theta_in_nonunits h_dual_derivations hCB
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (frame_growth_lower_bound hG g)
  obtain ⟨pair_bound_result, pair_bound_result_3, pair_bound_result_2⟩ := h_intro_var_23 (G g) P T (Fin n) u (pair_bound_monotone hg₁ theta_in_nonunits) h_dual_derivations
    (by rw [Fintype.card_fin]; omega) (fun β i => approx_degree_monotone hg₁ (hu β i)) left_kernel_of_one_minus_eps
  let E : alg_indep_data_algebraic_independence_bounding := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := theta_in_nonunits.2.1 }
  have h_iso : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (frame_growth_lower_bound hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (theta_in_nonunits.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := theta_in_nonunits.1; have := frame_growth_lower_bound hG g; omega
  have bounded_submodule_family : E.good_tuple_structure_truncated_gauge_approximation (G g + G (G g)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => approximation_monotone_in_degree_approximation_ring_operations (by omega) (theta_in_nonunits.2.2.1 l)⟩
  have h_extra_26 : bounded_family_operations (G g + G (G g)) E.y (map_step_bound ∪ pair_bound_result) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add kernel_decomp_witness.1 pair_bound_result_3.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact approximation_monotone_in_degree_approximation_ring_operations (by omega) (kernel_decomp_witness.2 a ha)
    · exact approximation_monotone_in_degree_approximation_ring_operations (by omega) (pair_bound_result_3.2 a ha)
  obtain ⟨h, card_bound_10, height_bound_with_discriminant_height_and_lattice_definitions, term_qxxucl⟩ := h_approx_update E _ (Fin (P.M + 1)) P.x (map_step_bound ∪ pair_bound_result) bounded_submodule_family P.adjoin_eq_top_2 h_extra_26
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, h_alg_indep_apply, sum_nonneg_2, h_coeff_degree_2⟩ := intro_hypothesis_2.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => approximation_monotone_in_degree_approximation_ring_operations ((hg₁.trans h_iso).trans ((Nat.le_add_left _ _).trans
        ((Nat.le_add_right _ 2).trans (frame_growth_lower_bound hG _)))) (theta_in_nonunits.2.2.1 l)) card_bound_10 height_bound_with_discriminant_height_and_lattice_definitions
    exact Or.inl ⟨H, h_alg_indep_apply, integrality_degree_monotone_polynomial_homogenization_lift hb2 sum_nonneg_2, h_coeff_degree_2 F y hy hyh⟩
  obtain ⟨z, h_z_mem, hzx⟩ := term_qxxucl F y hy hyh
  have complex_sign_to_zmod2 : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases pair_bound_result_2 F z (total_coeff_degree.trans hg₁) (fun a ha => h_z_mem a (Finset.mem_union_right _ ha)) with hE | formally_smooth
  · refine Or.inl (eval_vanishes_monotone hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, j_eq_inv_mul, u_ne_zero_3, h_cond, indicator_threshold_function, hb_result, h_log_le⟩ := h_extra_11 F z (fun a ha => h_z_mem a (Finset.mem_union_left _ ha))
  rw [complex_sign_to_zmod2] at h_log_le h_cond
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := h_intro_9 F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ indicator_threshold_function hb_result hR hfz hy0 j_eq_inv_mul u_ne_zero_3
    ((h_param_7 P F y).2.2 h_cond) h_log_le
  have hmem : ∀ i, f i ∈ z.A := fun i => h_z_mem _ (Finset.mem_union_left _ (h_bound_64 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine logHeight_inequality_from_commutation hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hpq i, ← hpq j]
      ring
    have hi := val_respects_aeval z P.x hxA (p i)
    have hj := val_respects_aeval z P.x hxA (p j)
    rw [complex_sign_to_zmod2] at hi hj
    rw [← hi.2, ← hj.2, ← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hi.1 (hmem j), ← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hj.1 (hmem i), hK]
  have height_sum : ∑ l : Fin m, height_sum_diophantine_approximation_framework_2_2 (fun a => z.val (P.determinant_ratio (u a))) (fun a i => z.val (u a i)) (indicator_threshold_function l)
      (hb_result l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y + Real.log |(discr F : ℝ)| + (G (G g) : ℝ)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _ fun l _ => formally_smooth (indicator_threshold_function l) (hb_result l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, complex_sign_to_zmod2] at this
    exact_mod_cast this
  rw [(h_param_7 P F y).1]
  exact height_growth_bounds_3.log_bound_inequality_heights_valuations_kahler (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) hR (by positivity) hpf hS height_sum
    (by exact_mod_cast h_vanishing_lift m (by have := hCB.1; omega))
    (by exact_mod_cast h_growth_bound_11 m R (by have := hCB.1; omega) (by omega))

end bounded_height_framework.V.height_bound_framework_2.weighted_family
