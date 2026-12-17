module
public import Proofs.height_bound_conjecture

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.height_bound_specialization
open Fintype (card)

namespace degree_approximation_height_bounds

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : main_estimates_and_descent g p) :
    main_estimates_and_descent g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem eval_vanishes_monotone {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R} (h : e ≤ e')
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  eval_vanishes_monotone h hx

theorem approx_degree_monotone {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, integrality_degree_monotone_polynomial_homogenization_lift h ha, integrality_degree_monotone_polynomial_homogenization_lift h hb, h0, he⟩

theorem pair_bound_monotone {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : pair_good_condition g P T) : pair_good_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => approximation_monotone_in_degree_approximation_ring_operations h (hP.2.2.1 b), fun j => integrality_degree_monotone_polynomial_homogenization_lift h (hP.2.2.2 j)⟩

section Bounds
variable {G : ℕ → ℕ}

theorem frame_growth_lower_bound (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => (Nat.le_add_right x 2).trans (frame_growth_lower_bound hG x)) c _

theorem iterate_monotone_in_argument (hG : good_function_structure_probabilistic_independence_bounds G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem iterate_bound_apply_g (hG : good_function_structure_probabilistic_independence_bounds G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem growing_function_bounds (hG : good_function_structure_probabilistic_independence_bounds G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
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

theorem val_agrees_with_phi_valuation_filtration_derivatives (z : valuation_data_diophantine_approximation_framework_2 K F) {a : K} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ :=
  by
  simp [valuation_data_diophantine_approximation_framework_2.val, h]

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations (z : valuation_data_diophantine_approximation_framework_2 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z ha, val_agrees_with_phi_valuation_filtration_derivatives z hb, val_agrees_with_phi_valuation_filtration_derivatives z (z.A.mul_mem ha hb), ← map_mul]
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
    exact (val_agrees_with_phi_valuation_filtration_derivatives z (hw l)).symm
  refine ⟨h1 ▸ (aeval w' p).2, ?_⟩
  rw [h1, val_agrees_with_phi_valuation_filtration_derivatives z (aeval w' p).2]
  exact h2

end Points

theorem logHeight_inequality_from_commutation {F ι : Type} [Field F] [AdmissibleAbsValues F] [Finite ι] {v w : ι → F}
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

theorem discriminant_log_nonneg_valuation_height_bounds_5 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem log_bound_inequality_heights_valuations_kahler {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hL : 0 ≤ L) (hR : 0 < R)
    (hE : 0 ≤ E) (hpf : hp ≤ hf) (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (formally_smooth : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + E * (1 + L))) (hm : m * (g + 1) ≤ g₁ + 1)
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
    have h2 : G g + G (G g) ≤ G^[3] g := (growing_function_bounds hG h1 le_rfl).1
    exact (iterate_bound_apply_g hG (iterate_bound_apply_g hG h2)).trans (top 5 g (by norm_num))
  · intro m R eval_composed_with_w_nonzero hm hR
    set b := g + eval_composed_with_w_nonzero
    have hg : g ≤ G^[0] b := Nat.le_add_right g eval_composed_with_w_nonzero
    have hdn : eval_composed_with_w_nonzero ≤ G^[1] b := (Nat.le_add_left eval_composed_with_w_nonzero g).trans (iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le 1) b)
    have h_thousand_le : G g ≤ G^[1] b := iterate_bound_apply_g hG hg
    have h2 : G g + eval_composed_with_w_nonzero ≤ G^[2] b := (growing_function_bounds hG h_thousand_le hdn).1
    have h3 : G (G g + eval_composed_with_w_nonzero) ≤ G^[3] b := iterate_bound_apply_g hG h2
    have m_ge_three : m ≤ G^[3] b := (hm.trans hg).trans (iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le 3) b)
    have h4 : m * G (G g + eval_composed_with_w_nonzero) ≤ G^[4] b := (growing_function_bounds hG m_ge_three h3).2
    have exponential_inverse_for_level_two : m + 2 ≤ G^[1] b := (Nat.add_le_add_right (hm.trans hg) 2).trans (frame_growth_lower_bound hG b)
    have h5 : (m + 2) * R ≤ G^[4] b :=
      (growing_function_bounds hG exponential_inverse_for_level_two (hR.trans h_thousand_le)).2.trans (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) b)
    exact (growing_function_bounds hG h4 h5).1.trans (top 5 b (by norm_num))
  · intro m hm
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    nlinarith

end Bounds

theorem main_height_upper_bound {G' : ℕ → ℕ} (h_param_7 : bad_place_height_formula) {g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : val_in_adjoin P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.defect_sum y + (k + 1 / (g + 1) : ℝ) *
      (logHeight y / finrank ℚ F) + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  have house_zero_eq_zero_house_function_and_theta_polynomials : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, logHeight_zero, zero_div]
  have := (h_param_7 P F y).2.1
  have := logHeight_nonneg y
  have := discriminant_log_nonneg_valuation_height_bounds_5 F
  positivity

end degree_approximation_height_bounds

open degree_approximation_height_bounds in
theorem lift_preserves_property_holds : height_ratio_growth_bounds := by
  classical
  intro h_intro_9 h_param_7 G G' hL intro_hypothesis_2 h_approx_update h_analytic_solution h_intro_var_23 g P T m k N f 𝒞 p q h_dual_derivations theta_in_nonunits hCB _ hpq F _ _ y hy
  have hG := hL.1
  obtain ⟨hb1, hb2, h_growth_bound_11, h_vanishing_lift⟩ := lift_growth_properties hL g
  by_cases hf : f = 0
  · exact Or.inr (main_height_upper_bound h_param_7 hf hpq F y hy)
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
  rcases pair_bound_result_2 F z (fun a ha => h_z_mem a (Finset.mem_union_right _ ha)) with hE | formally_smooth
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
      (hb_result l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y +
        (G (G g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _ fun l _ => formally_smooth (indicator_threshold_function l) (hb_result l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, complex_sign_to_zmod2] at this
    exact_mod_cast this
  rw [(h_param_7 P F y).1]
  exact log_bound_inequality_heights_valuations_kahler (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) (discriminant_log_nonneg_valuation_height_bounds_5 F) hR
    (by positivity) hpf hS height_sum (by exact_mod_cast h_vanishing_lift m (by have := hCB.1; omega))
    (by exact_mod_cast h_growth_bound_11 m R _ (by have := hCB.1; omega) (by omega))
end bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle
