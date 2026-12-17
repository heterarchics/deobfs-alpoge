module
public import Proofs.height_bound_conjecture

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.height_bound_specialization
open Fintype (card)

variable {G G' : ℕ → ℕ}

private theorem lt_iterate_self (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private theorem iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') :=
      Function.id_le_iterate_of_id_le (f := G) (fun x => (lt_iterate_self hG x).le) k (G^[i] b')
    _ = G^[i + k] b' := by rw [add_comm i k, Function.iterate_add_apply]

private theorem iterate_growing_seq_sum_product_bound (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have w_analytic_at := hG.2 (G^[i] b)
  have hxy : x * y ≤ G^[i] b * G^[i] b := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem evaluation_exponent_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t :=
  let ⟨H, hH, hb, hz⟩ := ht
  ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

private theorem approx_degree_monotone {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : g ≤ g') (hx : bounded_rational_expression g w x) : bounded_rational_expression g' w x :=
  let ⟨a, b, ha, hb, corollary_Q, hab⟩ := hx
  ⟨a, b, poly_degree_monotone_algebraic_independence_bounding h ha, poly_degree_monotone_algebraic_independence_bounding h hb, corollary_Q, hab⟩

private theorem pair_index_bound_monotone {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {g g' : ℕ} (h : g ≤ g')
    (hP : pair_good_condition g P T) : pair_good_condition g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => evaluation_exponent_monotone h (hP.2.2.1 b),
    fun j => poly_degree_monotone_algebraic_independence_bounding h (hP.2.2.2 j)⟩

private theorem valuation_additive_height_bound_algebraic_independence {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {a b : K} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, ha, hb, add_mem ha hb, ↓reduceDIte]
  exact map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩

private theorem valuation_multiplicative_height_bound_algebraic_independence {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {a b : K} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, ha, hb, mul_mem ha hb, ↓reduceDIte]
  exact map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩

private theorem valuation_aeval_mem_and_commutes {K F ι : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) (x : ι → K)
    (hx : ∀ l, x l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval x p ∈ z.A ∧ z.val (aeval x p) = aeval (fun l => z.val (x l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ha : (a : K) ∈ z.A := intCast_mem z.A a
    rw [show aeval x (C a) = (a : K) by simp,
      show aeval (fun l => z.val (x l)) (C a) = (a : F) by simp]
    refine ⟨ha, ?_⟩
    simp only [valuation_data_diophantine_approximation_framework_2.val, ha, ↓reduceDIte]
    rw [show (⟨(a : K), ha⟩ : z.A) = (a : z.A) by ext; simp, map_intCast]
  | add p p' hp hp' =>
    rw [map_add, map_add, valuation_additive_height_bound_algebraic_independence z hp.1 hp'.1, hp.2, hp'.2]
    exact ⟨add_mem hp.1 hp'.1, rfl⟩
  | mul_X p l hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, valuation_multiplicative_height_bound_algebraic_independence z hp.1 (hx l), hp.2]
    exact ⟨mul_mem hp.1 (hx l), rfl⟩

private theorem nat_le_pow_self_iterative_descent_bounds (hGG' : Lift G G') {g d m R : ℕ} (hm : m ≤ g) (hR : R ≤ G g) :
    m * G (G g + d) + (m + 2) * R ≤ G' (g + d) := by
  have hG := hGG'.1
  have h1 : G g ≤ G^[1] (g + d) := iterate_monotone_teichmuller_lift_construction_3 hG (i := 1) (j := 1) le_rfl (by omega)
  have h0 : g + d ≤ G^[1] (g + d) := iterate_monotone_teichmuller_lift_construction_3 hG (i := 0) (by omega) le_rfl
  have h3 := (iterate_growing_seq_sum_product_bound hG h1 (show d ≤ G^[1] (g + d) by omega)).1
  have h4 : G (G g + d) ≤ G^[3] (g + d) := by
    rw [Function.iterate_succ_apply']; exact hG.1 h3
  have h5 : m ≤ G^[3] (g + d) :=
    (show m ≤ G^[0] (g + d) by simp; omega).trans (iterate_monotone_teichmuller_lift_construction_3 hG (by omega) le_rfl)
  have reduction_coordinate_height_dichotomy := (iterate_growing_seq_sum_product_bound hG h5 h4).2
  have h7 : m + 2 ≤ G^[1] (g + d) := by
    have := hG.2 (g + d)
    have : g + d + 2 ≤ (g + d + 2) ^ (g + d + 2) := Nat.le_self_pow (by omega) _
    simp only [Function.iterate_one]; omega
  have z_sub_x_ne_zero := (iterate_growing_seq_sum_product_bound hG h7 (hR.trans h1)).2
  have h_sub_ne_zero := (iterate_growing_seq_sum_product_bound hG reduction_coordinate_height_dichotomy
    (z_sub_x_ne_zero.trans (iterate_monotone_teichmuller_lift_construction_3 hG (show 1 + 1 ≤ 4 by omega) le_rfl))).1
  exact h_sub_ne_zero.trans ((iterate_monotone_teichmuller_lift_construction_3 hG (show 4 + 1 ≤ 99 by omega) le_rfl).trans (hGG'.2 _))

private theorem reciprocal_growth_bound (hG : good_function_structure_probabilistic_independence_bounds G) {g m : ℕ} (hm : m ≤ g) :
    (m : ℝ) * (1 / (G g + 1)) ≤ 1 / (g + 1) := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : m * (g + 1) ≤ G g + 1 := by nlinarith [hG.2 g]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

theorem main_result_lift_preserves_property : height_ratio_growth_bounds := by
  intro hsum h_factorization_4 G G' hGG' h_closed_bound h_point_eq hcover hframe g P T m k N f 𝒞 p q h_matrix_identity_2 theta_in_nonunits h𝒞 hp
    hpq F _ _ y hy
  classical
  have hG := hGG'.1
  obtain ⟨ht_component, ht_component_2, -, -, -, -, -, -, h_valuation_norm, -⟩ := h_closed_bound
  have hm : m ≤ g := by have := h𝒞.1; omega
  have hlift : ∀ i, i ≤ 99 → ∀ e, e ≤ G^[i] g → e ≤ G' g := fun i hi e he =>
    he.trans ((iterate_monotone_teichmuller_lift_construction_3 hG hi le_rfl).trans (hGG'.2 g))
  obtain ⟨pred_trace, h_sqrt_nonneg_2, hfin⟩ := h_factorization_4 P F y
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hh := logHeight_nonneg y
  have house_zero_eq_zero_house_function_and_theta_polynomials : (fun i => aeval y (p i)) = 0 → logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * P.height_from_valuations y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := fun h0 => by
    rw [h0, logHeight_zero, zero_div]
    have := mul_nonneg (Nat.cast_nonneg m) h_sqrt_nonneg_2
    have : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) := by positivity
    have : (0 : ℝ) ≤ G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
    linarith
  by_cases h0 : ∀ i, aeval P.x (p i) = 0
  · exact .inr (house_zero_eq_zero_house_function_and_theta_polynomials (funext fun i => hy _ (h0 i)))
  push Not at h0
  obtain ⟨i₀, hi₀⟩ := h0
  have hf₀ : f i₀ ≠ 0 := fun h => hi₀ (by rw [← hpq, h, mul_zero])
  obtain ⟨n, R, u, map_step_bound, hnR, h_kernel, kernel_eq, hR, hu, left_kernel_of_one_minus_eps, hb⟩ :=
    hcover g P T m k N f 𝒞 (fun h => hf₀ (congrFun h i₀)) theta_in_nonunits h_matrix_identity_2 h𝒞
  have h_g_dominates : g ≤ G g := (lt_iterate_self hG g).le
  obtain ⟨pair_bound_result, h_frame_bound, hfr⟩ := hframe (G g) P T (Fin n) u (pair_index_bound_monotone h_g_dominates theta_in_nonunits) h_matrix_identity_2
    (by simp only [Fintype.card_fin]; omega) (fun β i => approx_degree_monotone h_g_dominates (hu β i)) left_kernel_of_one_minus_eps
  let E : alg_indep_data_algebraic_independence_bounding := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := theta_in_nonunits.2.1 }
  have h_prod_ne_zero_2 : ∀ l, bounded_dependence_with_constant g E.y (P.x l) := theta_in_nonunits.2.2.1
  have hpx : bounded_dependence_with_constant (G g) E.y (aeval P.x (p i₀)) :=
    (ht_component_2 E g (Fin (P.M + 1))).1 P.x _ h_prod_ne_zero_2
      ⟨p i₀, 1, hp i₀, by simp [main_estimates_and_descent, Nat.one_le_two_pow], by simp, by simp⟩
  have valuation_subring_cond : bounded_dependence_with_constant (G^[2] g) E.y (f i₀)⁻¹ :=
    (ht_component E (G g) _ _ (h_kernel.2 _ (kernel_eq i₀)) (h_kernel.2 _ (kernel_eq i₀))).2.2.2.1
  have hqs : bounded_dependence_with_constant (G^[3] g) E.y q := by
    rw [(eq_div_iff hf₀).2 (hpq i₀), div_eq_mul_inv]
    exact (ht_component E (G^[2] g) _ _
      (evaluation_exponent_monotone (iterate_monotone_teichmuller_lift_construction_3 hG (i := 1) (by omega) le_rfl) hpx) valuation_subring_cond).2.1
  set 𝒢 := insert q (map_step_bound ∪ pair_bound_result) with h𝒢
  have h_extra_23 : bounded_family_operations (G^[5] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have a1 : map_step_bound.card ≤ G^[2] g :=
        h_kernel.1.trans (iterate_monotone_teichmuller_lift_construction_3 hG (i := 1) (by omega) le_rfl)
      have a2 : pair_bound_result.card ≤ G^[2] g := h_frame_bound.1
      have a3 : 1 ≤ G^[3] g := (Nat.zero_le g).trans_lt (lt_iterate_self hG g) |>.trans_le
        (iterate_monotone_teichmuller_lift_construction_3 hG (i := 1) (by omega) le_rfl)
      have a_le_t_minus_invR_times_J_with_Q : _ ≤ G^[3] g := (iterate_growing_seq_sum_product_bound hG a1 a2).1
      have ackermann_bound_by_A : _ ≤ G^[4] g := (iterate_growing_seq_sum_product_bound hG a_le_t_minus_invR_times_J_with_Q a3).1
      calc 𝒢.card ≤ (map_step_bound ∪ pair_bound_result).card + 1 := Finset.card_insert_le _ _
        _ ≤ map_step_bound.card + pair_bound_result.card + 1 := by gcongr; exact Finset.card_union_le _ _
        _ ≤ G^[4] g := ackermann_bound_by_A
        _ ≤ G^[5] g := iterate_monotone_teichmuller_lift_construction_3 hG (by omega) le_rfl
    · intro x hx
      simp only [h𝒢, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hx | hx
      · exact evaluation_exponent_monotone (iterate_monotone_teichmuller_lift_construction_3 hG (by omega) le_rfl) hqs
      · exact evaluation_exponent_monotone (iterate_monotone_teichmuller_lift_construction_3 hG (i := 1) (by omega) le_rfl) (h_kernel.2 x hx)
      · exact evaluation_exponent_monotone (iterate_monotone_teichmuller_lift_construction_3 hG (i := 2) (by omega) le_rfl) (h_frame_bound.2 x hx)
  have bounded_submodule_family : E.good_tuple_structure_truncated_gauge_approximation (G^[5] g) P.x := by
    have hT : P.n ≤ P.M + 1 := by
      simpa using Fintype.card_le_of_injective T (Function.Injective.of_comp theta_in_nonunits.2.1.injective)
    have : P.M + 1 ≤ G^[5] g :=
      (show P.M + 1 ≤ G^[1] g by have := lt_iterate_self hG g; have := theta_in_nonunits.1; simp; omega).trans
        (iterate_monotone_teichmuller_lift_construction_3 hG (by omega) le_rfl)
    refine ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
      fun l => evaluation_exponent_monotone ((lt_iterate_self hG g).le.trans ?_) (h_prod_ne_zero_2 l)⟩
    exact iterate_monotone_teichmuller_lift_construction_3 hG (i := 1) (by omega) le_rfl
  obtain ⟨h, h_bounded_poly, hxh, existence_special_eigenvector⟩ := h_point_eq E (G^[5] g) (Fin (P.M + 1)) P.x 𝒢 bounded_submodule_family P.adjoin_eq_top h_extra_23
  by_cases hyh : aeval y h = 0
  ·
    obtain ⟨H, hH, h_second_component_6, h_elimination_bound⟩ := h_valuation_norm E (G (G^[5] g)) (Fin (P.M + 1)) P.x T h rfl
      (fun l => evaluation_exponent_monotone (h_g_dominates.trans (iterate_monotone_teichmuller_lift_construction_3 hG (i := 1) (by omega) le_rfl
        |>.trans (le_of_lt (lt_iterate_self hG _)))) (h_prod_ne_zero_2 l)) h_bounded_poly hxh
    refine .inl ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding (hlift 7 (by omega) _ ?_) h_second_component_6, h_elimination_bound F y hy hyh⟩
    simp only [← Function.iterate_succ_apply' G]; exact le_rfl
  obtain ⟨z, h_z_mem, hzx⟩ := existence_special_eigenvector F y hy hyh
  have hzy : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  have hz₁ : ∀ x ∈ map_step_bound, x ∈ z.A := fun x hx => h_z_mem x (by simp [h𝒢, hx])
  have hz₂ : ∀ x ∈ pair_bound_result, x ∈ z.A := fun x hx => h_z_mem x (by simp [h𝒢, hx])
  rcases hfr F z hz₂ with hex | hfr
  · refine .inl (evaluation_exponent_monotone (hlift 2 (by omega) _ le_rfl) ?_)
    rwa [show (fun i => z.val (P.x (T i))) = y ∘ T from funext fun i => (hzx (T i)).2] at hex
  obtain ⟨hy0, j_eq_inv_mul, u_ne_zero_2, hg, indicator_threshold_function, hb_result, hloc⟩ := hb F z hz₁
  rw [hzy] at hg hloc
  refine .inr ?_
  have complex_sign_to_zmod2 : (fun i => aeval y (p i)) = z.val q • fun i => z.val (f i) := by
    funext i
    have := (valuation_aeval_mem_and_commutes z P.x (fun l => (hzx l).1) (p i)).2
    rw [hzy] at this
    rw [← this, ← hpq, valuation_multiplicative_height_bound_algebraic_independence z (h_z_mem q (by simp [h𝒢])) (hz₁ _ (kernel_eq i))]
    rfl
  by_cases h_witness_48 : z.val q = 0
  · exact house_zero_eq_zero_house_function_and_theta_polynomials (by rw [complex_sign_to_zmod2, h_witness_48, zero_smul])
  rw [complex_sign_to_zmod2, logHeight_smul_eq_logHeight _ h_witness_48]
  have hy1 : y 0 = 1 := by
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simpa [sub_eq_zero] using this
  have hS := hsum F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i)) y
    (fun a => z.val (P.determinant_ratio (u a))) (fun a i => z.val (u a i)) (bad_finite_place_condition P y) indicator_threshold_function hb_result
    hR hy0 (fun h => one_ne_zero (hy1.symm.trans (congrFun h 0))) j_eq_inv_mul u_ne_zero_2 (hfin hg) hloc
  have bilinear_form_sub_left : ∑ l : Fin m, height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (u β)))
      (fun β i => z.val (u β i)) (indicator_threshold_function l) (hb_result l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y +
        G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) := by
    calc _ ≤ ∑ _l : Fin m, ((1 / (G g + 1) : ℝ) * logHeight y +
          G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) :=
          Finset.sum_le_sum fun l _ => by simpa [hzy] using hfr (indicator_threshold_function l) (hb_result l)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε := mul_le_mul_of_nonneg_right (reciprocal_growth_bound hG hm) hh
  have hC : ((m * G (G g + finrank ℚ F) + (m + 2) * R : ℕ) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast nat_le_pow_self_iterative_descent_bounds hGG' hm (hnR.trans' (by omega))
  push_cast at hC
  have h_log_pow_eq : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans
    (by linarith)
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_continuous_on_2 : (0 : ℝ) ≤ m * G (G g + finrank ℚ F) := by positivity
  have ha : (m : ℝ) * G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
      m * G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F :=
    le_mul_of_one_le_right (mul_nonneg h_continuous_on_2 (by linarith)) hD1
  have hb : ((m : ℝ) + 2) * finrank ℚ F * Real.log R ≤
      ((m : ℝ) + 2) * R * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F := by
    have : Real.log R ≤ R * (1 + Real.log |(discr F : ℝ)|) :=
      h_log_pow_eq.trans (le_mul_of_one_le_right (by positivity) hL)
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (m + 2) * finrank ℚ F)]
  have hc := mul_le_mul_of_nonneg_right hC
    (by positivity : (0 : ℝ) ≤ (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F)
  rw [pred_trace, div_le_iff₀ hD]
  have e : ∀ S : ℝ, (m * (S / finrank ℚ F) + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) * finrank ℚ F = m * S +
      (k + 1 / (g + 1) : ℝ) * logHeight y +
        G' (g + finrank ℚ F) * ((1 + Real.log |(discr F : ℝ)|) * finrank ℚ F) := fun S => by
    field_simp
  rw [e]
  nlinarith

end bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
