import Proofs.height_bound_conjectures
import Proofs.degree_approximation_monotone

noncomputable section
namespace bounded_height_framework_2.additive_point_functor.tower_growth_height_inequalities
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.algebraic_number_theory_minkowski
open bounded_height_framework_2.V.affine_cover_data_matrix_quadratic_forms (product_absolute_values bad_place_height_formula abelian_variety_data)

private theorem power_max_bound {m k g R : ℕ} {hp H S FS d E T : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hR : 0 < R) (hm : m ≤ g)
    (hsum : hp ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (formally_smooth_6 : FS ≤ m * ((1 / (g + 1) ^ 2 : ℝ) * H + d * E)) (hT : m * E + (m + 2) * R ≤ T) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T := by
  have moller_character_formula : 0 < d := by linarith
  have hm' : (m : ℝ) ≤ g := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g + 1) ^ 2 : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hg, one_mul]
    nlinarith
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

theorem auxiliary_height_bound_tower_growth_height_inequalities (hsum : product_absolute_values) (h_factorization_13 : bad_place_height_formula) {a : ℕ} {G E : ℕ → ℕ} {C g : ℕ}
    (h_closed_ball_prop : evaluation_or_set_existence a G) (hBC : auxiliary_construction_bound_number_field_approximation_and_witt_vectors G) (h_le_hi : pair_system_height_bound E G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {m k N : ℕ} {f : Fin N → P.K} {𝒞 : abelian_variety_data P m k f}
    {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {s : P.K} (h_matrix_identity_2 : pair_orthogonality_condition P T) (theta_in_nonunits : pair_good_condition g P T)
    (h𝒞 : construction_good_condition g 𝒞) (hps : ∀ i, s * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F]
    {y : Fin (P.M + 1) → F} (hy : zero_preserving_map P.x y) (ha : P.M + 1 ≤ a) (h_g_dominates : g ≤ G g) (h_iso : G (G g) ≤ C)
    (e_le_c : E g ≤ C) (valuation_compat_3 : 0 ≤ auxiliary_bound_gaussian_theta_transformations C F)
    (hC : ∀ R : ℕ, R ≤ 2 ^ G g → (m : ℝ) * auxiliary_bound_gaussian_theta_transformations (E g) F + (m + 2) * R ≤ auxiliary_bound_gaussian_theta_transformations C F) :
    has_small_degree_annihilator C (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * P.defect_sum y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + auxiliary_bound_gaussian_theta_transformations C F := by
  classical
  have hm : m ≤ g := by have := h𝒞.1; omega
  have h_continuous_6 := h_factorization_13 P F y
  have hh := logHeight_nonneg y
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  by_cases hf : f = 0
  ·
    refine .inr ?_
    have house_zero_eq_zero_house_function_and_theta_polynomials : (fun i => aeval y (p i)) = 0 := by
      funext i
      exact hy _ (by rw [← hps i, hf, Pi.zero_apply, mul_zero])
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, logHeight_zero, zero_div]
    have := mul_nonneg (Nat.cast_nonneg m) h_continuous_6.2.1
    have : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) :=
      mul_nonneg (by positivity) (div_nonneg hh (by linarith))
    linarith
  rcases h_closed_ball_prop (G g) P T ha (bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain.cover_height_bound_statement.pair_bound_monotone h_g_dominates theta_in_nonunits) F y hy with hex | ⟨z, h_eventually_eq_2, hzx⟩
  · exact .inl (bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain.cover_height_bound_statement.bounded_algebraic_dependence_degree_monotone h_iso hex)
  have hzy : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  obtain ⟨n, R, u, hn, valuation_compat, lin_indep, hR, hu, left_kernel_of_one_minus_eps, hb⟩ := hBC g P T m k N f 𝒞 hf theta_in_nonunits h_matrix_identity_2 h𝒞
  rcases h_le_hi g P T (Fin n) u theta_in_nonunits h_matrix_identity_2 (by simpa using hn) hu left_kernel_of_one_minus_eps F z h_eventually_eq_2 with hex | hfr
  · refine .inl (bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain.cover_height_bound_statement.bounded_algebraic_dependence_degree_monotone e_le_c ?_)
    rwa [show (fun i => z.val (P.x (T i))) = y ∘ T from funext fun i => (hzx (T i)).2] at hex
  obtain ⟨hy0, j_eq_inv_mul, u_ne_zero_3, hg, indicator_threshold_function, hb_result_3, hloc⟩ := hb F z h_eventually_eq_2
  rw [hzy] at hg hloc
  refine .inr ?_
  have hfA : ∀ i, f i ∈ z.A := fun i => h_eventually_eq_2 _ (lin_indep i)
  have h_34 : ∀ i, aeval P.x (p i) ∈ z.A ∧ z.val (aeval P.x (p i)) = aeval y (p i) := fun i => by
    have := bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain.cover_height_bound_statement.valuation_val_aeval z P.x (fun l => (hzx l).1) (p i)
    rw [hzy] at this
    exact this
  have h_shift_degree_eq : ∀ i j, aeval y (p i) * z.val (f j) = aeval y (p j) * z.val (f i) := fun i j => by
    have e : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by rw [← hps i, ← hps j]; ring
    have := congrArg z.val e
    rwa [bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain.cover_height_bound_statement.valuation_val_mul z (h_34 i).1 (hfA j),
      bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain.cover_height_bound_statement.valuation_val_mul z (h_34 j).1 (hfA i), (h_34 i).2, (h_34 j).2] at this
  have hpf := bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain.cover_height_bound_statement.logHeight_inequality_from_commutation hy0 h_shift_degree_eq
  have hy1 : y 0 = 1 := by
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simpa [sub_eq_zero] using this
  have h_intro_19 := hsum F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i)) y
    (fun a => z.val (P.determinant_ratio (u a))) (fun a i => z.val (u a i)) (affine_cover_data_matrix_quadratic_forms.bad_finite_place_condition P y) indicator_threshold_function hb_result_3
    hR hy0 (fun h => one_ne_zero (hy1.symm.trans (congrFun h 0))) j_eq_inv_mul u_ne_zero_3 (h_continuous_6.2.2 hg) hloc
  have bilinear_form_sub_left : ∑ l : Fin m, height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (u β)))
      (fun β i => z.val (u β i)) (indicator_threshold_function l) (hb_result_3 l) ≤
        m * ((1 / (g + 1) ^ 2 : ℝ) * logHeight y + finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (E g) F) := by
    calc _ ≤ ∑ _l : Fin m, ((1 / (g + 1) ^ 2 : ℝ) * logHeight y + finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (E g) F) :=
          Finset.sum_le_sum fun l _ => by simpa [hzy] using hfr (indicator_threshold_function l) (hb_result_3 l)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h_continuous_6.1]
  exact power_max_bound hd hh hR hm (hpf.trans h_intro_19) bilinear_form_sub_left (hC R valuation_compat)

end bounded_height_framework_2.additive_point_functor.tower_growth_height_inequalities
