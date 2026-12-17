import Proofs.sieve_bilinear_implication_chain

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system

private theorem house_le_exp_log {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    house (x : F) ≤ Real.exp (log_house x) := by
  unfold log_house
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem trivial_index_bound {A : masking_structure} {C : Type} (ω : C → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (h : ∃ b, ω b = 1)
    (P : A.e7_structure) : cone_relation P (fun _ : Unit => ω) := by
  obtain ⟨b, hb⟩ := h
  unfold cone_relation matrix_factorization_of_submodule
  rw [linearIndependent_unique_iff]
  intro h0
  have h1 := congr_fun h0 b
  simp [hb] at h1

private theorem coeff_bound_via_house {a ℓ k r x z J H T Y f h : ℝ}
    (ha : a * Real.exp (ℓ * k) ≤ Real.exp T * h + Real.exp H) (hh : h ≤ Real.exp (Y + f))
    (hY : Y = J - z - f - T - (4 * r + 3) * x) (h_coeff_degree_3 : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) :
    a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) =
      Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add, hY]
    ring_nf
  have e2 : Real.exp H * Real.exp (z + 2 * x) ≤ Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have g_inverse_lipschitz : 2 * Real.exp (J - (4 * r + 1) * x) ≤ Real.exp (J - 4 * x * k) := by
    have h2 : (2 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h3 : Real.exp (J - (4 * r + 1) * x) * Real.exp x ≤ Real.exp (J - 4 * x * k) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (J - (4 * r + 1) * x)]
  have eventually_property_c_at_top : Real.exp (J - (ℓ + 4 * x) * k) = Real.exp (J - 4 * x * k) * Real.exp (-(ℓ * k)) := by
    rw [← Real.exp_add]
    ring_nf
  have bounded_height_and_index_main_implication : a * Real.exp (z + 2 * x) =
      a * Real.exp (ℓ * k) * Real.exp (z + 2 * x) * Real.exp (-(ℓ * k)) := by
    rw [mul_assoc a, mul_assoc a, mul_comm (Real.exp (ℓ * k)), mul_assoc, ← Real.exp_add]
    simp
  have hT := Real.exp_pos T
  have hz := Real.exp_pos (z + 2 * x)
  rw [bounded_height_and_index_main_implication, eventually_property_c_at_top]
  gcongr
  calc a * Real.exp (ℓ * k) * Real.exp (z + 2 * x)
      ≤ (Real.exp T * h + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ (Real.exp T * Real.exp (Y + f) + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ Real.exp (J - 4 * x * k) := by nlinarith

private theorem inductive_step_decreasing_k (h_intro_32 : height_log_max_one_inequalities) (h_intro_var_19 : decrease_order_preserves_lift) {A : masking_structure} {n : ℕ}
    (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n) (hU : L.lifting_hypotheses) {H T : ℝ} (G : main_construction_structure_algebraic_number_theory_minkowski A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (z D : ℝ)
    (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (h_det_norm_lower_bound : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 4 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (left_kernel_of_one_minus_eps : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (hundred_ux_bound : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (h_mul_le_10 : 4 * D ≤ L.U * L.J)
    (h0 : L.adelic_transcendence_setup (Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (sum_elim_weight (fun _ : Unit => subset_product_x G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j) fun _ : Unit => j + 1) D c) :
    ∀ k ≤ j, L.adelic_transcendence_setup (Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (sum_elim_weight (fun _ : Unit => subset_product_x G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (D - k * (L.J - 5 * L.x))
      (c + 7 * k) := by
  have h_log_house_bound_8 : log_house (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ≤ L.J := by
    have h1 := (h_intro_32 (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  have h_card_sum_3 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have h_pow_ineq_4 : 0 ≤ L.J - 5 * L.x := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    simpa using h0
  | succ k h_omega_proof =>
    intro hk
    have h_k_le_d : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
    have disc_nonneg : 0 ≤ D - k * (L.J - 5 * L.x) := by
      have h1 := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ j by linarith) h_pow_ineq_4
      linarith
    have mul_ineq : D - k * (L.J - 5 * L.x) ≤ D := by
      have h1 : 0 ≤ (k : ℝ) * (L.J - 5 * L.x) := mul_nonneg (by positivity) h_pow_ineq_4
      linarith
    have h := h_intro_var_19 L hU hbase (Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (sum_elim_weight (fun _ : Unit => subset_product_x G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1) (.inl ()) 1 (L.J - 5 * L.x)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [h_card_sum_3]; omega, h_det_norm_lower_bound, by rintro (_ | _) <;> simp <;> omega,
        by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg disc_nonneg]; linarith, by omega⟩
      (by rw [h_card_sum_3]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero h_log_house_bound_8 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N,
        fun l => ?_, fun β => ?_⟩) (h_omega_proof (by omega))
    · have h_update_col : Function.update (Sum.elim (fun _ : Unit => j - k) fun _ : Unit => j + 1)
          (.inl ()) (Sum.elim (fun _ : Unit => j - k) (fun _ : Unit => j + 1) (.inl ()) - 1) =
          Sum.elim (fun _ : Unit => j - (k + 1)) fun _ : Unit => j + 1 := by
        funext β
        rcases β with ⟨⟩ | ⟨⟩
        · simp [Function.update]
          omega
        · simp [Function.update]
      rw [h_update_col] at h
      convert h using 1
      push_cast
      ring
    · by_cases hl : l = .inl ∅
      · subst hl
        have h1 : |(N : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (L.J - 5 * L.x) *
            Real.exp (5 * L.x) := by gcongr
        rw [← Real.exp_add, sub_add_cancel] at h1
        simpa [adjusted_value] using h1
      · simp [hl, Real.exp_nonneg]
    · rcases β with ⟨⟩ | ⟨⟩ <;>
        simp [four_point_cayley_matrix, sum_elim_weight, Pi.single_apply, subset_product_x]

private theorem base_case_counting_property (h_main_11 : lift_closure_properties) {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n)
    (hU : L.lifting_hypotheses) {H T : ℝ} (G : main_construction_structure_algebraic_number_theory_minkowski A.F n (L.U ^ 13) H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (z D : ℝ) (c j : ℕ) (hcard : 2 ^ G.r + Fintype.card C ≤ L.N)
    (h_det_norm_lower_bound : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) (fun _ => z) l)
    (hj : j + 1 ≤ n) (hn : 2 * n ≤ L.U)
    (h0 : L.adelic_transcendence_setup (Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (sum_elim_weight (fun _ : Unit => subset_product_x G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j - j) fun _ : Unit => j + 1) D c) :
    L.adelic_transcendence_setup (fun _ : C => z) (fun _ : Unit => ω) (fun _ => j + 1) D (c + 1) := by
  have h_card_sum_3 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have height_bound_bilinear := ((h_main_11 L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := Unit) Sum.inr Sum.inr_injective (by
    rintro (⟨⟩ | ⟨⟩) h
    · simp
    · exact absurd ⟨(), rfl⟩ h)
  exact ((h_main_11 L hU _ _ _ _ _).2 height_bound_bilinear).2.2.2.2.1 (𝒜' := C) Sum.inr
    (fun _ : Unit => ω) Sum.inr_injective
    (by intro α v; simp [four_point_cayley_matrix, Fintype.sum_sum_type, sum_elim_weight])
    h_det_norm_lower_bound (by rw [h_card_sum_3]; omega) (by intro; simp; omega) (by simp; omega)

private theorem lattice_parameter_bounds {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n) (hU : L.lifting_hypotheses) :
    (100 : ℝ) ≤ L.U ∧ (1 : ℝ) ≤ n ∧ 10 * (n : ℝ) ≤ L.U ∧ (L.U : ℝ) ≤ L.x ∧
      100 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J ∧ (L.U : ℝ) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
  have lower_bound_u : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.U_at_least_100.1
  have hUx : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have h1 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 36 := by
    have h2 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 21 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : (L.U : ℝ) ^ 36 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 21 := by ring
    rw [h3]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ L.U by linarith) 15]
  have h4 := mul_le_mul_of_nonneg_right h1 hx0
  have h5 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := mul_nonneg (by positivity) (by linarith [hU.size.2.2.1])
  have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  refine ⟨lower_bound_u, by exact_mod_cast hU.U_at_least_100.2.1, by exact_mod_cast hU.U_at_least_100.2.2, hUx, ?_, ?_⟩
  · nlinarith [hU.size.1]
  · have h7 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_right h7 hx0

theorem main_theorem_statement_holds_main_estimates_and_descent : condition_h := by
  intro h_intro_32 h_hypothesis_5 h_intro_assumption_3 h_defect_term h_intro_var_19 h_intro_var_14 h_main_11 A n L hU H T G c₀ h_main_hypothesis_4 C _ _ ω z house_one_le_one_house_function_and_theta_polynomials
    hω hcard hxz hzJ
  obtain ⟨lower_bound_u, hn1, nonnegativity_bound, hUx, hJx, h_hundred_le_pow⟩ := lattice_parameter_bounds L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hxU : L.x ≤ (L.U : ℝ) * L.x := by nlinarith
  have j_squared_eq_neg_one : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have h_diff_det_2 : 0 ≤ degree_dependent_constant A.F := (h_intro_32 (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) 1).2.2.2.2.2.2.2.1
  have h_finite_size : 4 * H ≤ L.J := h_main_hypothesis_4.size.1
  have valuation_subring_integral : 0 ≤ T := h_main_hypothesis_4.size.2.1
  have weight_decomp_proximity : 4 * ((n : ℝ) ^ 5 * log_three_times_bound_plus_house A.F + degree_dependent_constant A.F + 2 * T) ≤ L.J :=
    h_main_hypothesis_4.size.2.2.1
  have h_sum_in_span : 0 ≤ (n : ℝ) ^ 5 * log_three_times_bound_plus_house A.F := mul_nonneg (by positivity) h_main_hypothesis_4.size.2.2.2
  have quadratic_form_real_part_nonnegativity : 0 < n := hU.U_at_least_100.2.1
  have hr : 100 * (G.r + 1) ≤ L.U := by
    have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow (by omega) _
    have h2 : (G.r + 1) ^ n ≤ n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have h3 := h_main_hypothesis_4.count.2
    nlinarith
  have hrx : 100 * (((G.r : ℝ) + 1) * L.x) ≤ L.U * L.x := by
    have h1 : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
    nlinarith
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * (G.r + 1) ^ n = M := ⟨_, rfl⟩
  have h_power_ineq_5 : n ≤ M := by
    rw [← hM, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hMU : 100 * (n * M) ≤ L.U := by
    rw [← hM]
    linarith [h_main_hypothesis_4.count.2]
  have h_pow_succ : 30 * n * (c₀ + 1) * (G.r + 1) ^ n = 30 * M := by rw [← hM]; ring
  have h_off_diag_zero : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM]; ring
  have h_card_sum_3 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have h_bound_property : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have h_weight_eq_2 : ∀ I : Finset (Fin G.r), L.x ≤ adjusted_value L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (h_bound_property I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (h_bound_property I) hx0
    unfold adjusted_value
    nlinarith
  have h_det_norm_lower_bound : ∀ l : Finset (Fin G.r) ⊕ C,
      L.x ≤ Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) (fun _ : C => z) l := by
    rintro (I | b)
    exacts [h_weight_eq_2 I, hxz]
  have h_log_house_bound_8 : log_house (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) ≤ L.J := by
    have h1 := (h_intro_32 (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  rw [h_pow_succ]
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := (h_main_11 L hU (fun _ : C => z) (fun _ : Unit => ω) 0 0 0).1
      (trivial_index_bound ω house_one_le_one_house_function_and_theta_polynomials)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have h_j_lt_bound : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hY := ih (by omega)
    rw [show j * (30 * M) = 30 * (j * M) by ring] at hY
    rw [show (j + 1) * (30 * M) = 30 * (j * M) + 30 * M by ring]
    have hX := h_intro_var_14 L hU G c₀ h_main_hypothesis_4 (j + 1) hj
    rw [h_off_diag_zero] at hX
    have h_j_invariant : j * M + M ≤ n * M := by
      have := Nat.mul_le_mul_right M hj
      linarith [Nat.succ_mul j M]
    set E := (n : ℝ) ^ 5 * log_three_times_bound_plus_house A.F + degree_dependent_constant A.F + 2 * T with hE
    set h_residual_3 := L.J - z - degree_dependent_constant A.F - T - (4 * (G.r : ℝ) + 3) * L.x with h_residual_2
    have h_nonneg_product_25 : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := by positivity
    have power_le_bound : L.U ^ 15 * L.x ≤ h_residual_3 := by linarith
    have h_leq_two_l : h_residual_3 ≤ 2 * L.J := by linarith
    have h_coeff_degree_3 : H + z + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by linarith
    have h_eval_property := h_intro_assumption_3 L hU (adjusted_value L.J (G.ℓ + 4 * L.x)) (fun _ : C => z)
      (fun _ : Unit => subset_product_x G.s ∅) (fun _ : Unit => ω) (fun _ : Unit => ()) (fun _ : Unit => ())
      h_residual_3 (by simp only [Fintype.card_finset, Fintype.card_fin]; omega) (by
        intro N hN b
        obtain ⟨c, hc, hwt⟩ := G.lift ((N : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * ω b)
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : log_house ((N : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * ω b) ≤ h_residual_3 + degree_dependent_constant A.F := by
            have h1 := (h_intro_32 (N : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (ω b)).2.2.1
            have h2 := (h_intro_32 (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) 1).2.2.2.2.2.2.1 N h_residual_3 (by linarith [power_le_bound]) hN
            linarith [hω b]
          exact coeff_bound_via_house (hwt I) ((house_le_exp_log _).trans (Real.exp_le_exp.mpr hlh)) h_residual_2 h_coeff_degree_3
            (by linarith) (h_bound_property I)
        · have h1 : four_point_cayley_matrix (fun _ : Unit => subset_product_x G.s ∅) α c = (N : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * ω b := by
            rw [← hc]
            exact Finset.sum_congr rfl fun l _ => mul_comm _ _
          rw [h1]
          simp)
    have disjoint_not_mem := mul_le_mul_of_nonneg_right nonnegativity_bound j_squared_eq_neg_one
    have h_mul_le_mul_9 := mul_le_mul_of_nonneg_right hn1 j_squared_eq_neg_one
    have nonneg_linear_bound : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * log_three_times_bound_plus_house A.F + T) := by
      positivity
    have hDX : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * log_three_times_bound_plus_house A.F + T) ≤
        n * L.J + L.J / 4 := by
      push_cast
      linarith [mul_le_mul_of_nonneg_right h_j_lt_bound j_squared_eq_neg_one]
    have h_z_bounded : z + E ≤ L.J / 2 := by linarith
    have h_nonneg_jz : 0 ≤ (j : ℝ) * (z + E) := mul_nonneg (by positivity) (by linarith)
    have h_d_le_pow : (j : ℝ) * (z + E) ≤ n * (L.J / 2) :=
      mul_le_mul (by linarith) h_z_bounded (by linarith) (by linarith)
    have hDs : 4 * (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * log_three_times_bound_plus_house A.F + T) +
        (j : ℝ) * (z + E)) ≤ L.U * L.J := by
      linarith
    have hsum : L.adelic_transcendence_setup (Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
        (sum_elim_weight (fun _ : Unit => subset_product_x G.s ∅) fun _ : Unit => ω)
        (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
        (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * log_three_times_bound_plus_house A.F + T) + (j : ℝ) * (z + E))
        (12 * M + 30 * (j * M) + 2) := by
      refine ((h_main_11 L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨?_, h_det_norm_lower_bound, ?_, ?_, ?_⟩
      · rw [h_card_sum_3]
        omega
      · refine ((h_hypothesis_5 L.S (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j)
          (by rintro (_ | _) <;> simp <;> omega)).2.1).trans ?_
        have h1 : (∑ α, (Sum.elim (fun _ : Unit => j + 1) (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
          simp [Fintype.sum_sum_type]
          omega
        exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hc : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) ≤ 3 / 10 * L.U := by
          have h2 : ((10 * (12 * M + 30 * (j * M) + 1) : ℕ) : ℝ) ≤ ((3 * L.U : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 10 * (12 * M + 30 * (j * M) + 1) ≤ 3 * L.U)
          push_cast at h2 ⊢
          linarith
        have u_pos_at_places : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + 30 * (j * M) + 1 : ℕ) : ℝ) * L.lift_scale_factor ≤
            3 / 10 * ((L.S.lam : ℝ) ^ 2 * L.J) := by
          unfold auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor
          calc _ ≤ 3 / 10 * L.U * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ
          (add_nonneg nonneg_linear_bound h_nonneg_jz)
        have hk' := mul_le_mul_of_nonneg_left hDs (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have extension_defect := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hΛ
        unfold auxiliary_structure_sieve_bilinear_intersection_axioms.top
        linarith
      · omega
    have nonneg_ineq : 0 ≤ ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * log_three_times_bound_plus_house A.F + T) +
        (j : ℝ) * (z + E) := add_nonneg nonneg_linear_bound h_nonneg_jz
    have cl_plus_aj_bound := h_defect_term L hU (Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) fun _ : C => z)
      (sum_elim_weight (fun _ : Unit => subset_product_x G.s ∅) fun _ : Unit => ω)
      (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) (.inl ()) (.inr ()) h_residual_3
      (((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * log_three_times_bound_plus_house A.F + T) + (j : ℝ) * (z + E))
      (12 * M + 30 * (j * M) + 2) ⟨by rw [h_card_sum_3]; omega, h_det_norm_lower_bound,
      by rintro (_ | _) <;> simp <;> omega, by simp [Fintype.sum_sum_type]; omega,
      by rw [abs_of_nonneg nonneg_ineq]; exact hDs, by omega⟩ rfl h_eval_property power_le_bound h_leq_two_l hsum
    have hswap : (Sum.elim (fun _ : Unit => j + 1) fun _ : Unit => j) ∘
        Equiv.swap (Sum.inl ()) (Sum.inr ()) = Sum.elim (fun _ : Unit => j) fun _ => j + 1 := by
      funext β
      rcases β with ⟨⟩ | ⟨⟩ <;> simp
    rw [hswap] at cl_plus_aj_bound
    have h_deriv_bound_2 : ((j + 1 : ℕ) : ℝ) * L.J + ((n : ℝ) ^ 5 * log_three_times_bound_plus_house A.F + T) +
        (j : ℝ) * (z + E) - h_residual_3 - j * (L.J - 5 * L.x) =
        ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x := by
      rw [h_residual_2, hE]
      push_cast
      ring
    have h_nonneg_expr_2 : 0 ≤ ((j : ℝ) + 1) * (z + E) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) hx0)
    have diag_conjugator_low_eigenvalue := inductive_step_decreasing_k h_intro_32 h_intro_var_19 L hU G h_main_hypothesis_4.base.1 ω z _ _ j (by omega) h_det_norm_lower_bound hj
      (by omega) (by omega) (by linarith) hx0 (by linarith) (by rw [h_deriv_bound_2]; exact h_nonneg_expr_2)
      (by linarith) cl_plus_aj_bound j le_rfl
    have h_homogeneous := base_case_counting_property h_main_11 L hU G ω z _ _ j (by omega) h_det_norm_lower_bound hj (by omega) diag_conjugator_low_eigenvalue
    have hsub := ((h_main_11 L hU _ _ _ _ _).2 h_homogeneous).2.1
    refine ((h_main_11 L hU _ _ _ _ _).2 hsub).1 _ _ ?_ (by omega)
    have t_pow_bound_2 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
        have : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast hr
        linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    push_cast at h_deriv_bound_2 ⊢
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
