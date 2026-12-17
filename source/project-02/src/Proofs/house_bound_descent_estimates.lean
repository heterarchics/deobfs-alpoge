import Proofs.sieve_bilinear_axioms

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system

private theorem house_le_exp_weight {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    house (x : F) ≤ Real.exp (log_house x) := by
  unfold log_house
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem trivial_index_bound {A : masking_structure} {C : Type} (ω : C → A.computable_with_exp_bound) (h : ∃ b, ω b = 1)
    (P : A.pair_type_of_A_F) : matrix_nonsingularity_mod_p P (fun _ : Unit => ω) := by
  obtain ⟨b, hb⟩ := h
  unfold matrix_nonsingularity_mod_p base_change_fiber_data
  rw [linearIndependent_unique_iff]
  intro h0
  have h1 := congr_fun h0 b
  simp [hb] at h1

private theorem coeff_bound_via_house {a ℓ k r x z J H T Y f h : ℝ}
    (ha : a * Real.exp (ℓ * k) ≤ Real.exp T * h + Real.exp H) (hh : h ≤ Real.exp (Y + f))
    (hY : Y + z + f + T + (4 * r + 3) * x ≤ J) (h_coeff_degree_3 : H + z + (4 * r + 3) * x ≤ J) (hx : 1 ≤ x)
    (hk : k ≤ r) :
    a * Real.exp (z + 2 * x) ≤ Real.exp (J - (ℓ + 4 * x) * k) := by
  have e1 : Real.exp T * Real.exp (Y + f) * Real.exp (z + 2 * x) ≤
      Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have e2 : Real.exp H * Real.exp (z + 2 * x) ≤ Real.exp (J - (4 * r + 1) * x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have eval_one_neg_three_sum_twelve : 2 * Real.exp (J - (4 * r + 1) * x) ≤ Real.exp (J - 4 * x * k) := by
    have h2 : (2 : ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h3 : Real.exp (J - (4 * r + 1) * x) * Real.exp x ≤ Real.exp (J - 4 * x * k) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (J - (4 * r + 1) * x)]
  have eval_one_plus_three_sum_twelve : Real.exp (J - (ℓ + 4 * x) * k) = Real.exp (J - 4 * x * k) * Real.exp (-(ℓ * k)) := by
    rw [← Real.exp_add]
    ring_nf
  have eval_zero_neg_poly_eq_t_minus_three_sq : a * Real.exp (z + 2 * x) =
      a * Real.exp (ℓ * k) * Real.exp (z + 2 * x) * Real.exp (-(ℓ * k)) := by
    rw [mul_assoc a, mul_assoc a, mul_comm (Real.exp (ℓ * k)), mul_assoc, ← Real.exp_add]
    simp
  have hT := Real.exp_pos T
  have hz := Real.exp_pos (z + 2 * x)
  rw [eval_zero_neg_poly_eq_t_minus_three_sq, eval_one_plus_three_sum_twelve]
  gcongr
  calc a * Real.exp (ℓ * k) * Real.exp (z + 2 * x)
      ≤ (Real.exp T * h + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ (Real.exp T * Real.exp (Y + f) + Real.exp H) * Real.exp (z + 2 * x) := by gcongr
    _ ≤ Real.exp (J - 4 * x * k) := by nlinarith

private theorem card_subsets_bounded_by_j_le_pow (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact card_subsets_bounded_by_j_le_pow r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem small_finset_cardinality_bound (m r : ℕ) : Fintype.card (small_finset m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (small_finset m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := card_subsets_bounded_by_j_le_pow r m

section Flag
variable {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H T : ℝ}
  (Φ : adapted_matrix_structure s m ℓ H T)

private theorem sum_phi_cardinality_bound : ∑ I : high_rank_index_type Φ, complement_cardinality Φ I ≤ m * (r + 1) ^ m := by
  calc ∑ I : high_rank_index_type Φ, complement_cardinality Φ I ≤ ∑ _I : high_rank_index_type Φ, m :=
        Finset.sum_le_sum fun I _ => Nat.sub_le _ _
    _ = Fintype.card (high_rank_index_type Φ) * m := by simp
    _ ≤ (r + 1) ^ m * m :=
        Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (small_finset_cardinality_bound m r))
    _ = m * (r + 1) ^ m := mul_comm _ _

private theorem nonneg_main_estimates_and_descent_4 (z : Finset (Fin r) → ℝ) (hz : ∀ I, 0 ≤ z I) :
    0 ≤ weighted_index_sum Φ z :=
  Finset.sum_nonneg fun I _ => mul_nonneg (Nat.cast_nonneg _) (hz _)

private theorem upper_bound_main_estimates_and_descent (z : Finset (Fin r) → ℝ) {b : ℝ} (hb : 0 ≤ b) (hz : ∀ I, z I ≤ b) :
    weighted_index_sum Φ z ≤ ((m * (r + 1) ^ m : ℕ) : ℝ) * b := by
  calc weighted_index_sum Φ z ≤ ∑ I : high_rank_index_type Φ, (complement_cardinality Φ I : ℝ) * b :=
        Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hz _) (Nat.cast_nonneg _)
    _ = ((∑ I : high_rank_index_type Φ, complement_cardinality Φ I : ℕ) : ℝ) * b := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast sum_phi_cardinality_bound Φ) hb

private theorem empty_zero_main_estimates_and_descent (I : high_rank_index_type Φ) : filtered_sum_element Φ I ∅ = 0 := by
  unfold filtered_sum_element
  refine Finset.sum_eq_zero fun I' _ => ?_
  have h1 : ¬ I'.1 ⊆ ∅ := by
    intro h
    have h2 := I'.2.1
    rw [Finset.subset_empty.mp h] at h2
    simp at h2
  simp [subset_product_2, h1]

private theorem sum_decomposition_main_estimates_and_descent (I : high_rank_index_type Φ) (c : Finset (Fin r) → ℤ) :
    ∑ J, filtered_sum_element Φ I J * (c J : 𝓞 F) = matrix_coefficient_sum s Φ.g I.1 c := by
  unfold filtered_sum_element matrix_coefficient_sum
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J _ => ?_
  ring

private theorem swap_sum_elim_identity (j : ℕ) :
    (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (complement_cardinality Φ)) fun _ : Unit => j) ∘
      Equiv.swap (Sum.inl (Sum.inl ()) : (Unit ⊕ high_rank_index_type Φ) ⊕ Unit) (Sum.inr ()) =
      Sum.elim (Sum.elim (fun _ : Unit => j) (complement_cardinality Φ)) fun _ : Unit => j + 1 := by
  funext β
  rcases β with (⟨⟩ | I) | ⟨⟩
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Sum.elim_inl, Sum.elim_inr]
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    rfl
  · simp only [Function.comp_apply, Equiv.swap_apply_right, Sum.elim_inl, Sum.elim_inr]

end Flag

private theorem inductive_step_main_estimates_and_descent (h_intro_34 : height_log_max_one_inequalities) (h_intro_var_20 : decrease_order_preserves_lift) {A : masking_structure} {n : ℕ}
    (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n) (hU : L.lifting_hypotheses) {H T : ℝ} (G : flag_structure_algebraic_number_theory_minkowski_3 A.F n (L.U ^ 13) H T)
    (hbase : L.Base (3 * L.x)) {m : ℕ} (Φ : adapted_matrix_structure G.s m G.ℓ H T) {C : Type} [Fintype C]
    [DecidableEq C] (ω : C → A.computable_with_exp_bound) (z : C → ℝ) (D : ℝ) (c j : ℕ)
    (hcard : 2 ^ G.r + Fintype.card C + 2 ≤ L.N)
    (h_det_norm_lower_bound : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) z l)
    (add_order_eq_n : ∀ I, complement_cardinality Φ I ≤ n) (hj : j + 1 ≤ n)
    (hsum : j + ∑ I, complement_cardinality Φ I + (j + 1) + 2 * n ≤ L.U) (hc : c + 7 * j + 10 ≤ L.U)
    (left_kernel_of_one_minus_eps : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J) (hx : 0 ≤ L.x) (hundred_ux_bound : L.x ≤ (L.U : ℝ) ^ 15 * L.x)
    (hD : 0 ≤ D - j * (L.J - 5 * L.x)) (h_mul_le_12 : 4 * D ≤ L.U * L.J)
    (h0 : L.adelic_transcendence_setup (Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) z)
      (sum_elim_weight (Sum.elim (fun _ : Unit => subset_product_2 G.s ∅) (filtered_sum_element Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j) (complement_cardinality Φ)) fun _ : Unit => j + 1) D c) :
    ∀ k ≤ j, L.adelic_transcendence_setup (Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) z)
      (sum_elim_weight (Sum.elim (fun _ : Unit => subset_product_2 G.s ∅) (filtered_sum_element Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - k) (complement_cardinality Φ)) fun _ : Unit => j + 1)
      (D - k * (L.J - 5 * L.x)) (c + 7 * k) := by
  have h_log_house_bound_14 : log_house (1 : A.computable_with_exp_bound) ≤ L.J := by
    have h1 := (h_intro_34 (1 : A.computable_with_exp_bound) 1).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    simp only [Int.cast_one] at h1
    linarith
  have h_card_sum_4 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have h_pow_ineq : 0 ≤ L.J - 5 * L.x := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    simpa using h0
  | succ k h_omega_proof =>
    intro hk
    have h_k_le_d : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
    have disc_nonneg : 0 ≤ D - k * (L.J - 5 * L.x) := by
      have h1 := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ j by linarith) h_pow_ineq
      linarith
    have mul_ineq : D - k * (L.J - 5 * L.x) ≤ D := by
      have h1 : 0 ≤ (k : ℝ) * (L.J - 5 * L.x) := mul_nonneg (by positivity) h_pow_ineq
      linarith
    have h := h_intro_var_20 L hU hbase (Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) z)
      (sum_elim_weight (Sum.elim (fun _ : Unit => subset_product_2 G.s ∅) (filtered_sum_element Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - k) (complement_cardinality Φ)) fun _ : Unit => j + 1)
      (.inl (.inl ())) 1 (L.J - 5 * L.x) (D - k * (L.J - 5 * L.x)) (c + 7 * k)
      ⟨by rw [h_card_sum_4]; omega, h_det_norm_lower_bound, by
        rintro ((⟨⟩ | I) | ⟨⟩)
        · simp only [Sum.elim_inl]
          omega
        · simp only [Sum.elim_inl, Sum.elim_inr]
          exact add_order_eq_n I
        · simp only [Sum.elim_inr]
          omega,
        by simp [Fintype.sum_sum_type]; omega, by rw [abs_of_nonneg disc_nonneg]; linarith, by omega⟩
      (by rw [h_card_sum_4]; omega) (by simp [Fintype.sum_sum_type]; omega) (by simp; omega)
      one_ne_zero h_log_house_bound_14 (by linarith) (by linarith) (fun N hN => ⟨Pi.single (.inl ∅) N,
        fun l => ?_, fun β => ?_⟩) (h_omega_proof (by omega))
    · have h_update_col : Function.update
          (Sum.elim (Sum.elim (fun _ : Unit => j - k) (complement_cardinality Φ)) fun _ : Unit => j + 1)
          (.inl (.inl ()))
          ((Sum.elim (Sum.elim (fun _ : Unit => j - k) (complement_cardinality Φ)) fun _ : Unit => j + 1)
            (.inl (.inl ())) - 1) =
          Sum.elim (Sum.elim (fun _ : Unit => j - (k + 1)) (complement_cardinality Φ)) fun _ : Unit => j + 1
              := by
        funext β
        rcases β with (⟨⟩ | I) | ⟨⟩
        · simp [Function.update] <;> omega
        · simp [Function.update]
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
    · rcases β with (⟨⟩ | I) | ⟨⟩
      · simp [submodule_2, sum_elim_weight, Pi.single_apply, subset_product_2]
      · simp [submodule_2, sum_elim_weight, Pi.single_apply, empty_zero_main_estimates_and_descent]
      · simp [submodule_2, sum_elim_weight, Pi.single_apply]

private theorem base_case_simplification (h_main_14 : lift_closure_properties) {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n)
    (hU : L.lifting_hypotheses) {H T : ℝ} (G : flag_structure_algebraic_number_theory_minkowski_3 A.F n (L.U ^ 13) H T) {m : ℕ}
    (Φ : adapted_matrix_structure G.s m G.ℓ H T) {C : Type} [Fintype C] [DecidableEq C] (ω : C → A.computable_with_exp_bound) (z : C → ℝ)
    (D : ℝ) (c j : ℕ)
    (h0 : L.adelic_transcendence_setup (Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) z)
      (sum_elim_weight (Sum.elim (fun _ : Unit => subset_product_2 G.s ∅) (filtered_sum_element Φ)) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j - j) (complement_cardinality Φ)) fun _ : Unit => j + 1) D c) :
    L.adelic_transcendence_setup (Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) z) (sum_elim_weight (filtered_sum_element Φ) fun _ : Unit => ω)
      (Sum.elim (complement_cardinality Φ) fun _ : Unit => j + 1) D c := by
  have h := ((h_main_14 L hU _ _ _ _ _).2 h0).2.2.2.1 (τ := high_rank_index_type Φ ⊕ Unit)
    (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) ?_ ?_
  · convert h using 1
    · funext β l
      rcases β with I | ⟨⟩ <;> rcases l with J | b <;> rfl
    · funext β
      rcases β with I | ⟨⟩ <;> rfl
  · intro a b hab
    rcases a with I | ⟨⟩ <;> rcases b with I' | ⟨⟩ <;> simp_all
  · rintro ((⟨⟩ | I) | ⟨⟩) h
    · simp
    · exact absurd ⟨Sum.inl I, rfl⟩ h
    · exact absurd ⟨Sum.inr (), rfl⟩ h

private theorem linear_bound_4a_minus_b {a b c : ℝ} (h1 : a ≤ c / 25) (h2 : 0 ≤ b) (h3 : 0 ≤ c) :
    4 * (a - b) ≤ c := by
  linarith

private theorem abs_bound_4a_leq_c {a c : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ c / 25) (h3 : 0 ≤ c) : 4 * |a| ≤ c :=
    by
  rw [abs_of_nonneg h0]
  linarith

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

set_option maxHeartbeats 1000000 in
theorem main_implication_result_2 : prop_implication_b_main_estimates_and_descent := by
  intro h_intro_53 h_intro_34 h_hypothesis_7 h_intro_assumption_7 h_defect_term_2 h_intro_var_20 h_intro_var_16 h_main_hypothesis_10 h_main_14 A n L hU H T G c₀ h_main_hypothesis_5 C _ _
    ω z z₀ house_one_le_one_house_function_and_theta_polynomials hω hxz hcard hzJ
  obtain ⟨lower_bound_u, hn1, nonnegativity_bound_2, hUx, hJx, h_hundred_le_pow⟩ := lattice_parameter_bounds L hU
  have hx0 : 0 ≤ L.x := by linarith
  have hx1 : 1 ≤ L.x := by linarith
  have term_mrwdbv : 0 ≤ (L.U : ℝ) ^ 15 * L.x := mul_nonneg (by positivity) hx0
  have hundred_ux_bound : L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L.U by linarith) hx0
    linarith
  have j_squared_eq_neg_one : 0 ≤ L.J := by linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := hU.lam.2.2
  have h_finite_size : 4 * H ≤ L.J := h_main_hypothesis_5.size.1
  have valuation_subring_integral_2 : 0 ≤ T := h_main_hypothesis_5.size.2.1
  have cast_expansion_eq : 8 * T ≤ L.J := h_main_hypothesis_5.size.2.2
  have quadratic_form_real_part_nonnegativity : 0 < n := hU.U_at_least_100.2.1
  have log_house_nonneg_3 : ∀ b, 0 ≤ log_house (ω b) := fun b => (h_intro_34 (ω b) 1).1.trans (h_intro_34 (ω b) 1).2.1
  obtain ⟨b₀, hb₀⟩ := house_one_le_one_house_function_and_theta_polynomials
  have hz₀ : L.x ≤ z₀ := by linarith [(hxz b₀).1, (hxz b₀).2, log_house_nonneg_3 b₀]
  obtain ⟨P, hP⟩ : ∃ P, (G.r + 1) ^ n = P := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, n * (c₀ + 1) * P = M := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ Nat.one_le_pow _ _ (by omega)
  have np_le_m : n * P ≤ M := by
    rw [← hM, mul_right_comm]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h_n_le_product : n ≤ n * P := Nat.le_mul_of_pos_right n hP1
  have h_le_mul_p : P ≤ n * P := Nat.le_mul_of_pos_left P quadratic_form_real_part_nonnegativity
  have m_le_n_times_m : M ≤ n * M := Nat.le_mul_of_pos_left M quadratic_form_real_part_nonnegativity
  have hMU : 100 * (n * M) ≤ L.U := by
    calc 100 * (n * M) = 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := by rw [← hM, ← hP]; ring
      _ ≤ L.U := h_main_hypothesis_5.count.2
  have h_aeval_in_p_2 : G.r + 1 ≤ P := by
    rw [← hP]
    exact Nat.le_self_pow (by omega) _
  have h_pow_split_2 : 35 * n * (c₀ + 1) * (G.r + 1) ^ n = 35 * M := by rw [← hM, ← hP]; ring
  have h_off_diag_zero_2 : 12 * n * (c₀ + 1) * (G.r + 1) ^ n = 12 * M := by rw [← hM, ← hP]; ring
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : 10 * n * (G.r + 1) ^ n = 10 * (n * P) := by rw [← hP]; ring
  have h_k_pos_2 : 40 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n = 40 * (n * M) := by rw [← hM, ← hP]; ring
  have h_scaled_bound_14 : 100 * ((n * P : ℕ) : ℝ) ≤ L.U := by exact_mod_cast (by omega : 100 * (n * P) ≤ L.U)
  have h_n_le_np : (n : ℝ) ≤ ((n * P : ℕ) : ℝ) := by exact_mod_cast h_n_le_product
  have hrx : (4 * (G.r : ℝ) + 3) * L.x ≤ (L.U : ℝ) ^ 15 * L.x := by
    have h1 : 4 * (G.r : ℝ) + 3 ≤ L.U := by exact_mod_cast (by omega : 4 * G.r + 3 ≤ L.U)
    have h2 := mul_le_mul_of_nonneg_right h1 hx0
    linarith
  have h_nonneg_product_15 : 0 ≤ (4 * (G.r : ℝ) + 3) * L.x := mul_nonneg (by positivity) hx0
  have h_bound_scaled : 100 * ((G.r : ℝ) + 1) ≤ L.U := by exact_mod_cast (by omega : 100 * (G.r + 1) ≤ L.U)
  have h_card_sum_4 : Fintype.card (Finset (Fin G.r) ⊕ C) = 2 ^ G.r + Fintype.card C := by
    simp [Fintype.card_sum, Fintype.card_finset]
  have hℓ : 0 ≤ G.ℓ ∧ G.ℓ * G.r ≤ H := G.weight
  have h_bound_property : ∀ I : Finset (Fin G.r), (I.card : ℝ) ≤ G.r := fun I => by
    exact_mod_cast (by simpa using Finset.card_le_univ I)
  have h_weight_eq_2 : ∀ I : Finset (Fin G.r), L.x ≤ adjusted_value L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have a1 := mul_le_mul_of_nonneg_left (h_bound_property I) hℓ.1
    have a2 := mul_le_mul_of_nonneg_left (h_bound_property I) hx0
    unfold adjusted_value
    nlinarith
  have submodule_pi_bound : ∀ I : Finset (Fin G.r), adjusted_value L.J (G.ℓ + 4 * L.x) I ≤ L.J := by
    intro I
    have a1 : 0 ≤ (G.ℓ + 4 * L.x) * I.card := mul_nonneg (by linarith) (by positivity)
    unfold adjusted_value
    linarith
  have h_det_norm_lower_bound : ∀ l : Finset (Fin G.r) ⊕ C, L.x ≤ Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) z l := by
    rintro (I | b)
    exacts [h_weight_eq_2 I, (hxz b).1]
  have yz_snd_ne_zero : ∀ b, (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) + z b + log_house (ω b) + T + (4 * (G.r : ℝ)
      + 3) * L.x ≤ L.J := by
    intro b
    linarith [(hxz b).2]
  have h_coeff_degree_3 : ∀ b, H + z b + (4 * (G.r : ℝ) + 3) * L.x ≤ L.J := by
    intro b
    linarith [(hxz b).2, log_house_nonneg_3 b]
  have power_le_bound : (L.U : ℝ) ^ 15 * L.x ≤ (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) := by linarith
  have h_leq_two_l : (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) ≤ 2 * L.J := by linarith
  rw [h_pow_split_2]
  intro j
  induction j with
  | zero =>
    intro _
    have h0 := (h_main_14 L hU z (fun _ : Unit => ω) 0 0 0).1 (trivial_index_bound ω ⟨b₀, hb₀⟩)
    simp only [Nat.cast_zero, zero_mul]
    exact h0
  | succ j ih =>
    intro hj
    have hj' : j < n := hj
    have h_j_lt_bound : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have hY := ih (by omega)
    have hX := h_intro_var_16 L hU G c₀ h_main_hypothesis_5 j hj'
    rw [h_off_diag_zero_2] at hX
    have h_mul_bound_4 : j * (35 * M) + 35 * M ≤ 35 * (n * M) := by
      calc j * (35 * M) + 35 * M = (j + 1) * (35 * M) := by ring
        _ ≤ n * (35 * M) := Nat.mul_le_mul_right _ hj
        _ = 35 * (n * M) := by ring
    have h_formally_rational_3 : ∑ I : high_rank_index_type (G.flag j hj'), complement_cardinality (G.flag j hj') I ≤ n * P := by
      refine (sum_phi_cardinality_bound (G.flag j hj')).trans ?_
      rw [← hP]
      exact Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) hj)
    have h_complement_bound : ∀ I, complement_cardinality (G.flag j hj') I ≤ n := fun I => (Nat.sub_le _ _).trans hj
    have h_weighted_sum_nonneg : 0 ≤ weighted_index_sum (G.flag j hj') (adjusted_value L.J (G.ℓ + 4 * L.x)) := nonneg_main_estimates_and_descent_4
        _ _ fun I => hx0.trans (h_weight_eq_2 I)
    have h_weighted_sum_2 : weighted_index_sum (G.flag j hj') (adjusted_value L.J (G.ℓ + 4 * L.x)) ≤ ((n * P : ℕ) : ℝ) * L.J
        := by
      refine (upper_bound_main_estimates_and_descent _ _ j_squared_eq_neg_one submodule_pi_bound).trans (mul_le_mul_of_nonneg_right ?_ j_squared_eq_neg_one)
      rw [← hP]
      exact_mod_cast Nat.mul_le_mul hj (Nat.pow_le_pow_right (by omega) hj)
    have weighted_index_nonneg : 0 ≤ (((j : ℝ) + 1) * L.J + weighted_index_sum (G.flag j hj') (adjusted_value L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T)) :=
      add_nonneg (add_nonneg (mul_nonneg (by linarith) j_squared_eq_neg_one) h_weighted_sum_nonneg) (mul_nonneg hj0 (by linarith))
    have local_cont_diff_congruence_2 : (((j : ℝ) + 1) * L.J + weighted_index_sum (G.flag j hj') (adjusted_value L.J (G.ℓ + 4 * L.x)) + (j
        : ℝ) * (z₀ + T)) ≤ L.U * L.J / 25 := by
      have a1 := mul_le_mul_of_nonneg_right h_j_lt_bound j_squared_eq_neg_one
      have a2 : (j : ℝ) * (z₀ + T) ≤ n * L.J := by
        have h1 := mul_le_mul_of_nonneg_left (show z₀ + T ≤ L.J by linarith) hj0
        have h2 := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by linarith) j_squared_eq_neg_one
        linarith
      have a3 := mul_le_mul_of_nonneg_right h_n_le_np j_squared_eq_neg_one
      have a_le_t_minus_invR_times_J_with_Q := mul_le_mul_of_nonneg_right h_scaled_bound_14 j_squared_eq_neg_one
      linarith
    have hsum : L.adelic_transcendence_setup (Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) z) (sum_elim_weight (Sum.elim (fun _ :
        Unit => subset_product_2 G.s ∅) (filtered_sum_element (G.flag j hj'))) fun _ : Unit => ω)
        (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (complement_cardinality (G.flag j hj'))) fun _ : Unit => j)
        (((j : ℝ) + 1) * L.J + weighted_index_sum (G.flag j hj') (adjusted_value L.J (G.ℓ + 4 * L.x)) + (j : ℝ) *
            (z₀ + T)) (12 * M + j * (35 * M) + 2) := by
      refine ((h_main_14 L hU _ _ _ _ _).2 hX).2.2.2.2.2 _ _ _ _ _ ?_ hY
      refine ⟨by rw [h_card_sum_4]; omega, h_det_norm_lower_bound, ?_, ?_, by omega⟩
      · refine ((h_hypothesis_7 L.S (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (complement_cardinality (G.flag j hj')))
          fun _ : Unit => j) ?_).2.1).trans ?_
        · rintro ((⟨⟩ | I) | ⟨⟩)
          · simp only [Sum.elim_inl]
            omega
          · simp only [Sum.elim_inl, Sum.elim_inr]
            exact h_complement_bound I
          · simp only [Sum.elim_inr]
            omega
        · have h1 : (∑ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (complement_cardinality (G.flag j hj')))
              (fun _ : Unit => j) α) : ℕ) ≤ L.U := by
            simp [Fintype.sum_sum_type]
            omega
          exact_mod_cast h1
      · have hΛ : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by positivity
        have hcR : ((12 * M + j * (35 * M) + 1 : ℕ) : ℝ) ≤ L.U := by
          exact_mod_cast (by omega : 12 * M + j * (35 * M) + 1 ≤ L.U)
        have u_pos_at_places : (0 : ℝ) < L.U := by linarith
        have hl : ((12 * M + j * (35 * M) + 1 : ℕ) : ℝ) * L.lift_scale_factor ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
          unfold auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor
          calc _ ≤ (L.U : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U) :=
                mul_le_mul_of_nonneg_right hcR (div_nonneg hΛ u_pos_at_places.le)
            _ = _ := by field_simp
        have hk := mul_le_mul_of_nonneg_right hκ weighted_index_nonneg
        have hk' := mul_le_mul_of_nonneg_left local_cont_diff_congruence_2 (show 0 ≤ (L.S.lam : ℝ) ^ 2 by positivity)
        have extension_defect := mul_le_mul_of_nonneg_right lower_bound_u hΛ
        unfold auxiliary_structure_sieve_bilinear_intersection_axioms.top
        linarith
    have h_sym : ((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ n * L.J := by
      have a1 := mul_le_mul h_j_lt_bound (show z₀ + T ≤ L.J / 2 by linarith) (by linarith) (by linarith)
      have a2 : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ L.J / 2 := by
        have h1 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by
          have : 100 * ((G.r : ℝ) + 1) ≤ L.U := h_bound_scaled
          linarith
        have := mul_le_mul_of_nonneg_right h1 hx0
        linarith
      have a3 := mul_le_mul_of_nonneg_right hn1 j_squared_eq_neg_one
      linarith
    have h_omega_ineq : 12 * M + j * (35 * M) + 2 + 1 + 7 * j ≤ 40 * (n * M) := by omega
    have h_linear_bound : 12 * M + j * (35 * M) + 2 + 1 + 7 * j + 10 * (n * P) + 1 ≤
        j * (35 * M) + 35 * M := by omega
    have h_proximity_bound : (((j : ℝ) + 1) * L.J + weighted_index_sum (G.flag j hj') (adjusted_value L.J (G.ℓ + 4 * L.x)) + (j
        : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) - j * (L.J - 5 * L.x) =
        weighted_index_sum (G.flag j hj') (adjusted_value L.J (G.ℓ + 4 * L.x)) + (((j : ℝ) + 1) * (z₀ + T) + (4 *
            (G.r : ℝ) + 3 + 5 * j) * L.x) := by ring
    have h_e_eq_zero : 0 ≤ ((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x :=
      add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by positivity) hx0)
    have hs1 : j + ∑ I, complement_cardinality (G.flag j hj') I + (j + 1) + 2 * n ≤ L.U := by omega
    have pfaffian_as_determinant_of_submatrix : 12 * M + j * (35 * M) + 2 + 1 + 7 * j + 10 ≤ L.U := by omega
    have lattice_approx_bound : 6 * ((L.U : ℝ) ^ 15 * L.x) ≤ L.J := by linarith
    have h_log_disc_nonneg_2 : 0 ≤ (((j : ℝ) + 1) * L.J + weighted_index_sum (G.flag j hj') (adjusted_value L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) - j * (L.J - 5 * L.x)
        := by
      rw [h_proximity_bound]
      exact add_nonneg h_weighted_sum_nonneg h_e_eq_zero
    have h_weighted_index_bound : 4 * ((((j : ℝ) + 1) * L.J + weighted_index_sum (G.flag j hj') (adjusted_value L.J (G.ℓ + 4 *
        L.x)) + (j : ℝ) * (z₀ + T)) - (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x)) ≤ L.U * L.J :=
      linear_bound_4a_minus_b local_cont_diff_congruence_2 (term_mrwdbv.trans power_le_bound) (mul_nonneg (by positivity) j_squared_eq_neg_one)
    have hR1 : Fintype.card (Finset (Fin G.r) ⊕ C) + 1 ≤ L.N := by rw [h_card_sum_4]; omega
    have valuation_compat_expansion : ∑ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (complement_cardinality (G.flag j hj')))
        (fun _ : Unit => j) α) + n ≤ L.U := by
      simp [Fintype.sum_sum_type]
      omega
    have r_ge_four : 4 * |(((j : ℝ) + 1) * L.J + weighted_index_sum (G.flag j hj') (adjusted_value L.J (G.ℓ + 4 * L.x))
        + (j : ℝ) * (z₀ + T))| ≤ L.U * L.J :=
      abs_bound_4a_leq_c weighted_index_nonneg local_cont_diff_congruence_2 (mul_nonneg (by positivity) j_squared_eq_neg_one)
    have prop_preserved_equiv : 12 * M + j * (35 * M) + 2 - 5 + 10 ≤ L.U := by omega
    have h_val_zero : ∀ α, (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (complement_cardinality (G.flag j hj')))
        (fun _ : Unit => j) α) ≤ n := by
      rintro ((⟨⟩ | I) | ⟨⟩)
      · simp only [Sum.elim_inl]
        omega
      · simp only [Sum.elim_inl, Sum.elim_inr]
        exact h_complement_bound I
      · simp only [Sum.elim_inr]
        omega
    have h_card_bound_7 : Fintype.card (Finset (Fin G.r)) + Fintype.card C ≤ L.N := by
      simp only [Fintype.card_finset, Fintype.card_fin]
      omega
    have h_eval_property := h_intro_assumption_7 L hU (adjusted_value L.J (G.ℓ + 4 * L.x)) z (Sum.elim (fun _ : Unit => subset_product_2 G.s
        ∅) (filtered_sum_element (G.flag j hj')))
      (fun _ : Unit => ω) (fun _ : Unit => (Sum.inl () : Unit ⊕ high_rank_index_type (G.flag j hj'))) (fun _ :
          Unit => ())
      (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) h_card_bound_7 (by
        intro N hN b
        have hfl : approximation_by_surjective_eval (j + 1) ((N : A.computable_with_exp_bound) * ω b) :=
          (h_intro_53 A.computable_with_exp_bound n).2.2 (j + 1) _ hj ((h_intro_53 A.computable_with_exp_bound n).2.1 _ _ ((h_intro_53 A.computable_with_exp_bound n).1 N) (hω b)).2.2
        obtain ⟨c, complex_sign_to_zmod2, bound_monotone_exponent, hwt⟩ := (G.flag j hj').flat _ hfl
        refine ⟨c, fun I => ?_, fun α => ?_⟩
        · have hlh : log_house ((N : A.computable_with_exp_bound) * ω b) ≤ (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) + log_house (ω b)
            := by
            have h1 := (h_intro_34 (N : A.computable_with_exp_bound) (ω b)).2.2.1
            have h2 := (h_intro_34 (1 : A.computable_with_exp_bound) 1).2.2.2.2.2.2.1 N _ (term_mrwdbv.trans power_le_bound) hN
            exact h1.trans (add_le_add h2 le_rfl)
          exact coeff_bound_via_house (hwt I) ((house_le_exp_weight _).trans (Real.exp_le_exp.mpr hlh)) (yz_snd_ne_zero b)
            (h_coeff_degree_3 b) hx1 (h_bound_property I)
        · rcases α with ⟨⟩ | I
          · have h1 : submodule_2 (Sum.elim (fun _ : Unit => subset_product_2 G.s ∅) (filtered_sum_element (G.flag j hj')))
              (.inl ()) c =
                (N : A.computable_with_exp_bound) * ω b := by
              rw [← complex_sign_to_zmod2]
              exact Finset.sum_congr rfl fun l _ => mul_comm _ _
            rw [h1]
            simp
          · have h1 : submodule_2 (Sum.elim (fun _ : Unit => subset_product_2 G.s ∅) (filtered_sum_element (G.flag j hj')))
              (.inr I) c = 0 := by
              rw [← bound_monotone_exponent I.1 I.2]
              exact sum_decomposition_main_estimates_and_descent _ I c
            rw [h1]
            simp)
    have equiv_left_ne_zero : (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (complement_cardinality (G.flag j hj'))) fun _ :
        Unit => j) (Sum.inr ()) + 1 = (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (complement_cardinality
        (G.flag j hj'))) fun _ : Unit => j) (Sum.inl (Sum.inl ())) := rfl
    have h_row_op_closed : L.row_op_closed_property (Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) z) (sum_elim_weight (Sum.elim (fun _ :
        Unit => subset_product_2 G.s ∅) (filtered_sum_element (G.flag j hj'))) fun _ : Unit => ω)
        (fun _ : Unit => (Sum.inl (Sum.inl ()) : (Unit ⊕ high_rank_index_type (G.flag j hj')) ⊕ Unit))
        (fun _ : Unit => (Sum.inr () : (Unit ⊕ high_rank_index_type (G.flag j hj')) ⊕ Unit))
        (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) := h_eval_property
    have cl_plus_aj_bound := h_defect_term_2 L hU (Sum.elim (adjusted_value L.J (G.ℓ + 4 * L.x)) z) (sum_elim_weight (Sum.elim (fun _
        : Unit => subset_product_2 G.s ∅) (filtered_sum_element (G.flag j hj'))) fun _ : Unit => ω)
      (Sum.elim (Sum.elim (fun _ : Unit => j + 1) (complement_cardinality (G.flag j hj'))) fun _ : Unit => j)
      (.inl (.inl ())) (.inr ()) (L.J - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x) (((j : ℝ) + 1) * L.J +
          weighted_index_sum (G.flag j hj') (adjusted_value L.J (G.ℓ + 4 * L.x)) + (j : ℝ) * (z₀ + T)) (12 * M +
          j * (35 * M) + 2)
      ⟨hR1, h_det_norm_lower_bound, h_val_zero, valuation_compat_expansion, r_ge_four, prop_preserved_equiv⟩
      equiv_left_ne_zero h_row_op_closed power_le_bound h_leq_two_l hsum
    rw [swap_sum_elim_identity (G.flag j hj') j] at cl_plus_aj_bound
    have ideal_restriction_norm_bound := inductive_step_main_estimates_and_descent h_intro_34 h_intro_var_20 L hU G h_main_hypothesis_5.base.1 (G.flag j hj') ω z ((((j : ℝ) + 1) *
        L.J + weighted_index_sum (G.flag j hj') (adjusted_value L.J (G.ℓ + 4 * L.x)) + (j : ℝ) * (z₀ + T)) - (L.J
        - z₀ - T - (4 * (G.r : ℝ) + 3) * L.x)) ((12 * M + j * (35 * M) + 2) + 1) j
      hcard h_det_norm_lower_bound h_complement_bound hj hs1 pfaffian_as_determinant_of_submatrix lattice_approx_bound hx0 hundred_ux_bound h_log_disc_nonneg_2 h_weighted_index_bound cl_plus_aj_bound j le_rfl
    have h_annulus_bound := base_case_simplification h_main_14 L hU G (G.flag j hj') ω z _ _ j ideal_restriction_norm_bound
    have h_bilinear_bound_4 := h_main_hypothesis_10 L hU G c₀ h_main_hypothesis_5 j hj' ω z (j + 1) (12 * M + j * (35 * M) + 2 + 1 + 7 * j)
      (((j : ℝ) + 1) * (z₀ + T) + (4 * (G.r : ℝ) + 3 + 5 * j) * L.x) hcard (fun b => (hxz b).1) hj
      (by rw [abs_of_nonneg h_e_eq_zero]; exact h_sym) (by rw [h_k_pos_2]; exact h_omega_ineq) (by
        convert h_annulus_bound using 2
        rw [h_proximity_bound]
        ring)
    clear h_annulus_bound ideal_restriction_norm_bound cl_plus_aj_bound hsum h_eval_property h_row_op_closed hX hY
    rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant] at h_bilinear_bound_4
    have t_pow_bound : (4 * (G.r : ℝ) + 3 + 5 * j) * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by
      have h1 : (L.U : ℝ) ≤ (L.U : ℝ) ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
      have h2 : 4 * (G.r : ℝ) + 3 + 5 * j ≤ L.U := by linarith
      exact mul_le_mul_of_nonneg_right (h2.trans h1) hx0
    have hsub := ((h_main_14 L hU _ _ _ _ _).2 h_bilinear_bound_4).2.1
    refine ((h_main_14 L hU _ _ _ _ _).2 hsub).1 _ _ ?_ ?_
    · push_cast
      linarith
    · rw [show (j + 1) * (35 * M) = j * (35 * M) + 35 * M by ring]
      exact h_linear_bound

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
