import Proofs.sieve_bilinear_implication
import Proofs.q_power_monotonicity

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant NumberField

variable {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}

private theorem kappa_one_bound (hN : L.large_parameters_hypotheses) : 0 ≤ L.κ₁ ∧ L.κ₁ ≤ (L.S.lam : ℝ) ^ 2 / 2 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.U_at_least_100.1
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hk := hN.lam.2.2
  have h1 : (L.S.lam : ℝ) ^ 2 / L.U ≤ (L.S.lam : ℝ) ^ 2 / 100 :=
    div_le_div_of_nonneg_left hl (by norm_num) hU
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.κ₁
  exact ⟨add_nonneg L.S.kappa_nonneg (by positivity), by linarith⟩

private theorem h_and_kappa_bounds (hN : L.large_parameters_hypotheses) :
    0 ≤ L.h ∧ n * L.κ₁ * (3 * L.x + 1) ≤ L.h ∧ 2 * (n * L.κ₁ * (2 * L.J) + L.h) ≤ L.top := by
  obtain ⟨transition_matrix_existence, from_membership⟩ := kappa_one_bound hN
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.U_at_least_100.1
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.U_at_least_100.2.2
  have hx : (L.U : ℝ) ≤ L.x := hN.size.2.2.2
  have hH : 1 ≤ L.H := hN.size.2.2.1
  have extension_defect : (1 : ℝ) ≤ L.U := by linarith
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have h_cubic : (0 : ℝ) < (L.U : ℝ) ^ 3 := by positivity
  have hxJ : (L.U : ℝ) ^ 4 * L.x ≤ L.J :=
    calc (L.U : ℝ) ^ 4 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
          mul_le_mul (pow_le_pow_right₀ extension_defect (by norm_num)) (by linarith) (by linarith)
            (by positivity)
      _ ≤ L.J := hN.size.1
  have left_kernel_of_one_minus_eps : 0 ≤ L.J := le_trans (mul_nonneg (by positivity) (by linarith)) hxJ
  have hx0 : 0 ≤ L.x := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ L.h := by
    unfold auxiliary_structure_sieve_bilinear_intersection_axioms.h
    exact div_nonneg (mul_nonneg hl left_kernel_of_one_minus_eps) (by positivity)
  refine ⟨height_bound_with_discriminant_height_and_lattice_definitions, ?_, ?_⟩
  · unfold auxiliary_structure_sieve_bilinear_intersection_axioms.h
    rw [le_div_iff₀ h_cubic]
    calc n * L.κ₁ * (3 * L.x + 1) * (L.U : ℝ) ^ 3
        ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (4 * L.x) * (L.U : ℝ) ^ 3 := by
          gcongr <;> linarith
      _ = (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) / 5 := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) :=
          div_le_self (mul_nonneg hl (mul_nonneg (by positivity) hx0)) (by norm_num)
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_left hxJ hl
  · have norm_le_one_2 : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      unfold auxiliary_structure_sieve_bilinear_intersection_axioms.h
      exact div_le_self (by positivity) (one_le_pow₀ extension_defect)
    have h2 : n * L.κ₁ * (2 * L.J) ≤ L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 :=
      calc n * L.κ₁ * (2 * L.J) ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (2 * L.J) := by
            gcongr
            linarith
        _ = L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 := by ring
    have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * (4 / 5 * L.U - 2) :=
      mul_nonneg (mul_nonneg hl left_kernel_of_one_minus_eps) (by linarith)
    unfold auxiliary_structure_sieve_bilinear_intersection_axioms.top
    nlinarith

private theorem exp_half_bounds {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z ∧ Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z) ≤ z / 2 ∧
      z / 2 ≤ Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z) + 1 ∧ 0 ≤ Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z) ∧
      (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z : ℝ) ≤ Real.exp (z / 2) := by
  have hy : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hu : 1 ≤ auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z := Nat.le_floor (by simpa using hy)
  have hu' : (1 : ℝ) ≤ auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z := by exact_mod_cast hu
  have hle : (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z : ℝ) ≤ Real.exp (z / 2) := Nat.floor_le (Real.exp_pos _).le
  have hlt : Real.exp (z / 2) < auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z + 1 := Nat.lt_floor_add_one _
  refine ⟨hu, ?_, ?_, Real.log_nonneg hu', hle⟩
  · calc Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z) ≤ Real.log (Real.exp (z / 2)) :=
          Real.log_le_log (by linarith) hle
      _ = z / 2 := Real.log_exp _
  · have h2 : Real.exp (z / 2) ≤ 2 * auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z := by linarith
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity)] at h3
    linarith [Real.log_two_lt_d9]

private theorem lift_trivially_holds (P : A.pair_type_of_A_F) : polynomial_vanishes_on_weight_matrix P (fun _ _ : Unit => (1 : A.computable_with_exp_bound)) := by
  unfold polynomial_vanishes_on_weight_matrix matrix_submodule_retraction
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem main_bound_with_card_constraint (hN : L.large_parameters_hypotheses) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ]
    (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (h_det_norm_lower_bound : ∀ α, L.x ≤ z α) (ha : ∀ q, a q ≤ 1) (hσ : Fintype.card σ ≤ 2) (hD : 2 * D ≤ L.top)
    (hc : c ≤ L.U) : L.valid_encoding_structure_conditional_midpoint_protocol z a D c := by
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.U_at_least_100.2.2
  have hσ' : (Fintype.card σ : ℝ) ≤ 2 := by exact_mod_cast hσ
  refine ⟨hcard, h_det_norm_lower_bound, ?_, hD, hc⟩
  calc ∑ q, (a q : ℝ) ≤ ∑ _q : σ × Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun q _ => by exact_mod_cast ha q
    _ = Fintype.card σ * n := by simp [Fintype.card_prod]
    _ ≤ 2 * n := by gcongr
    _ ≤ L.U := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem le_one_main_estimates_and_descent {j : Fin n} (q : Bool × Fin n) : indicator_pair_function j q ≤ 1 := by
  unfold indicator_pair_function
  split_ifs <;> simp

private theorem weighted_sum_bounds_2 {κ x z l h N top J j : ℝ} (hk : 0 ≤ κ) (hj : 0 ≤ j) (h_power_eq_2 : j + 1 ≤ N)
    (hx : 0 ≤ x) (hl₁ : l ≤ z / 2) (hl₂ : z / 2 ≤ l + 1) (hz : 0 ≤ z) (hzJ : z ≤ 2 * J)
    (hh : N * κ * (3 * x + 1) ≤ h) (htop : 2 * (N * κ * (2 * J) + h) ≤ top) :
    (j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l ≤ (j + 1) * κ * z + h ∧
      2 * ((j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l) ≤ top := by
  have ht : -j ≤ (1 - j) * (z / 2 - l) := by
    nlinarith [mul_nonneg hj (show 0 ≤ 1 - (z / 2 - l) by linarith)]
  have h4 : κ * ((j + 1) * (3 * x + 1)) ≤ N * κ * (3 * x + 1) := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h_power_eq_2 (by linarith : (0 : ℝ) ≤ 3 * x + 1)) hk
    linarith
  have h5 := mul_le_mul_of_nonneg_left (show -j - 3 * x * (j + 1) ≤
    (1 - j) * (z / 2 - l) - 3 * x * (j + 1) by linarith) hk
  have reduction_coordinate_height_dichotomy : (j + 1) * κ * z ≤ N * κ * (2 * J) := by
    have := mul_le_mul h_power_eq_2 hzJ hz (by linarith)
    nlinarith
  constructor <;> nlinarith

private theorem lift_sum_elim (h_main_4 : lift_basic_properties) (h_intro_4 : growth_sequence_moments) (hN : L.large_parameters_hypotheses) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] (growth_rate_param mapped_submodule_le_z0 : 𝒜 → ℝ) (w : 𝒜 → A.computable_with_exp_bound) (j : Fin n) (D D' : ℝ) (c c' : ℕ)
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (h_theta_param : L.valid_encoding_structure_conditional_midpoint_protocol (Sum.elim growth_rate_param mapped_submodule_le_z0) (sum_type_weight (Pi.single ((), j) 1)
      fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then 1 else 0) (D + D') (c + c'))
    (hX : L.Lift growth_rate_param (fun _ : Unit => w) (Pi.single ((), j) 1) D c)
    (hY : L.Lift mapped_submodule_le_z0 (fun _ : Unit => w) (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) D' c') :
    L.Lift (Sum.elim growth_rate_param mapped_submodule_le_z0) (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (indicator_pair_function j)
      (D + D') (c + c' + 1) := by
  have hS := h_intro_4 L hN growth_rate_param mapped_submodule_le_z0 (fun _ : Unit => w) (fun _ : Unit => w) _ _ D D' c c' hD hD' h_theta_param hX hY
  have h1 := (((h_main_4 L hN).2 (Sum.elim growth_rate_param mapped_submodule_le_z0) _).2 _ _ _ hS).2.1
    (fun b : Bool => cond b (Sum.inr ()) (Sum.inl ()))
    (by intro a b h; cases a <;> cases b <;> simp_all)
    (by rintro ⟨(⟨⟩ | ⟨⟩), k⟩ h; exacts [(h ⟨false, rfl⟩).elim, (h ⟨true, rfl⟩).elim])
  convert h1 using 1
  · funext b l
    cases b <;> cases l <;> rfl
  · funext ⟨b, k⟩
    cases b <;> simp [sum_type_weight, indicator_pair_function, Pi.single_apply]

private theorem lift_unit_reduction (h_main_4 : lift_basic_properties) (h_shift_bounds : lift_elimination) (hN : L.large_parameters_hypotheses)
    {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (growth_rate_param mapped_submodule_le_z0 : 𝒜 → ℝ) (w : 𝒜 → A.computable_with_exp_bound) (i₀ : 𝒜)
    (hw : w i₀ = 1) (j : Fin n) (u : ℕ) (D : ℝ) (c : ℕ) (h_theta_param : L.valid_encoding_structure_conditional_midpoint_protocol (Sum.elim growth_rate_param mapped_submodule_le_z0)
      (fun q : (Unit ⊕ Unit) × Fin n =>
        indicator_pair_function j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2)) D c)
    (hX : (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (growth_rate_param i₀))
    (hY : Real.exp (3 * L.x) ≤ Real.exp (mapped_submodule_le_z0 i₀))
    (h : L.Lift (Sum.elim growth_rate_param mapped_submodule_le_z0)
      (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => (u : A.computable_with_exp_bound) * w l)) (indicator_pair_function j) D c) :
    L.Lift (Sum.elim growth_rate_param mapped_submodule_le_z0) (fun _ : Unit => Sum.elim w fun l => (u : A.computable_with_exp_bound) * w l)
      (fun q => indicator_pair_function j (false, q.2)) D (c + 1) := by
  have h1 := (((h_main_4 L hN).2 (Sum.elim growth_rate_param mapped_submodule_le_z0) _).2 _ _ _ h).2.1
    (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)
    (by rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all)
    (by rintro ⟨b, k⟩ h; cases b; exacts [(h ⟨.inl (), rfl⟩).elim, (h ⟨.inr (), rfl⟩).elim])
  have e1 : ((fun b => cond b (Sum.elim (0 : 𝒜 → A.computable_with_exp_bound) w) (Sum.elim w fun l => (u : A.computable_with_exp_bound) * w l)) ∘
      (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)) =
      Sum.elim (fun _ : Unit => Sum.elim w fun l => (u : A.computable_with_exp_bound) * w l)
        (fun _ : Unit => Sum.elim (0 : 𝒜 → A.computable_with_exp_bound) w) := by
    funext q
    rcases q with ⟨⟩ | ⟨⟩ <;> rfl
  rw [e1] at h1
  have det_bound_divisibility : (Matrix.of fun β β' : Unit => submodule_x (fun _ : Unit => Sum.elim (0 : 𝒜 → A.computable_with_exp_bound) w) β
      (Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))).det = 1 := by
    rw [Matrix.det_unique]
    simp [submodule_x, Fintype.sum_sum_type, Pi.single_apply, hw]
  refine h_shift_bounds L hN (Sum.elim growth_rate_param mapped_submodule_le_z0) (fun _ : Unit => Sum.elim w fun l => (u : A.computable_with_exp_bound) * w l)
    (fun _ : Unit => Sum.elim 0 w) (fun q : (Unit ⊕ Unit) × Fin n =>
      indicator_pair_function j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2))
    (fun _ => Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))
    D c h_theta_param ?_ ?_ (by rw [det_bound_divisibility]; exact one_ne_zero) ?_ ?_ h1
  · simpa using le_trans (by norm_num) hN.U_at_least_100.1
  · intro α β
    simp [submodule_x, Fintype.sum_sum_type, Pi.single_apply, hw]
  · rw [det_bound_divisibility]
    simp only [normalized_norm, negation_vector, map_one, Int.cast_one, abs_one, max_self, Real.log_one, zero_div]
    positivity
  · rintro - (l | l) <;> by_cases hl : l = i₀
    · subst hl
      simpa using hX
    · simp [hl, (Real.exp_pos _).le]
    · subst hl
      simpa using hY
    · simp [hl, (Real.exp_pos _).le]

theorem condition_d_holds : condition_d_main_estimates_and_descent_2 := by
  intro h_main_4 h_intro_4 h_main_hypothesis_5 h_shift_bounds h_inductive_step A n L hN z j c c' hN2 hz hzJ hcc hX hY
  have hx : (100 : ℝ) ≤ L.x := le_trans (by exact_mod_cast hN.U_at_least_100.1) hN.size.2.2.2
  have norm_nonneg_z : 0 ≤ z := by linarith
  obtain ⟨hu1, h_exp_bounds, h_exp_half_bound, half_exp_bound, h_u_fourth_bound⟩ := exp_half_bounds norm_nonneg_z
  generalize auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z = u at hY hu1 h_exp_bounds h_exp_half_bound half_exp_bound h_u_fourth_bound
  obtain ⟨transition_matrix_existence, -⟩ := kappa_one_bound hN
  obtain ⟨height_bound_with_discriminant_height_and_lattice_definitions, norm_le_one_2, h_infimum⟩ := h_and_kappa_bounds hN
  have hcard : Fintype.card (Unit ⊕ Unit) ≤ L.N := by simpa using hN2
  have hjn : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  obtain ⟨log_bound, htop⟩ := weighted_sum_bounds_2 transition_matrix_existence hj0 hjn (by linarith) h_exp_bounds h_exp_half_bound norm_nonneg_z hzJ norm_le_one_2 h_infimum
  have hD0 : 0 ≤ (((j : ℕ) : ℝ) + 1) * L.κ₁ * (z / 2 + 3 * L.x) := by positivity
  have disc_ne_zero : 0 ≤ ((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u) :=
    mul_nonneg (mul_nonneg hj0 transition_matrix_existence) (by linarith)
  have hlk : 0 ≤ L.κ₁ * Real.log u := mul_nonneg transition_matrix_existence half_exp_bound
  have mem_inf_left : L.Lift (fun _ : Unit => z - Real.log u) (fun _ _ : Unit => (1 : A.computable_with_exp_bound))
      (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) (((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u))
      c' := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · have h0 := ((h_main_4 L hN).2 (fun _ : Unit => z - Real.log u)
        (fun _ _ : Unit => (1 : A.computable_with_exp_bound))).1 lift_trivially_holds
      have ha : (fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then (1 : ℝ≥0) else 0) = 0 := by
        funext q
        simp [hj]
      rw [ha]
      refine (((h_main_4 L hN).2 _ _).2 0 0 0 h0).1 _ c' ?_ (Nat.zero_le _)
      simp only [hj]
      push_cast
      nlinarith
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) + 1 = j := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
      have h1 := hY i hi
      convert h1 using 1
      · funext ⟨_, k⟩
        rw [← hi]
        simp [Pi.single_apply, Fin.ext_iff]
      · rw [← hi]
        push_cast
        ring
  have h_det_norm_lower_bound : ∀ α, L.x ≤ Sum.elim (fun _ : Unit => z / 2 + 3 * L.x)
      (fun _ : Unit => z - Real.log u) α := by
    rintro (_ | _) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> linarith
  have hB := lift_sum_elim h_main_4 h_intro_4 hN _ _ (fun _ : Unit => (1 : A.computable_with_exp_bound)) j _ _ c c' hD0 disc_ne_zero
    (main_bound_with_card_constraint hN _ _ _ _ hcard h_det_norm_lower_bound (by
      rintro ⟨(_ | _), k⟩ <;> simp only [sum_type_weight, Pi.single_apply] <;> split_ifs <;> simp)
      (by simp) (by linarith) (by omega)) hX mem_inf_left
  have h_intro_48 := h_main_hypothesis_5 L hN _ _ (fun _ : Unit => (1 : A.computable_with_exp_bound)) j u _ (c + c' + 1)
    (main_bound_with_card_constraint hN _ _ _ _ hcard h_det_norm_lower_bound le_one_main_estimates_and_descent (by simp) (by linarith) (by omega))
    (fun _ => by linarith) (by omega) (by linarith) hB
  have quadratic_fourier_bound := lift_unit_reduction h_main_4 h_shift_bounds hN _ _ (fun _ : Unit => (1 : A.computable_with_exp_bound)) () rfl j u _
    (c + c' + 1 + 1) (main_bound_with_card_constraint hN _ _ _ _ hcard h_det_norm_lower_bound (fun q => le_one_main_estimates_and_descent _) (by simp)
      (by linarith) (by omega))
    (calc (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (z / 2) * Real.exp (3 * L.x) := by gcongr
      _ = Real.exp (z / 2 + 3 * L.x) := (Real.exp_add _ _).symm)
    (Real.exp_le_exp.2 (by linarith)) h_intro_48
  have surj_witness := h_inductive_step L hN (fun _ : Unit => z) _ (fun _ : Unit => (1 : A.computable_with_exp_bound)) _ u _
    (c + c' + 1 + 1 + 1)
    (main_bound_with_card_constraint hN _ _ _ _ hcard h_det_norm_lower_bound (fun q => le_one_main_estimates_and_descent _) (by simp) (by linarith) (by omega))
    (by omega) (fun _ => ⟨by linarith, by linarith⟩) quadratic_fourier_bound
  have hfin := (((h_main_4 L hN).2 _ _).2 _ _ _ surj_witness).1 (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
    (by push_cast; linarith) (by omega)
  convert hfin using 1
  funext ⟨_, k⟩
  simp [indicator_pair_function, Pi.single_apply]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open bounded_height_framework.E.ultrafilter_data (separates_points_by_algebra_maps)
open bounded_height_framework.G (partition_block is_norm_on_R2)

namespace scaled_phase_map_valuation_shift
variable {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n)

theorem row_empty_eq_one (b : Bool) : K.row b ∅ = 1 := by
  cases b <;> simp [growth_data_sorting_network_permutation_bounds.row, K.h_mon_empty_eq_one]

theorem single_pair {σ : Type} [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_3 σ] (α γ : σ) :
    K.prodLift_x σ α (γ, ∅) = if γ = α then 1 else 0 := by
  simp only [growth_data_sorting_network_permutation_bounds.prodLift_x]
  split_ifs <;> simp [row_empty_eq_one]

theorem sum_expansion_scaled_phase_map_valuation_shift {σ : Type} [Fintype σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_3 σ] (α : σ) (v : σ × K.C → ℤ) :
    submodule_x (K.prodLift_x σ) α v = ∑ I, K.row (has_int_sieve_bilinear_intersection_axioms_3.int α) I * (v (α, I) : A.computable_with_exp_bound) := by
  simp only [submodule_x, growth_data_sorting_network_permutation_bounds.prodLift_x, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single α (fun γ _ h => by simp [h]) (by simp)]
  simp

theorem true_case {σ : Type} [Fintype σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_3 σ] {α : σ}
    (h : has_int_sieve_bilinear_intersection_axioms_3.int α = true) (v : σ × K.C → ℤ) : submodule_x (K.prodLift_x σ) α v = v (α, ∅) := by
  simp [sum_expansion_scaled_phase_map_valuation_shift, growth_data_sorting_network_permutation_bounds.row, h]

theorem decomposition_scaled_phase_map_valuation_shift {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (top bot : B → σ) (e : B → R) (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) :
    submodule_x (extend_weight_by_correction top bot e w) α v = submodule_x w α v + ∑ β with top β = α, e β * submodule_x w (bot β) v := by
  simp only [submodule_x, extend_weight_by_correction, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem identity_when_top_ne {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) {l : σ × Finset (Fin r)}
    (h : ∀ β, top β ≠ l.1) : add_boundary_correction top bot c v l = v l := by
  simp [add_boundary_correction, h]

theorem compose_add {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c c' : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) :
    add_boundary_correction top bot c' (add_boundary_correction top bot c v) = add_boundary_correction top bot (c + c') v := by
  funext l
  simp only [add_boundary_correction, h, ite_false, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_filter, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem shift_zero_is_identity_scaled_phase_map_valuation_shift {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (v : σ × Finset (Fin r) → ℤ) : add_boundary_correction top bot 0 v = v := by
  funext l
  simp [add_boundary_correction]

theorem shift_preserves_property_scaled_phase_map_valuation_shift {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c : B → Finset (Fin r) → ℤ) : surjective_pair_condition (add_boundary_correction top bot c) := by
  refine ⟨fun v v' => ?_, fun u => ⟨add_boundary_correction top bot (-c) u, ?_⟩⟩
  · funext l
    simp only [add_boundary_correction, ← Finset.sum_filter, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [compose_add h, neg_add_cancel, shift_zero_is_identity_scaled_phase_map_valuation_shift]

theorem top_bot_disjoint {σ B : Type} [has_int_sieve_bilinear_intersection_axioms_3 σ] {top bot : B → σ}
    (hk : ∀ β, has_int_sieve_bilinear_intersection_axioms_3.int (top β) = false ∧ has_int_sieve_bilinear_intersection_axioms_3.int (bot β) = true)
    (β β' : B) : top β ≠ bot β' := fun e => by
  have h := (hk β).1
  rw [e, (hk β').2] at h
  exact Bool.noConfusion h

variable {σ : Type} [Fintype σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_3 σ] {B : Type} [Fintype B]

theorem shift_coefficient_update {top bot : B → σ}
    (hk : ∀ β, has_int_sieve_bilinear_intersection_axioms_3.int (top β) = false ∧ has_int_sieve_bilinear_intersection_axioms_3.int (bot β) = true) (c : B → K.C → ℤ) (α : σ)
    (v : σ × K.C → ℤ) : submodule_x (K.prodLift_x σ) α (add_boundary_correction top bot c v) =
      submodule_x (K.prodLift_x σ) α v + ∑ β with top β = α, K.val (c β) * (v (bot β, ∅) : A.computable_with_exp_bound) := by
  rw [sum_expansion_scaled_phase_map_valuation_shift, sum_expansion_scaled_phase_map_valuation_shift]
  simp only [add_boundary_correction, ← Finset.sum_filter, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain rfl := (Finset.mem_filter.1 hβ).2
  simp only [growth_data_sorting_network_permutation_bounds.val, Finset.sum_mul, growth_data_sorting_network_permutation_bounds.row, (hk β).1]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem shift_additive_relation {top bot : B → σ}
    (hk : ∀ β, has_int_sieve_bilinear_intersection_axioms_3.int (top β) = false ∧ has_int_sieve_bilinear_intersection_axioms_3.int (bot β) = true) (c : B → K.C → ℤ)
    (e : B → A.computable_with_exp_bound) : compatible_weight_pair (add_boundary_correction top bot c) (extend_weight_by_correction top bot e (K.prodLift_x σ))
      (extend_weight_by_correction top bot (fun β => e β + K.val (c β)) (K.prodLift_x σ)) := by
  refine ⟨shift_preserves_property_scaled_phase_map_valuation_shift (top_bot_disjoint hk) c, fun α v => ?_⟩
  have hb : ∀ (β : B) (u : σ × K.C → ℤ), submodule_x (K.prodLift_x σ) (bot β) u = u (bot β, ∅) :=
    fun β u => true_case K (hk β).2 u
  have hs : ∀ β, add_boundary_correction top bot c v (bot β, ∅) = v (bot β, ∅) := fun β =>
    identity_when_top_ne top bot c v fun β' => top_bot_disjoint hk β' β
  rw [decomposition_scaled_phase_map_valuation_shift, decomposition_scaled_phase_map_valuation_shift, shift_coefficient_update K hk]
  simp only [hb, hs, add_mul, Finset.sum_add_distrib]
  ring

omit [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_3 σ] in
theorem linear_independence_criterion_scaled_phase_map_valuation_shift {𝒜 : Type} (P : A.pair_type_of_A_F) (w : σ → 𝒜 → A.computable_with_exp_bound)
    (h : ∀ g : σ → entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 P.1,
      (∀ l, ∑ α, g α * (P.2 (w α l)).coeff 0 = 0) → ∀ α, g α = 0) :
    polynomial_vanishes_on_weight_matrix P w := by
  refine Fintype.linearIndependent_iff.2 fun g hg => h g fun l => ?_
  simpa using congrFun hg l

theorem constant_frame_preservation {σ : Type} [Finite σ] [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_3 σ] {top bot : B → σ}
    (hk : ∀ β, has_int_sieve_bilinear_intersection_axioms_3.int (top β) = false ∧ has_int_sieve_bilinear_intersection_axioms_3.int (bot β) = true) (e : B → A.computable_with_exp_bound) (P : A.pair_type_of_A_F) :
    polynomial_vanishes_on_weight_matrix P (extend_weight_by_correction top bot e (K.prodLift_x σ)) := by
  have hbot : ∀ (β : B) (γ : σ), has_int_sieve_bilinear_intersection_axioms_3.int γ = false → bot β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).2
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have htop : ∀ (β : B) (γ : σ), has_int_sieve_bilinear_intersection_axioms_3.int γ = true → top β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).1
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have := Fintype.ofFinite σ
  refine linear_independence_criterion_scaled_phase_map_valuation_shift P _ fun g hg => ?_
  have h1 : ∀ γ, has_int_sieve_bilinear_intersection_axioms_3.int γ = false → g γ = 0 := by
    intro γ hγ
    have := hg (γ, ∅)
    simp only [extend_weight_by_correction, single_pair, fun β => (hbot β γ hγ).symm, ite_false,
      mul_zero] at this
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [Ne.symm hα]) (by simp)] at this
    simpa using this
  intro γ
  cases hγ : has_int_sieve_bilinear_intersection_axioms_3.int γ
  · exact h1 γ hγ
  have := hg (γ, ∅)
  rw [Finset.sum_eq_single γ] at this
  · simpa [extend_weight_by_correction, single_pair, htop _ γ hγ] using this
  · intro α _ hα
    cases hα' : has_int_sieve_bilinear_intersection_axioms_3.int α
    · simp [h1 α hα']
    · simp [extend_weight_by_correction, single_pair, Ne.symm hα, htop _ α hα']
  · simp

theorem frame_instance_construction : frame_structure_main_estimates_and_descent K σ where
  frame P := by
    refine linear_independence_criterion_scaled_phase_map_valuation_shift P _ fun g hg γ => ?_
    have := hg (γ, ∅)
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [single_pair, Ne.symm hα]) (by simp)] at this
    simpa [single_pair] using this
  comp {τ} _ _ _ f hf hk := by
    refine ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend (Prod.map f id) u 0,
      Function.extend_comp (hf.prodMap Function.injective_id) u 0⟩⟩, fun β v => ?_⟩
    change submodule_x (K.prodLift_x σ) (f β) v = _
    rw [sum_expansion_scaled_phase_map_valuation_shift, sum_expansion_scaled_phase_map_valuation_shift, hk]
    rfl
  add α γ u kernel_nonzero hk := by
    refine ⟨⟨fun v v' => ?_, fun w => ⟨compose_phi_with_projection (update_add_multiple_main_estimates_and_descent α γ (-u)) w, ?_⟩⟩, fun β v => ?_⟩
    · funext l
      simp only [compose_phi_with_projection, update_add_multiple_main_estimates_and_descent, Function.update_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext ⟨a, I⟩
      by_cases h1 : a = α
      · subst h1
        simp [compose_phi_with_projection, update_add_multiple_main_estimates_and_descent, Function.update_apply, kernel_nonzero.symm]
      · simp [compose_phi_with_projection, update_add_multiple_main_estimates_and_descent, Function.update_apply, h1]
    · simp only [decomposition_scaled_phase_map_valuation_shift, sum_expansion_scaled_phase_map_valuation_shift]
      by_cases hβ : β = α
      · subst hβ
        simp only [hk, Finset.filter_true, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.mul_sum, Finset.sum_const, Finset.card_singleton, one_smul, compose_phi_with_projection, update_add_multiple_main_estimates_and_descent,
          Function.update_self, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
          add_right_inj]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
      · simp [compose_phi_with_projection, update_add_multiple_main_estimates_and_descent, hβ, Ne.symm hβ]
  shear_map top bot c hsep := by
    refine ⟨fun v => ?_, shift_preserves_property_scaled_phase_map_valuation_shift (fun β β' => hsep.2 β β') c, fun hk e => shift_additive_relation K hk c e⟩
    rw [compose_add (fun β β' => hsep.2 β β'), add_neg_cancel, shift_zero_is_identity_scaled_phase_map_valuation_shift]

variable {ι : Type} [Finite ι] [DecidableEq ι] (dep : ι → ℕ)

theorem dep_shift_representation (z : ι → K.C → ℤ) : module_element_from_integers K dep z = extend_weight_by_correction (fun β : partition_block dep => ((β, false) : is_norm_on_R2 dep))
    (fun β => (β, true)) (fun β => K.val (z (bounded_height_framework.G.partition_block.fst_2 β))) (K.prodLift_x (is_norm_on_R2 dep)) := by
  funext x l
  rcases x with ⟨β, b⟩
  cases b <;> simp [module_element_from_integers, bounded_height_framework.G.step_update, extend_weight_by_correction]

theorem add_preserves_val (c c' : K.C → ℤ) : K.val (c + c') = K.val c + K.val c' := by
  simp [growth_data_sorting_network_permutation_bounds.val, add_mul, Finset.sum_add_distrib]

end scaled_phase_map_valuation_shift

open scaled_phase_map_valuation_shift in
theorem instance_main_estimates_and_descent_4 : prop_e_sieve_bilinear_intersection_axioms := by
  intro A n K
  refine ⟨fun σ _ _ _ => frame_instance_construction K, fun {ι} _ _ dep z z' => ?_⟩
  have hk : ∀ β : partition_block dep, has_int_sieve_bilinear_intersection_axioms_3.int (((β, false) : is_norm_on_R2 dep)) = false ∧
      has_int_sieve_bilinear_intersection_axioms_3.int (((β, true) : is_norm_on_R2 dep)) = true := fun _ => ⟨rfl, rfl⟩
  have hsep := top_bot_disjoint hk
  refine ⟨?_, ?_, fun v => ?_, ?_, fun P => ?_, dep_shift_representation K dep z⟩
  · funext x l
    rcases x with ⟨β, b⟩
    cases b <;> simp [module_element_from_integers, bounded_height_framework.G.step_update, growth_data_sorting_network_permutation_bounds.val]
  · funext v l
    simp [lift_z_with_pair, add_boundary_correction]
  · simp only [lift_z_with_pair]
    rw [compose_add hsep]
    have h0 : ((fun β : partition_block dep => z (bounded_height_framework.G.partition_block.fst_2 β)) + fun β => (-z) (bounded_height_framework.G.partition_block.fst_2 β)) = 0 := by
      funext β I
      simp
    rw [h0, shift_zero_is_identity_scaled_phase_map_valuation_shift]
  · have he : (fun β : partition_block dep => K.val ((z' + z) (bounded_height_framework.G.partition_block.fst_2 β))) =
        fun β => K.val (z' (bounded_height_framework.G.partition_block.fst_2 β)) + K.val (z (bounded_height_framework.G.partition_block.fst_2 β)) := by
      funext β
      rw [Pi.add_apply, add_preserves_val]
    rw [dep_shift_representation, dep_shift_representation, he]
    exact shift_additive_relation K hk _ _
  · rw [dep_shift_representation]
    exact constant_frame_preservation K hk _ P

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
