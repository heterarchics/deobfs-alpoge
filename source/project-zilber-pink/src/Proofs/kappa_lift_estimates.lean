import Proofs.sieve_bilinear_implication_chain

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant NumberField

variable {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}

private theorem kappa_one_bound (hN : L.lifting_hypotheses) : 0 ≤ L.κ₁ ∧ L.κ₁ ≤ (L.S.lam : ℝ) ^ 2 / 2 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.U_at_least_100.1
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hk := hN.lam.2.2
  have h1 : (L.S.lam : ℝ) ^ 2 / L.U ≤ (L.S.lam : ℝ) ^ 2 / 100 :=
    div_le_div_of_nonneg_left hl (by norm_num) hU
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.κ₁
  exact ⟨add_nonneg L.S.kappa_nonneg (by positivity), by linarith⟩

private theorem h_and_kappa_bounds (hN : L.lifting_hypotheses) :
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

private theorem lift_trivially_holds (P : A.e7_structure) : cone_relation P (fun _ _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) := by
  unfold cone_relation matrix_factorization_of_submodule
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem lift_verification_with_data (hN : L.lifting_hypotheses) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ]
    (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (h_det_norm_lower_bound : ∀ α, L.x ≤ z α) (ha : ∀ q, a q ≤ 1) (hσ : Fintype.card σ ≤ 2) (hD : 2 * D ≤ L.top)
    (hc : c ≤ L.U) : L.base_change_data z a D c := by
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

private theorem lift_sum_elim (h_main_11 : lift_axioms) (h_intro_16 : growth_sequence_moments) (hN : L.lifting_hypotheses) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] (growth_rate_param mapped_submodule_le_z0 : 𝒜 → ℝ) (w : 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (j : Fin n) (D D' : ℝ) (c c' : ℕ)
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (h_theta_param : L.base_change_data (Sum.elim growth_rate_param mapped_submodule_le_z0) (sum_elim_coeff (Pi.single ((), j) 1)
      fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then 1 else 0) (D + D') (c + c'))
    (hX : L.Lift growth_rate_param (fun _ : Unit => w) (Pi.single ((), j) 1) D c)
    (hY : L.Lift mapped_submodule_le_z0 (fun _ : Unit => w) (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) D' c') :
    L.Lift (Sum.elim growth_rate_param mapped_submodule_le_z0) (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (indicator_pair_function j)
      (D + D') (c + c' + 1) := by
  have hS := h_intro_16 L hN growth_rate_param mapped_submodule_le_z0 (fun _ : Unit => w) (fun _ : Unit => w) _ _ D D' c c' hD hD' h_theta_param hX hY
  have h1 := (((h_main_11 L hN).2 (Sum.elim growth_rate_param mapped_submodule_le_z0) _).2 _ _ _ hS).2.1
    (fun b : Bool => cond b (Sum.inr ()) (Sum.inl ()))
    (by intro a b h; cases a <;> cases b <;> simp_all)
    (by rintro ⟨(⟨⟩ | ⟨⟩), k⟩ h; exacts [(h ⟨false, rfl⟩).elim, (h ⟨true, rfl⟩).elim])
  convert h1 using 1
  · funext b l
    cases b <;> cases l <;> rfl
  · funext ⟨b, k⟩
    cases b <;> simp [sum_elim_coeff, indicator_pair_function, Pi.single_apply]

private theorem lift_unit_reduction (h_main_11 : lift_axioms) (h_shift_bounds : lift_elimination_step) (hN : L.lifting_hypotheses)
    {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (growth_rate_param mapped_submodule_le_z0 : 𝒜 → ℝ) (w : 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (i₀ : 𝒜)
    (hw : w i₀ = 1) (j : Fin n) (u : ℕ) (D : ℝ) (c : ℕ) (h_theta_param : L.base_change_data (Sum.elim growth_rate_param mapped_submodule_le_z0)
      (fun q : (Unit ⊕ Unit) × Fin n =>
        indicator_pair_function j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2)) D c)
    (hX : (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (growth_rate_param i₀))
    (hY : Real.exp (3 * L.x) ≤ Real.exp (mapped_submodule_le_z0 i₀))
    (h : L.Lift (Sum.elim growth_rate_param mapped_submodule_le_z0)
      (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => (u : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * w l)) (indicator_pair_function j) D c) :
    L.Lift (Sum.elim growth_rate_param mapped_submodule_le_z0) (fun _ : Unit => Sum.elim w fun l => (u : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * w l)
      (fun q => indicator_pair_function j (false, q.2)) D (c + 1) := by
  have h1 := (((h_main_11 L hN).2 (Sum.elim growth_rate_param mapped_submodule_le_z0) _).2 _ _ _ h).2.1
    (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)
    (by rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all)
    (by rintro ⟨b, k⟩ h; cases b; exacts [(h ⟨.inl (), rfl⟩).elim, (h ⟨.inr (), rfl⟩).elim])
  have e1 : ((fun b => cond b (Sum.elim (0 : 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) w) (Sum.elim w fun l => (u : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * w l)) ∘
      (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)) =
      Sum.elim (fun _ : Unit => Sum.elim w fun l => (u : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * w l)
        (fun _ : Unit => Sum.elim (0 : 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) w) := by
    funext q
    rcases q with ⟨⟩ | ⟨⟩ <;> rfl
  rw [e1] at h1
  have differentiability_of_matrix_determinant : (Matrix.of fun β β' : Unit => four_point_cayley_matrix (fun _ : Unit => Sum.elim (0 : 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) w) β
      (Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))).det = 1 := by
    rw [Matrix.det_unique]
    simp [four_point_cayley_matrix, Fintype.sum_sum_type, Pi.single_apply, hw]
  refine h_shift_bounds L hN (Sum.elim growth_rate_param mapped_submodule_le_z0) (fun _ : Unit => Sum.elim w fun l => (u : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * w l)
    (fun _ : Unit => Sum.elim 0 w) (fun q : (Unit ⊕ Unit) × Fin n =>
      indicator_pair_function j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2))
    (fun _ => Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))
    D c h_theta_param ?_ ?_ (by rw [differentiability_of_matrix_determinant]; exact one_ne_zero) ?_ ?_ h1
  · simpa using le_trans (by norm_num) hN.U_at_least_100.1
  · intro α β
    simp [four_point_cayley_matrix, Fintype.sum_sum_type, Pi.single_apply, hw]
  · rw [differentiability_of_matrix_determinant]
    simp only [local_height_weight, one_le_pow_2, map_one, Int.cast_one, abs_one, max_self, Real.log_one, zero_div]
    positivity
  · rintro - (l | l) <;> by_cases hl : l = i₀
    · subst hl
      simpa using hX
    · simp [hl, (Real.exp_pos _).le]
    · subst hl
      simpa using hY
    · simp [hl, (Real.exp_pos _).le]

theorem condition_d_holds : condition_d_main_estimates_and_descent_2 := by
  intro h_main_11 h_intro_16 h_main_hypothesis_6 h_shift_bounds h_inductive_step A n L hN z j c c' hN2 hz hzJ hcc hX hY
  have hx : (100 : ℝ) ≤ L.x := le_trans (by exact_mod_cast hN.U_at_least_100.1) hN.size.2.2.2
  have norm_nonneg_z : 0 ≤ z := by linarith
  obtain ⟨hu1, h_exp_bounds, h_exp_half_bound, half_exp_bound, h_u_fourth_bound⟩ := exp_half_bounds norm_nonneg_z
  generalize auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z = u at hY hu1 h_exp_bounds h_exp_half_bound half_exp_bound h_u_fourth_bound
  obtain ⟨transition_matrix_existence, -⟩ := kappa_one_bound hN
  obtain ⟨height_bound_with_discriminant_height_and_lattice_definitions, norm_le_one_2, h_infimum⟩ := h_and_kappa_bounds hN
  have hcard : Fintype.card (Unit ⊕ Unit) ≤ L.N := by simpa using hN2
  have hjn : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  obtain ⟨log_bound_2, htop⟩ := weighted_sum_bounds_2 transition_matrix_existence hj0 hjn (by linarith) h_exp_bounds h_exp_half_bound norm_nonneg_z hzJ norm_le_one_2 h_infimum
  have hD0 : 0 ≤ (((j : ℕ) : ℝ) + 1) * L.κ₁ * (z / 2 + 3 * L.x) := by positivity
  have disc_ne_zero : 0 ≤ ((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u) :=
    mul_nonneg (mul_nonneg hj0 transition_matrix_existence) (by linarith)
  have hlk : 0 ≤ L.κ₁ * Real.log u := mul_nonneg transition_matrix_existence half_exp_bound
  have mem_inf_left : L.Lift (fun _ : Unit => z - Real.log u) (fun _ _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2))
      (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) (((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u))
      c' := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · have h0 := ((h_main_11 L hN).2 (fun _ : Unit => z - Real.log u)
        (fun _ _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2))).1 lift_trivially_holds
      have ha : (fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then (1 : ℝ≥0) else 0) = 0 := by
        funext q
        simp [hj]
      rw [ha]
      refine (((h_main_11 L hN).2 _ _).2 0 0 0 h0).1 _ c' ?_ (Nat.zero_le _)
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
  have hB := lift_sum_elim h_main_11 h_intro_16 hN _ _ (fun _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) j _ _ c c' hD0 disc_ne_zero
    (lift_verification_with_data hN _ _ _ _ hcard h_det_norm_lower_bound (by
      rintro ⟨(_ | _), k⟩ <;> simp only [sum_elim_coeff, Pi.single_apply] <;> split_ifs <;> simp)
      (by simp) (by linarith) (by omega)) hX mem_inf_left
  have h_intro_126 := h_main_hypothesis_6 L hN _ _ (fun _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) j u _ (c + c' + 1)
    (lift_verification_with_data hN _ _ _ _ hcard h_det_norm_lower_bound le_one_main_estimates_and_descent (by simp) (by linarith) (by omega))
    (fun _ => by linarith) (by omega) (by linarith) hB
  have quadratic_fourier_bound := lift_unit_reduction h_main_11 h_shift_bounds hN _ _ (fun _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) () rfl j u _
    (c + c' + 1 + 1) (lift_verification_with_data hN _ _ _ _ hcard h_det_norm_lower_bound (fun q => le_one_main_estimates_and_descent _) (by simp)
      (by linarith) (by omega))
    (calc (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (z / 2) * Real.exp (3 * L.x) := by gcongr
      _ = Real.exp (z / 2 + 3 * L.x) := (Real.exp_add _ _).symm)
    (Real.exp_le_exp.2 (by linarith)) h_intro_126
  have surj_witness_2 := h_inductive_step L hN (fun _ : Unit => z) _ (fun _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) _ u _
    (c + c' + 1 + 1 + 1)
    (lift_verification_with_data hN _ _ _ _ hcard h_det_norm_lower_bound (fun q => le_one_main_estimates_and_descent _) (by simp) (by linarith) (by omega))
    (by omega) (fun _ => ⟨by linarith, by linarith⟩) quadratic_fourier_bound
  have hfin := (((h_main_11 L hN).2 _ _).2 _ _ _ surj_witness_2).1 (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
    (by push_cast; linarith) (by omega)
  convert hfin using 1
  funext ⟨_, k⟩
  simp [indicator_pair_function, Pi.single_apply]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
