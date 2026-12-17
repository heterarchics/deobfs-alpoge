import Proofs.sieve_bilinear_implication_chain

namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

variable {A : masking_structure} {n : ℕ} (L : auxiliary_structure_sieve_bilinear_intersection_axioms A n)

private theorem x_nonneg (hU : L.lifting_hypotheses) : 0 ≤ L.x :=
  le_trans (Nat.cast_nonneg _) hU.size.2.2.2

private theorem J_nonneg_main_estimates_and_descent_3 (hU : L.lifting_hypotheses) : 0 ≤ L.J := by
  have hx := x_nonneg L hU
  have hH := hU.size.2.2.1
  have hpos : (0 : ℝ) ≤ (L.U : ℝ) ^ 36 := by positivity
  have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem three_x_le_J (hU : L.lifting_hypotheses) : 3 * L.x ≤ L.J := by
  have hx := x_nonneg L hU
  have hH := hU.size.2.2.1
  have lam_ge_hundred : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.U_at_least_100.1
  have h3 : (3 : ℝ) ≤ (L.U : ℝ) ^ 36 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem kappa1_nonneg (hU : L.lifting_hypotheses) : 0 ≤ L.κ₁ := by
  have h := hU.lam.2.1
  have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 / 3 := by positivity
  have : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.κ₁
  linarith

private theorem nonneg_main_estimates_and_descent_3 (hU : L.lifting_hypotheses) : 0 ≤ L.lift_scale_factor := by
  have := J_nonneg_main_estimates_and_descent_3 L hU
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor
  positivity

private theorem g_lift_monotone (hB : lift_axioms) (hU : L.lifting_hypotheses) {z : ℝ} {a : Unit × Fin n → NNReal}
    {D D' : ℝ} {c c' : ℕ} (hD : D ≤ D') (hc : c ≤ c')
    (h : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) a D c) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) a D' c' := by
  have hh : 0 ≤ L.h := by
    have := J_nonneg_main_estimates_and_descent_3 L hU
    unfold auxiliary_structure_sieve_bilinear_intersection_axioms.h
    positivity
  have hcast : (c : ℝ) * L.h ≤ (c' : ℝ) * L.h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh
  exact (((hB L hU).2 _ _).2 _ _ _ h).1 D' c' (by linarith) hc

private theorem lift_trivially_holds (P : A.e7_structure) : cone_relation P fun _ _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2) := by
  unfold cone_relation matrix_factorization_of_submodule
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem nat_sub_mul_inequality (K a b a' : ℕ) (hK : 5 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ a') :
    K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5 := by
  have h1 : K * a + K * b ≤ K * a' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
  have h2 : 5 ≤ K * b := le_trans hK (Nat.le_mul_of_pos_right _ hb)
  have h3 : 5 ≤ K * a := le_trans hK (Nat.le_mul_of_pos_right _ ha)
  omega

private theorem power_sum_bound_sieve_approximation_bounds_2_3 (p j : ℕ) :
    (p + 1) ^ (j + 1) + (p + 1) ^ j ≤ (p + 1 + 1) ^ (j + 1) := by
  have : (p + 1) ^ j ≤ (p + 1 + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  calc (p + 1) ^ (j + 1) + (p + 1) ^ j = (p + 1 + 1) * (p + 1) ^ j := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ j := Nat.mul_le_mul_left _ this
    _ = (p + 1 + 1) ^ (j + 1) := by ring

private theorem B_bound (p : ℕ) (j : Fin n) :
    6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * n * (p + 1) ^ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (p + 1) ^ ((j : ℕ) + 1) ≤ (p + 1) ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  calc 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * (p + 1) ^ ((j : ℕ) + 1) := Nat.sub_le _ _
    _ ≤ 6 * (p + 1) ^ n := Nat.mul_le_mul_left _ hj
    _ ≤ 6 * (n * (p + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    _ = 6 * n * (p + 1) ^ n := by ring

private theorem lift_main_construction (hB : lift_axioms) (hD : single_index_lift_combination) (hU : L.lifting_hypotheses) (hN : 2 ≤ L.N)
    (p : ℕ) : 6 * n * (p + 1) ^ n ≤ L.U → ∀ (z : ℝ) (j : Fin n), 2 ^ p * (10 * L.x) ≤ z →
    z ≤ 2 * L.J → (∀ z' ∈ auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset L.x p z, L.Base z') →
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (Pi.single ((), j) 1)
      (((j : ℕ) + 1) * L.κ₁ * z) (6 * (p + 1) ^ ((j : ℕ) + 1) - 5) := by
  have hx := x_nonneg L hU
  have hκ := kappa1_nonneg L hU
  induction p with
  | zero =>
    intro _ z j hz _ h_extra_37
    have hz' : 10 * L.x ≤ z := by simpa using hz
    have hmem : z ∈ auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset L.x 0 z := by simp [auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset]
    have hb := (hB L hU).1 z (by linarith) (h_extra_37 z hmem) j
    rw [show 6 * (0 + 1) ^ ((j : ℕ) + 1) - 5 = 1 by simp]
    exact g_lift_monotone L hB hU (mul_nonneg (mul_nonneg (by positivity) hκ) (by linarith)) le_rfl hb
  | succ p ih =>
    intro hp z j hz hzJ h_extra_37
    have hp' : 6 * n * (p + 1) ^ n ≤ L.U :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hp
    have three_x_le_j := three_x_le_J L hU
    have house_pow_le_pow_house : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have hq : 10 * L.x ≤ 2 ^ p * (10 * L.x) := le_mul_of_one_le_left (by linarith) house_pow_le_pow_house
    have hz2 : 2 ^ p * (10 * L.x) ≤ z / 2 := by rw [pow_succ] at hz; linarith
    have hm : ((auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z : ℕ) : ℝ) ≤ Real.exp (z / 2) :=
      Nat.floor_le (Real.exp_pos _).le
    have nonvanishing_log_representation : Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z) ≤ z / 2 := by
      rcases Nat.eq_zero_or_pos (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z) ≤ Real.log (Real.exp (z / 2)) :=
            Real.log_le_log (by exact_mod_cast h) hm
          _ = z / 2 := Real.log_exp _
    have h_log_nonneg_29 : 0 ≤ Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z) := Real.log_natCast_nonneg _
    have ih₁ := ih hp' (z / 2 + 3 * L.x) j (by linarith) (by linarith) fun z' hz' =>
      h_extra_37 z' (by simp only [auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset, Finset.mem_union]; exact Or.inl hz')
    have ih₂ : ∀ i : Fin n, (i : ℕ) + 1 = j →
        L.Lift (fun _ : Unit => z - Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z)) (fun _ _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2))
          (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z)))
          (6 * (p + 1) ^ (j : ℕ) - 5) := by
      intro i hi
      have := ih hp' (z - Real.log (auxiliary_structure_sieve_bilinear_intersection_axioms.summand_weight z)) i (by linarith) (by linarith)
        fun z' hz' =>
          h_extra_37 z' (by simp only [auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset, Finset.mem_union]; exact Or.inr hz')
      rwa [hi] at this
    have reduce_polynomial_identity_to_S := nat_sub_mul_inequality 6 _ _ _ (by omega)
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) (power_sum_bound_sieve_approximation_bounds_2_3 p j)
    have hUc := le_trans (B_bound (p + 1) j) hp
    have hd := hD L hU z j _ _ hN (by linarith) hzJ (le_trans reduce_polynomial_identity_to_S hUc) ih₁ ih₂
    exact g_lift_monotone L hB hU le_rfl reduce_polynomial_identity_to_S hd

private theorem equiv_composition_constant_zero_is_zero : index_indicator (n := n) (fun _ : Unit => (0 : ℕ)) = 0 := by
  funext q
  simp [index_indicator]

private theorem shifted_unit_function_is_pi_single (k : ℕ) (hk : k < n) :
    index_indicator (n := n) (fun _ : Unit => k + 1) = Pi.single ((), (⟨k, hk⟩ : Fin n)) 1 := by
  funext q
  rcases q with ⟨u, i⟩
  simp [index_indicator, Pi.single_apply, Fin.ext_iff]

theorem main_result_proof : condition_e_main_estimates_and_descent := by
  intro hB hD A n L hU p z hN hp hz hzJ h_extra_37 j hj
  have hx := x_nonneg L hU
  have left_kernel_of_one_minus_eps := J_nonneg_main_estimates_and_descent_3 L hU
  have norm_nonneg_z : 0 ≤ z := le_trans (by positivity) hz
  have h_sq_bound_2 := nonneg_main_estimates_and_descent_3 L hU
  unfold auxiliary_structure_sieve_bilinear_intersection_axioms.adelic_transcendence_setup
  rcases Nat.eq_zero_or_pos j with rfl | j_pos
  · rw [equiv_composition_constant_zero_is_zero]
    have h0 := ((hB L hU).2 (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.main_hypotheses_bundle_automorphic_transfer_framework_2))).1
      fun P => lift_trivially_holds P
    refine g_lift_monotone L hB hU ?_ (Nat.zero_le _) h0
    push_cast
    have : (0 : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.lift_scale_factor := by positivity
    push_cast at this
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    rw [shifted_unit_function_is_pi_single k hk]
    have h := lift_main_construction L hB hD hU hN p hp z ⟨k, hk⟩ hz hzJ h_extra_37
    refine g_lift_monotone L hB hU ?_ (B_bound p ⟨k, hk⟩) h
    have main_result_q_submodule_and_formal_series : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have hc_le_n : 2 * n ≤ 6 * n * (p + 1) ^ n :=
      calc 2 * n ≤ 6 * n * 1 := by omega
        _ ≤ 6 * n * (p + 1) ^ n := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    have hC : (2 * n : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast hc_le_n
    have key : ((k : ℝ) + 1) * z ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J :=
      calc ((k : ℝ) + 1) * z ≤ n * (2 * L.J) := mul_le_mul main_result_q_submodule_and_formal_series hzJ norm_nonneg_z (Nat.cast_nonneg _)
        _ = (2 * n) * L.J := by ring
        _ ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J := mul_le_mul_of_nonneg_right hC left_kernel_of_one_minus_eps
    have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
    have strict_fderiv_matrix_exp := mul_le_mul_of_nonneg_right key hl
    have e1 : (((⟨k, hk⟩ : Fin n) : ℕ) + 1 : ℝ) * L.κ₁ * z =
        L.S.κ * (((k + 1 : ℕ) : ℝ) * z) + ((k : ℝ) + 1) * z * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold auxiliary_structure_sieve_bilinear_intersection_axioms.κ₁
      push_cast
      ring
    have e2 : ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.lift_scale_factor =
        ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold auxiliary_structure_sieve_bilinear_intersection_axioms.lift_scale_factor
      ring
    rw [e1, e2]
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
