module
public import Proofs.bounded_poly_approximation_mono
public import Proofs.bounded_model_cocycle
public import Proofs.iterate_bound_computability
public import Proofs.bounded_approx_exponent

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {G : ℕ → ℕ} {hT : combined_properties_bundle_structure} {s : graph_data_with_weight_condition} {d b : ℕ} {Ω : Type}

private theorem existence_small_resolution (V : reduced_family_structure hT s d Ω) {δ M : ℝ} {C R A : ℕ} (hδ : 0 < δ)
    (hC : ∀ o (i j : Fin s.β.r), (make_size_from_height_scaled (V.X o).F (V.J o)).size ((V.C o).a j - (V.C o).a i) ≤ C)
    (hM : V.lift_to_QD ≤ M) (r_nonneg : 0 < R)
    (k_div_r_nonneg : 2 * ((s.β.r * s.β.r : ℕ) : ℝ) * (d * C) * (192 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) ≤ R * δ)
    (hA : 16 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * M / δ ≤ A) (o : Ω)
    (hsize : (V.X o).size ≤ δ / (192 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) / (d + 2) * V.J o) :
    ∃ U q : ℕ, (V.C o).spectrum_parameters (V.lam o) (δ * V.J o) R A U q := by
  classical
  set n : ℕ := 8 * s.σ.g - 8 with n_def
  have h_eight_m_sq : (8 : ℝ) ≤ n := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 8 ≤ n)
  have hn : (0 : ℝ) < n := by linarith
  have hnN : 8 ≤ n := by exact_mod_cast h_eight_m_sq
  let μ := {p : Fin s.β.r × Fin s.β.r // p.1 ≠ p.2}
  obtain ⟨D, h_disc_eq⟩ : ∃ D : ℝ, D = δ / (192 * n) := ⟨_, rfl⟩
  have hD : 0 < D := by rw [h_disc_eq]; positivity
  rw [← h_disc_eq] at hsize
  obtain ⟨K, h_k_def⟩ : ∃ K : ℝ, K = 2 * Fintype.card μ * (d * C) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [h_k_def]; positivity
  have hR : (0 : ℝ) < R := by exact_mod_cast r_nonneg
  have k_div_r_nonneg : K ≤ R * D := by
    have hμ : (Fintype.card μ : ℝ) ≤ ((s.β.r * s.β.r : ℕ) : ℝ) := by
      exact_mod_cast (Fintype.card_subtype_le _).trans (by simp)
    rw [h_k_def, h_disc_eq, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc 2 * (Fintype.card μ : ℝ) * (d * C) * (192 * n)
        ≤ 2 * ((s.β.r * s.β.r : ℕ) : ℝ) * (d * C) * (192 * n) := by gcongr
      _ ≤ R * δ := k_div_r_nonneg
  have hJ1 : 1 ≤ V.J o := V.lam_ge_1 o
  have is_homogeneous_2 := V.log_lam_le_T o
  generalize hj_def : V.J o = J at *
  have h_prod_le_j : 1 ≤ D / (d + 2) * J := (V.X o).size_L_at_least_one.trans hsize
  have hd : (0 : ℝ) < d := by
    have := finrank_positive_linear_recurrence_and_polynomial_bounds (F := (V.X o).F)
    rwa [(V.X o).finrank_eq] at this
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith
  have h2D : 2 * (D / (d + 2)) ≤ D := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hd.le hD.le]
  let y : μ → (V.X o).F := fun m => (V.C o).a m.1.2 - (V.C o).a m.1.1
  have hy0 : ∀ m, y m ≠ 0 := fun m => sub_ne_zero.mpr ((V.C o).injective.ne (Ne.symm m.2))
  have hyh : ∀ m, Height.logHeight₁ (y m) ≤ d * C * J := by
    intro m
    have h := size_from_height_scaled_le_iff.mp (hC o m.1.1 m.1.2)
    rw [hj_def, max_eq_right hJ1] at h
    change Height.logHeight₁ (y m) / (Module.finrank ℚ (V.X o).F : ℝ) ≤ C * J at h
    rw [(V.X o).finrank_eq, div_le_iff₀ hd] at h
    linarith
  set S' := (V.X o).S.image FinitePlace.mk with h_def_s_prime
  obtain ⟨U, h_bound_49, -, hUS, h_bound_120, h_choose_3⟩ :=
    hT.filtration_height_bound (V.X o).F μ y S' (d * (C : ℝ)) J R 1 r_nonneg one_pos hy0 hyh
  have hsum : ∑ w ∈ S', Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ d * (D / (d + 2)) * J := by
    refine (Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _).trans ?_
    simp only [FinitePlace.maximalIdeal_mk]
    have hdisc : 0 ≤ Real.log |(discr (V.X o).F : ℝ)| := by
      apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero (V.X o).F)
    have log_height_upper_bound_height_bounds_and_monotonicity := hsize
    simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.size, conductor_bound, (V.X o).finrank_eq] at log_height_upper_bound_height_bounds_and_monotonicity
    have hS : (∑ l ∈ (V.X o).S, Real.log (Ideal.absNorm l.asIdeal)) / d ≤ D / (d + 2) * J := by
      linarith
    rw [div_le_iff₀ hd] at hS
    linarith
  have h_log_height_eq_5 : Real.log U ≤ δ * J / (64 * n) := by
    have h1 : 2 * Fintype.card μ * (d * (C : ℝ)) * J / R ≤ D * J := by
      rw [div_le_iff₀ hR, ← h_k_def]
      linarith [mul_le_mul_of_nonneg_right k_div_r_nonneg j_squared_eq_neg_one]
    have h2 : d * (D / (d + 2)) * J ≤ D * J := by
      have : d * (D / (d + 2)) ≤ D := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      exact mul_le_mul_of_nonneg_right this j_squared_eq_neg_one
    have h3 : Real.log 3 ≤ D * J := by
      have h_g3_fixed : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith [mul_le_mul_of_nonneg_right h2D j_squared_eq_neg_one]
    have h4 : δ * J / (64 * n) = 3 * (D * J) := by
      rw [h_disc_eq]; field_simp; ring
    simp only [Nat.cast_one, Real.log_one] at h_choose_3
    linarith
  have h_nilpotent_3 : 4 * ((4 * n : ℕ) : ℝ) * Real.log 2 ≤ δ * J := by
    have linear_le_tower : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h_deriv_sum_bound : 2 ≤ D * J := by
      linarith [mul_le_mul_of_nonneg_right h2D j_squared_eq_neg_one]
    have delta_bound_degree : δ * J = 192 * n * (D * J) := by
      rw [h_disc_eq]; field_simp
    push_cast
    rw [delta_bound_degree]
    linarith [mul_le_mul_of_nonneg_left linear_le_tower hn.le, mul_le_mul_of_nonneg_left h_deriv_sum_bound hn.le]
  obtain ⟨q, norm_inv_two_rat_le_one, h_norm_bound_18, pow_le_base, -⟩ := hT.combined_exp_bound.2 (4 * n) δ J (by omega) h_nilpotent_3
  have h_log_inverse_eq : δ * J / (16 * n) ≤ Real.log q := by
    have := Real.log_le_log (Real.exp_pos _) h_norm_bound_18
    rw [Real.log_exp] at this
    convert this using 2
    push_cast; ring
  refine ⟨U, q, ?_⟩
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace (V.X o).F))
  refine
    { U_ge_two := ?_
      prime_pow_ge_two := norm_inv_two_rat_le_one
      small := fun l hl => ?_
      cubic_growth_dominance := fun w i j hij => ?_
      pow_le := ?_
      lam_bound_exp := fun i => ?_
      modified_energy_functional := ?_ }
  · have h := (h_bound_120 v).1
    rw [InfinitePlace.map_natCast] at h
    have : 1 < U := by exact_mod_cast h
    omega
  · obtain ⟨h1, h2⟩ := hUS _ (Finset.mem_image_of_mem _ hl)
    exact ⟨h1, fun i j hij => h2 ⟨(i, j), hij⟩⟩
  · have h := (h_bound_120 w).2 ⟨(i, j), hij⟩
    rwa [InfinitePlace.map_natCast] at h
  · have h : 2 * (4 * n) = 8 * (8 * s.σ.g - 8) := by omega
    rw [← h]
    exact pow_le_base
  · have hl := V.lam_pos_parameter_bounds_inequalities o i
    have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [← Real.exp_log hl, ← Real.exp_log (pow_pos zero_character_bounded_denominator A), Real.log_pow, Real.exp_le_exp]
    have h1 : Real.log (V.lam o i) ≤ M * J :=
      (le_abs_self _).trans ((is_homogeneous_2 i).trans (mul_le_mul_of_nonneg_right hM (by linarith)))
    have h3 : 0 ≤ δ * J / (16 * n) := by positivity
    have h4 : M * J = 16 * n * M / δ * (δ * J / (16 * n)) := by
      field_simp
    calc Real.log (V.lam o i) ≤ M * J := h1
      _ = 16 * n * M / δ * (δ * J / (16 * n)) := h4
      _ ≤ A * Real.log q := mul_le_mul hA h_log_inverse_eq h3 (by positivity)
  · have h : δ * J / (32 * n) = δ * J / (16 * n) - 2 * (δ * J / (64 * n)) := by
      field_simp; ring
    linarith

theorem reduced_family_structure.model_bounded.existence_of_bounded_approximation_for_valuation (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.model_bounded b) (hd : d ≤ b)
    {V : reduced_family_structure hT s d Ω} (hV : V.model_bounded b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b) :
    ∃ R A : ℕ, R ≤ iterated_99_composition G b ∧ A ≤ iterated_99_composition G b ∧ ∀ o, (iterated_99_composition G b : ℕ) * (V.X o).size ≤ V.J o →
      ∃ U q : ℕ, (V.C o).spectrum_parameters (V.lam o) ((m : ℝ)⁻¹ * V.J o) R A U q := by
  set n : ℕ := 8 * s.σ.g - 8 with n_def
  set r : ℕ := s.β.r with h_r_def
  have hg2 := s.σ.two_le
  have hgb := hs.model.genus_2
  have computable_bound_existence_established : r ≤ b := hs.branch.values
  have hb2 : b + 2 ≤ G^[2] b := hG.iterate_succ_strict_growth (hG.iterate_succ_strict_growth (hG.weight_dominate 0 le_rfl))
  set c : ℕ := G^[3] b with h_c_def
  have hc : 1000 * (b + 2) ≤ c := hG.entropy_subadditive (hG.thousand_le_double_iterate b) hb2
  have h4 : c ^ 4 ≤ G^[4] b := hG.two_pow_q_le_C le_rfl (by omega)
  obtain ⟨R, h_rho_def_2⟩ : ∃ R : ℕ, R = 384 * (r * r) * d * (2 * b + 1) * n * m + 1 := ⟨_, rfl⟩
  obtain ⟨A, set_a_def⟩ : ∃ A : ℕ, A = 16 * n * b * m := ⟨_, rfl⟩
  have h_eventually_bound_2 : R ≤ iterated_99_composition G b := by
    have h7 : c ^ 7 ≤ G^[4] b := hG.two_pow_q_le_C le_rfl (by omega)
    refine hG.bounded_iterate_implies_one_step (n := 5) (by norm_num) (h_rho_def_2 ▸ hG.iterate_succ_strict_growth (h7.trans' ?_))
    calc 384 * (r * r) * d * (2 * b + 1) * n * m ≤ c * (c * c) * c * c * c * c := by
          gcongr <;> omega
      _ = c ^ 7 := by ring
  have h_single_le_sum : A ≤ iterated_99_composition G b := by
    refine hG.bounded_iterate_implies_one_step (n := 4) (by norm_num) (set_a_def ▸ h4.trans' ?_)
    calc 16 * n * b * m ≤ c * c * c * c := by gcongr <;> omega
      _ = c ^ 4 := by ring
  have h_factorial_bound_2 : 192 * n * m * (d + 2) ≤ iterated_99_composition G b := by
    refine hG.bounded_iterate_implies_one_step (n := 4) (by norm_num) (h4.trans' ?_)
    calc 192 * n * m * (d + 2) ≤ c * c * c * c := by gcongr <;> omega
      _ = c ^ 4 := by ring
  refine ⟨R, A, h_eventually_bound_2, h_single_le_sum, fun o ho => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have quadratic_form_real_part_nonnegativity : 0 < n := by omega
  refine existence_small_resolution V (C := b + b + 1) (M := b) (inv_pos.mpr hm0)
    (fun o i j => ((make_size_from_height_scaled _ _).size_sub_inequality _ _).trans
      (by have := hV.model_bounded_2.value o i; have := hV.model_bounded_2.value o j; omega))
    hV.lift_to_QD (by omega) ?_ ?_ o ?_
  · rw [le_mul_inv_iff₀ hm0, h_rho_def_2]
    push_cast
    linarith
  · rw [div_inv_eq_mul, set_a_def]
    push_cast
    exact le_of_eq (by ring)
  · have hs0 : 0 ≤ (V.X o).size := zero_le_one.trans (V.X o).size_L_at_least_one
    have h_pos_n : 0 < 192 * n * m * (d + 2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) quadratic_form_real_part_nonnegativity) hm) (by omega)
    have hN : ((192 * n * m * (d + 2) : ℕ) : ℝ) ≤ (iterated_99_composition G b : ℕ) := by exact_mod_cast h_factorial_bound_2
    have e : (m : ℝ)⁻¹ / (192 * n) / (d + 2) * V.J o = V.J o / ((192 * n * m * (d + 2) : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [e, le_div_iff₀ (by exact_mod_cast h_pos_n)]
    linarith [mul_le_mul_of_nonneg_right hN hs0]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
