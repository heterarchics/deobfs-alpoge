import Proofs.matrix_ring_hom_properties

set_option autoImplicit false
noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem equiv_mod_iff_map_eq {N : ℤ} {x y : Matrix ι ι ℤ} : approx_mod_integer N x y ↔ ∃ m : Matrix ι ι ℤ, x = y + N • m := by
  refine ⟨fun h => ?_, fun ⟨m, h⟩ i j => ⟨m i j, by simp [h]⟩⟩
  choose m hm using h
  exact ⟨of m, Matrix.ext fun i j => (sub_eq_iff_eq_add'.1 (hm i j))⟩

theorem equiv_conj_mul {N : ℤ} {u v x y z : Matrix ι ι ℤ} (h : approx_mod_integer N (v * x) (y * v)) (h' : approx_mod_integer N (u * y) (z * u)) :
    approx_mod_integer N (u * v * x) (z * (u * v)) := by
  obtain ⟨m, h⟩ := equiv_mod_iff_map_eq.1 h
  obtain ⟨m', h'⟩ := equiv_mod_iff_map_eq.1 h'
  refine equiv_mod_iff_map_eq.2 ⟨u * m + m' * v, ?_⟩
  rw [mul_assoc, h, mul_add, ← mul_assoc, h', add_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  abel

theorem integer_trace_preserved_on_closure {S : Set (Matrix ι ι ℤ)} {y : Matrix ι ι ℚ} (h : ∀ a ∈ S, ∃ z : ℤ, (y * int_matrix_to_rat_bilinear_form_shift_operator a).trace = z) :
    ∀ a ∈ AddSubgroup.closure S, ∃ z : ℤ, (y * int_matrix_to_rat_bilinear_form_shift_operator a).trace = z := by
  intro a ha
  induction ha using AddSubgroup.closure_induction with
  | mem a ha => exact h a ha
  | zero => exact ⟨0, by simp [int_matrix_to_rat_bilinear_form_shift_operator]⟩
  | add a b _ _ p q =>
    obtain ⟨z, p⟩ := p
    obtain ⟨w, q⟩ := q
    exact ⟨z + w, by rw [int_to_rat_matrix_add, mul_add, trace_add, p, q, Int.cast_add]⟩
  | neg a _ p =>
    obtain ⟨z, p⟩ := p
    exact ⟨-z, by rw [int_to_rat_matrix_neg, mul_neg, trace_neg, p, Int.cast_neg]⟩

omit [Fintype ι] in
theorem single_id (i j : ι) : int_matrix_to_rat_bilinear_form_shift_operator (single i j 1) = single i j 1 := by
  ext a b
  simp [int_matrix_to_rat_bilinear_form_shift_operator, single]

theorem denominator_bound_transfer {U : Submodule ℚ (Matrix ι ι ℚ)} {q R : ℕ} (h : dense_predicate (U : Set (Matrix ι ι ℚ)) q) (cross_ratio_field : 0 < R)
    (H : ∀ x, int_matrix_to_rat_bilinear_form_shift_operator x ∈ U → (∀ y, int_matrix_to_rat_bilinear_form_shift_operator y ∈ U → (q : ℤ) ∣ (x * y).trace) → ∀ i j, (q : ℤ) ∣ R * x i j) :
    dense_predicate (U : Set (Matrix ι ι ℚ)) R := by
  refine ⟨cross_ratio_field, fun A => ?_⟩
  obtain ⟨B, hB, h2⟩ := h.2 A
  have q0 : (q : ℚ) ≠ 0 := by exact_mod_cast h.1.ne'
  choose m hm using H B hB fun y hy => ⟨(A * y).trace, by
    have := h2 _ hy
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, ← int_to_rat_matrix_mul, ← int_to_rat_matrix_mul, int_to_rat_matrix_trace, int_to_rat_matrix_trace, smul_eq_mul,
      sub_eq_zero] at this
    exact_mod_cast this.symm⟩
  have e : int_matrix_to_rat_bilinear_form_shift_operator (of m) = ((R : ℚ) / q) • int_matrix_to_rat_bilinear_form_shift_operator B := by
    ext i j
    have : (R : ℚ) * B i j = q * m i j := by exact_mod_cast hm i j
    simp only [int_matrix_to_rat_bilinear_form_shift_operator, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this
  refine ⟨of m, e ▸ U.smul_mem _ hB, fun Y hY => ?_⟩
  rw [e, show (R : ℚ) • int_matrix_to_rat_bilinear_form_shift_operator A = ((R : ℚ) / q) • (q : ℚ) • int_matrix_to_rat_bilinear_form_shift_operator A by rw [smul_smul, div_mul_cancel₀ _ q0], ← smul_sub,
    Matrix.smul_mul, trace_smul, h2 Y hY, smul_zero]

theorem main_theorem_dim_one {C : Submodule ℚ (Matrix ι ι ℚ)} {pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ} {δ : ℕ} {Y : ℝ}
    (δ0 : 0 < δ) (m1 : ∀ x, pr x ∈ C) (rho_inv_mul_eq_one : ∀ x ∈ C, pr x = x)
    (galois_division_valuation : ∀ i j a b, δ * |(pr (single i j 1) a b : ℝ)| ≤ Y)
    (H : ∀ i j a b, ∃ z : ℤ, δ * pr (single i j 1) a b = z) : choice_admissibility (C : Set (Matrix ι ι ℚ)) Y := by
  intro x hx
  choose z hz using H
  rw [← rho_inv_mul_eq_one x hx, matrix_eq_sum_single x]
  simp only [map_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show single i j (x i j) = (x i j / δ) • (δ : ℚ) • single i j (1 : ℚ) by
    rw [smul_smul, div_mul_cancel₀ _ (by positivity), smul_single, smul_eq_mul, mul_one], map_smul, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨C.smul_mem _ (m1 _), of (z i j), Matrix.ext (hz i j),
    fun a b => le_of_eq_of_le ?_ (galois_division_valuation i j a b)⟩)
  rw [of_apply, show (z i j a b : ℝ) = δ * (pr (single i j 1) a b : ℝ) by exact_mod_cast (hz i j a b).symm,
    abs_mul, Nat.abs_cast]

theorem bounded_height_and_index_main_implication (c0 : valuation_etale_compatibility) (term_one_x : bounded_height_and_index) (total_scale : flattening_exists) (s_eq_lam : lie_subalgebra_divisibility_bound_bilinear_form_shift_operator_3) (e2 : grid_pair) (phi_preserves_sum_condition : lie_adjugation_intertwining) (bounded_rational_projection_from_linear_map : weight_decomposition_proximity) : valuation_integrality_spectral := by
  intro ι _ _
  obtain ⟨a1, term_one_x⟩ := term_one_x ι
  obtain ⟨a2, total_scale⟩ := total_scale ι
  obtain ⟨c, s_eq_lam⟩ := s_eq_lam ι
  obtain ⟨a3, phi_preserves_sum_condition⟩ := phi_preserves_sum_condition ι
  obtain ⟨a_le_t_minus_invR_times_J_with_Q, bounded_rational_projection_from_linear_map⟩ := bounded_rational_projection_from_linear_map ι
  refine ⟨(a3 + a_le_t_minus_invR_times_J_with_Q + 2) * a2 + (c.factorial + (a3 + (a3 + a_le_t_minus_invR_times_J_with_Q + 2) * a1)) * c, ?_⟩
  intro E J θ k _ η X 𝔫 q T D hE zero_not_in_domain_I left_kernel_of_one_minus_eps pf mt eval_composed_with_w_nonzero G
  obtain ⟨C, env⟩ := e2 ι E J T.map_aeval_2
  obtain ⟨pr, e, e0, m1, rho_inv_mul_eq_one, implication_chain_14, galois_division_valuation, transfer_integral_closure, galois_analytic_div⟩ := bounded_rational_projection_from_linear_map E J X C T.map_aeval_2 hE zero_not_in_domain_I left_kernel_of_one_minus_eps env
  have q0 := eval_composed_with_w_nonzero.1
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Set (Matrix ι ι ℤ), ∀ u, u ∈ 𝒰 ↔ (IsCoprime u.det q ∧
    setwise_intertwiner_property (𝔫 : Set (Matrix ι ι ℚ)) q u) ∧ commuting_intertwiner_property J (e * (e * q)) u := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨δ, δ0, hδ, H⟩ := phi_preserves_sum_condition E J θ k η X C (AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m)) (e * q)
    T D hE zero_not_in_domain_I left_kernel_of_one_minus_eps env (by positivity) (fun z => AddSubgroup.subset_closure (.inr ⟨z, rfl⟩))
    (AddSubgroup.subset_closure (.inl ((hU 1).2 ⟨⟨by simp [isCoprime_one_left], fun x hx =>
      ⟨x, hx, fun i j => by simp⟩⟩, fun ψ _ i j => by simp⟩))) fun σ hσ N theta_nonvanishing_bound => by
      have p : 0 < e * (e * q) := by positivity
      obtain ⟨u, curry_pair, u1, primrec_snd_unpair⟩ := G σ hσ (N * (e * (e * q))) (by positivity)
      have d1 : (e * (e * q) : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
      have d2 : (q : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N * e * e, by push_cast; ring⟩
      have u0 := ((c0 ι E θ σ u _ (by positivity)).2 T.map_aeval_2.teichm_ller_lift curry_pair).of_isCoprime_of_dvd_right
        ((d2.pow two_ne_zero).mul_left 2)
      refine ⟨u, (c0 ι E θ σ u N theta_nonvanishing_bound).1 _ p curry_pair, fun a ha => ?_⟩
      refine (AddSubgroup.mem_comap (f := AddMonoidHom.mulLeft u)).1 ((AddSubgroup.closure_le _).2 ?_ ha)
      rintro v (ratio_le_sum_cross | ⟨m, rfl⟩)
      · obtain ⟨⟨v0, v1⟩, v2⟩ := (hU v).1 ratio_le_sum_cross
        refine AddSubgroup.subset_closure (.inl ((hU (u * v)).2 ⟨⟨det_mul u v ▸ u0.mul_left v0, fun x hx => ?_⟩,
          fun ψ h => equiv_conj_mul (v2 ψ h) fun i j => d1.trans (u1 ψ h i j)⟩))
        obtain ⟨y, hy, h1⟩ := v1 x hx
        obtain ⟨z, hz, h2⟩ := primrec_snd_unpair y hy
        exact ⟨z, hz, equiv_conj_mul h1 fun i j => d2.trans (h2 i j)⟩
      · exact AddSubgroup.subset_closure (.inr ⟨u * m, (Matrix.mul_smul u _ m).symm⟩)
  clear phi_preserves_sum_condition bounded_rational_projection_from_linear_map G
  have K : ∀ (l : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (lᵀ * E * u).trace) →
      ∀ a ∈ AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m),
        ∃ z : ℤ, ((pr ((r : ℚ)⁻¹ • int_matrix_to_rat_bilinear_form_shift_operator l))ᵀ * int_matrix_to_rat_bilinear_form_shift_operator E * int_matrix_to_rat_bilinear_form_shift_operator a).trace = z := fun l r linear_map_precompose_q hl => integer_trace_preserved_on_closure fun a ha => by
    have poly_f : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos linear_map_precompose_q q0).ne'
    have h_dvd_q : (r : ℤ) ∣ q := by exact_mod_cast linear_map_precompose_q
    obtain ⟨b, hb, z, hz⟩ : ∃ b, pr (int_matrix_to_rat_bilinear_form_shift_operator a) = int_matrix_to_rat_bilinear_form_shift_operator b ∧ (r : ℤ) ∣ (lᵀ * E * b).trace := by
      obtain ha | ⟨m, rfl⟩ := ha
      · obtain ⟨m, hm⟩ := galois_analytic_div _ a ((hU a).1 ha).2
        refine ⟨_, hm, ?_⟩
        rw [mul_add, trace_add, Matrix.mul_smul, trace_smul]
        exact (hl a ha).add ((h_dvd_q.mul_left _).mul_right _)
      · obtain ⟨z, hz⟩ := transfer_integral_closure m
        refine ⟨(q : ℤ) • z, ?_, ?_⟩
        · beta_reduce
          rw [← natCast_zsmul, int_to_rat_matrix_smul, int_to_rat_matrix_smul, map_smul, ← hz, smul_smul]
          push_cast
          rw [mul_comm]
        · rw [Matrix.mul_smul, trace_smul]
          exact h_dvd_q.mul_right _
    refine ⟨z, ?_⟩
    rw [implication_chain_14, hb, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, show (int_matrix_to_rat_bilinear_form_shift_operator l)ᵀ = int_matrix_to_rat_bilinear_form_shift_operator lᵀ from rfl,
      ← int_to_rat_matrix_mul, ← int_to_rat_matrix_mul, int_to_rat_matrix_trace, hz, smul_eq_mul]
    push_cast
    field_simp
  replace H : ∀ (x : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (u * x).trace) → ∀ y,
      ∃ z : ℤ, δ * (int_matrix_to_rat_bilinear_form_shift_operator x * pr (int_matrix_to_rat_bilinear_form_shift_operator y)).trace = r * z := fun x r linear_map_precompose_q hx y => by
    have poly_f : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos linear_map_precompose_q q0).ne'
    have ex : (-(x * E))ᵀᵀ * E = x := by rw [transpose_transpose, neg_mul, mul_assoc, hE.1, mul_neg, mul_one, neg_neg]
    obtain ⟨z, hz⟩ := H _ (m1 _) _ (m1 _) (K (-(x * E))ᵀ r linear_map_precompose_q fun u hu => by
      rw [ex, trace_mul_comm]
      exact hx u hu) (K y 1 (one_dvd q) fun u _ => by simp)
    refine ⟨z, ?_⟩
    rw [implication_chain_14, rho_inv_mul_eq_one _ (m1 _), transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      show (int_matrix_to_rat_bilinear_form_shift_operator (-(x * E))ᵀ)ᵀ = int_matrix_to_rat_bilinear_form_shift_operator (-(x * E))ᵀᵀ from rfl, ← int_to_rat_matrix_mul, ex, Nat.cast_one, inv_one, one_smul,
      smul_eq_mul] at hz
    rw [← hz]
    field_simp
  clear K
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have eta_pos := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  have ideal_comap_inl : X + 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  generalize Module.finrank ℚ k + η + X + 2 = p at p2 ideal_comap_inl hδ ⊢
  have gaussian_sum := main_theorem_dim_one (C := Subalgebra.toSubmodule C) (Y := p ^ (a3 + a_le_t_minus_invR_times_J_with_Q)) δ0 m1 rho_inv_mul_eq_one (fun i j a b => by
      rw [pow_add]
      exact mul_le_mul hδ ((galois_division_valuation i j a b).trans (pow_le_pow_left₀ (by linarith) ideal_comap_inl _)) (abs_nonneg _) (by positivity))
    fun i j a b => by
      simpa [single_id, trace_single_mul] using H (single b a 1) 1 (one_dvd q) (fun u _ => by simp) (single i j 1)
  have indexed_family_pullback_along_sigma : ∀ n, (p ^ (a3 + a_le_t_minus_invR_times_J_with_Q) + 2) ^ n ≤ p ^ ((a3 + a_le_t_minus_invR_times_J_with_Q + 2) * n) := fun n => by
    have : 1 ≤ p ^ (a3 + a_le_t_minus_invR_times_J_with_Q) := one_le_pow₀ (by linarith)
    rw [pow_mul, pow_add p _ 2]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (p - 2)]) n
  obtain ⟨N, discriminant_of_z, hN⟩ := (term_one_x _ _ (by positivity) gaussian_sum).2 env.nd
  have theta_nonvanishing_bound := discriminant_of_z.1
  refine ⟨(total_scale _ (by positivity)).1 _ _ ((indexed_family_pullback_along_sigma a2).trans (pow_le_pow_right₀ (by linarith) (by omega))) ?_,
    (c.factorial * (δ * N)) ^ c, denominator_bound_transfer (U := 𝔫.toSubmodule) eval_composed_with_w_nonzero (by positivity)
      (s_eq_lam 𝔫 q _ 𝒰 pf q0 (by positivity) (fun u hu => ((hU u).1 hu).1) fun r linear_map_precompose_q x hx h i j => ?_), ?_⟩
  · rw [env.center_submodule]
    exact ((total_scale _ (by positivity)).2.2 _ ⊥ gaussian_sum fun x hx => hx ▸ Submodule.zero_mem _).2.2
  · obtain ⟨B, hB, h2⟩ := discriminant_of_z.2 (single j i 1)
    obtain ⟨z, hz⟩ := H x r linear_map_precompose_q h B
    have := h2 _ (env.mt _ (mt _ hx))
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, single_id, trace_single_mul, sub_eq_zero] at this
    rw [rho_inv_mul_eq_one _ hB, trace_mul_comm, ← this] at hz
    simp only [int_matrix_to_rat_bilinear_form_shift_operator, map_apply, smul_eq_mul, one_mul, ← mul_assoc] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul, pow_add, pow_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (nat_le_pow_of_two_le_bilinear_form_shift_operator p2 _) (mul_le_mul hδ (hN.trans (indexed_family_pullback_along_sigma a1))
      (by positivity) (by positivity)) (by positivity) (by positivity)) c

end bilinear_form_shift_operator
