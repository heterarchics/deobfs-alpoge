import Proofs.lie_ideal_theta_series

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.matrix_bound_from_data
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem inf_and_closed_under_conjunction {P Q : ℕ → Prop} (p : chain_threshold_structure P) (q : chain_threshold_structure Q) : chain_threshold_structure fun M => P M ∧ Q M := by
  obtain ⟨a, ha, p⟩ := p
  obtain ⟨b, hb, q⟩ := q
  exact ⟨a * b, by positivity, fun M h d =>
    ⟨p M h ((dvd_mul_right a b).trans d), q M h ((dvd_mul_left b a).trans d)⟩⟩

theorem inf_closed_under_implication {P Q : ℕ → Prop} (p : chain_threshold_structure P) (h : ∀ M, 0 < M → P M → Q M) : chain_threshold_structure Q :=
  p.imp fun _ p => ⟨p.1, fun M a b => h M a (p.2 M a b)⟩

theorem sum_bounded_by_pow {p x y : ℝ} (hp : 2 ≤ p) {a b : ℕ} (hx : x ≤ p ^ a) (hy : y ≤ p ^ b) :
    x + y ≤ p ^ (a + b + 1) := by
  have h1 : p ^ a ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : p ^ b ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : 0 < p ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem pow_le_pow_of_le_pow {p x : ℝ} (h : 0 ≤ x) {a : ℕ} (hx : x ≤ p ^ a) (c : ℕ) : x ^ c ≤ p ^ (a * c) :=
  (pow_le_pow_left₀ h hx c).trans_eq (pow_mul p a c).symm

theorem bounded_specialization_main : second_main_implication_statement := by
  intro main_hypotheses_implication_lie_lattice_entry_bounds esymm_small_valuation_identity_gaussian_sum_period_domain monoid_inequality_bound lt ht g
  refine inf_closed_under_implication (inf_and_closed_under_conjunction (monoid_inequality_bound g) (inf_and_closed_under_conjunction (lt g) (ht g))) ?_
  rintro M hM ⟨⟨c₁, monoid_inequality_bound⟩, ⟨c₂, lt⟩, c₃, ht⟩
  have key : ∀ r : ℕ, ∃ b : ℕ, ∀ (τ : valuation_ring_structure g) k, closure_under_ops_analytic_closure_operations M k τ → Module.finrank ℚ (minimal_sub_object τ) < r →
      ∃ N, low_rank_decomposition_circuit_complexity_encoding_3 τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, ih⟩ := ih
      obtain ⟨b', hb⟩ := esymm_small_valuation_identity_gaussian_sum_period_domain.2 ((1 + c₃ + 1 + 1 + 1) * c₁ +
        (c₃ + (1 + (c₃ + 1 + 1) * c₂ + 1 + 1) * b + 1 + 1 + 1) * c₂)
      refine ⟨b', fun τ k hk hr => ?_⟩
      have e := (main_hypotheses_implication_lie_lattice_entry_bounds g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, alg_closed_val_extension_root, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := monoid_inequality_bound τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((pow_le_pow_of_le_pow (by positivity)
          (sum_bounded_by_pow p2 (sum_bounded_by_pow p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((main_hypotheses_implication_lie_lattice_entry_bounds g τ hk.1).2.2.2.2 𝔫 alg_closed_val_extension_root nm nn) nm n0 nd
        obtain ⟨N₁, c1, box_power⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₃ + 1 + 1) * c₂) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ c₂ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (pow_le_pow_of_le_pow (by positivity) (sum_bounded_by_pow p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast box_power).trans
          (pow_le_pow_of_le_pow (by positivity) (sum_bounded_by_pow p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₂ by exact_mod_cast hN').trans ((pow_le_pow_of_le_pow (by positivity)
          (sum_bounded_by_pow p2 (sum_bounded_by_pow p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, key⟩ := key (Module.finrank ℚ (real_matrix g ℚ) + 1)
  refine ⟨(8 * M ^ 2 + 2) ^ b, b, fun d τ hτ hd => ?_⟩
  obtain ⟨d0, k, hk, prod_map_scalar_id⟩ := esymm_small_valuation_identity_gaussian_sum_period_domain.1 g M d τ hM hτ hd
  obtain ⟨N, ⟨𝔥, a, D⟩, hN⟩ := key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (minimal_sub_object τ).toSubmodule))
  refine ⟨𝔥, N, a.1, (main_hypotheses_implication_lie_lattice_entry_bounds g τ hτ).2.1 𝔥 a, D, hN.trans ?_⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem norm_inv_unit {g : ℕ} (γ : multiplicative_submultiplicative g) : int_to_rat_matrix γ⁻¹.1 * int_to_rat_matrix γ.1 = 1 :=
  ((Int.castRingHom ℚ).mapMatrix.map_mul _ _).symm.trans (by
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, map_one])

theorem action_inv_right (sum_type_cardinality_bound : inductive_hypothesis) {g : ℕ} (γ : multiplicative_submultiplicative g) {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) : H_det_one γ⁻¹.1 (H_det_one γ.1 τ) = τ := by
  obtain ⟨l1, sum_type_cardinality_bound, H1_pi_plus_terms_le_exp_T, cp_log_q_times_H1_pi_le_q_times⟩ := sum_type_cardinality_bound g
  rw [l1, l1, ← ((cp_log_q_times_H1_pi_le_q_times _ (sum_type_cardinality_bound γ).1).2 τ h).2.2 _ (sum_type_cardinality_bound γ⁻¹).1, norm_inv_unit, (H1_pi_plus_terms_le_exp_T τ).1]

theorem ex_pow_monotone {m : ℕ} (m0 : 0 < m) : ex (1 / (8 * ((4 * m : ℕ) : ℂ) ^ 2)) ^ (2 * (4 * m) ^ 2) = I := by
  have : (m : ℂ) ≠ 0 := by exact_mod_cast m0.ne'
  rw [ex, ← exp_nat_mul]
  convert exp_pi_div_two_mul_I using 2
  push_cast
  field_simp
  ring

theorem main_theorem_hypotheses_imply_continuity_estimate : main_theorem_hypotheses_gaussian_sum_period_domain := by
  intro base red sum_type_cardinality_bound counting_function_upper_bound_choice_cardinality_bounds field_descent_valuation_3 period_domain_gaussian_sum_triple_product d2 d0 d3 bounded_height_and_index_main_implication g1 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result main_hypotheses_implication_lie_lattice_entry_bounds secondary_hypotheses_implication g
  obtain ⟨c, c0, red⟩ := red g
  refine inf_closed_under_implication (inf_and_closed_under_conjunction (base g c c0) (g1 g)) ?_
  rintro M hM ⟨⟨⟨m, rfl⟩, 𝒯, B⟩, g1⟩
  obtain ⟨C, integer_null_vector_existence_result⟩ := integer_null_vector_existence_result g _ c 𝒯 B c0
  obtain ⟨κ, secondary_hypotheses_implication⟩ := secondary_hypotheses_implication g c c0
  obtain ⟨a, bounded_height_and_index_main_implication⟩ := bounded_height_and_index_main_implication (fin_g_coproduct g)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|C| + (g + Fintype.card (fin_g_coproduct g))) (one_lt_two (α := ℝ))
  suffices h : ∀ (τ : valuation_ring_structure g) k η, hermite_reduction_conditions c τ → closure_under_ops_analytic_closure_operations (4 * m) k τ → bounded_growth_embeddings (4 * m) k τ η → ∃ N, low_rank_decomposition_circuit_complexity_encoding_3 τ N ∧
      (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ (((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ) by
    refine ⟨((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ, fun τ k η hk hh => ?_⟩
    obtain ⟨γ, hγ⟩ := red τ hk.1
    have t := (analytic_zeta_polynomial_dependence_result g γ τ).2 _ c 𝒯 k B hM hk
    obtain ⟨N, cN, hN⟩ := h _ k η hγ t.1 (t.2 η hh)
    exact ⟨N, action_inv_right sum_type_cardinality_bound γ hk.1 ▸ (analytic_zeta_polynomial_dependence_result g γ⁻¹ _).1 N cN, hN⟩
  intro τ k η hr hk hh
  have left_kernel_of_one_minus_eps := integer_null_vector_existence_result τ k η hr hk hh
  obtain ⟨eta_pos, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (main_hypotheses_implication_lie_lattice_entry_bounds g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (counting_function_upper_bound_choice_cardinality_bounds g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (period_domain_gaussian_sum_triple_product g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := ex_pow_monotone m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-cast_to_complex τ) _ s s0).2.1 g (d2 g τ hk.1)) hI eta_pos (fun c => by
    have : (s • theta_series_sum_theta_series_lie_algebra τ) (bilinear_form_shift_operator.pair_of_fin2 c) = s * rational_theta_series (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [rational_theta_series, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [bilinear_form_shift_operator.pair_of_fin2]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have h_finrank_nonneg_2 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := bounded_height_and_index_main_implication _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (period_domain_gaussian_sum_triple_product g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (left_kernel_of_one_minus_eps i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((field_descent_valuation_3 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | cast_to_complex τ ∈ real_span_lie 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-cast_to_complex τ) _ _ t0).2.2 _ _ ((d0 _ _ (-cast_to_complex τ) _ s s0).2.2 _ _ fun σ hσ N theta_nonvanishing_bound => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have adjugate_times_eval : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (eta2_over_eta3_cubed g σ τ u N mk theta_nonvanishing_bound).1, fun ψ h i j => adjugate_times_eval.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((eta2_over_eta3_cubed g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => adjugate_times_eval.trans (h.2 i j)⟩))
  obtain ⟨N', cN, hN'⟩ := secondary_hypotheses_implication 𝔩 τ N _ hr hl hN bN S
  refine ⟨N', cN, hN'.trans ?_⟩
  have p2 : 2 ≤ Module.finrank ℚ k + η + 2 := by linarith
  have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have perm_cond_apply : η ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have one_point_to_k : (Module.finrank ℚ k + 1) * η + 1 ≤ (Module.finrank ℚ k + η + 2) ^ 2 := by nlinarith
  generalize Module.finrank ℚ k + η + 2 = p at p2 pd perm_cond_apply one_point_to_k ⊢
  have p1 : 2 ≤ p ^ 1 := by simpa
  have sum_of_coefficients : (2 : ℝ) ^ n ≤ p ^ n := pow_le_pow_left₀ (by norm_num) p2 n
  have g_at_base : (0 : ℝ) ≤ g + Fintype.card (fin_g_coproduct g) := by positivity
  refine pow_le_pow_of_le_pow (by positivity) (sum_bounded_by_pow p2 (pow_le_pow_of_le_pow (by positivity) (sum_bounded_by_pow p2 (sum_bounded_by_pow p2
    (sum_bounded_by_pow p2 pd ?_) ?_) p1) _) p1) _
  · rw [add_assoc]
    exact sum_bounded_by_pow p2 perm_cond_apply (by linarith [abs_nonneg C])
  · rw [pow_add]
    exact mul_le_mul (by linarith) one_point_to_k x0 (by positivity)

theorem abs_sum_mul_le_card_mul {κ : Type} [Fintype κ] {f : κ → ℤ} {b : ℤ} (h : ∀ i, |f i| ≤ b) :
    |∑ i, f i| ≤ Fintype.card κ * b :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun q _ => h q).trans_eq (by simp))

theorem trace_bound_by_card_pow {g : ℕ} (v : indexed_function g ℤ) {b : ℤ} (ratio_le_sum_cross : ∀ p q, |v p q| ≤ b) :
    |(primrec_fst_of_tuple v (J (Fin g) ℤ) * primrec_fst_of_tuple v (J (Fin g) ℤ)).trace| ≤ Fintype.card (fin_g_coproduct g) ^ 6 * b ^ 2 := by
  have left_kernel_of_one_minus_eps : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := by
    rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have ht : ∀ i j, |primrec_fst_of_tuple v (J (Fin g) ℤ) i j| ≤ Fintype.card (fin_g_coproduct g × fin_g_coproduct g) * b := fun i j => by
    rw [primrec_fst_of_tuple, of_apply]
    refine abs_sum_mul_le_card_mul fun q => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (left_kernel_of_one_minus_eps _ _)).trans (ratio_le_sum_cross _ _)
  generalize primrec_fst_of_tuple v (J (Fin g) ℤ) = t at ht
  simp only [Matrix.trace, diag_apply, mul_apply]
  refine (abs_sum_mul_le_card_mul fun i => abs_sum_mul_le_card_mul (b := (Fintype.card (fin_g_coproduct g × fin_g_coproduct g) * b) ^ 2) fun j => ?_).trans_eq ?_
  · rw [abs_mul, sq]
    exact mul_le_mul (ht i j) (ht j i) (abs_nonneg _) ((abs_nonneg _).trans (ht i j))
  · rw [Fintype.card_prod]
    push_cast
    ring

theorem nat_exp_growth_bound {X A B C κ s : ℕ} (h : s ≤ (X + B * (A * X ^ 2) ^ 2 + 2) ^ κ) :
    C * s ≤ (X + 2) ^ (C + (B * A ^ 2 + 4 + 1) * κ) := by
  have k : ∀ n : ℕ, n < (X + 2) ^ n := fun n => Nat.lt_pow_self (by omega)
  rw [pow_add, pow_mul]
  refine Nat.mul_le_mul (k C).le (h.trans (Nat.pow_le_pow_left ?_ κ))
  have h1 : B * (A * X ^ 2) ^ 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := by
    rw [pow_add, show B * (A * X ^ 2) ^ 2 = B * A ^ 2 * X ^ 4 by ring]
    exact Nat.mul_le_mul (k _).le (Nat.pow_le_pow_left (by omega) 4)
  have h2 : X + 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := Nat.le_self_pow (by omega) _
  rw [pow_succ (X + 2)]
  nlinarith

theorem conditional_theorem_norm_height_galois_property : main_conditional_theorem_transfer_structure_congruence := by
  intro base red sum_type_cardinality_bound action_preserves_subspace_and_rank phi_one_is_lift g1 analytic_zeta_polynomial_dependence_result t1 t2 bound_on_bind_one_pow_height_bound_parameters symplectic_action_implies_matrix_en height_decrease_and_nor_bound_conclusion relation_implies_algebraicity_lie_lattice_entry_bounds g
  obtain ⟨c, c0, red⟩ := red g
  refine inf_closed_under_implication (inf_and_closed_under_conjunction (base g c c0) (g1 g)) ?_
  rintro M hM ⟨⟨-, 𝒯, B⟩, g1⟩
  obtain ⟨C, phi_one_is_lift⟩ := phi_one_is_lift g c c0
  obtain ⟨A, hA⟩ := exists_nat_ge C
  obtain ⟨κ, bound_on_bind_one_pow_height_bound_parameters⟩ := bound_on_bind_one_pow_height_bound_parameters g c c0
  obtain ⟨C₄, symplectic_action_implies_matrix_en⟩ := symplectic_action_implies_matrix_en g M c 𝒯 B hM
  obtain ⟨κ', relation_implies_algebraicity_lie_lattice_entry_bounds⟩ := relation_implies_algebraicity_lie_lattice_entry_bounds g
  refine ⟨C₄ + (Fintype.card (fin_g_coproduct g) ^ 6 * A ^ 2 + 4 + 1) * κ + κ', fun τ₀ k h_bound_33 X hk₀ h_pos_inv_lam_pow h_subfield_le b0_minus_c_mul_b1_ne_zero h_remaining_21 => ?_⟩
  obtain ⟨γ, hr⟩ := red τ₀ hk₀.1
  have hk := ((analytic_zeta_polynomial_dependence_result g γ τ₀).2 M c 𝒯 k B hM hk₀).1
  obtain ⟨e1, e2, phi_preserves_sum_condition⟩ := action_preserves_subspace_and_rank g _ ((sum_type_cardinality_bound g).2.1 γ).1
  obtain ⟨𝔫, conjugate_clm⟩ := e1 h_bound_33
  have cm := (e2 τ₀ hk₀.1).1
  have sc_inv_lam_pow_c := ((phi_preserves_sum_condition _ _ conjugate_clm).2.2 τ₀ hk₀.1).2.1 h_pos_inv_lam_pow
  have de := (phi_preserves_sum_condition _ _ conjugate_clm).2.1 γ rfl X h_remaining_21
  have G_composition := (phi_preserves_sum_condition _ _ cm).1
  have fn := (phi_preserves_sum_condition _ _ conjugate_clm).1
  rw [← (sum_type_cardinality_bound g).1] at cm sc_inv_lam_pow_c G_composition
  have back := fun N h => action_inv_right sum_type_cardinality_bound γ hk₀.1 ▸ (analytic_zeta_polynomial_dependence_result g γ⁻¹ (H_det_one γ.1 τ₀)).1 N h
  have term_inv : int_to_rat_matrix γ.1 * int_to_rat_matrix γ⁻¹.1 = 1 := mul_eq_one_comm.1 (norm_inv_unit γ)
  have le : 𝔫 ≤ minimal_sub_object (H_det_one γ.1 τ₀) := fun Y hY => by
    have e : int_to_rat_matrix γ.1 * (int_to_rat_matrix γ⁻¹.1 * Y * int_to_rat_matrix γ.1) * (int_to_rat_matrix γ.1)⁻¹ = Y := by
      rw [inv_eq_right_inv term_inv, ← mul_assoc, ← mul_assoc, term_inv, one_mul, mul_assoc, term_inv, mul_one]
    exact e ▸ (cm _).1 (h_subfield_le ((conjugate_clm _).2 (e.symm ▸ hY)))
  have ne : 𝔫 ≠ ⊥ := by
    rintro rfl
    refine b0_minus_c_mul_b1_ne_zero (LieSubalgebra.toSubmodule_injective (Submodule.finrank_eq_zero.1 (fn.symm.trans ?_)))
    exact finrank_bot ℚ (real_matrix g ℚ)
  generalize H_det_one γ.1 τ₀ = τ at *
  obtain ⟨v, ratio_le_sum_cross, option_elim_selector⟩ := phi_one_is_lift 𝔫 τ X hr sc_inv_lam_pow_c.1 de
  obtain ⟨τ₁, w, sum_inl_extension⟩ := t1 g 𝔫 τ X _ sc_inv_lam_pow_c.1 de.1 (option_elim_selector _).1 (option_elim_selector _).2
  obtain ⟨S, cS, hS⟩ := bound_on_bind_one_pow_height_bound_parameters τ X (Fintype.card (fin_g_coproduct g) ^ 6 * (A * X ^ 2) ^ 2) hr
  have tr := trace_bound_by_card_pow v (b := A * X ^ 2) fun p q => by
    exact_mod_cast (ratio_le_sum_cross p q).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := symplectic_action_implies_matrix_en τ₁ k S hk.2.1 hk.2.2.1 fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk hσ
    obtain ⟨exponential_size_witness, t', τ', u', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six⟩ := t2 g σ τ τ₁ u 𝔫 _ X mk sc_inv_lam_pow_c de w sum_inl_extension
    obtain ⟨δ, hδ⟩ := red τ' a_le_t_minus_invR_times_J_with_Q.tgt
    exact ⟨τ', u', δ, a_le_t_minus_invR_times_J_with_Q, hS exponential_size_witness t' τ' δ a1 a2 a3 iterated_double_bound_ackermann_five (by rw [iterate_ack_four_le_ack_six]; exact_mod_cast tr) hδ⟩
  refine ⟨τ₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ ((nat_exp_growth_bound cS).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))), G_composition ▸ Submodule.finrank_lt_finrank_of_lt
      (s := (minimal_sub_object τ₁).toSubmodule) (t := (minimal_sub_object τ).toSubmodule) (height_decrease_and_nor_bound_conclusion g 𝔫 _ τ τ₁ sc_inv_lam_pow_c le ne w sum_inl_extension), fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := relation_implies_algebraicity_lie_lattice_entry_bounds 𝔫 τ τ₁ X N₁ sc_inv_lam_pow_c.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

end matrix_quadratic_form_bounds.matrix_bound_from_data
