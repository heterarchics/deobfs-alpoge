module
public import Proofs.sieve_weighted_measure
public import Proofs.rational_approximation_projection
public import Proofs.kernel_equivariance_local
public import Proofs.measure_convolution_sieve
public import Proofs.rational_approx_predicate
public import Proofs.additive_combination_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context}

theorem double_update_comb_eq {q qc v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') {L : product_finite_type → ZMod q} (hL : uniform_random_variable L)
    {c : product_finite_type → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc) {Rx : product_finite_type → Fin v'}
    (h_config_exists : ∀ ω, (Rx ω : ℕ) = (L ω).val / qc) : uniform_random_variable (fun ω => (c ω, Rx ω)) := by
  classical
  subst hq
  have boolean_component_weight : ∀ x : ZMod (qc * v'), x.val / qc < v' := fun x => Nat.div_lt_of_lt_mul (ZMod.val_lt x)
  let f : ZMod (qc * v') → ZMod qc × Fin v' := fun x => ((x.val : ZMod qc), ⟨x.val / qc, boolean_component_weight x⟩)
  have hf : Function.Injective f := by
    intro x y hxy
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have h_coeff_eq_5 : x.val % qc = y.val % qc := by
      have := congrArg ZMod.val h1
      rwa [ZMod.val_natCast, ZMod.val_natCast] at this
    apply ZMod.val_injective
    calc x.val = qc * (x.val / qc) + x.val % qc := (Nat.div_add_mod _ _).symm
      _ = qc * (y.val / qc) + y.val % qc := by rw [h_coeff_eq_5, h2]
      _ = y.val := Nat.div_add_mod _ _
  have hcard : Fintype.card (ZMod (qc * v')) = Fintype.card (ZMod qc × Fin v') := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin]
  have heq : (fun ω => (c ω, Rx ω)) =
      fun ω => Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩) (L ω) := by
    funext ω
    rw [Equiv.ofBijective_apply]
    refine Prod.ext (ZMod.val_injective qc ?_) (Fin.ext ?_)
    · show (c ω).val = ((L ω).val : ZMod qc).val
      rw [hc ω, ZMod.val_natCast]
    · exact h_config_exists ω
  rw [heq]
  exact independent_family_measure.indep_equiv_map hL _

theorem existence_indep_E_V {q qc Ω u v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') (hqc : qc = Ω * u)
    {L : product_finite_type → ZMod q} (hL : uniform_random_variable L) {c : product_finite_type → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc)
    {V : product_finite_type → Fin (u * v')} (hV : ∀ ω, (V ω : ℕ) = (L ω).val / Ω) (m : ℕ) [NeZero m] (hm : m ≤ Ω) :
    ∃ E : product_finite_type → ZMod m, uniform_random_variable E ∧ Indep E V ∧
      exceptional_set_density_prop ((m : ℝ) / Ω) (fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod m)) (lift_vec_to_O L) ∧
      exceptional_set_density_prop ((m : ℝ) / Ω) (fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod m)) (lift_vec_to_O c) := by
  haveI : NeZero Ω := ⟨fun h => NeZero.ne qc (by rw [hqc, h, zero_mul])⟩
  have hq' : q = Ω * (u * v') := by rw [hq, hqc, mul_assoc]
  set X₀ : product_finite_type → ZMod Ω := fun ω => ((L ω).val : ZMod Ω) with h_x_nonneg
  have h_val_mod_omega : ∀ ω, (X₀ ω).val = (L ω).val % Ω := fun ω => by simp only [h_x_nonneg, ZMod.val_natCast]
  obtain ⟨probabilistic_indep_2, -, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp (double_update_comb_eq hq' hL (c := X₀) h_val_mod_omega (Rx := V) hV)
  obtain ⟨E, Q, h_adjoin_le_q, h_exists_24, hpr⟩ := decompose_finsupp_low_high (q := Ω) (m := m) hm probabilistic_indep_2 hind
  have trunc_error_bound : uniform_random_variable E := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_adjoin_le_q).1
  have h_eisenstein_data : Indep E V := h_exists_24.mono (fun ω ω' h => (Prod.mk.inj h).1) (fun _ _ h => h)
  have key : ∀ ω, lift_vec_to_O X₀ ω = lift_vec_to_O E ω + m * (Q ω : ℕ) → E ω = (((L ω).val % Ω : ℕ) : ZMod m) := by
    intro ω h
    have h' : (((L ω).val % Ω : ℕ) : ℤ) = ((E ω).val : ℤ) + m * (Q ω : ℕ) := by
      rw [← h_val_mod_omega ω]
      exact h
    have h'' := congrArg (fun z : ℤ => (z : ZMod m)) h'
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val] at h''
    exact h''.symm
  refine ⟨E, trunc_error_bound, h_eisenstein_data, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (Indep.rel_update trunc_error_bound h_eisenstein_data fun v => Equiv.addRight (((Ω * (v : ℕ) : ℕ) : ZMod m))).1
  · refine le_trans (monotone_additive_combinatorics_sieve_4 (B := fun ω => lift_vec_to_O X₀ ω ≠ lift_vec_to_O E ω + m * (Q ω : ℕ)) fun ω kernel_nonzero_2 heq => kernel_nonzero_2 ?_) hpr
    simp only [slice_by_fixed_q, lift_vec_to_O, Int.cast_natCast]
    rw [key ω heq, ← Nat.cast_add, hV ω, Nat.mod_add_div]
  · exact (Indep.rel_update trunc_error_bound h_eisenstein_data fun v => Equiv.addRight (((Ω * ((v : ℕ) % u) : ℕ) : ZMod m))).1
  · refine le_trans (monotone_additive_combinatorics_sieve_4 (B := fun ω => lift_vec_to_O X₀ ω ≠ lift_vec_to_O E ω + m * (Q ω : ℕ)) fun ω kernel_nonzero_2 heq => kernel_nonzero_2 ?_) hpr
    simp only [slice_by_fixed_q, lift_vec_to_O, Int.cast_natCast]
    rw [key ω heq, hc ω, hqc, Nat.mod_mul, Nat.cast_add, hV ω]

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_smoothed_Y_bound {q qc Ω u v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') (hqc : qc = Ω * u)
    (hn : sc.n = 1) {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a) (is_special_element_def : w.field_sieve_data sc qc a) {L : product_finite_type → ZMod q} (hL : uniform_random_variable L)
    {c : product_finite_type → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc) (sym_implies : 10 * sc.Y ≤ sc.τ * Ω) {r : ℝ≥0} (hr : 1 ≤ r) :
    dist (is_special_element_def.Y c ⊞₂ r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω => (L ω).val / Ω)
      (J.Y L ⊞₂ r • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω => (L ω).val / Ω) ≤ 50 * sc.e := by
  classical
  have h_sc_lower_bound := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have he0 := sc.chain_edge_lengths_positive
  have h_ramification_tower := sc.linear_log_cubic_bound
  have g_nonzero_tau := sc.tau_positive_2
  have h_loc_component := sc.tau_le_bound_2
  have hΛ := sc.scale_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_et_bound : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ valuation_subring_integral] at h_ramification_tower
  have he1 : sc.e ≤ 1 / 100 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
    nlinarith
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := by linarith
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; linarith
    exact h_loc_component.trans (pow_le_one₀ (div_nonneg he0.le valuation_subring_integral.le) h1)
  set X := sc.G / sc.e with h_ratio_quantity_eq
  have unit_coe_inv_eq : 1 / sc.e ≤ X := div_le_div_of_nonneg_right wronskian_valuation_bounds_2 he0.le
  have hGX : sc.G ≤ X := by rw [h_ratio_quantity_eq, le_div_iff₀ he0]; nlinarith
  have h_one_le_t_pow_2 : sc.T ≤ 1 / sc.e := by rw [le_div_iff₀ he0]; linarith
  have sc_t_sq_le_x : sc.T * sc.T ≤ X := by
    calc sc.T * sc.T ≤ sc.G * (1 / sc.e) := mul_le_mul h_ideal_gen_prop h_one_le_t_pow_2 valuation_subring_integral.le (by linarith)
      _ = X := by rw [h_ratio_quantity_eq]; ring
  have four_a_sq_bound : 10 ^ 4 ≤ X := by nlinarith
  have hX1 : 1 ≤ X := by linarith
  have mul_support_subset : sc.T ≤ X := h_ideal_gen_prop.trans hGX
  have h_scaled_bound_11 : 10 * sc.T / sc.e ≤ 10 * X ^ 2 := by
    rw [div_eq_mul_one_div, mul_assoc]
    have : sc.T * (1 / sc.e) ≤ X * X := mul_le_mul mul_support_subset unit_coe_inv_eq (by positivity) (by linarith)
    calc 10 * (sc.T * (1 / sc.e)) ≤ 10 * (X * X) := by linarith
      _ = 10 * X ^ 2 := by ring
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
  have h_idempotent_eq : X ≤ X ^ 2 := by
    calc X = X * 1 := by ring
      _ ≤ X * X := by gcongr
      _ = X ^ 2 := by ring
  have hq' : q = Ω * (u * v') := by rw [hq, hqc, mul_assoc]
  haveI : NeZero Ω := ⟨fun h => NeZero.ne qc (by rw [hqc, h, zero_mul])⟩
  have val_div_omega_bound : ∀ ω, (L ω).val / Ω < u * v' := fun ω =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (L ω)) hq')
  set V : product_finite_type → Fin (u * v') := fun ω => ⟨(L ω).val / Ω, val_div_omega_bound ω⟩ with h_eval_2
  have hV : ∀ ω, (V ω : ℕ) = (L ω).val / Ω := fun ω => rfl
  have loc_instance_2 : Loc V := by
    obtain ⟨I, hI⟩ := hL.1
    refine ⟨I, ?_⟩
    intro x y h
    exact Fin.ext (show (L x).val / Ω = (L y).val / Ω by rw [hI h])
  have deriv_u_eq_one : uniform_random_variable V := by
    have h_val_mod_omega : ∀ ω, (((L ω).val : ZMod Ω)).val = (L ω).val % Ω := fun ω => ZMod.val_natCast _ _
    exact (indep_pair_iff_probabilistic_independence_bounds_3.mp (double_update_comb_eq hq' hL (c := fun ω => ((L ω).val : ZMod Ω)) h_val_mod_omega (Rx := V) hV)).2.1
  have huv : 0 < u * v' := Nat.pos_of_ne_zero fun h => NeZero.ne q (by rw [hq', h, mul_zero])
  have witt_map_in_graded_ideal : (1 : ℝ) ≤ Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Ω)
  have special_repr_impl : H V ≤ sc.T := by
    rw [uniform_random_variable.H deriv_u_eq_one, Fintype.card_fin]
    calc Real.log ((u * v' : ℕ) : ℝ) ≤ Real.log q := by
          apply Real.log_le_log (by exact_mod_cast huv)
          rw [hq']
          push_cast
          exact le_mul_of_one_le_left (by positivity) witt_map_in_graded_ideal
      _ ≤ sc.T := J.log_q_le_t
  have v_polynomial_identity : ∀ ω, (L ω).val / qc < v' := fun ω =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (L ω)) hq)
  have hcu : uniform_random_variable c :=
    (indep_pair_iff_probabilistic_independence_bounds_3.mp (double_update_comb_eq hq hL hc (Rx := fun ω => ⟨(L ω).val / qc, v_polynomial_identity ω⟩) fun _ => rfl)).1
  have h_height_bound_17 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (L ω).val / Ω) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V :=
    W_eq_of_mutual_equiv (fun ω ω' h => by rw [← hV ω, ← hV ω', h]) (fun ω ω' h => Fin.ext h)
  rw [h_height_bound_17]
  set F := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V with h_theta_zero_linear
  refine le_trans (antitone_dist_along_ray_normed_cone_structure F (is_special_element_def.Y c) (J.Y L) hr) ?_
  show dist (is_special_element_def.Y c ⊞₂ (1 : ℝ≥0) • F) (J.Y L ⊞₂ (1 : ℝ≥0) • F) ≤ 50 * sc.e
  rw [one_smul]
  have hN1 : 1 ≤ √sc.T := Real.one_le_sqrt.mpr (by linarith)
  have hF := local_field_predicate_bound w loc_instance_2 hN1 he0 (by linarith) (by rw [Real.sq_sqrt valuation_subring_integral.le]; exact special_repr_impl)
  rw [Real.sq_sqrt valuation_subring_integral.le] at hF
  have hF0 : F.step_mean = 0 := (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid loc_instance_2)).1
  set δ := sc.e / 10 with h_det_eq_6
  have h_delta_nonneg_3 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by linarith
  have valuation_compat : (1 : ℝ) ≤ 10 * sc.T / sc.e := by rw [le_div_iff₀ he0]; linarith
  obtain ⟨A', h_approx_5, h_exists_a_prime⟩ := is_special_element_def.approx c hcu
  obtain ⟨B', h_approx_4, h_nat_degree⟩ := J.approx L hL
  obtain ⟨v₁, hv₁, approx_pair, -⟩ := rational_approximation_pair w h_approx_5 hF0 hF h_delta_nonneg_3 hδ1 wronskian_valuation_bounds_2 valuation_compat rfl rfl
  obtain ⟨v₂, hv₂, v2_approx_bound, -⟩ := rational_approximation_pair w h_approx_4 hF0 hF h_delta_nonneg_3 hδ1 wronskian_valuation_bounds_2 valuation_compat rfl rfl
  have hx₁ : w.approximation_sequence (is_special_element_def.Y c ⊞₂ F) (2 * (sc.G + 10 * sc.T / sc.e + 4))
      (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 4) *
        Real.log (2 * (sc.G + 10 * sc.T / sc.e + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨v₁, hv₁, ?_⟩
    calc dist v₁ (is_special_element_def.Y c ⊞₂ F) ≤ dist v₁ (A' ⊞₂ F) + dist (A' ⊞₂ F) (is_special_element_def.Y c ⊞₂ F) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist A' (is_special_element_def.Y c) + dist F F) := add_le_add approx_pair (op_lipschitz _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hx₂ : w.approximation_sequence (J.Y L ⊞₂ F) (2 * (sc.G + 10 * sc.T / sc.e + 4))
      (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 4) *
        Real.log (2 * (sc.G + 10 * sc.T / sc.e + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨v₂, hv₂, ?_⟩
    calc dist v₂ (J.Y L ⊞₂ F) ≤ dist v₂ (B' ⊞₂ F) + dist (B' ⊞₂ F) (J.Y L ⊞₂ F) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist B' (J.Y L) + dist F F) := add_le_add v2_approx_bound (op_lipschitz _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  set S := 20 * X ^ 2 with h_s_def_2
  have hS0 : 0 < S := by positivity
  set K := sc.e ^ 2 / (800 * S) with h_k_def_2
  have hK0 : 0 < K := by positivity
  have hSK : √(8 * S * K) = sc.e / 10 := by
    rw [h_k_def_2, show 8 * S * (sc.e ^ 2 / (800 * S)) = (sc.e / 10) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have hSA : sc.G + 2 * δ ≤ S := by linarith
  have h_finite_dim_field : 10 * sc.T / sc.e + 2 * δ ≤ S := by linarith
  have gram_determinant_properties : sc.ω.weight_exception_sum_bound sc.e _ := is_special_element_def.names c hcu
  have M2 : sc.ω.weight_exception_sum_bound sc.e _ := J.names L hL
  have nilpotent_matrix_norm_bounds := w.dist_bound_modular_sum (is_special_element_def.approx c hcu) hF h_delta_nonneg_3 hSA h_finite_dim_field hK0 sc.ω
  have valuation_integral_closure_convergence := w.dist_bound_modular_sum (J.approx L hL) hF h_delta_nonneg_3 hSA h_finite_dim_field hK0 sc.ω
  have hfin := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω gram_determinant_properties M2) nilpotent_matrix_norm_bounds) valuation_integral_closure_convergence
  replace hfin : sc.ω.weight_exception_sum_bound (sc.e + sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) +
      (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ)) fun P => dist (w.A.field_map P (is_special_element_def.Y c ⊞₂ F)) (w.A.field_map P (J.Y L ⊞₂ F)) ≤
      10 * sc.e + 16 * δ + 2 * (sc.e / 10) := by
    refine hfin.mono sc.ω le_rfl fun P h_weighted_homog_sum hP => ?_
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hP
    have h_diag := (sc.scaled_component_has P h_weighted_homog_sum).2
    haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have mul_le_mul_right_3 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) = P := by rw [hn, pow_one]
    have h_omega_ne_zero : (0 : ℝ) < Ω := by linarith
    have h_mul_le_5 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Ω ≤ sc.τ := by
      rw [div_le_iff₀ h_omega_ne_zero, mul_le_mul_right_3]
      have : (0 : ℝ) ≤ P := by positivity
      linarith
    have h_is_unit_2 : (P : ℕ) ^ sc.n ≤ Ω := by
      have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ Ω := by
        rw [mul_le_mul_right_3]
        have : (0 : ℝ) ≤ P := by positivity
        have : sc.τ * Ω ≤ Ω := mul_le_of_le_one_left h_omega_ne_zero.le hτ1
        linarith
      exact_mod_cast this
    obtain ⟨E, trunc_error_bound, h_eisenstein_data, h_star_proj, term_gynjer⟩ := existence_indep_E_V hq hqc hL hc hV ((P : ℕ) ^ sc.n) h_is_unit_2
    have d1 := h1 _ ⟨term_gynjer.1, term_gynjer.2.trans h_mul_le_5⟩
    have d2 := h2 _ ⟨h_star_proj.1, h_star_proj.2.trans h_mul_le_5⟩
    have h_functorial_eq : w.A.field_map P F = kernel_quotient_path_construction (w.A.res P) V := projection_commutes_with_local_section P loc_instance_2
    have h_c_prime := (w.convolution_shift_invariance_additive_combinatorics_sieve is_special_element_def.iterative_join is_special_element_def.le_one P loc_instance_2 trunc_error_bound h_eisenstein_data
        fun v => ((Ω * ((v : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))).trans
      (w.convolution_shift_invariance_additive_combinatorics_sieve J.iterative_join J.le_one P loc_instance_2 trunc_error_bound h_eisenstein_data
        fun v => ((Ω * (v : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))).symm
    have t1 := (op_lipschitz (w.A.field_map P (is_special_element_def.Y c)) (kernel_quotient_path_construction (w.A.res P) V)
      (w.parallel_set P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
      (kernel_quotient_path_construction (w.A.res P) V))
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := (op_lipschitz (w.parallel_set P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
      (kernel_quotient_path_construction (w.A.res P) V) (w.A.field_map P (J.Y L)) (kernel_quotient_path_construction (w.A.res P) V))
    rw [dist_self] at t1 bound_on_bind_one_pow_lie_lattice_entry_bounds
    rw [dist_comm] at d2
    have tr := dist_triangle4 (w.A.field_map P (is_special_element_def.Y c) ⊞₂ kernel_quotient_path_construction (w.A.res P) V)
      ((w.parallel_set P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ kernel_quotient_path_construction (w.A.res P) V)
      ((w.parallel_set P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ kernel_quotient_path_construction (w.A.res P) V)
      (w.A.field_map P (J.Y L) ⊞₂ kernel_quotient_path_construction (w.A.res P) V)
    have t2 : dist ((w.parallel_set P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        kernel_quotient_path_construction (w.A.res P) V) ((w.parallel_set P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        kernel_quotient_path_construction (w.A.res P) V) = 0 := by rw [h_c_prime, dist_self]
    have hmid : dist (w.A.field_map P (is_special_element_def.Y c) ⊞₂ w.A.field_map P F) (w.A.field_map P (J.Y L) ⊞₂ w.A.field_map P F) ≤
        2 * sc.e := by
      rw [h_functorial_eq]
      linarith
    rw [hSK] at h3 h4
    rw [dist_comm] at h4
    have := dist_triangle4 (w.A.field_map P (is_special_element_def.Y c ⊞₂ F)) (w.A.field_map P (is_special_element_def.Y c) ⊞₂ w.A.field_map P F)
      (w.A.field_map P (J.Y L) ⊞₂ w.A.field_map P F) (w.A.field_map P (J.Y L ⊞₂ F))
    linarith
  have hsq : √sc.T ≤ sc.T := by
    calc √sc.T = √sc.T * 1 := by ring
      _ ≤ √sc.T * √sc.T := by gcongr
      _ = sc.T := Real.mul_self_sqrt valuation_subring_integral.le
  have half_pow_sq : √sc.T + 1 ≤ 2 * X := by linarith
  have h5 : X ≤ X ^ 5 := le_self_pow₀ hX1 (by norm_num)
  have inv_e_sq_le_x_sq : 1 / sc.e ^ 2 ≤ X ^ 2 := by
    rw [one_div, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) unit_coe_inv_eq 2
  have h_basic_open : 2 * S / δ ≤ 400 * X ^ 3 := by
    rw [h_det_eq_6, div_div_eq_mul_div, show 2 * S * 10 / sc.e = 20 * S * (1 / sc.e) by ring]
    calc 20 * S * (1 / sc.e) ≤ 20 * S * X := by gcongr
      _ = 400 * X ^ 3 := by rw [h_s_def_2]; ring
  have analytic_equiv_property_implication : sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ) ≤ 2 * 10 ^ 7 * X ^ 5 := by
    have : 2000 * S * (2 * S / δ) ≤ 16 * 10 ^ 6 * X ^ 5 := by
      calc 2000 * S * (2 * S / δ) ≤ 2000 * (20 * X ^ 2) * (400 * X ^ 3) := by rw [h_s_def_2]; gcongr
        _ = 16 * 10 ^ 6 * X ^ 5 := by ring
    linarith
  have h_eps_cubed_le_eps : (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) ≤ 1 / 10 := by
    rw [← div_div]
    refine ratio_upper_bound_additive_combinatorics_sieve four_a_sq_bound ?_ hΛ
    rw [h_k_def_2, div_div_eq_mul_div]
    calc _ ≤ 2 * 10 ^ 7 * X ^ 5 * (800 * S) / sc.e ^ 2 := by gcongr
      _ = 2 * 10 ^ 7 * X ^ 5 * (800 * S) * (1 / sc.e ^ 2) := by ring
      _ ≤ 2 * 10 ^ 7 * X ^ 5 * (800 * S) * X ^ 2 := by gcongr
      _ = 32 * 10 ^ 10 * X ^ 9 := by rw [h_s_def_2]; ring
      _ ≤ 10 ^ 13 * X ^ 9 := by gcongr; norm_num
  set S₁ := sc.G + 10 * sc.T / sc.e + 4 with hS₁
  have s1_upper_bound : S₁ ≤ 15 * X ^ 2 := by linarith
  have h_four_le_s1 : 4 ≤ S₁ := by
    have : 0 ≤ 10 * sc.T / sc.e := by positivity
    linarith
  set S' := 40 * X ^ 2 with filtered_set
  have s0_subset_s_prime : 0 < S' := by positivity
  set K' := sc.e ^ 2 / (800 * S') with h_k_def_5
  have k_prime_nonneg : 0 < K' := by positivity
  have sqrt_eq_2 : √(8 * S' * K') = sc.e / 10 := by
    rw [h_k_def_5, show 8 * S' * (sc.e ^ 2 / (800 * S')) = (sc.e / 10) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have bound_sum_le : 2 * S₁ + 2 * δ ≤ S' := by linarith
  have h_log_nonneg_26 : 1 ≤ 2 * S₁ / δ := by rw [le_div_iff₀ h_delta_nonneg_3]; linarith
  have nonvanishing_log_representation : Real.log (2 * S₁ / δ) ≤ 2 * S₁ / δ :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * S₁ / δ) := Real.log_nonneg h_log_nonneg_26
  have h_ratio_bound_12 : 2 * S₁ / δ ≤ 300 * X ^ 3 := by
    rw [h_det_eq_6, div_div_eq_mul_div, show 2 * S₁ * 10 / sc.e = 20 * S₁ * (1 / sc.e) by ring]
    calc 20 * S₁ * (1 / sc.e) ≤ 20 * (15 * X ^ 2) * X := by gcongr
      _ = 300 * X ^ 3 := by ring
  have hB₁ : sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) ≤ 10 ^ 7 * X ^ 5 := by
    have : 2000 * S₁ * Real.log (2 * S₁ / δ) ≤ 2000 * (15 * X ^ 2) * (300 * X ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left s1_upper_bound (by norm_num)) (nonvanishing_log_representation.trans h_ratio_bound_12) h_log_nonneg_59 (by positivity)
    have h_sub_ne_zero : 2000 * (15 * X ^ 2) * (300 * X ^ 3) = 9 * 10 ^ 6 * X ^ 5 := by ring
    linarith
  have bound_s_prime_over_delta : 2 * S' / δ ≤ 800 * X ^ 3 := by
    rw [h_det_eq_6, div_div_eq_mul_div, show 2 * S' * 10 / sc.e = 20 * S' * (1 / sc.e) by ring]
    calc 20 * S' * (1 / sc.e) ≤ 20 * S' * X := by gcongr
      _ = 800 * X ^ 3 := by rw [filtered_set]; ring
  have h_frac_lt_five : (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) +
      (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ)) + 2000 * S' * (2 * S' / δ)) /
      (K' * sc.ω.Λ) ≤ 1 / 10 := by
    rw [← div_div]
    refine ratio_upper_bound_additive_combinatorics_sieve four_a_sq_bound ?_ hΛ
    have hnum : sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) +
        (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ)) + 2000 * S' * (2 * S' / δ) ≤
        10 ^ 8 * X ^ 5 := by
      have : 2000 * S' * (2 * S' / δ) ≤ 64 * 10 ^ 6 * X ^ 5 := by
        calc 2000 * S' * (2 * S' / δ) ≤ 2000 * (40 * X ^ 2) * (800 * X ^ 3) := by rw [filtered_set]; gcongr
          _ = 64 * 10 ^ 6 * X ^ 5 := by ring
      linarith
    rw [h_k_def_5, div_div_eq_mul_div]
    calc _ ≤ 10 ^ 8 * X ^ 5 * (800 * S') / sc.e ^ 2 := by gcongr
      _ = 10 ^ 8 * X ^ 5 * (800 * S') * (1 / sc.e ^ 2) := by ring
      _ ≤ 10 ^ 8 * X ^ 5 * (800 * S') * X ^ 2 := by gcongr
      _ = 32 * 10 ^ 11 * X ^ 9 := by rw [filtered_set]; ring
      _ ≤ 10 ^ 13 * X ^ 9 := by gcongr; norm_num
  have hdist := w.dist_bound_via_covering hx₁ hx₂ h_delta_nonneg_3 bound_sum_le bound_sum_le k_prime_nonneg sc.ω hfin (by linarith)
  rw [sqrt_eq_2] at hdist
  linarith

end additive_combinatorics_sieve
