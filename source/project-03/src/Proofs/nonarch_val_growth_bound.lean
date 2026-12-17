module
public import Proofs.germ_approximation_existence
public import Proofs.size_tower_growth_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open Matrix bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

private theorem germ_monotone_growth {F : Type} [Field F] (𝒢 : Germ F) {a X L L₁ k k₁ : ℕ} (h : 𝒢.valuation_compatibility_state_machine_expansion a X L k)
    (hL : L ≤ L₁) (hc : L₁ + threshold_power a k₁ ≤ L + threshold_power a k) : 𝒢.valuation_compatibility_state_machine_expansion a X L₁ k₁ :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (property_monotone_in_b (by have := h.2.2.1; omega) le_rfl (size_monotone_inductive_step_arithmetic hc) hs)⟩

private theorem bound_at_least_a (r a : ℕ) : a ≤ tower_exponent_bound_height_bound_roth_theorem r a := by
  unfold tower_exponent_bound_height_bound_roth_theorem
  refine (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a).le.trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  exact (by omega : Nat.log 2 a + 1 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))

private theorem double_n_le_pow_two (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := n)
    omega

section section_name_46
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ) {q : ℕ}

private theorem nonarch_val_int_le_one (hw : IsNonarchimedean w) (n : ℤ) : w (n : F) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => by simp) 

private theorem nonarch_val_coprime_eq_one (hq : q.Prime) (hw : IsNonarchimedean w) (hwq : w q < 1)
    (m : ℤ) (hm : ¬ (q : ℤ) ∣ m) : w (m : F) = 1 := by
  have hp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  obtain ⟨x, y, hxy⟩ := (Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hm
  have h1 : ((x : F) * q + (y : F) * m) = 1 := by
    have := congrArg (Int.cast : ℤ → F) hxy
    push_cast at this
    exact this
  have h2 : (1 : ℝ) ≤ max (w ((x : F) * q)) (w ((y : F) * m)) := by
    have := hw ((x : F) * q) ((y : F) * m)
    rw [h1, map_one] at this
    exact this
  have h3 : w ((x : F) * q) < 1 := by
    rw [map_mul]
    calc w (x : F) * w q ≤ 1 * w q := by
          gcongr
          exact nonarch_val_int_le_one w hw x
      _ < 1 := by simpa using hwq
  have h4 : 1 ≤ w ((y : F) * m) := by
    rcases le_max_iff.mp h2 with h | h
    · exact absurd h (not_le.mpr h3)
    · exact h
  have h5 : w ((y : F) * m) ≤ w (m : F) := by
    rw [map_mul]
    calc w (y : F) * w m ≤ 1 * w m := by
          gcongr
          exact nonarch_val_int_le_one w hw y
      _ = w m := one_mul _
  exact le_antisymm (nonarch_val_int_le_one w hw m) (h4.trans h5)

private theorem nonarch_val_int_power_of_q (hq : q.Prime) (hw : IsNonarchimedean w) (hwq : w q < 1)
    (n : ℤ) (hn : n ≠ 0) : ∃ k : ℕ, w (n : F) = w q ^ k := by
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hn) q
    hq.one_lt.ne'
  refine ⟨k, ?_⟩
  have habs : w (n : F) = w ((n.natAbs : ℤ) : F) := by
    rcases Int.natAbs_eq n with h | h
    · rw [← h]
    · conv_lhs => rw [h]
      simp
  have hm' : ¬ (q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
  rw [habs, he]
  push_cast
  have h1 := nonarch_val_coprime_eq_one w hq hw hwq m hm'
  push_cast at h1
  rw [map_mul, map_pow, h1, mul_one]

private theorem nonarch_val_rat_power_of_q [CharZero F] (hq : q.Prime) (hw : IsNonarchimedean w)
    (hwq : w q < 1) (c : ℚ)
    (hc : c ≠ 0) : ∃ e : ℤ, w (c : F) = w q ^ e := by
  obtain ⟨k₁, h₁⟩ := nonarch_val_int_power_of_q w hq hw hwq c.num (Rat.num_ne_zero.mpr hc)
  obtain ⟨k₂, h₂⟩ := nonarch_val_int_power_of_q w hq hw hwq c.den (by exact_mod_cast c.den_nz)
  have zero_character_bounded_denominator : w (q : F) ≠ 0 := by
    simp [hq.ne_zero]
  refine ⟨(k₁ : ℤ) - k₂, ?_⟩
  have hc' : (c : F) = (c.num : F) / ((c.den : ℤ) : F) := by
    push_cast
    exact_mod_cast (Rat.num_div_den c).symm
  rw [hc', map_div₀, h₁, h₂, zpow_sub₀ zero_character_bounded_denominator]
  simp

end section_name_46

private theorem valuation_ring_hom_inv {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F)
    (hz : bounded_height_framework.V.height_bound_framework_2.is_closed_under_inverse z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) :
    x⁻¹ ∈ z.A ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hi := hz x hx h
  have hx0 : x ≠ 0 := by rintro rfl; exact h (valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations z)
  refine ⟨hi, ?_⟩
  have := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hi
  rw [mul_inv_cancel₀ hx0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

private theorem valuation_ring_hom_rat {K F : Type} [Field K] [Field F] [CharZero F] (z : bounded_height_framework.V.pointed_stalk_hom K F)
    (hz : bounded_height_framework.V.height_bound_framework_2.is_closed_under_inverse z) (c : ℚ) : (c : K) ∈ z.A ∧ z.val (c : K) = c := by
  have hd : ((c.den : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have h_forall_k_j : z.val ((c.den : ℤ) : K) ≠ 0 := by
    rw [val_int_eq_int]; exact_mod_cast c.den_nz
  obtain ⟨hi, hiv⟩ := valuation_ring_hom_inv z hz hd h_forall_k_j
  have hn : ((c.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have e : (c : K) = ((c.num : ℤ) : K) * ((c.den : ℤ) : K)⁻¹ := by
    push_cast; rw [Rat.cast_def c, div_eq_mul_inv]
  rw [e]
  refine ⟨z.A.mul_mem hn hi, ?_⟩
  rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hn hi, hiv, val_int_eq_int, val_int_eq_int]
  push_cast; rw [Rat.cast_def c, div_eq_mul_inv]

private theorem val_matrix_inverse {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F)
    (hz : bounded_height_framework.V.height_bound_framework_2.is_closed_under_inverse z) {μ : Type} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ K)
    (hM : ∀ i j, M i j ∈ z.A) (det_bound_divisibility : (M.map z.val).det ≠ 0) :
    (∀ i j, M⁻¹ i j ∈ z.A) ∧ M⁻¹.map z.val = (M.map z.val)⁻¹ := by
  set canonical_measure_existence_and_properties : Matrix μ μ z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩ with h_in_z_a
  have hsub : canonical_measure_existence_and_properties.map z.A.subtype = M := by ext i j; rfl
  have h_z_eval : canonical_measure_existence_and_properties.map z.φ = M.map z.val := by
    ext i j; exact (val_equals_phi z ⟨M i j, hM i j⟩).symm
  have h_det_factorization : z.φ canonical_measure_existence_and_properties.det ≠ 0 := by
    rw [RingHom.map_det]; exact (show (canonical_measure_existence_and_properties.map z.φ).det ≠ 0 by rw [h_z_eval]; exact det_bound_divisibility)
  have h_log_le_linear : (canonical_measure_existence_and_properties.det : K) ∈ z.A := canonical_measure_existence_and_properties.det.2
  have h_forall_k_j : z.val (canonical_measure_existence_and_properties.det : K) ≠ 0 := by rw [val_equals_phi]; exact h_det_factorization
  obtain ⟨hi, -⟩ := valuation_ring_hom_inv z hz h_log_le_linear h_forall_k_j
  have moller_character_formula : (canonical_measure_existence_and_properties.det : K) ≠ 0 := by intro h; apply h_forall_k_j; rw [h]; exact valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations z
  have hunit : IsUnit canonical_measure_existence_and_properties.det := by
    refine IsUnit.of_mul_eq_one (b := ⟨(canonical_measure_existence_and_properties.det : K)⁻¹, hi⟩) ?_
    apply Subtype.ext
    simp [mul_inv_cancel₀ moller_character_formula]
  have hmul : canonical_measure_existence_and_properties * canonical_measure_existence_and_properties⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have h1 : M * (canonical_measure_existence_and_properties⁻¹).map z.A.subtype = 1 := by
    rw [← hsub, ← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : M.map z.val * (canonical_measure_existence_and_properties⁻¹).map z.φ = 1 := by
    rw [← h_z_eval, ← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  have e1 : M⁻¹ = (canonical_measure_existence_and_properties⁻¹).map z.A.subtype := Matrix.inv_eq_right_inv h1
  have e2 : (M.map z.val)⁻¹ = (canonical_measure_existence_and_properties⁻¹).map z.φ := Matrix.inv_eq_right_inv h2
  refine ⟨fun i j => by rw [e1]; exact (canonical_measure_existence_and_properties⁻¹ i j).2, ?_⟩
  rw [e1, e2]
  ext i j
  simp [val_equals_phi]

theorem main_result_p_adic_from_axioms : germ_p_adic_from_axioms := by
  intro orbit_separation effective_transfer_property_holds field_ext_intro _ h_dual_derivations h_meromorphic_entries F _ _ 𝒢 a a' X L r N ι γ β _ _ _ ξ y I v u τ h_set_eq_singleton f _ hfU _ h_t_mem_invariant
  obtain ⟨hb2, -, h_val_compat_3, h_mem_closed_ball, hbasis, hγ, hy, h_valuation_cond_2, -, det_ratio_eq, -, -⟩ := h_set_eq_singleton
  unfold Germ.germ_p_adic_refinement
  intro w C alpha_mul_w_zero place_log_bound q hq hqa hw hwq ρ hρ hfe
  have h_g_le_a : 𝒢.s ≤ a' := h_val_compat_3.1
  have h_le_2 : a' ≤ L := h_val_compat_3.2.1
  have hX : 2 ≤ X := h_val_compat_3.2.2.1
  set scaled_symmetric_bilinear_form := tower_exponent_bound_height_bound_roth_theorem r a with quadratic_form_bound_by_rank
  have h_le_self_pow : scaled_symmetric_bilinear_form ≤ scaled_symmetric_bilinear_form ^ 2 := Nat.le_self_pow (by norm_num) scaled_symmetric_bilinear_form
  have h_le_trans : a ≤ a' := (bound_at_least_a r a).trans (h_le_self_pow.trans hb2)
  have hbq : scaled_symmetric_bilinear_form < q := by omega
  have hrs : r + card β = 𝒢.s := by simpa using hbasis.2
  have hz := 𝒢.isLocal
  have h_intro_68 : ∀ i j, 𝒢.constrained_simplex X L (v i (𝒢.T j)) := fun i j => hbasis.1.2 (Sum.inl i) j
  have hu_basis : ∀ i j, 𝒢.constrained_simplex X L (u i (𝒢.T j)) := fun i j => hbasis.1.2 (Sum.inr i) j
  have h_pow_le_8 : threshold_power a' 1 ≤ threshold_power a' 2 := function_monotone_in_k a' (by norm_num)
  have h_binom_double_le : 2 * threshold_power a' 2 ≤ threshold_power a' 3 := binom_double_le_succ a' 2
  have cost_monotone : threshold_power a' 3 ≤ threshold_power a' 6 := function_monotone_in_k a' (by norm_num)
  have c0 : threshold_power a' 0 = 1 := by simp [threshold_power]
  have h_cost_pos : 0 < threshold_power a' 1 := binomial_coefficient_positivity a' 1
  have h_ready_result_2 : 𝒢.valuation_compatibility_state_machine_expansion a' X L 2 := germ_monotone_growth 𝒢 h_val_compat_3 le_rfl (by omega)
  have h_growth_expansion : 𝒢.valuation_compatibility_state_machine_expansion a' X (L + threshold_power a' 1) 2 := germ_monotone_growth 𝒢 h_val_compat_3 (by omega) (by omega)
  have valuation_compat_state : 𝒢.valuation_compatibility_state_machine_expansion a' X (L + threshold_power a' 1) 0 := germ_monotone_growth 𝒢 h_val_compat_3 (by omega) (by rw [c0]; omega)
  have h_growth : 𝒢.valuation_compatibility_state_machine_expansion a' X L 3 := germ_monotone_growth 𝒢 h_val_compat_3 le_rfl (by omega)
  have h_in_or_inv : ∀ l, ξ l ∈ 𝒢.z.A := fun l => (h_mem_closed_ball.2 l).1.1
  have h_compose_elim : ∀ l, 𝒢.z.val (ξ l) ≠ 0 := fun l => (h_mem_closed_ball.2 l).2
  have hfA : ∀ l, f l ∈ 𝒢.z.A := fun l => (hfU.2 l).1.1
  have hfv : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hfU.2 l).2
  have v_in_g_set : ∀ i l, v i (ξ l) ∈ 𝒢.z.A := fun i l =>
    ((field_ext_intro F 𝒢 a' X L).2.2.2.2.2.1 (ξ l) (v i) h_ready_result_2 (h_mem_closed_ball.2 l).1 (h_intro_68 i)).1
  have h_u_b_in_g : ∀ i l, u i (ξ l) ∈ 𝒢.z.A := fun i l =>
    ((field_ext_intro F 𝒢 a' X L).2.2.2.2.2.1 (ξ l) (u i) h_ready_result_2 (h_mem_closed_ball.2 l).1 (hu_basis i)).1
  have h_u_in_g : ∀ i l, u i (f l) ∈ 𝒢.z.A := fun i l =>
    ((field_ext_intro F 𝒢 a' X (L + threshold_power a' 1)).2.2.2.2.2.1 (f l) (u i) h_growth_expansion (hfU.2 l).1
      (fun j => 𝒢.germ_monotone_in_L (by omega) le_rfl (by omega) (hu_basis i j))).1
  have valuation_fixes_rat : ∀ c : ℚ, (c : 𝒢.K) ∈ 𝒢.z.A := fun c => (valuation_ring_hom_rat 𝒢.z hz c).1
  have h_val_fixes_rat : ∀ c : ℚ, 𝒢.z.val (c : 𝒢.K) = c := fun c => (valuation_ring_hom_rat 𝒢.z hz c).2
  have h_inv_in_g : ∀ l, (ξ l)⁻¹ ∈ 𝒢.z.A ∧ 𝒢.z.val (ξ l)⁻¹ = (𝒢.z.val (ξ l))⁻¹ := fun l =>
    valuation_ring_hom_inv 𝒢.z hz (h_in_or_inv l) (h_compose_elim l)
  have hfi : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A ∧ 𝒢.z.val (f l)⁻¹ = (𝒢.z.val (f l))⁻¹ := fun l =>
    valuation_ring_hom_inv 𝒢.z hz (hfA l) (hfv l)
  have h_coeff_bounded : ((q : ℕ) : 𝒢.K) ∈ 𝒢.z.A := natCast_mem 𝒢.z.A q
  have zero_character_bounded_denominator : (q : F) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h_one_le_rho : w (((q * ρ : ℚ)) : F) ≤ 1 := by push_cast; exact hρ
  obtain ⟨O, 𝒲, obtain_witness_6, hO⟩ := h_meromorphic_entries 𝒢.K F 𝒢.z scaled_symmetric_bilinear_form q (q * ρ) w hz hq hbq hw hwq h_one_le_rho
  set ι' := algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) with hι'
  set d : Derivation ℚ 𝒢.K 𝒢.K := ∑ b, ((C b : ℚ) : 𝒢.K) • u b with hd
  have h_d_expand : ∀ g, d g = ∑ b, ((C b : ℚ) : 𝒢.K) * u b g := fun g => by simp [hd]
  obtain ⟨D₀, h_eventually_2⟩ := orbit_separation 𝒢.K d
  choose v' hv' using fun i => orbit_separation 𝒢.K (v i)
  have h_exp_neg_small : ∀ k, 𝒢.constrained_simplex X L (Sum.elim y (ξ ∘ I) k) := by
    rintro (k | k)
    · exact (hy k).1
    · exact (h_mem_closed_ball.2 (I k)).1
  have h_continuous_ext : ∀ k, ∃ c : ℚ, 𝒢.z.val (Sum.elim y (ξ ∘ I) k) = c := by
    rintro (k | k)
    · exact (hy k).2
    · exact h_valuation_cond_2 k
  choose discriminant_coeff linear_bound_2 using h_continuous_ext
  have hcard : card (γ ⊕ Fin r) ≤ 2 ^ a' := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have := double_n_le_pow_two a'
    omega
  have h_j_bound_2 : ∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, main_estimates_and_descent scaled_symmetric_bilinear_form P →
      bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.choice_admissibility X (size L) P := by
    intro P hP
    have eval_sum_le_size : scaled_symmetric_bilinear_form ≤ size L := (h_le_self_pow.trans hb2).trans (h_le_2.trans (L_le_size_L L))
    refine ⟨hP.1.trans eval_sum_le_size, ?_⟩
    calc bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs P ≤ 2 ^ scaled_symmetric_bilinear_form := hP.2
      _ ≤ X ^ scaled_symmetric_bilinear_form := Nat.pow_le_pow_left (by omega) _
      _ ≤ X ^ size L := Nat.pow_le_pow_right (by omega) eval_sum_le_size
  have h_height_bound_22 : ∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, main_estimates_and_descent scaled_symmetric_bilinear_form P →
      ι' (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) = 0 ∨
        ι' (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) ∈ 𝒲.H := by
    intro P hP
    have hreg := (field_ext_intro F 𝒢 a' X L).2.2.2.1 (γ ⊕ Fin r) (Sum.elim y (ξ ∘ I)) P h_g_le_a h_le_2 hX hcard
      h_exp_neg_small (h_j_bound_2 P hP)
    by_cases h0 : MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P = 0
    · left; rw [h0, map_zero]
    right
    have cons_le_sum_pairs := ((field_ext_intro F 𝒢 a' X (L + threshold_power a' 1)).2.2.2.2.1 _ valuation_compat_state hreg).1 h0
    have complex_sign_to_zmod2 : 𝒢.z.val (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) =
        ((MvPolynomial.aeval discriminant_coeff P : ℚ) : F) := by
      rw [(aeval_val_commutes 𝒢.z _ (fun k => (h_exp_neg_small k).1) P).2]
      have : 𝒢.z.val ∘ Sum.elim y (ξ ∘ I) = (algebraMap ℚ F).toIntAlgHom ∘ discriminant_coeff := by
        ext k; simp [linear_bound_2 k]
      rw [this]
      exact (MvPolynomial.comp_aeval_apply discriminant_coeff (algebraMap ℚ F).toIntAlgHom P).symm
    have hc0 : MvPolynomial.aeval discriminant_coeff P ≠ 0 := by
      intro h; apply cons_le_sum_pairs; rw [complex_sign_to_zmod2, h, Rat.cast_zero]
    obtain ⟨e, he⟩ := nonarch_val_rat_power_of_q w hq hw hwq _ hc0
    exact ((hO _ hreg.1).2.2 e (by rw [complex_sign_to_zmod2]; exact he)).1
  have h_q_ne_zero_3 : 0 ≤ w q := by positivity
  have nf_exists : ∀ l, 𝒲.witt_congruence_pair ((q : AlgebraicClosure 𝒢.K) • D₀) (ι' (f l)) := by
    intro l
    right
    obtain ⟨e, he, hae⟩ := hfe l
    obtain ⟨hH, hch⟩ := (hO (f l) (hfA l)).2.2 e he
    refine ⟨hH, ?_⟩
    have h_in_z_2 : d (f l) ∈ 𝒢.z.A ∧
        𝒢.z.val (d (f l)) = ∑ b, (C b : F) * 𝒢.z.val (u b (f l)) := by
      rw [h_d_expand]
      have := valuation_preserves_finite_sum 𝒢.z Finset.univ (fun b => ((C b : ℚ) : 𝒢.K) * u b (f l))
        (fun b _ => 𝒢.z.A.mul_mem (valuation_fixes_rat _) (h_u_in_g b l))
      refine ⟨this.1, this.2.trans ?_⟩
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z (valuation_fixes_rat _) (h_u_in_g b l), h_val_fixes_rat]
    have hm1 : d (f l) * (f l)⁻¹ ∈ 𝒢.z.A := 𝒢.z.A.mul_mem h_in_z_2.1 (hfi l).1
    have exponential_inverse_for_level_two : d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K) ∈ 𝒢.z.A := 𝒢.z.A.sub_mem hm1 (valuation_fixes_rat _)
    have hgA : (q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K)) ∈ 𝒢.z.A :=
      𝒢.z.A.mul_mem h_coeff_bounded exponential_inverse_for_level_two
    have coeff_eval_eq : 𝒢.z.val ((q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K))) =
        q * (alpha_mul_w_zero l - ρ * e) := by
      rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z h_coeff_bounded exponential_inverse_for_level_two, val_nat_cast_valuation_derivation_defect, val_sub_on_carrier 𝒢.z hm1 (valuation_fixes_rat _), valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z h_in_z_2.1 (hfi l).1,
        h_in_z_2.2, (hfi l).2, h_val_fixes_rat]
      simp only [alpha_mul_w_zero, Matrix.vecMul, dotProduct, Germ.prodLift_x, Matrix.of_apply, Function.comp_apply]
      push_cast
      ring
    have hlt : O.valuation (ι' ((q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K)))) < 1 := by
      rw [← (hO _ hgA).2.1, coeff_eval_eq, map_mul]
      calc w q * w (alpha_mul_w_zero l - ρ * e) ≤ w q * 1 := by gcongr
        _ < 1 := by simpa using hwq
    have rational_in_zmultiples_implies_zero : ι' (f l) ≠ 0 := by
      rw [map_ne_zero]
      intro h; apply hfv l; rw [h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
    convert hlt using 2
    rw [hch, Derivation.smul_apply, h_eventually_2]
    simp only [map_mul, map_sub, map_inv₀, map_natCast, map_ratCast, smul_eq_mul]
    push_cast
    field_simp
    rfl
  obtain ⟨c, hc⟩ := h_t_mem_invariant v' hv' O 𝒲 ((q : AlgebraicClosure 𝒢.K) • D₀) h_height_bound_22 nf_exists
  have h_independent_pair_3 : 𝒢.independent_pair_structure X L v := ⟨hbasis.1.1.comp Sum.inl Sum.inl_injective, fun i j => h_intro_68 i j⟩
  have h_range_eq : r ≤ a' := by omega
  have hUt : 𝒢.galois_divisor_group a' X L (ξ ∘ I) := ⟨by simpa using h_range_eq, fun k => h_mem_closed_ball.2 (I k)⟩
  obtain ⟨P₀, hP₀⟩ := h_dual_derivations F 𝒢 a' X L (Fin r) (ξ ∘ I) v h_growth hUt h_independent_pair_3 det_ratio_eq
  have submatrix_det_ne_zero := hP₀.2.2.1
  have row_lin_indep : LinearIndependent F (𝒢.prodLift_x v ξ).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g ᵥ* scaled_submatrix (𝒢.z.val ∘ (ξ ∘ I)) (𝒢.prodLift_x v (ξ ∘ I)) id = 0 := by
      ext k
      have := congrFun hg (I k)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row,
        Germ.prodLift_x, Matrix.of_apply] at this
      simp only [Matrix.vecMul, dotProduct, scaled_submatrix, Matrix.of_apply, Germ.prodLift_x,
        Function.comp_apply,
        id, Pi.zero_apply]
      simp_rw [mul_div_assoc']
      rw [← Finset.sum_div, this, zero_div]
    exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero submatrix_det_ne_zero h0) i
  obtain ⟨J, h_transfer_4, h_transfer_9⟩ := effective_transfer_property_holds F ι (Fin r) w (fun l => 𝒢.z.val (ξ l)) (𝒢.prodLift_x v ξ) h_compose_elim row_lin_indep
  set valuation_height_diophantine_approximation : Matrix (Fin r) ι 𝒢.K := Matrix.of fun i l => v i (ξ l) * (ξ l)⁻¹ with h_int_structure
  have h_jordan_hom_mem : ∀ i l, valuation_height_diophantine_approximation i l ∈ 𝒢.z.A := fun i l => 𝒢.z.A.mul_mem (v_in_g_set i l) (h_inv_in_g l).1
  have galois_scaling_eq : ∀ i l, 𝒢.z.val (valuation_height_diophantine_approximation i l) = 𝒢.prodLift_x v ξ i l / 𝒢.z.val (ξ l) := by
    intro i l
    simp only [h_int_structure, Matrix.of_apply]
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z (v_in_g_set i l) (h_inv_in_g l).1, (h_inv_in_g l).2, div_eq_mul_inv]
    rfl
  set M : Matrix (Fin r) (Fin r) 𝒢.K := valuation_height_diophantine_approximation.submatrix id J with hM
  have h_in_z_a : ∀ i k, M i k ∈ 𝒢.z.A := fun i k => h_jordan_hom_mem i (J k)
  have h_map_split_aeval : M.map 𝒢.z.val = scaled_submatrix (fun l => 𝒢.z.val (ξ l)) (𝒢.prodLift_x v ξ) J := by
    ext i k
    simp only [hM, Matrix.map_apply, Matrix.submatrix_apply, id, scaled_submatrix, Matrix.of_apply]
    exact galois_scaling_eq i (J k)
  have map_det_ne_zero : (M.map 𝒢.z.val).det ≠ 0 := h_map_split_aeval ▸ h_transfer_4
  obtain ⟨h_inv_2, h_matrix_inv_result⟩ := val_matrix_inverse 𝒢.z hz M h_in_z_a map_det_ne_zero
  have h_det_ne_zero_8 : M.det ≠ 0 := by
    intro h
    have := (val_determinant 𝒢.z M h_in_z_a).2
    rw [h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations] at this
    exact map_det_ne_zero this.symm
  have h_mul_vec_zero : IsUnit M.det := isUnit_iff_ne_zero.mpr h_det_ne_zero_8
  have h_log_bound_30 : ∀ l, d (ξ l) ∈ 𝒢.z.A ∧
      𝒢.z.val (d (ξ l)) = ∑ b, (C b : F) * 𝒢.z.val (u b (ξ l)) := by
    intro l
    rw [h_d_expand]
    have := valuation_preserves_finite_sum 𝒢.z Finset.univ (fun b => ((C b : ℚ) : 𝒢.K) * u b (ξ l))
      (fun b _ => 𝒢.z.A.mul_mem (valuation_fixes_rat _) (h_u_b_in_g b l))
    refine ⟨this.1, this.2.trans ?_⟩
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z (valuation_fixes_rat _) (h_u_b_in_g b l), h_val_fixes_rat]
  have unit_in_group : ∀ l, d (ξ l) * (ξ l)⁻¹ ∈ 𝒢.z.A := fun l => 𝒢.z.A.mul_mem (h_log_bound_30 l).1 (h_inv_in_g l).1
  choose existence_of_analytic_factorization h_analytic_factor using fun l => obtain_witness_6 (ι' (ξ l))
  set g : Fin r → 𝒢.K := fun k => ((existence_of_analytic_factorization (J k) : ℚ) : 𝒢.K) - q * (d (ξ (J k)) * (ξ (J k))⁻¹) with hg
  set c₀ : Fin r → 𝒢.K := g ᵥ* M⁻¹ with hc₀
  set G : ι → 𝒢.K := fun l => q * (d (ξ l) * (ξ l)⁻¹) + ∑ i, c₀ i * valuation_height_diophantine_approximation i l with hG
  set is_norm_on_R2 : Matrix (Fin r) ι 𝒢.K := M⁻¹ * valuation_height_diophantine_approximation with mem_adjoin_inverse_eval
  have hgA : ∀ k, g k ∈ 𝒢.z.A := fun k => 𝒢.z.A.sub_mem (valuation_fixes_rat _) (𝒢.z.A.mul_mem h_coeff_bounded (unit_in_group _))
  have h_mem_3 : ∀ i, c₀ i ∈ 𝒢.z.A := fun i => by
    simp only [hc₀, Matrix.vecMul, dotProduct]
    exact 𝒢.z.A.sum_mem fun k _ => 𝒢.z.A.mul_mem (hgA k) (h_inv_2 k i)
  have h_ga_le_as : ∀ l, G l ∈ 𝒢.z.A := fun l => 𝒢.z.A.add_mem (𝒢.z.A.mul_mem h_coeff_bounded (unit_in_group l))
    (𝒢.z.A.sum_mem fun i _ => 𝒢.z.A.mul_mem (h_mem_3 i) (h_jordan_hom_mem i l))
  have h_norm_convergence : ∀ k l, is_norm_on_R2 k l ∈ 𝒢.z.A := fun k l => by
    rw [mem_adjoin_inverse_eval, Matrix.mul_apply]
    exact 𝒢.z.A.sum_mem fun i _ => 𝒢.z.A.mul_mem (h_inv_2 k i) (h_jordan_hom_mem i l)
  have norm_times_unit : ∀ k l, 𝒢.z.val (is_norm_on_R2 k l) =
      ((scaled_submatrix (fun l => 𝒢.z.val (ξ l)) (𝒢.prodLift_x v ξ) J)⁻¹ * 𝒢.prodLift_x v ξ) k l / 𝒢.z.val (ξ l) := by
    intro k l
    have hs := valuation_preserves_finite_sum 𝒢.z Finset.univ (fun i => M⁻¹ k i * valuation_height_diophantine_approximation i l)
      (fun i _ => 𝒢.z.A.mul_mem (h_inv_2 k i) (h_jordan_hom_mem i l))
    rw [mem_adjoin_inverse_eval, Matrix.mul_apply, hs.2, Matrix.mul_apply, Finset.sum_div, ← h_map_split_aeval, ← h_matrix_inv_result]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z (h_inv_2 k i) (h_jordan_hom_mem i l), galois_scaling_eq, Matrix.map_apply, mul_div_assoc]
  have hNO : ∀ k l, ι' (is_norm_on_R2 k l) ∈ O := fun k l =>
    ((hO _ (h_norm_convergence k l)).1).mp (by rw [norm_times_unit]; exact h_transfer_9 k l)
  have main_hypothesis : valuation_height_diophantine_approximation = M * is_norm_on_R2 := by
    rw [mem_adjoin_inverse_eval, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h_mul_vec_zero, Matrix.one_mul]
  have h_vmap_eq_g : c₀ ᵥ* M = g := by
    rw [hc₀, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ h_mul_vec_zero, Matrix.vecMul_one]
  have h_in_vanishing_ideal_2 : ∀ k, G (J k) = ((existence_of_analytic_factorization (J k) : ℚ) : 𝒢.K) := by
    intro k
    have h1 : ∑ i, c₀ i * valuation_height_diophantine_approximation i (J k) = (c₀ ᵥ* M) k := rfl
    simp only [hG]
    rw [h1, h_vmap_eq_g, hg]
    ring
  set C' : Fin r → F := fun i => 𝒢.z.val (c₀ i) / q with hC'
  have h_group : ∀ l, 𝒢.z.val (G l) = q * place_log_bound C' l := by
    intro l
    have hs := valuation_preserves_finite_sum 𝒢.z Finset.univ (fun i => c₀ i * valuation_height_diophantine_approximation i l)
      (fun i _ => 𝒢.z.A.mul_mem (h_mem_3 i) (h_jordan_hom_mem i l))
    have e1 : 𝒢.z.val (G l) = q * (𝒢.z.val (d (ξ l)) * (𝒢.z.val (ξ l))⁻¹) +
        ∑ i, 𝒢.z.val (c₀ i) * (𝒢.prodLift_x v ξ i l / 𝒢.z.val (ξ l)) := by
      simp only [hG]
      rw [add_preserves_val 𝒢.z (𝒢.z.A.mul_mem h_coeff_bounded (unit_in_group l)) hs.1, valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z h_coeff_bounded (unit_in_group l), val_nat_cast_valuation_derivation_defect,
        valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z (h_log_bound_30 l).1 (h_inv_in_g l).1, (h_inv_in_g l).2, hs.2]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations 𝒢.z (h_mem_3 i) (h_jordan_hom_mem i l), galois_scaling_eq]
    rw [e1, (h_log_bound_30 l).2]
    simp only [place_log_bound, hC', Matrix.vecMul, dotProduct, Pi.add_apply, Germ.prodLift_x, Matrix.of_apply,
      Function.comp_apply]
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have iota_ne_zero : ∀ l, ι' (ξ l) ≠ 0 := fun l => by
    rw [map_ne_zero]
    intro h; apply h_compose_elim l; rw [h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  set E : Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K) :=
    (q : AlgebraicClosure 𝒢.K) • D₀ + ∑ i, c i • v' i with hE
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ l, ι' (ξ l) ∈ 𝒲.H ∧
      O.valuation (E (ι' (ξ l)) / ι' (ξ l) - 𝒲.ch (ι' (ξ l))) < 1 := fun l =>
    (hc l).resolve_left (iota_ne_zero l)
  set η : ι → AlgebraicClosure 𝒢.K := fun l => E (ι' (ξ l)) / ι' (ξ l) - 𝒲.ch (ι' (ξ l)) with hη
  have ratio_e_over_iota : ∀ l, E (ι' (ξ l)) / ι' (ξ l) =
      q * ι' (d (ξ l) * (ξ l)⁻¹) + ∑ i, c i * ι' (valuation_height_diophantine_approximation i l) := by
    intro l
    have h1 : E (ι' (ξ l)) = q * ι' (d (ξ l)) + ∑ i, c i * ι' (v i (ξ l)) := by
      simp only [hE, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
      simp [hι', h_eventually_2, hv']
    rw [h1, add_div, Finset.sum_div]
    simp only [h_int_structure, Matrix.of_apply, map_mul, map_inv₀]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
  have h_mem_z : ∀ l, ι' (G l) = q * ι' (d (ξ l) * (ξ l)⁻¹) + ∑ i, ι' (c₀ i) * ι' (valuation_height_diophantine_approximation i l) := by
    intro l
    simp only [hG, map_add, map_mul, map_sum, map_natCast]
  set Δ : Fin r → AlgebraicClosure 𝒢.K := fun i => c i - ι' (c₀ i) with hΔ
  have hdiff : ∀ l, E (ι' (ξ l)) / ι' (ξ l) - ι' (G l) = ∑ i, Δ i * ι' (valuation_height_diophantine_approximation i l) := by
    intro l
    rw [ratio_e_over_iota, h_mem_z]
    simp only [hΔ, sub_mul, Finset.sum_sub_distrib]
    ring
  have h_extra_47 : ∀ k, ∑ i, Δ i * ι' (M i k) = η (J k) := by
    intro k
    have h1 : ∀ i, M i k = valuation_height_diophantine_approximation i (J k) := fun i => rfl
    simp only [h1]
    rw [← hdiff (J k), h_in_vanishing_ideal_2 k, map_ratCast, ← h_analytic_factor (J k)]
  have hsplit : ∀ l, ∑ i, Δ i * ι' (valuation_height_diophantine_approximation i l) = ∑ k, η (J k) * ι' (is_norm_on_R2 k l) := by
    intro l
    have h1 : ∀ i, valuation_height_diophantine_approximation i l = ∑ k, M i k * is_norm_on_R2 k l := fun i => by
      rw [main_hypothesis, Matrix.mul_apply]
    simp only [h1, map_sum, map_mul, ← h_extra_47, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have log_bound : ∀ l, ι' (G l) = 𝒲.ch (ι' (ξ l)) + (η l - ∑ k, η (J k) * ι' (is_norm_on_R2 k l)) := by
    intro l
    rw [← hsplit, ← hdiff]
    simp only [hη]
    ring
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ l, O.valuation (η l - ∑ k, η (J k) * ι' (is_norm_on_R2 k l)) < 1 := by
    intro l
    have h1 : ∀ k, O.valuation (η (J k) * ι' (is_norm_on_R2 k l)) < 1 := fun k => by
      rw [map_mul]
      calc O.valuation (η (J k)) * O.valuation (ι' (is_norm_on_R2 k l)) ≤ O.valuation (η (J k)) * 1 := by
            gcongr
            exact O.valuation_le_one ⟨_, hNO k l⟩
        _ < 1 := by rw [mul_one]; exact (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (J k)).2
    have h2 := Valuation.map_sum_lt O.valuation one_ne_zero (s := Finset.univ) (fun k _ => h1 k)
    calc O.valuation (η l - ∑ k, η (J k) * ι' (is_norm_on_R2 k l))
        ≤ max (O.valuation (η l)) (O.valuation (∑ k, η (J k) * ι' (is_norm_on_R2 k l))) :=
          Valuation.map_sub _ _ _
      _ < 1 := max_lt (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat l).2 h2
  refine ⟨C', fun l => ⟨?_, ?_⟩⟩
  · rw [← h_group l, (hO _ (h_ga_le_as l)).1, log_bound l]
    exact O.add_mem _ _ (𝒲.integral _ (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat l).1) (O.mem_of_valuation_le_one _ (aeval_homogeneous_scaling_span_integrality_transcendence l).le)
  · intro e he
    have hch := ((hO (ξ l) (h_in_or_inv l)).2.2 e he).2
    have hA2 : G l - (((q * ρ * e : ℚ)) : 𝒢.K) ∈ 𝒢.z.A := 𝒢.z.A.sub_mem (h_ga_le_as l) (valuation_fixes_rat _)
    have global_presentation_existence_conjecture_trivial : 𝒢.z.val (G l - (((q * ρ * e : ℚ)) : 𝒢.K)) = q * (place_log_bound C' l - ρ * e) := by
      rw [val_sub_on_carrier 𝒢.z (h_ga_le_as l) (valuation_fixes_rat _), h_group, h_val_fixes_rat]
      push_cast
      ring
    rw [← global_presentation_existence_conjecture_trivial, (hO _ hA2).2.1, map_sub, map_ratCast, ← hch, log_bound l]
    simpa using aeval_homogeneous_scaling_span_integrality_transcendence l

end bounded_height_framework.V.height_bound_roth_theorem
