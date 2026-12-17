module
public import Proofs.diophantine_approximation_stability
public import Proofs.index_reconstruction_distance
public import Proofs.operator_norm_and_concentration
public import Proofs.modular_reduction_crt
public import Proofs.modular_measure_approximation
public import Proofs.row_operation_congruence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2.cone_foldr_summability
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_crt_injectivity_zmod_crt_matrix_action {a M N : ℕ} [NeZero a] [NeZero M] (hN : N = a * M) {z z' : ZMod a} {h h' : ZMod M}
    (he : ((z.val + a * h.val : ℕ) : ZMod N) = ((z'.val + a * h'.val : ℕ) : ZMod N)) : z = z' ∧ h = h' := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have bound : ∀ (y : ZMod a) (k : ZMod M), y.val + a * k.val < a * M := fun y k => by
    have hy := ZMod.val_lt y
    have hk := ZMod.val_lt k
    calc y.val + a * k.val < a + a * k.val := by omega
      _ = a * (k.val + 1) := by ring
      _ ≤ a * M := Nat.mul_le_mul_left _ hk
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (bound z h), Nat.mod_eq_of_lt (bound z' h')] at he
  have hz : z.val = z'.val := by
    have := congrArg (· % a) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt z),
      Nat.mod_eq_of_lt (ZMod.val_lt z')] at this
    exact this
  have hh : h.val = h'.val := by
    have := congrArg (· / a) he
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt z),
      Nat.div_eq_of_lt (ZMod.val_lt z'), zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ hz, ZMod.val_injective _ hh⟩

theorem evaluation_as_zmod_val (E : main_structure_spectral_character_approximation L) (r : ℕ) {q : ℕ} (Y : product_finite_type → vec_mod_q E.w.D q) (o : product_finite_type) (j : E.w.D) :
    E.lift_to_power r Y o j = ((Y o j).val : ZMod (E.P ^ r)) := by
  show (((E.w.basis_poly_term 1).repr (lift_vec_to_O (E.w.basis_poly_term 1) (Y o)) j : ℤ) : ZMod (E.P ^ r)) = _
  rw [basis_repr_rounding]
  exact Int.cast_natCast _

theorem inverse_power_dominates_error (k : ℕ) : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
  refine ⟨k + 2, fun E hE => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.sc_T_lower_bound]
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  have h_power_bound_23 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ jac_det_field (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
  have h_continuous_3 : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx hcR
  have h_t_pos_2 : 0 < E.sc.T := by linarith
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 := by
        gcongr
        exact he.trans (inv_anti₀ (by positivity) h_continuous_3)
    _ = (E.sc.T ^ k)⁻¹ := by
        rw [pow_add]
        field_simp
    _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) h_power_bound_23 k)

theorem covering_preserved_under_combination (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (hasFDeriv_re_of_hasDerivAt : r ≤ e)
    (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : product_finite_type → vec_mod_q E.w.D (E.P ^ e))
    (H H' : product_finite_type → vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → product_finite_type → vec_mod_q E.w.D (E.P ^ e))
    (hU : uniform_random_variable (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    uniform_random_variable (shifted_pair (E.add_mod_q (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.add_mod_q X Y)) (E.add_mod_q X Y)) := by
  have nonvanishing_period : NeZero (E.P ^ r) := ⟨fun h => NeZero.ne (E.P ^ e * E.Υ ^ 2)
    (by rw [show e = r + (e - r) by omega, pow_add, h, zero_mul, zero_mul])⟩
  have hN : E.P ^ e * E.Υ ^ 4 = E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hasFDeriv_re_of_hasDerivAt]
  have hdvd : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hasFDeriv_re_of_hasDerivAt
  have h_extra_45 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right hdvd _
  let g : ZMod (E.P ^ e) →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  let g' : ZMod (E.P ^ e * E.Υ ^ 2) →+* ZMod (E.P ^ r) := ZMod.castHom h_extra_45 (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let diff_times_count : vec_mod_q E.w.D (E.P ^ e) →+ vec_mod_q E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have h_g_d_bound : Function.Surjective diff_times_count := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let pair_zero_eq_encode_decode_state : ((vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × vec_mod_q E.w.D (E.P ^ e) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → vec_mod_q E.w.D (E.P ^ e))) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × vec_mod_q E.w.D (E.P ^ e) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    ((AddMonoidHom.fst _ _).comp (AddMonoidHom.fst _ _)).prod
      (((AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.fst _ _))).prod (AddMonoidHom.snd _ _))
  have rational_in_zmultiples_implies_zero : Function.Surjective pair_zero_eq_encode_decode_state := by
    rintro ⟨x, y, h⟩
    exact ⟨((x, y, 0, 0), h), by simp [pair_zero_eq_encode_decode_state]⟩
  have h0 := uniform_random_variable.comp hU (surjective_add_hom_is_measurable pair_zero_eq_encode_decode_state rational_in_zmultiples_implies_zero)
  let ψ : vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × vec_mod_q E.w.D (E.P ^ e) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →
      vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × vec_mod_q E.w.D (E.P ^ e) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    fun q => (fun j => q.1 j + (((q.2.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2)), q.2.1, q.2.2)
  have hψ : Function.Bijective ψ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    rintro ⟨x, y, h⟩ ⟨x', y', h'⟩ he
    simp only [ψ, Prod.mk.injEq] at he
    obtain ⟨hx, rfl, rfl⟩ := he
    have : x = x' := funext fun j => add_right_cancel (congrFun hx j)
    subst this
    rfl
  have h1 := uniform_random_variable.comp h0 (equiv_is_valid (Equiv.ofBijective ψ hψ))
  let f2 : vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × vec_mod_q E.w.D (E.P ^ e) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →+
      vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × vec_mod_q E.w.D (E.P ^ r) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    (AddMonoidHom.id _).prodMap (diff_times_count.prodMap (AddMonoidHom.id _))
  have hf2 : Function.Surjective f2 := by
    rintro ⟨x, y, h⟩
    obtain ⟨y', hy'⟩ := h_g_d_bound y
    exact ⟨(x, y', h), by simp [f2, hy']⟩
  have h2 := uniform_random_variable.comp h1 (surjective_add_hom_is_measurable f2 hf2)
  let φ : vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × vec_mod_q E.w.D (E.P ^ r) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →
      vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 4) × vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) := fun q =>
    (fun j => (((q.2.1 j - g' (q.1 j)).val + E.P ^ r * (q.2.2 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((q.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), q.1)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, z, h⟩ ⟨u', z', h'⟩ he
      simp only [φ, Prod.mk.injEq] at he
      obtain ⟨hw, rfl⟩ := he
      have key : ∀ j, z j - g' (u j) = z' j - g' (u j) ∧ h j = h' j := fun j =>
        zmod_crt_injectivity_zmod_crt_matrix_action hN (add_right_cancel (congrFun hw j))
      have hz : z = z' := funext fun j => sub_left_inj.mp (key j).1
      have hh : h = h' := funext fun j => (key j).2
      subst hz
      subst hh
      rfl
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
      rw [hN, mul_pow]
      ring
  have h3 := uniform_random_variable.comp h2 (equiv_is_valid (Equiv.ofBijective φ hφ))
  convert h3 using 1
  funext ω
  refine Prod.ext ?_ rfl
  funext j
  show (((E.lift_to_power r (fun ω j => -X ω j) ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
    (((g (Y ω j) - g' (X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2)))).val + E.P ^ r * (H' ω j).val : ℕ) :
        ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
  congr 4
  rw [evaluation_as_zmod_val, map_add, map_natCast]
  simp only [g, g', ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [show (((-X ω j).val : ℕ) : ZMod (E.P ^ r)) = ZMod.cast (-X ω j) from (ZMod.cast_eq_val _).symm,
    ZMod.cast_neg h_extra_45, ZMod.cast_eq_val]
  ring

theorem covering_preserved_under_negation (E : main_structure_spectral_character_approximation L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (hasFDeriv_re_of_hasDerivAt : r ≤ e)
    (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : product_finite_type → vec_mod_q E.w.D (E.P ^ e))
    (H H' : product_finite_type → vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → product_finite_type → vec_mod_q E.w.D (E.P ^ e))
    (hU : uniform_random_variable (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    uniform_random_variable (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) := by
  have : NeZero (E.P ^ r) := ⟨fun h => NeZero.ne (E.P ^ e * E.Υ ^ 2)
    (by rw [show e = r + (e - r) by omega, pow_add, h, zero_mul, zero_mul])⟩
  have hdvd : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ hasFDeriv_re_of_hasDerivAt) _
  let f : ((vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × vec_mod_q E.w.D (E.P ^ e) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → vec_mod_q E.w.D (E.P ^ e))) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2) × vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    (-((AddMonoidHom.fst _ _).comp (AddMonoidHom.fst _ _))).prod (AddMonoidHom.snd _ _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    exact ⟨((-y, 0, 0, 0), v), by simp [f]⟩
  have hu := uniform_random_variable.comp hU (surjective_add_hom_is_measurable f hf)
  have h_lift_preserves_pair : uniform_random_variable (shifted_pair (fun ω j => -X ω j) H') := by
    convert hu using 1
    funext ω
    rfl
  have hp := modular_reduction_crt_lift.preservation_under E r hdvd _ H' h_lift_preserves_pair
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      uniform_random_variable (fun o (j : E.w.D) => ((((E.lift_to_power r (fun ω j => -X ω j) o j).val + E.P ^ r * (H' o j).val : ℕ)) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (sieve_data_structure_spectral_character_approximation.lift_top_mod_p_pow_r (E.lift_to_power r (fun ω j => -X ω j)) H' hp).1
  exact key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hasFDeriv_re_of_hasDerivAt])

theorem discrepancy_bound_for_reconstructed_map : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ (e : ℕ) (W : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 4))
    (U : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)), uniform_random_variable W →
    probability_x (fun o => E.w.twisted_module_map 1 W o ≠ E.w.twisted_module_map 1 (E.add_mod_q W U) o + (-1) * E.w.twisted_module_map 1 U o) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE e W U hW => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have one_le_upsilon_2 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hQ : E.P ^ e * E.Υ ^ 2 ≤ E.P ^ e * E.Υ ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right one_le_upsilon_2 (by norm_num))
  have q_ge_four : E.P ^ e * E.Υ ^ 4 = E.P ^ e * E.Υ ^ 2 * E.Υ ^ 2 := by ring
  have himp : ∀ o, E.w.twisted_module_map 1 W o ≠ E.w.twisted_module_map 1 (E.add_mod_q W U) o + (-1) * E.w.twisted_module_map 1 U o →
      ∃ j ∈ (Finset.univ : Finset E.w.D), E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2 ≤ (W o j).val := by
    intro o ho
    by_contra hno
    push Not at hno
    apply ho
    have boolean_component_weight : ∀ j, (E.add_mod_q W U o j).val = (W o j).val + (U o j).val := by
      intro j
      have h1 := hno j (Finset.mem_univ _)
      have h2 := ZMod.val_lt (U o j)
      simp only [main_structure_spectral_character_approximation.add_mod_q]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (U o j).val < E.P ^ e * E.Υ ^ 4),
        Nat.mod_eq_of_lt (by omega)]
    simp only [field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, additive_combinatorics_sieve.Field.lift_vec_to_O, boolean_component_weight, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    ring
  refine (additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.measure_mono_modular_arithmetic_and_measure_bounds himp).trans ?_
  refine (additive_combinatorics_sieve.Field.row_op_cone_bound.outer_measure_subadditivity_2 _ _).trans ?_
  have hj : ∀ j, probability_x (fun o => E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2 ≤ (W o j).val) ≤
      ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) / ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) := by
    intro j
    have h_j_eq_c4 : uniform_random_variable (fun o => W o j) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod (E.P ^ e * E.Υ ^ 4)) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have := uniform_random_variable.comp hW (surjective_add_hom_is_measurable _ hs)
      convert this using 1
      funext o
      rfl
    have := additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.val_lower_bound_measure h_j_eq_c4 (E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2)
    rwa [Nat.sub_sub_self hQ] at this
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.beta_T_bounds.1
  obtain ⟨-, -, h_bound_122, term_rcuemq, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by norm_num) hcR
  have h_ball_bound_3 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) h_bound_122
  have corollary_Q : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) term_rcuemq
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.sc_lo_sq_bound
    simp only [main_structure_spectral_character_approximation.Υ, Nat.cast_pow]
    exact this
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.lower_bound_on_M
    have house_pow_le_pow_house := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have one_point_weighted_sum_probabilistic_independence_bounds : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have h_pos_matrix_aux : (0 : ℝ) < ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    have : 0 < E.P ^ e * E.Υ ^ 2 := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have h_dot_product_pos : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast one_le_upsilon_2
  have h_ratio_in_oval : ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) / ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) = 1 / (E.Υ : ℝ) ^ 2 := by
    have hc : ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) = ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 := by
      rw [q_ge_four]
      push_cast
      ring
    rw [hc]
    field_simp
  rw [h_ratio_in_oval]
  have h_b_in_t1 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h_bound_plus_kappa : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have h1 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have h2 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) := h1.trans hY
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have alg_indep_result : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ corollary_Q.le
    rwa [inv_mul_cancel₀ corollary_Q.ne'] at this
  calc (Fintype.card E.w.D : ℝ) * (1 / (E.Υ : ℝ) ^ 2) ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 4) := by
        apply mul_le_mul hd _ (by positivity) (by linarith)
        exact one_div_le_one_div_of_le (by positivity) h_bound_plus_kappa
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
        have h3 : 8 * (E.g.β * E.sc.T) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 3]
        have h4 : 0 < E.sc.T := by linarith
        nlinarith [mul_le_mul_of_nonneg_left alg_indep_result (by positivity : (0:ℝ) ≤ (E.g.β * E.sc.T) ^ 4 / E.g.β)]

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2.cone_foldr_summability

end
