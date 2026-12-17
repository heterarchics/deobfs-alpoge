module

public import Proofs.spectral_approximation_main
public import Proofs.sum_distance_bounds_2
public import Proofs.crt_independence_lift
public import Proofs.outer_measure_properties
public import Proofs.independent_family_props
public import Proofs.field_encoding_injectivity
public import Proofs.reduction_map_monotonicity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_existence_and_transfer
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem is_zmod_reduction (E : main_structure_spectral_character_approximation L) (r : ℕ) {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (o : product_finite_type) (j : E.w.D) :
    E.lift_to_power r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [main_structure_spectral_character_approximation.lift_to_power, basis_repr_to_zmod, field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, basis_repr_rounding]

theorem preservation_under (E : main_structure_spectral_character_approximation L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : product_finite_type → vec_mod_q E.w.D E.top) (H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)) (h : uniform_random_variable (shifted_pair Y H)) :
    uniform_random_variable (shifted_pair (E.lift_to_power r Y) H) := by
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ hr
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let diff_times_count : vec_mod_q E.w.D E.top →+ vec_mod_q E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have h_g_d_bound : Function.Surjective diff_times_count := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : vec_mod_q E.w.D E.top × vec_mod_q E.w.D (E.complement_power r) →+ vec_mod_q E.w.D (E.P ^ r) × vec_mod_q E.w.D (E.complement_power r) :=
    diff_times_count.prodMap (AddMonoidHom.id _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := h_g_d_bound y
    exact ⟨(x, v), by simp [f, hx]⟩
  have hu := uniform_random_variable.comp h (surjective_add_hom_is_measurable f hf)
  convert hu using 1
  funext o
  refine Prod.ext ?_ rfl
  funext j
  show E.lift_to_power r Y o j = ZMod.cast (Y o j)
  rw [is_zmod_reduction, ZMod.cast_eq_val, Int.cast_natCast]

theorem satisfies_crt_lift_independence_preservation (E : main_structure_spectral_character_approximation L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : product_finite_type → vec_mod_q E.w.D E.top) (H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)) (h : uniform_random_variable (shifted_pair Y H)) :
    uniform_random_variable (E.lift_top_mod_p_pow_r r Y H) := by
  have hp := preservation_under E r hr Y H h
  have key : ∀ (N : ℕ) [NeZero N], E.P ^ r * E.complement_power r = N →
      uniform_random_variable (fun o (j : E.w.D) => ((((E.lift_to_power r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    exact (sieve_data_structure_spectral_character_approximation.lift_top_mod_p_pow_r (E.lift_to_power r Y) H hp).1
  exact key E.top (by simp only [main_structure_spectral_character_approximation.complement_power, main_structure_spectral_character_approximation.top]; rw [← pow_add, Nat.add_sub_cancel' hr])

theorem elliptic_curve_property_at_seven_transfer (E : main_structure_spectral_character_approximation L) (hE : E.valid_encoding_structure_conditional_midpoint_protocol 7) {m r : ℕ} (hs : E.good_norm_condition m r E.top) : is_admissible_packing E.w E.sc m E.top := by
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have hW := E.beta_T_bounds.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ analytic_approx) hW.2.2.1
  have hlo : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ analytic_approx)) hW.2.2.2.1
  have lam_pow_bound : 5 ≤ E.P := E.lower_bound_on_M
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (by omega : 1 ≤ E.P)
  have lo_sq_bound : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [main_structure_spectral_character_approximation.Υ, Nat.cast_pow]; exact E.sc_lo_sq_bound
  have one_le_upsilon_2 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne E.Υ)
  have lo_le_upsilon : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
    have a1 : E.sc.lo ≤ E.sc.lo ^ 2 := le_self_pow₀ hlo (by norm_num)
    have a2 : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := le_self_pow₀ one_le_upsilon_2 (by norm_num)
    linarith
  refine ⟨?_, ?_⟩
  · rcases le_or_gt 0 (E.sc.Y ^ m) with hY | hY
    · exact (mul_le_mul_of_nonneg_left lo_le_upsilon hY).trans hs.1
    · have : E.sc.Y ^ m * E.sc.lo ≤ 0 := by nlinarith
      exact this.trans (Nat.cast_nonneg _)
  · have h_divides_2 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
    have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h_divides_2
    have h_log_bound_166 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
      rw [main_structure_spectral_character_approximation.top, Nat.cast_pow, Real.log_pow]
    have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ jac_det_field (by norm_num)
    have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.lower_bound_z]
    rw [htop]
    calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans h_log_bound_166) (by positivity) (by positivity)
      _ = E.Z ^ 6 + E.Z := by ring
      _ ≤ E.Z ^ 7 := by linarith
      _ ≤ E.sc.T := hE.2.1

theorem elliptic_curve_distance_bound : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (a : bounded_measurable_function L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → bounded_measurable_function.is_pull_family E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.good_norm_condition m r E.top → ∀ δ : ℝ, E.approximation_property_diophantine_approximation_main_10 m r δ a → ∀ (Y Y' : product_finite_type → vec_mod_q E.w.D E.top), uniform_random_variable Y → uniform_random_variable Y' →
        probability_x (fun o => E.lift_to_power r Y o ≠ E.lift_to_power r Y' o) ≤ E.sc.τ / 4 →
        dist (E.eval_S a E.top Y) (E.eval_S a E.top Y') ≤ 2 * δ + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 7, ?_⟩
  intro E hE m r a hm witt_map_eq hmn ha hr hs δ hT Y Y' hY hY' hres
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h_log_height_le : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_iterate_product_bound_2 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ jac_det_field (by norm_num)
    exact_mod_cast hr.trans (h_iterate_product_bound_2.trans (Nat.le_ceil _))
  obtain ⟨H, hH, hind⟩ := sieve_data_structure_spectral_character_approximation.exists_independent_witness (fun i : Fin 2 => ![Y, Y'] i)
    (fun i => by fin_cases i; exacts [hY.1, hY'.1]) (vec_mod_q E.w.D (E.complement_power r))
  have h_sum_elim_eq : ∀ i : Fin 2, measurable_wrt (![Y, Y'] i) (fun o (i' : Fin 2) => ![Y, Y'] i' o) :=
    fun i ω ω' h => congrFun h i
  have h_graded_ideal_eval : uniform_random_variable (shifted_pair Y H) := sieve_projection_bounds.indep_pair_uniform hY hH (Indep.mono hind (h_sum_elim_eq 0) (sieve_projection_bounds.indep_self H))
  have shifted_pair_data : uniform_random_variable (shifted_pair Y' H) :=
    sieve_projection_bounds.indep_pair_uniform hY' hH (Indep.mono hind (h_sum_elim_eq 1) (sieve_projection_bounds.indep_self H))
  have h1 := hT hs Y H h_graded_ideal_eval
  have h2 := hT hs Y' H shifted_pair_data
  have hU := satisfies_crt_lift_independence_preservation E r h_log_height_le Y H h_graded_ideal_eval
  have hU' := satisfies_crt_lift_independence_preservation E r h_log_height_le Y' H shifted_pair_data
  have hsub : probability_x (fun o => E.w.twisted_module_map 1 (E.lift_top_mod_p_pow_r r Y H) o ≠ E.w.twisted_module_map 1 (E.lift_top_mod_p_pow_r r Y' H) o) ≤
      probability_x (fun o => E.lift_to_power r Y o ≠ E.lift_to_power r Y' o) :=
    sieve_projection_bounds.entropy_monotone_in_event (fun o kernel_nonzero_2 heq => kernel_nonzero_2 (by
      have hx : E.lift_top_mod_p_pow_r r Y H o = E.lift_top_mod_p_pow_r r Y' H o := by
        funext j
        show ((((E.lift_to_power r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod E.top) =
          ((((E.lift_to_power r Y' o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod E.top)
        rw [heq]
      show lift_vec_to_O (E.w.basis_poly_term 1) (E.lift_top_mod_p_pow_r r Y H o) = lift_vec_to_O (E.w.basis_poly_term 1) (E.lift_top_mod_p_pow_r r Y' H o)
      rw [hx]))
  have h_log_height_bound_7 : probability_x (fun o => E.w.twisted_module_map 1 (E.lift_top_mod_p_pow_r r Y H) o ≠ E.w.twisted_module_map 1 (E.lift_top_mod_p_pow_r r Y' H) o) ≤ E.sc.τ / 2 := by
    linarith [E.sc.tau_positive_2]
  have hypotheses_imply_all_satisfying : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := ⟨hm, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, ha⟩
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have hadm := elliptic_curve_property_at_seven_transfer E (hE.mono (by omega)) hs
  have box_extension_bound := E.ℛ.dist_eT_sq hc1 hypotheses_imply_all_satisfying hadm hadm hU hU' h_log_height_bound_7
  have he : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    have he1 : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
    have hcR : k + 2 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
    have h_t_pos_2 : 0 < E.sc.T := by linarith
    have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ jac_det_field (by omega)).trans hE.2.1
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hcR)) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (pow_pos (by linarith) k) (pow_le_pow_left₀ (by linarith) hZT k)
  have hmid : dist (E.eval_S a E.top (E.lift_top_mod_p_pow_r r Y H)) (E.eval_S a E.top (E.lift_top_mod_p_pow_r r Y' H)) ≤ E.sc.e * E.sc.T ^ 2 :=
    (E.S.res.dist_nonexpanding_under _ _).trans box_extension_bound
  calc dist (E.eval_S a E.top Y) (E.eval_S a E.top Y')
      ≤ dist (E.eval_S a E.top Y) (E.eval_S a E.top (E.lift_top_mod_p_pow_r r Y H)) +
          dist (E.eval_S a E.top (E.lift_top_mod_p_pow_r r Y H)) (E.eval_S a E.top (E.lift_top_mod_p_pow_r r Y' H)) +
          dist (E.eval_S a E.top (E.lift_top_mod_p_pow_r r Y' H)) (E.eval_S a E.top Y') := dist_triangle4 _ _ _ _
    _ ≤ 2 * δ + (E.Z ^ k)⁻¹ := by
        rw [dist_comm (E.eval_S a E.top (E.lift_top_mod_p_pow_r r Y' H))]
        linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_existence_and_transfer

end
