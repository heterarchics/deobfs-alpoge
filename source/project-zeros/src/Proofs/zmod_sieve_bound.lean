module

public import Proofs.diophantine_approximation_stability
public import Proofs.zmod_crt_surjectivity
public import Proofs.threshold_existence_c_top
public import Proofs.pairing_divisor_approximation
public import Proofs.pairwise_height_lower_bound
public import Proofs.product_pairwise_distance
public import Proofs.lattice_pairing_reduction
public import Proofs.bilinear_form_independence_2
public import Proofs.product_metric_space_dist
public import Proofs.field_independence_counting
public import Proofs.evaluation_subadditivity
public import Proofs.isometry_predicate_property
public import Proofs.field_encoding_injectivity
public import Proofs.uniform_random_var_equiv
public import Proofs.kernel_equivariance_local
public import Proofs.independent_family_props
public import Proofs.entropy_dependence_restriction
public import Proofs.lattice_eval_orthogonal
public import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.entropy_sieve_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace zmod_decomposition

theorem zmod_decomposition_unique {a M N : ℕ} [NeZero a] [NeZero M] (hN : N = a * M) {z z' : ZMod a} {h h' : ZMod M}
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

theorem reduce_mod_cast (E : main_structure_spectral_character_approximation L) (r : ℕ) {q : ℕ} (Y : product_finite_type → vec_mod_q E.w.D q) (o : product_finite_type) (j : E.w.D) :
    E.lift_to_power r Y o j = ((Y o j).val : ZMod (E.P ^ r)) := by
  show (((E.w.basis_poly_term 1).repr (lift_vec_to_O (E.w.basis_poly_term 1) (Y o)) j : ℤ) : ZMod (E.P ^ r)) = _
  rw [basis_repr_rounding]
  exact Int.cast_natCast _

end zmod_decomposition

theorem multidim_sieve_bound : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → bounded_measurable_function L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (E.P ^ r))
      (H : ∀ i, product_finite_type → vec_mod_q E.w.D (E.complement_power r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (b i) (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) (q i)) →
      (∀ i, E.good_norm_condition m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      uniform_random_variable (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      inner_product_form (E.S.residual_map (kernel_quotient_path_construction E.w.W (fun ω (i : ι) => D i ω))) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c (fun _ => E.top) (fun i => E.lift_mod_n r (D i) (H i) E.top))) ≤ ∑ i, automorphism_family_weight m (c i) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cF, hF⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_and_height_estimates.existence_of_threshold_c_top (L := L)
  refine ⟨k + κ + 3 + cF, ?_⟩
  intro E hE ι _ _ m r b c q _ X D G hι hr _hb hc depth_bound_hypothesis htop hU
  classical
  have hEF : E.valid_encoding_structure_conditional_midpoint_protocol cF := hE.mono (by omega)
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ jac_det_field (by omega : k + κ + 3 + cF ≠ 0)) hE.2.1
  have h_z_pow_le_t : E.Z ^ κ ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ jac_det_field (by omega : κ ≤ k + κ + 3 + cF)) hE.2.1
  have h_t_pos_2 : 0 < E.sc.T := by linarith
  set approximation_admissibility : product_finite_type → (ι → vec_mod_q E.w.D (E.P ^ r)) := fun ω i => D i ω with h_diff_det
  set tower_fixed_subgroup : product_finite_type → (ι → vec_mod_q E.w.D (E.complement_power r)) := fun ω i => G i ω with h_aeval_ne_zero
  set D2 : ι → product_finite_type → vec_mod_q E.w.D E.top := fun i => E.lift_mod_n r (D i) (G i) E.top with local_cont_diff_congruence_2
  set Z := shifted_pair approximation_admissibility tower_fixed_subgroup with z_def_4
  have hXZ : uniform_random_variable (shifted_pair (fun ω (i : ι) => X i ω) Z) := hU
  have hZU : uniform_random_variable Z := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.pair_independent_snd hXZ
  have h_subset_4 : uniform_random_variable (shifted_pair Z (fun ω (i : ι) => X i ω)) := uniform_random_variable.swap hXZ
  have indep_action_data : uniform_random_variable tower_fixed_subgroup := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.pair_independent_snd hZU
  have h_lin_indep_3 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_iterate_product_bound_2 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ jac_det_field (by norm_num)
    exact_mod_cast (hr.trans h_iterate_product_bound_2).trans (Nat.le_ceil _)
  have hN : E.top = E.P ^ r * E.complement_power r := by
    unfold main_structure_spectral_character_approximation.top main_structure_spectral_character_approximation.complement_power
    rw [← pow_add, Nat.add_sub_cancel' h_lin_indep_3]
  let φ : (ι → vec_mod_q E.w.D (E.P ^ r)) × (ι → vec_mod_q E.w.D (E.complement_power r)) → (ι → vec_mod_q E.w.D E.top) :=
    fun p i j => (((p.1 i j).val + E.P ^ r * (p.2 i j).val : ℕ) : ZMod E.top)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨d, h⟩ ⟨d', h'⟩ he
      have key : ∀ i j, d i j = d' i j ∧ h i j = h' i j := fun i j =>
        zmod_decomposition.zmod_decomposition_unique hN (congrFun (congrFun he i) j)
      simp only [Prod.mk.injEq]
      exact ⟨funext fun i => funext fun j => (key i j).1, funext fun i => funext fun j => (key i j).2⟩
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
      rw [hN]
      ring
  have fun_eq_phi_comp : ∀ ω, (fun i => D2 i ω) = φ (Z ω) := by
    intro ω
    funext i j
    show (((E.lift_to_power r (D i) ω j).val + E.P ^ r * (G i ω j).val : ℕ) : ZMod E.top) =
      (((D i ω j).val + E.P ^ r * (G i ω j).val : ℕ) : ZMod E.top)
    rw [zmod_decomposition.reduce_mod_cast, ZMod.natCast_zmod_val]
  have valuation_bound_4 : measurable_wrt (fun ω i => D2 i ω) Z := fun ω ω' h =>
    (fun_eq_phi_comp ω).trans ((congrArg φ h).trans (fun_eq_phi_comp ω').symm)
  have measurable_wrt_z : measurable_wrt Z (fun ω i => D2 i ω) := fun ω ω' h =>
    hφ.1 ((fun_eq_phi_comp ω).symm.trans (h.trans (fun_eq_phi_comp ω')))
  have proper_analytic_data_11 : uniform_random_variable (fun ω i => D2 i ω) := by
    have h2 := uniform_random_variable.comp hZU (equiv_is_valid (Equiv.ofBijective φ hφ))
    convert h2 using 1
    funext ω
    exact fun_eq_phi_comp ω
  obtain ⟨h_indep_37, indep_pi_family_6⟩ := (entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff (E := D2)).1 proper_analytic_data_11
  have one_le_upsilon_2 : 1 ≤ E.Υ :=
    Nat.one_le_iff_ne_zero.2 (by unfold main_structure_spectral_character_approximation.Υ; exact pow_ne_zero _ E.p.1.P.prop.ne_zero)
  have hqt : ∀ i, q i ≤ E.top := fun i => le_trans (Nat.le_mul_of_pos_right _ one_le_upsilon_2) (htop i)
  have hft : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) E.top := fun i => by
    have hs := depth_bound_hypothesis i
    refine (hF E hEF m r (c i) (hc i).1 (hc i).2.2.1 (hc i).2.1 (hc i).2.2.2.1 hr ⟨?_, ?_, Or.inr rfl⟩).1
    · exact hs.1.trans (by exact_mod_cast hqt i)
    · exact hs.2.1.trans (hqt i)
  have h_main_2 : ∀ {a : bounded_measurable_function L} {qq : ℕ}, E.parameter_size_constraints_complexity_degree_bounds m a qq → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hf.2.2.2.1⟩
  set y : ι → E.w.W.M.F := fun i => E.ℛ.sieve_map_definition (c i) E.top (D2 i) with hy
  have h_height_bound_3 : ∀ i, stabilizer_of_coloring (D2 i) (y i) := fun i => E.ℛ.fix (D2 i) (h_main_2 (hft i)) (hft i).2.2.2.2 (h_indep_37 i)
  have h_13 : ∀ i, is_nonpositive_on_special_set (y i) := fun i => E.ℛ.apply_satisfies (D2 i) (h_main_2 (hft i)) (hft i).2.2.2.2 (h_indep_37 i)
  set β := span_of_finset_pairwise Finset.univ y with hβ
  set F : ι → E.w.W.M.F := fun i => kernel_quotient_path_construction E.w.W (D2 i) with h_theta_zero_linear
  have stabilizer_fixed_point_4 : ∀ i, stabilizer_of_coloring (D2 i) (F i) := fun i => W_Z_satisfies_predicate (h_indep_37 i).1
  have h_rank_function : ∀ i, is_nonpositive_on_special_set (F i) := fun i => (additive_combinatorics_sieve.Field.field_galois_approximation.to_is_integral (h := E.w.tomasking_structure) (h_indep_37 i).1).apply_satisfies
  have h_kernel_bound_2 : kernel_quotient_path_construction E.w.W Z = span_of_finset_pairwise Finset.univ F := by
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.W_eq_of_mutual_equiv measurable_wrt_z valuation_bound_4]
    exact (additive_combinatorics_sieve.Field.field_galois_approximation.product_of_local_spaces E.w.tomasking_structure indep_pi_family_6 fun i => (h_indep_37 i).1).symm
  have top_val_eq : inner_product_form β (kernel_quotient_path_construction E.w.W Z) ≤
      ∑ i, automorphism_family_weight m (c i) + (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    rw [h_kernel_bound_2, spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_with_sum proper_analytic_data_11 y F h_13 h_rank_function h_height_bound_3 stabilizer_fixed_point_4]
    have hi : ∀ i, inner_product_form (y i) (F i) ≤ automorphism_family_weight m (c i) + E.sc.e * E.sc.T ^ 2 := fun i => by
      have h := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_divisor_approximation_2.bilinear_form_approximation_2 E.ℛ (by have := hE.1; omega)
        (by have := hE.1; omega) (h_main_2 (hft i)) (hft i).2.2.2.2 (h_indep_37 i)
      linarith [(abs_le.1 h).2]
    calc ∑ i, inner_product_form (y i) (F i) ≤ ∑ i, (automorphism_family_weight m (c i) + E.sc.e * E.sc.T ^ 2) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_analytic_closure_5 : ∀ i : ι, H tower_fixed_subgroup ≤ E.sc.T ^ 2 := fun i => by
    have hcard : (Fintype.card (ι → vec_mod_q E.w.D (E.complement_power r)) : ℝ) =
        ((E.complement_power r : ℝ) ^ Fintype.card E.w.D) ^ Fintype.card ι := by
      simp [Fintype.card_fun, ZMod.card]
    rw [uniform_random_variable.H indep_action_data, hcard, Real.log_pow, Real.log_pow]
    have complement_le_top : E.complement_power r ≤ E.top := by
      unfold main_structure_spectral_character_approximation.complement_power main_structure_spectral_character_approximation.top
      exact Nat.pow_le_pow_right E.p.1.P.prop.pos (Nat.sub_le _ _)
    have complement_power_pos : (0 : ℝ) < E.complement_power r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have rank_bound_inequality : Real.log (E.complement_power r) ≤ Real.log E.top :=
      Real.log_le_log complement_power_pos (by exact_mod_cast complement_le_top)
    have h_log_nonneg_59 : 0 ≤ Real.log (E.complement_power r) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
    have hdl : (Fintype.card E.w.D : ℝ) * Real.log (E.complement_power r) ≤ E.sc.T :=
      le_trans (mul_le_mul_of_nonneg_left rank_bound_inequality (by positivity)) (hft i).2.2.2.2.2
    calc (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.complement_power r)) ≤ E.sc.T * E.sc.T :=
          mul_le_mul (hι.trans h_z_pow_le_t) hdl (by positivity) h_t_pos_2.le
      _ = E.sc.T ^ 2 := by ring
  have ideal_restriction_norm_bound : -((Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ inner_product_form (kernel_quotient_path_construction E.w.W tower_fixed_subgroup) β := by
    have h1 := additive_combinatorics_sieve.Field.field_galois_approximation.approximation_error_and_lift.evaluation_subadditivity.evaluation_subadditive_over_finset_sum E.w (kernel_quotient_path_construction E.w.W tower_fixed_subgroup) Finset.univ y
    have h2 : ∀ i, -(E.sc.e * E.sc.T ^ 2) ≤ inner_product_form (kernel_quotient_path_construction E.w.W tower_fixed_subgroup) (y i) := fun i => by
      rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
      exact spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.lower_bound_y_x_z E.ℛ (by have := hE.1; omega) (h_main_2 (hft i))
        (hft i).2.2.2.2 (h_indep_37 i) indep_action_data.1 (h_analytic_closure_5 i)
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
    simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
    linarith
  obtain ⟨u₁, hu₁, ho₁, h_k_z_eq, -⟩ := spectral_character_approximation.dense_embedding_data.complement_pair_existence (h := E.w.tomasking_structure) h_subset_4 (1 : ℝ≥0)
  simp only [one_smul] at ho₁ h_k_z_eq
  have stabilizer_fixed_point_12 : stabilizer_of_coloring Z β := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting.measurable_product_map E.w _ fun i _ =>
    (h_height_bound_3 i).mono (fun o o' h => congrFun (valuation_bound_4 o o' h) i)
  have h_orthogonal_levels : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (kernel_quotient_path_construction E.w.W Z) u₁ β := h_k_z_eq _ stabilizer_fixed_point_12
  have surj_onto_result : additive_combinatorics_sieve.Field.field_galois_approximation.field_surj_onto E.w.tomasking_structure (kernel_quotient_path_construction E.w.W Z) := additive_combinatorics_sieve.Field.field_galois_approximation.to_is_integral hZU.1
  have R := spectral_character_approximation.dense_embedding_data.map_preserves_kernel_and_addition E.S surj_onto_result hu₁ ho₁ h_orthogonal_levels
  have h_lift_preserves_pair := (spectral_character_approximation.dense_embedding_data.independent_pairing_decomposition E.S hZU).1
  have e1 : inner_product_form (E.S.residual_map β) (E.S.residual_map (kernel_quotient_path_construction E.w.W approximation_admissibility)) + inner_product_form (E.S.residual_map β) (E.S.residual_map (kernel_quotient_path_construction E.w.W tower_fixed_subgroup)) ≤
      inner_product_form β (kernel_quotient_path_construction E.w.W Z) := by
    calc _ ≤ inner_product_form (E.S.residual_map β) (E.S.residual_map (kernel_quotient_path_construction E.w.W approximation_admissibility) ⊞₂ E.S.residual_map (kernel_quotient_path_construction E.w.W tower_fixed_subgroup)) :=
          normed_smul_metric_space.additive_pairing (E.S.residual_map β) (E.S.residual_map (kernel_quotient_path_construction E.w.W approximation_admissibility)) (E.S.residual_map (kernel_quotient_path_construction E.w.W tower_fixed_subgroup))
      _ = inner_product_form (E.S.residual_map β) (E.S.residual_map (kernel_quotient_path_construction E.w.W Z)) := (congrArg (inner_product_form (E.S.residual_map β)) h_lift_preserves_pair).symm
      _ = inner_product_form β (kernel_quotient_path_construction E.w.W Z) := R.2.1
  have h_inner_prod_le_transfer : inner_product_form (kernel_quotient_path_construction E.w.W tower_fixed_subgroup) β ≤ inner_product_form (E.S.residual_map (kernel_quotient_path_construction E.w.W tower_fixed_subgroup)) (E.S.residual_map β) :=
    (entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ _ _).1
  have e2 : -((Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ inner_product_form (E.S.residual_map β) (E.S.residual_map (kernel_quotient_path_construction E.w.W tower_fixed_subgroup)) := by
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
    exact ideal_restriction_norm_bound.trans h_inner_prod_le_transfer
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := by linarith
  have house_pow_le_pow_house : E.sc.T ^ (k + κ + 1 + 2) ≤ E.sc.T ^ E.nat_matrix_to_real :=
    pow_le_pow_right₀ analytic_approx (by have := hE.1; omega)
  have hbound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + κ + 1))⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.beta_T_bounds.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (k + κ + 1 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) house_pow_le_pow_house) (by positivity)
      _ = (E.sc.T ^ (k + κ + 1))⁻¹ := by
          rw [pow_add _ (k + κ + 1) 2, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (k + κ + 1))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ h_z_nonneg.le hZT _)
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.chain_edge_lengths_positive; positivity
  have hn : (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ (k + 1))⁻¹ := by
    calc (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ :=
          mul_le_mul hι hbound he0 (pow_pos h_z_nonneg κ).le
      _ = (E.Z ^ (k + 1))⁻¹ := by
          rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (pow_pos h_z_nonneg κ).ne', one_mul]
  have one_point_weighted_sum_probabilistic_independence_bounds : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h_char_eval : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.lower_bound_z])
    have : 0 ≤ (E.Z ^ k)⁻¹ := (inv_pos.2 (pow_pos h_z_nonneg k)).le
    nlinarith
  change inner_product_form (E.S.residual_map (kernel_quotient_path_construction E.w.W approximation_admissibility)) (E.S.residual_map β) ≤ _
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure]
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.entropy_sieve_approximation

end
