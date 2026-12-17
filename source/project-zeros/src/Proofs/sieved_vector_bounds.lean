module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.lwe_rounding_error
public import Proofs.shear_matrix_equidistribution
public import Proofs.free_lattice_independence
public import Proofs.norm_spectral_gap_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.crt_combining_and_approximation_framework

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem zmod_sub_val_cast_identity {q hensel_lift_main q' : ℕ} [NeZero q] [NeZero hensel_lift_main] [NeZero q'] (scaled_bound_2 : q' ≤ hensel_lift_main) (a : ZMod q)
    (x : ZMod q') (d : ZMod hensel_lift_main) (hxd : x.val ≤ d.val) :
    a - (((d - ((x.val : ℕ) : ZMod hensel_lift_main)).val : ℕ) : ZMod q) = a + ((x.val : ℕ) : ZMod q) - ((d.val : ℕ) : ZMod q) := by
  have h_lt_one_2 : x.val < hensel_lift_main := lt_of_lt_of_le (ZMod.val_lt x) scaled_bound_2
  have boolean_component_weight : (((x.val : ℕ) : ZMod hensel_lift_main)).val = x.val := ZMod.val_natCast_of_lt h_lt_one_2
  have hle : (((x.val : ℕ) : ZMod hensel_lift_main)).val ≤ d.val := by rw [boolean_component_weight]; exact hxd
  rw [ZMod.val_sub hle, boolean_component_weight, Nat.cast_sub hxd]
  ring

private theorem val_lt_bound {hensel_lift_main : ℕ} [NeZero hensel_lift_main] (b : ℕ) {E : product_finite_type → ZMod hensel_lift_main} (hE : uniform_random_variable E) :
    probability_x (fun o => (E o).val < b) ≤ (b : ℝ) / hensel_lift_main := by
  rw [probability_of_preimage hE (fun d : ZMod hensel_lift_main => d.val < b)]
  unfold gl_index_type.probability_x
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hinj : Set.InjOn (fun d : ZMod hensel_lift_main => d.val) (Finset.univ.filter fun d : ZMod hensel_lift_main => d.val < b) :=
    fun x _ y _ h => ZMod.val_injective hensel_lift_main h
  have h := Finset.card_le_card_of_injOn (fun d : ZMod hensel_lift_main => d.val) (t := Finset.range b)
    (fun d hd => by simpa using (Finset.mem_filter.1 hd).2) hinj
  have h' : (Finset.univ.filter fun d : ZMod hensel_lift_main => d.val < b).card ≤ b := by simpa using h
  have h'' := (Nat.cast_le (α := ℝ)).2 h'
  convert h'' using 3
  ext d
  simp

private theorem quadratic_bound_sqrt {sc : sieve_parameter_context} (hT : sieve_condition sc) {G n x : ℝ} (hn : 0 ≤ n)
    (hx : x ^ 2 ≤ G + n * (1 / sc.T)) : x ≤ √G + sieve_decay_level3 sc / 2 * √n := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hc0 : 0 ≤ sieve_decay_level3 sc := by
    unfold sieve_decay_level3 sieve_decay_power
    exact Real.rpow_nonneg valuation_subring_integral.le _
  have matrix_divisibility_implies_subspace_preservation : sieve_decay_level3 sc ^ 2 = sc.T ^ (-(2 / 27 : ℝ)) := by
    unfold sieve_decay_level3 sieve_decay_power
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have h_valuation_sum_2 : (84 : ℝ) ≤ sc.T ^ (1 / 5 : ℝ) := by
    have h5 : (84 : ℝ) ^ (5 : ℕ) ≤ sc.T :=
      le_trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
        (by norm_num : (10 : ℕ) ≤ 5000))) hT.1
    have h := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one] at h
  have hb : sc.T ^ (1 / 5 : ℝ) ≤ sc.T ^ (25 / 27 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hsplit : sc.T ^ (-(2 / 27 : ℝ)) = sc.T ^ (-1 : ℝ) * sc.T ^ (25 / 27 : ℝ) := by
    rw [← Real.rpow_add valuation_subring_integral]; norm_num
  have hinv : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have inv_pos_bound : 0 ≤ sc.T ^ (-1 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
  have h_case : 1 / sc.T ≤ (sieve_decay_level3 sc / 2) ^ 2 := by
    rw [div_pow, matrix_divisibility_implies_subspace_preservation, hsplit, hinv]
    have h := mul_le_mul_of_nonneg_left (h_valuation_sum_2.trans hb) inv_pos_bound
    linarith
  set c := sieve_decay_level3 sc / 2 with hc
  have h_c0_ne_zero : 0 ≤ c := by rw [hc]; positivity
  have hsn := Real.sq_sqrt hn
  have h_snoc_nonneg := Real.sqrt_nonneg n
  have sqrt_nonneg_6 := Real.sqrt_nonneg G
  have h_dim_bound_6 : G ≤ √G ^ 2 := by
    rcases le_or_gt 0 G with h_min_spec | h_min_spec
    · rw [Real.sq_sqrt h_min_spec]
    · rw [Real.sqrt_eq_zero_of_nonpos h_min_spec.le]; nlinarith
  have h1 : n * (1 / sc.T) ≤ n * c ^ 2 := mul_le_mul_of_nonneg_left h_case hn
  have h2 : 0 ≤ √G * (c * √n) := mul_nonneg sqrt_nonneg_6 (mul_nonneg h_c0_ne_zero h_snoc_nonneg)
  have exp_nilpotent_intertiner : (√G + c * √n) ^ 2 = √G ^ 2 + 2 * (√G * (c * √n)) + c ^ 2 * √n ^ 2 := by ring
  have v_le_bound_expr : x ^ 2 ≤ (√G + c * √n) ^ 2 := by
    rw [exp_nilpotent_intertiner, hsn]
    nlinarith
  exact abs_le_of_sq_le_sq' v_le_bound_expr (by positivity) |>.2

private theorem tower_Y_squared_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {hensel_lift_main : σ → ℕ} [∀ α, NeZero (hensel_lift_main α)]
    {p' : σ → ℕ → ℝ → ℝ≥0} {ζ : ∀ α, structure_with_cell_distance_bound w sc (hensel_lift_main α) (p' α)} (hζ : ∀ α, approximation_structure_zmod_equidistribution_main (ζ α))
    {E : product_finite_type → ∀ α, ZMod (hensel_lift_main α)} (hE : uniform_random_variable E) :
    norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y E) ^ 2 ≤
      ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p' α) (p' α) + Fintype.card σ * (1 / sc.T) := by
  have hDs := (indep_pi_iff (E := fun α o => E o α)).1 hE
  have mZ : ∀ α, (ζ α).Y (fun o => E o α) ∈ zero_valued_set w.A (fun o => E o α) :=
    fun α => ⟨(ζ α).toapproximation_data_field_sieve_construction.fix _ (hDs.1 α), (ζ α).toapproximation_data_field_sieve_construction.mean _ (hDs.1 α)⟩
  have hZ2 : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction).Y E) ^ 2 = ∑ α, norm_from_origin ((ζ α).Y fun o => E o α) ^ 2 := by
    rw [← norm_sq_eq_sq_norm]
    simp only [← norm_sq_eq_sq_norm]
    exact independence_norm_misc.prod_sum_2 hDs.2 mZ mZ
  have proper_analytic : ∀ α, norm_from_origin ((ζ α).Y fun o => E o α) ^ 2 ≤ weighted_integral_sum_additive_combinatorics_sieve sc.n (p' α) (p' α) + 1 / sc.T := fun α => by
    have h := (hζ α).sq_norm_eq_integral_sq _ (hDs.1 α)
    rw [abs_le] at h
    linarith [h.2]
  rw [hZ2]
  refine (Finset.sum_le_sum fun α _ => proper_analytic α).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem main_Y_bound (hT : sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {height_cardinality_instances : ℝ} (h_sc_reaches : 1 ≤ height_cardinality_instances)
    (h_le_t_6 : height_cardinality_instances ≤ sc.T ^ (1 / 1000 : ℝ)) {q D q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (D α)]
    [∀ α, NeZero (q' α)] {p' : σ → ℕ → ℝ → ℝ≥0} {δ' S Λ e₀ : ℝ}
    (h_bound_p_prime : ∀ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p' α) (p' α) ≤ height_cardinality_instances ^ 2)
    (scaled_bound_2 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ D α) (h_bound_31 : ∀ α, (D α : ℝ) * sc.T ^ 4 ≤ q α)
    (v : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (v_none_eq_x : ∀ X : product_finite_type → ∀ α, ZMod (q α), uniform_random_variable X → norm_from_origin (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {h_cell_choice : ∀ α, structure_with_cell_distance_bound w sc (D α) (p' α)} (cell_choice : ∀ α, approximation_structure_zmod_equidistribution_main (h_cell_choice α))
    (hle : Le zmod_shift_add v (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_choice α).toapproximation_data_field_sieve_construction) (δ' * √(Fintype.card σ))) (infimum_related_value : valuation_ordering_property v S Λ e₀)
    {X : product_finite_type → ∀ α, ZMod (q' α)} (hX : uniform_random_variable X) :
    norm_from_origin ((injective_reindex 1 q' v).Y X) ≤ √(∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p' α) (p' α)) +
      ((δ' + sieve_decay_level3 sc / 2) * √(Fintype.card σ) + e₀ + Λ * sqrt_three_tau_power_plus_tau_h (Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
  classical
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have cumulative_implication : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ analytic_approx
  have q_le_d : ∀ α, q' α ≤ D α := fun α => by
    have h1 := scaled_bound_2 α
    have h3 : (q' α : ℝ) ≤ q' α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) cumulative_implication
    exact_mod_cast h3.trans h1
  obtain ⟨derivation_structure_standard_etale_charts, h_dual_deriv_2, hDX⟩ := exists_independent_rename (∀ α, ZMod (D α)) hX.1
  obtain ⟨A₁, hA₁, h_surjective_5⟩ := exists_independent_rename (∀ α, ZMod (q α)) (Loc.shifted_pair hX.1 h_dual_deriv_2.1)
  have h_analytic_2 : uniform_random_variable (shifted_pair X A₁) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hA₁, (Indep.mono h_surjective_5 (indep_self A₁) (indep_left X derivation_structure_standard_etale_charts)).symm⟩
  have h_proper_analytic_action_4 : uniform_random_variable (shifted_pair A₁ (shifted_pair X derivation_structure_standard_etale_charts)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA₁, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, h_dual_deriv_2, hDX.symm⟩, h_surjective_5⟩
  set holds_for_all_large_primes_def : product_finite_type → ∀ α, ZMod (q α) := fun o => zmod_shift_add (A₁ o) (X o) with h_def_eq_3
  have upper_unipotent_3x3 := Indep.rel_update hA₁ h_surjective_5
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) => Equiv.addRight fun α => (((p.1 α).val : ℕ) : ZMod (q α)))
  have hAa : uniform_random_variable holds_for_all_large_primes_def := upper_unipotent_3x3.1
  have indep_mono_result : Indep holds_for_all_large_primes_def derivation_structure_standard_etale_charts := Indep.mono upper_unipotent_3x3.2 (indep_self _) (indep_right X derivation_structure_standard_etale_charts)
  have h_proper_analytic_55 : uniform_random_variable (fun o => (holds_for_all_large_primes_def o, derivation_structure_standard_etale_charts o)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hAa, h_dual_deriv_2, indep_mono_result⟩
  set F' : w.A.M.F := (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A₁ with hF'
  set u : w.A.M.F := (injective_reindex 1 q' v).Y X with h_u_exists_2
  have boolean_component_weight : u = preserves_truncation X (v.Y holds_for_all_large_primes_def ⊞₂ F') := by
    show (push (product_structure_qprime_q 1 q' v)).Y X = _
    rw [push_y_evaluates_component _ X A₁ h_analytic_2]
    rfl
  have h_is_unit_4 : is_nonpositive_on_special_set u := zero_norm_implies_special_property ((injective_reindex 1 q' v).mean X hX)
  have huF : stabilizer_of_coloring X u := (injective_reindex 1 q' v).fix X hX
  have hcone := fixed_set_of_cocycle_nonempty_closed (X := w.A.M.F) X
  have hsq : inner_product_form (v.Y holds_for_all_large_primes_def ⊞₂ F') u = norm_from_origin u ^ 2 := by
    rw [boolean_component_weight]
    exact (proj_norm_and_minimizer (convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty hcone.1 hcone.2) hcone.1.smul _).1
  set prod_set_x : w.A.M.F := (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_choice α).toapproximation_data_field_sieve_construction).Y derivation_structure_standard_etale_charts with h_chart
  have h_zeta_pow_2 : is_nonpositive_on_special_set prod_set_x := zero_norm_implies_special_property ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_choice α).toapproximation_data_field_sieve_construction).mean derivation_structure_standard_etale_charts h_dual_deriv_2)
  have h_zeta_ne_zero_2 : stabilizer_of_coloring derivation_structure_standard_etale_charts prod_set_x := (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_choice α).toapproximation_data_field_sieve_construction).fix derivation_structure_standard_etale_charts h_dual_deriv_2
  have h_inner_prod_zero_3 : inner_product_form u prod_set_x = 0 := inner_indep_families_zero hDX.symm h_is_unit_4 huF h_zeta_ne_zero_2
  have h_convex_bound : norm_from_origin u ^ 2 ≤ inner_product_form u ((v.Y holds_for_all_large_primes_def ⊞₂ F') ⊞₂ prod_set_x) := by
    have h := additive_pairing u (v.Y holds_for_all_large_primes_def ⊞₂ F') prod_set_x
    rw [h_inner_prod_zero_3, inner_symm_normed_cone_structure, hsq] at h
    linarith
  have h_indep_shifted_pair_5 : Indep derivation_structure_standard_etale_charts (shifted_pair A₁ X) :=
    ((Indep.associativity_x h_surjective_5 hDX.symm).1).symm
  have h_stabilizer_fixed_pt_3 : stabilizer_of_coloring (shifted_pair A₁ X) (v.Y holds_for_all_large_primes_def) :=
    (v.fix holds_for_all_large_primes_def hAa).mono (loc_composed_measurable (shifted_pair A₁ X) fun p => zmod_shift_add p.1 p.2)
  have h_stabilizer_shifted : stabilizer_of_coloring (shifted_pair A₁ X) F' :=
    weighted_triple_approximation.scalar_mul_preserves_vanishing ((W_Z_satisfies_predicate hA₁.1).mono (indep_left A₁ X)) 1
  have h_re_diff_le_norm : (v.Y holds_for_all_large_primes_def ⊞₂ F') ⊞₂ prod_set_x = (v.Y holds_for_all_large_primes_def ⊞₂ prod_set_x) ⊞₂ F' := by
    have h := (dist_add_indep_eq h_indep_shifted_pair_5 h_zeta_pow_2 h_zeta_ne_zero_2 h_stabilizer_fixed_pt_3 h_stabilizer_shifted).2
    rw [op_commutativity, h, op_commutativity prod_set_x]
  set act' : (∀ α, ZMod (q α)) → (∀ α, ZMod (D α)) → ∀ α, ZMod (q α) :=
    fun a d α => a α - (((d α).val : ℕ) : ZMod (q α)) with h_act_def
  have hle' : Le act' v (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_choice α).toapproximation_data_field_sieve_construction) (δ' * √(Fintype.card σ)) :=
    le_inverse_action hle (fun a d => by funext α; simp [act', zmod_shift_add]) (fun a d => by funext α; simp [act', zmod_shift_add])
  set X₁ : product_finite_type → ∀ α, ZMod (q α) := fun o => act' (holds_for_all_large_primes_def o) (derivation_structure_standard_etale_charts o) with x1_def
  have moller_column_decomposition : dist (v.Y holds_for_all_large_primes_def ⊞₂ prod_set_x) (v.Y X₁ ⊞₂ prod_set_x) ≤ δ' * √(Fintype.card σ) := hle'.2 holds_for_all_large_primes_def derivation_structure_standard_etale_charts h_proper_analytic_55
  have proper_analytic_data_14 : uniform_random_variable X₁ := by
    have h := (Indep.rel_update hA₁ h_surjective_5 (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      Equiv.addRight fun α => (((p.1 α).val : ℕ) : ZMod (q α)) - (((p.2 α).val : ℕ) : ZMod (q α)))).1
    have he : X₁ = fun o => (Equiv.addRight fun α => (((X o α).val : ℕ) : ZMod (q α)) -
        (((derivation_structure_standard_etale_charts o α).val : ℕ) : ZMod (q α))) (A₁ o) := by
      funext o α
      simp only [X₁, act', holds_for_all_large_primes_def, zmod_shift_add, Equiv.coe_addRight, Pi.add_apply]
      ring
    rw [he]
    exact h
  set def_correction : product_finite_type → ∀ α, ZMod (D α) := fun o α => derivation_structure_standard_etale_charts o α - (((X o α).val : ℕ) : ZMod (D α)) with defn_proof
  have prob_indep_bound_3 : uniform_random_variable (shifted_pair def_correction X) :=
    uniform_random_variable.rel_update (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_dual_deriv_2, hX, hDX⟩) (fun x : ∀ α, ZMod (q' α) =>
      Equiv.subRight fun α => (((x α).val : ℕ) : ZMod (D α)))
  have h_prob_indep_bounds_2 : Indep X def_correction := (indep_pair_iff_probabilistic_independence_bounds_3.1 prob_indep_bound_3).2.2.symm
  have h_indep_shifted_17 : Indep A₁ (shifted_pair X def_correction) :=
    Indep.mono h_surjective_5 (indep_self A₁) (loc_composed_measurable (shifted_pair X derivation_structure_standard_etale_charts) fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      (p.1, fun α => p.2 α - (((p.1 α).val : ℕ) : ZMod (D α))))
  have h_indep_44 : Indep X (shifted_pair A₁ def_correction) := (Indep.associativity_x h_indep_shifted_17 h_prob_indep_bounds_2).2
  set X₂ : product_finite_type → ∀ α, ZMod (q α) := fun o => act' (A₁ o) (def_correction o) with h_x_two_def
  have h_proper_action_24 : uniform_random_variable X₂ :=
    (Indep.rel_update hA₁ h_indep_shifted_17 (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      Equiv.subRight fun α => (((p.2 α).val : ℕ) : ZMod (q α)))).1
  have adjoin_decomp_result : ∀ α, uniform_random_variable fun o => derivation_structure_standard_etale_charts o α := ((indep_pi_iff (E := fun α o => derivation_structure_standard_etale_charts o α)).1 h_dual_deriv_2).1
  have hsub : {o | X₁ o ≠ X₂ o} ⊆ ⋃ α, {o | (derivation_structure_standard_etale_charts o α).val < q' α} := by
    intro o ho
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hno
    apply ho
    funext α
    have hxd : (X o α).val ≤ (derivation_structure_standard_etale_charts o α).val := ((ZMod.val_lt (X o α)).le).trans (hno α)
    simp only [X₁, X₂, act', holds_for_all_large_primes_def, def_correction, zmod_shift_add]
    rw [zmod_sub_val_cast_identity (q_le_d α) (A₁ o α) (X o α) (derivation_structure_standard_etale_charts o α) hxd]
  have hτ : ∀ α, (q' α : ℝ) / D α ≤ (sc.T ^ 4)⁻¹ := fun α => by
    have hD0 : (0 : ℝ) < D α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [div_le_iff₀ hD0, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact scaled_bound_2 α
  have hpr : probability_x (fun o => X₁ o ≠ X₂ o) ≤ Fintype.card σ * (sc.T ^ 4)⁻¹ := by
    calc probability_x (fun o => X₁ o ≠ X₂ o) ≤ well_typed_assignment.real (⋃ α, {o | (derivation_structure_standard_etale_charts o α).val < q' α}) :=
          measureReal_mono hsub
      _ ≤ ∑ α, well_typed_assignment.real {o | (derivation_structure_standard_etale_charts o α).val < q' α} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _α : σ, (sc.T ^ 4)⁻¹ := Finset.sum_le_sum fun α _ =>
          (val_lt_bound (q' α) (adjoin_decomp_result α)).trans (hτ α)
      _ = Fintype.card σ * (sc.T ^ 4)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact hσ.trans h4
  have h_j_related := infimum_related_value X₁ X₂ proper_analytic_data_14 h_proper_action_24 _ (by positivity) hτ1 hpr
  have h_stabilizer_fixed_12 : stabilizer_of_coloring (shifted_pair A₁ def_correction) (v.Y X₂) :=
    (v.fix X₂ h_proper_action_24).mono (loc_composed_measurable (shifted_pair A₁ def_correction) fun p => act' p.1 p.2)
  have stabilizer_fixed_point_14 : stabilizer_of_coloring (shifted_pair A₁ def_correction) F' :=
    weighted_triple_approximation.scalar_mul_preserves_vanishing ((W_Z_satisfies_predicate hA₁.1).mono (indep_left A₁ def_correction)) 1
  have inner_prod_shift_eq : inner_product_form u (v.Y X₂ ⊞₂ F') = 0 := inner_indep_families_zero h_indep_44 h_is_unit_4 huF (weighted_triple_approximation.indep_add_mem h_stabilizer_fixed_12 stabilizer_fixed_point_14)
  have h_val_nonneg : dist ((v.Y holds_for_all_large_primes_def ⊞₂ prod_set_x) ⊞₂ F') ((v.Y X₁ ⊞₂ prod_set_x) ⊞₂ F') ≤ δ' * √(Fintype.card σ) := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact moller_column_decomposition
  have d_le_b : dist ((v.Y X₁ ⊞₂ prod_set_x) ⊞₂ F') ((v.Y X₂ ⊞₂ prod_set_x) ⊞₂ F') ≤
      e₀ + Λ * sqrt_three_tau_power_plus_tau_h (Fintype.card σ * (sc.T ^ 4)⁻¹) S := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h_j_related
  have h_bound_52 : dist ((v.Y X₂ ⊞₂ prod_set_x) ⊞₂ F') (v.Y X₂ ⊞₂ F') ≤ norm_from_origin prod_set_x := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm, dist_op_right]
  have hdist : dist ((v.Y holds_for_all_large_primes_def ⊞₂ prod_set_x) ⊞₂ F') (v.Y X₂ ⊞₂ F') ≤ δ' * √(Fintype.card σ) +
      (e₀ + Λ * sqrt_three_tau_power_plus_tau_h (Fintype.card σ * (sc.T ^ 4)⁻¹) S) + norm_from_origin prod_set_x :=
    (dist_triangle _ _ _).trans (add_le_add ((dist_triangle _ _ _).trans (add_le_add h_val_nonneg d_le_b)) h_bound_52)
  have hlip := inner_lipschitz_in_second_arg u ((v.Y holds_for_all_large_primes_def ⊞₂ prod_set_x) ⊞₂ F') (v.Y X₂ ⊞₂ F')
  rw [inner_prod_shift_eq, sub_zero] at hlip
  rw [h_re_diff_le_norm] at h_convex_bound
  have zeta_norm_one : norm_from_origin prod_set_x ≤ √(∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p' α) (p' α)) + sieve_decay_level3 sc / 2 * √(Fintype.card σ) := by
    exact quadratic_bound_sqrt hT (Nat.cast_nonneg _) (tower_Y_squared_bound cell_choice h_dual_deriv_2)
  set R := δ' * √(Fintype.card σ) + (e₀ + Λ * sqrt_three_tau_power_plus_tau_h (Fintype.card σ * (sc.T ^ 4)⁻¹) S) + norm_from_origin prod_set_x with hR
  have r_nonneg : 0 ≤ R := dist_nonneg.trans hdist
  have hu0 := norm_nonneg_normed_cone_structure_3 u
  have log_bound_8 : norm_from_origin u ≤ R := by
    have h2 : norm_from_origin u ^ 2 ≤ norm_from_origin u * R :=
      h_convex_bound.trans (hlip.trans (mul_le_mul_of_nonneg_left hdist hu0))
    nlinarith
  have hfin : R ≤ √(∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p' α) (p' α)) +
      ((δ' + sieve_decay_level3 sc / 2) * √(Fintype.card σ) + e₀ + Λ * sqrt_three_tau_power_plus_tau_h (Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
    rw [hR]
    nlinarith [zeta_norm_one]
  exact log_bound_8.trans hfin

end spectral_character_approximation.zmod_equidistribution_main.crt_combining_and_approximation_framework
