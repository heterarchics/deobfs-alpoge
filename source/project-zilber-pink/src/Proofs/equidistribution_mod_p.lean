module
public import Proofs.cone_evaluation_decomposition
public import Proofs.moment_double_factorial
public import Proofs.dense_orbit_bracket_invariance
public import Proofs.gaussian_factor_summation
public import Proofs.cone_basis_existence
public import Proofs.gauss_sum_p_adic_lift
public import Proofs.convolution_product_pairing
public import Proofs.p_adic_variance_bound
public import Proofs.finset_sum_pair_ops
public import Proofs.row_update_independence
public import Proofs.independent_family_properties
public import Proofs.spectral_lift_constructions_2
public import Proofs.truncation_kernel_membership
public import Proofs.convex_finsum_properties
public import Proofs.inner_product_shift_invariance

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.convolution_product_pairing
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space additive_combinatorics_sieve.Cone


variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem eval_produces_unit {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (i : ℕ) : measurable_bdd_above_on_Ico p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem frobenius_satisfies_property {m : ℕ} {E V : saturation_set → ZMod (p ^ m)} (hE : proper_analytic_action_data (pair_height_add E V)) {i : ℕ} (hi : i < m) :
    proper_analytic_action_data (pair_height_add (distribution_concentration_property p i ∘ E) (distribution_concentration_property p i ∘ V)) := by
  have h := proper_analytic_action_data.indep_family_reindex (proper_analytic_action_data.pairwise_independent_mod_pow hE) (i := fun α : Fin 2 => (α, (⟨i, hi⟩ : Fin m)))
    (fun α β h => (Prod.ext_iff.1 h).1)
  refine equidistributed_pair_iff.1 ?_
  convert h using 1
  funext ω α
  fin_cases α <;> rfl

theorem equidistribution_linear_combination {e f : saturation_set → ZMod p} (hE : proper_analytic_action_data (pair_height_add e f)) {b : ZMod p} (hb : b ≠ 0) (k : ZMod p) :
    proper_analytic_action_data fun ω => b * e ω + k * f ω := by
  have h := measure_minkowski_constructions.row_ops_weighted_comb.independence_add_right (E := ![e, f]) (α := 0) (γ := 1) (proper_analytic_action_data.vec_pair hE) (by decide)
    (Ne.isUnit hb) k
  simpa using proper_analytic_action_data.one_2 h 0

variable {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {a c : ℕ → ℝ → ℝ≥0} {E₁ E₂ : saturation_set → ZMod (p ^ (n + 1))}

theorem dist_lower_bound_sum (ha : decreasing_truncated_sequence_prop (n + 1) a) (hc : decreasing_truncated_sequence_prop n c) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a (m + 1) - c m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a (m + 1) - c m)) ≤
      dist (mollifier_function_construction S (n + 1) a E₁ ⊞₂ mollifier_function_construction S (n + 1) c E₂)
        (mollifier_function_construction S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ mollifier_function_construction S (n + 1) c E₂) ^ 2 := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.prime_bound_3
  obtain ⟨A, hA⟩ := ha.2.1
  set ϱ : ℝ≥0 := A + 1 with def_rho_eq
  have h_kernel_cond : ∀ μ ∈ support_interval p, a 0 μ ≤ ϱ := fun μ _ => (hA 0 μ).trans (le_add_of_nonneg_right zero_le_one)
  have hc1 : decreasing_truncated_sequence_prop (n + 1) c := ⟨hc.1, hc.2.1, hc.2.2.1, fun m hm => hc.2.2.2 m (by omega)⟩
  set T : saturation_set → ZMod p := distribution_concentration_property p n ∘ E₂ with hT
  set R : saturation_set → ZMod (p ^ n) := truncated_composition_in_kernel p n ∘ E₂ with hR
  set V : saturation_set → ZMod (p ^ (n + 1)) := fun ω => lift_mod_pn_plus_one n (T ω) (R ω) with hV
  set L : saturation_set → ZMod (p ^ (n + 1)) := fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω with hL
  set L' : saturation_set → ZMod (p ^ (n + 1)) := fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω + κ * V ω with hL'
  set F : W.M.F := ϱ • gamma_condition W T with hF
  set valuation_derivation_degree := mollifier_function_construction S (n + 1) a E₁ with hPa
  set domain_conditions := mollifier_function_construction S (n + 1) c E₂ with hPc
  set mollifier_function := mollifier_function_construction S (n + 1) a L with h_analytic_at_zero_4
  set mollifier_fn := mollifier_function_construction S (n + 1) a L' with mollifier_def
  have fourier_parity : proper_analytic_action_data E₁ := hE.prod_fst_x
  have implies_euclidean_plane : proper_analytic_action_data E₂ := hE.snd
  have top_monotone_p_adic_approximation_main_4 := top_level_predicate_holds (n := n) hE
  have convolution_product_pairing_2 := linear_combination_preserves_property_convolution_product_pairing (n := n) hE β κ
  have h_pair_rearrange := pair_rearrangement_preserves_property (n := n) hE
  have h_mem_filter : proper_analytic_action_data T := top_monotone_p_adic_approximation_main_4.snd
  have h_galois_scaling : proper_analytic_action_data R := top_monotone_p_adic_approximation_main_4.prod_fst_x.snd
  have deriv_u_eq_one : proper_analytic_action_data V := h_pair_rearrange.snd
  have h_lo : proper_analytic_action_data L := (cone_pairing_decomposition.independence_add_right hE β _).prod_fst_x
  have h_proper_analytic_6 : proper_analytic_action_data L' := convolution_product_pairing_2.prod_fst_x.prod_fst_x
  have predicate_closed_under_addition_sieve_projection_bounds : ∀ {Γ : Type} {Z : saturation_set → Γ} {x y : W.M.F}, stabilizer_of_coloring Z x → stabilizer_of_coloring Z y → stabilizer_of_coloring Z (x ⊞₂ y) :=
    fun hx hy g hg => by rw [smul_add_distributive, hx g hg, hy g hg]
  have stabilizer_fixed_pt_2 : stabilizer_of_coloring E₁ valuation_derivation_degree := (cone_construction_is_cone S ha).eqv.span_implies fourier_parity
  have h_stabilizer_17 : stabilizer_of_coloring R domain_conditions := (cone_level_compatibility S hc (Nat.le_succ n) implies_euclidean_plane).1
  have h_stabilizer : stabilizer_of_coloring L mollifier_function := (cone_construction_is_cone S ha).eqv.span_implies h_lo
  have h_stabilizer_l : stabilizer_of_coloring L' mollifier_fn := (cone_construction_is_cone S ha).eqv.span_implies h_proper_analytic_6
  have main_upper_bound_expression : stabilizer_of_coloring T F := ((constant_map_is_equimeasurable (W := W)).eqv.smul ϱ).span_implies h_mem_filter
  have h_finite_place_log : is_nonpositive_on_special_set F := ((constant_map_is_equimeasurable (W := W)).eqv.smul ϱ |>.span_implies h_mem_filter) |> fun _ => (constant_map_is_equimeasurable.valid_implies_well_formed T h_mem_filter).smul ϱ
  have h_nonpositive_special : is_nonpositive_on_special_set valuation_derivation_degree := (cone_construction_is_cone S ha).valid_implies_well_formed E₁ fourier_parity
  have term_pgssus : is_nonpositive_on_special_set domain_conditions := (cone_construction_is_cone S hc1).valid_implies_well_formed E₂ implies_euclidean_plane
  have h_measurable_shifted_4 : measurable_wrt E₁ (pair_height_add E₁ R) := fun _ _ h => congrArg Prod.fst h
  have shifted_pair_measurable : measurable_wrt R (pair_height_add E₁ R) := fun _ _ h => congrArg Prod.snd h
  have h_measurable_9 : measurable_wrt L (pair_height_add E₁ R) := scaled_linear_combination_property _ _
  have h_meas_wrt_5 : measurable_wrt T E₂ := fun _ _ h => by simp only [hT, Function.comp_apply, h]
  have h_measurable_14 : measurable_wrt R E₂ := fun _ _ h => by simp only [hR, Function.comp_apply, h]
  have h_measurable_shifted_3 : measurable_wrt L' (pair_height_add L' T) := fun _ _ h => congrArg Prod.fst h
  have h_shifted_pair_meas_2 : measurable_wrt T (pair_height_add L' T) := fun _ _ h => congrArg Prod.snd h
  have shift_assoc_witness : Indep T (pair_height_add E₁ R) := top_monotone_p_adic_approximation_main_4.indep_2.symm
  have shifted_pair_indep_2 : Indep R (pair_height_add L' T) := convolution_product_pairing_2.indep_2.symm
  have h_indep_l_t : Indep L T := top_monotone_p_adic_approximation_main_4.indep_2.mono h_measurable_9 fun _ _ h => h
  have d0 : dist (F ⊞₂ (valuation_derivation_degree ⊞₂ domain_conditions)) (F ⊞₂ (mollifier_function ⊞₂ domain_conditions)) = dist (valuation_derivation_degree ⊞₂ domain_conditions) (mollifier_function ⊞₂ domain_conditions) :=
    (dist_add_indep_eq shift_assoc_witness h_finite_place_log main_upper_bound_expression (predicate_closed_under_addition_sieve_projection_bounds (stabilizer_fixed_pt_2.mono h_measurable_shifted_4) (h_stabilizer_17.mono shifted_pair_measurable)) (predicate_closed_under_addition_sieve_projection_bounds (h_stabilizer.mono h_measurable_9) (h_stabilizer_17.mono shifted_pair_measurable))).1
  have H_satisfies_conditions : F ⊞₂ (valuation_derivation_degree ⊞₂ domain_conditions) = valuation_derivation_degree ⊞₂ (F ⊞₂ domain_conditions) := by
    rw [(dist_add_indep_eq shift_assoc_witness h_finite_place_log main_upper_bound_expression (stabilizer_fixed_pt_2.mono h_measurable_shifted_4) (h_stabilizer_17.mono shifted_pair_measurable)).2, op_commutativity F valuation_derivation_degree,
      ← (dist_add_indep_eq hE.indep_2 h_nonpositive_special stabilizer_fixed_pt_2 (main_upper_bound_expression.mono h_meas_wrt_5) (h_stabilizer_17.mono h_measurable_14)).2]
  have h_reg_cond : (fun ω => L ω + (κ : ZMod (p ^ (n + 1))) * ((T ω).val : ZMod (p ^ (n + 1)))) = L' := by
    funext ω
    simp only [hL, hL', hV, lift_mod_pn_plus_one]
    rw [show (p : ZMod (p ^ (n + 1))) * κ * E₂ ω = κ * ((p : ZMod (p ^ (n + 1))) * E₂ ω) by ring, p_times_y_is_up_of_projection]
    simp only [hR, Function.comp_apply]
    ring
  have shift : mollifier_function ⊞₂ F = mollifier_fn ⊞₂ F := by
    have h := cone_independent_shift_invariance S (fun t : ZMod p => (κ : ZMod (p ^ (n + 1))) * (t.val : ZMod (p ^ (n + 1)))) ha h_kernel_cond h_lo h_indep_l_t
    rw [h_reg_cond] at h
    exact h.symm
  have h_renaming_exists : F ⊞₂ (mollifier_function ⊞₂ domain_conditions) = mollifier_fn ⊞₂ (F ⊞₂ domain_conditions) := by
    rw [(dist_add_indep_eq shift_assoc_witness h_finite_place_log main_upper_bound_expression (h_stabilizer.mono h_measurable_9) (h_stabilizer_17.mono shifted_pair_measurable)).2, op_commutativity F mollifier_function, shift]
    have h1 := (dist_add_indep_eq shifted_pair_indep_2 term_pgssus h_stabilizer_17 (main_upper_bound_expression.mono h_shifted_pair_meas_2) (h_stabilizer_l.mono h_measurable_shifted_3)).2
    calc (mollifier_fn ⊞₂ F) ⊞₂ domain_conditions = domain_conditions ⊞₂ (F ⊞₂ mollifier_fn) := by rw [op_commutativity, op_commutativity mollifier_fn F]
      _ = (domain_conditions ⊞₂ F) ⊞₂ mollifier_fn := h1
      _ = mollifier_fn ⊞₂ (F ⊞₂ domain_conditions) := by rw [op_commutativity, op_commutativity        domain_conditions F]
  set h_gamma_lt : ℕ → ℝ → ℝ≥0 := fun i => if i = 0 then (fun _ => ϱ) else additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c (i - 1)) with h_step_def
  have h_gamma_bound_6 : ∀ i, measurable_bdd_above_on_Ico p (h_gamma_lt i) := by
    intro i
    rcases i with _ | i
    · simp only [h_step_def, ite_true]
      exact ⟨measurable_const, ⟨ϱ, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩
    · simp only [h_step_def, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      exact eval_produces_unit hc i
  have h_tensor_decomp : distribution_concentration_property p 0 ∘ V = T := funext fun ω => lift_mod_zero_recovers_t _ _
  have zmod_divide_eq_r : divide_to_zmod_p_pow_j p n ∘ V = R := funext fun ω => lift_mod_n_recovers_r _ _
  have h_tensor_decomp_congr : ∀ i, distribution_concentration_property p (i + 1) ∘ V = distribution_concentration_property p i ∘ R := fun i => funext fun ω => by
    simp only [Function.comp_apply, hV]
    rw [← digit_shift, lift_mod_n_recovers_r]
  have trunc_error_bound_2 : proper_analytic_action_data fun ω α => ![E₁, V] α ω := proper_analytic_action_data.vec_pair h_pair_rearrange
  obtain ⟨𝒦, cone_indep_bounds⟩ := existence_of_kernel_family D trunc_error_bound_2
  have def_symmetric_difference_op : F ⊞₂ digit_weighted_sum D n (fun i => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c i)) R = digit_weighted_sum D (n + 1) h_gamma_lt V := by
    have hb : ∀ i < n + 1, D.convolution_decomposition_under_partition (h_gamma_lt i) (distribution_concentration_property p i ∘ V) ∈ 𝒦 := fun i hi => by
      simpa using cone_indep_bounds.convolution_decomposition_under_partition (h_gamma_bound_6 i) 1 i hi
    unfold digit_weighted_sum
    rw [convex_finset_sum_and_digit_independence.finsum_range_succ_zero cone_indep_bounds.flat hb, h_tensor_decomp]
    congr 1
    · simp only [hF, h_step_def, ite_true]
      rw [show (fun _ : ℝ => ϱ) = ϱ • (fun _ : ℝ => (1 : ℝ≥0)) by funext; simp,
        dense_data_structure.smul D (γ := fun _ => 1) ⟨measurable_const, ⟨1, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩ h_mem_filter]
      rw [show (fun _ : ℝ => (1 : ℝ≥0)) = 1 from rfl, D.one T h_mem_filter]
    · refine finite_sum_congruence_scaled_grid_lattice_3 fun i _ => ?_
      rw [h_tensor_decomp_congr i]
      simp [h_step_def]
  have h_continuous_7 : domain_conditions = mollifier_function_construction S n c R := (cone_level_compatibility S hc (Nat.le_succ n) implies_euclidean_plane).2
  have indep_pair_2 : Indep T R := (Indep.mono top_monotone_p_adic_approximation_main_4.indep_2 shifted_pair_measurable fun _ _ h => h).symm
  have stabilizer_mollifier : stabilizer_of_coloring R (mollifier_function_construction S n c R) := by rw [← h_continuous_7]; exact h_stabilizer_17
  have nb := convex_finset_sum_and_digit_independence.lift_additive_approximation indep_pair_2 h_finite_place_log main_upper_bound_expression (measurable_and_measurable_set h_galois_scaling).2 stabilizer_mollifier
    ((weight_family_is_admissible (D := D) (eval_produces_unit hc)).eqv.span_implies h_galois_scaling) ((n : ℝ≥0) / ϱ) (cone_measure_triple_relation S hc h_galois_scaling)
  have e1 : weighted_sum_construction_probabilistic_independence_bounds W (n + 1) V = ((n : ℝ≥0) / ϱ) • F ⊞₂ weighted_sum_construction_probabilistic_independence_bounds W n R := by
    rw [(weighted_sum_recurrence deriv_u_eq_one).1, h_tensor_decomp, zmod_divide_eq_r, hF, smul_smul, div_mul_cancel₀ _ (by positivity : ϱ ≠ 0)]
  have n1 : probabilistic_independence_bounds.witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W (n + 1) V) (F ⊞₂ domain_conditions) (digit_weighted_sum D (n + 1) h_gamma_lt V) := by
    rw [e1, h_continuous_7, ← def_symmetric_difference_op]
    exact nb
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt⟩
  set g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![(β : ZMod (p ^ (n + 1))), (κ : ZMod (p ^ (n + 1))); 0, 1]
    with hg
  set g₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![1, 0; 0, 1] with hg₁
  have case_split_complex_function : IsUnit g := (Matrix.isUnit_iff_isUnit_det _).2 (by simp [hg, Matrix.det_fin_two_of])
  have g1_is_unit_2 : IsUnit g₁ := (Matrix.isUnit_iff_isUnit_det _).2 (by simp [hg₁, Matrix.det_fin_two_of])
  have exp_local_factorization : linear_combination_of_evaluations (g 0) ![E₁, V] = L' := by funext ω; simp [linear_combination_of_evaluations, Fin.sum_univ_two, hg, hL']
  have main_auxiliary_existence_polynomial_coefficient_bounds_approximation : linear_combination_of_evaluations (g 1) ![E₁, V] = V := by funext ω; simp [linear_combination_of_evaluations, Fin.sum_univ_two, hg]
  have log_house_nonneg_2 : linear_combination_of_evaluations (g₁ 0) ![E₁, V] = E₁ := by funext ω; simp [linear_combination_of_evaluations, Fin.sum_univ_two, hg₁]
  have log_height_pair_eq_logHeight1 : linear_combination_of_evaluations (g₁ 1) ![E₁, V] = V := by funext ω; simp [linear_combination_of_evaluations, Fin.sum_univ_two, hg₁]
  have zmod_cast_ring_hom : distribution_concentration_property p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [distribution_concentration_property]
  have tensor_decomp_eq_one : distribution_concentration_property p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by simp [distribution_concentration_property, ZMod.val_one]
  have nu_prod_ne_zero : ∀ i, mod_p_linear_combination i (g 0) ![E₁, V] = fun ω => distribution_concentration_property p 0 (β : ZMod (p ^ (n + 1))) * distribution_concentration_property p i (E₁ ω) +
      distribution_concentration_property p 0 (κ : ZMod (p ^ (n + 1))) * distribution_concentration_property p i (V ω) := by
    intro i; funext ω; simp [mod_p_linear_combination, linear_combination_of_evaluations, Fin.sum_univ_two, hg]
  have h_trunc_comb : ∀ i, mod_p_linear_combination i (g 1) ![E₁, V] = distribution_concentration_property p i ∘ V := by
    intro i; funext ω; simp [mod_p_linear_combination, linear_combination_of_evaluations, Fin.sum_univ_two, hg, zmod_cast_ring_hom, tensor_decomp_eq_one]
  have h_mod_p_eq : ∀ i, mod_p_linear_combination i (g₁ 0) ![E₁, V] = distribution_concentration_property p i ∘ E₁ := by
    intro i; funext ω; simp [mod_p_linear_combination, linear_combination_of_evaluations, Fin.sum_univ_two, hg₁, zmod_cast_ring_hom, tensor_decomp_eq_one]
  have h_trunc_comb_2 : ∀ i, mod_p_linear_combination i (g₁ 1) ![E₁, V] = distribution_concentration_property p i ∘ V := by
    intro i; funext ω; simp [mod_p_linear_combination, linear_combination_of_evaluations, Fin.sum_univ_two, hg₁, zmod_cast_ring_hom, tensor_decomp_eq_one]
  have measurable_wrt_2 : measurable_wrt T V := fun ω ω' h => by
    have := congrArg (distribution_concentration_property p 0) h
    simpa [hV, lift_mod_zero_recovers_t] using this
  have h_measurable_wrt_12 : measurable_wrt R V := fun ω ω' h => by
    have := congrArg (divide_to_zmod_p_pow_j p n) h
    simpa [hV, lift_mod_n_recovers_r] using this
  have perm_invariant_family_pointwise : stabilizer_of_coloring V (F ⊞₂ domain_conditions) := predicate_closed_under_addition_sieve_projection_bounds (main_upper_bound_expression.mono measurable_wrt_2) (h_stabilizer_17.mono h_measurable_wrt_12)
  set γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i => additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i), h_gamma_lt] with h_gcd_def
  have hγ : ∀ α i, measurable_bdd_above_on_Ico p (γ α i) := by
    intro α i
    fin_cases α
    · exact eval_produces_unit ha i
    · exact h_gamma_bound_6 i
  have h_chain_boxes := p_adic_lift_bound trunc_error_bound_2 g case_split_complex_function γ hγ ![mollifier_fn, F ⊞₂ domain_conditions]
    (by intro α; fin_cases α
        · simpa [exp_local_factorization] using h_stabilizer_l
        · simpa [main_auxiliary_existence_polynomial_coefficient_bounds_approximation] using perm_invariant_family_pointwise)
    (by intro α; fin_cases α
        · simpa [exp_local_factorization, h_gcd_def] using cone_measure_triple_relation S ha h_proper_analytic_6
        · simpa [main_auxiliary_existence_polynomial_coefficient_bounds_approximation, h_gcd_def] using n1) hp
  have cast_to_complex := p_adic_lift_bound trunc_error_bound_2 g₁ g1_is_unit_2 γ hγ ![valuation_derivation_degree, F ⊞₂ domain_conditions]
    (by intro α; fin_cases α
        · simpa [log_house_nonneg_2] using stabilizer_fixed_pt_2
        · simpa [log_height_pair_eq_logHeight1] using perm_invariant_family_pointwise)
    (by intro α; fin_cases α
        · simpa [log_house_nonneg_2, h_gcd_def] using cone_measure_triple_relation S ha fourier_parity
        · simpa [log_height_pair_eq_logHeight1, h_gcd_def] using n1) hp
  rw [modular_pair_constructions.fin2_sum_eq_binary_op, modular_pair_constructions.fin2_sum_eq_binary_op] at cast_to_complex h_chain_boxes
  simp only [nu_prod_ne_zero, h_trunc_comb, h_mod_p_eq, h_trunc_comb_2, h_gcd_def, Matrix.cons_val_zero, Matrix.cons_val_one] at cast_to_complex h_chain_boxes
  set Y := span_of_finset_pairwise (Finset.range (n + 1)) (fun i => D.convolution_decomposition_under_partition (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i)) (distribution_concentration_property p i ∘ E₁)) ⊞₂
    span_of_finset_pairwise (Finset.range (n + 1)) (fun i => D.convolution_decomposition_under_partition (h_gamma_lt i) (distribution_concentration_property p i ∘ V)) with hY
  set Y' := span_of_finset_pairwise (Finset.range (n + 1)) (fun i => D.convolution_decomposition_under_partition (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i)) fun ω =>
      distribution_concentration_property p 0 (β : ZMod (p ^ (n + 1))) * distribution_concentration_property p i (E₁ ω) + distribution_concentration_property p 0 (κ : ZMod (p ^ (n + 1))) * distribution_concentration_property p i (V ω)) ⊞₂
    span_of_finset_pairwise (Finset.range (n + 1)) (fun i => D.convolution_decomposition_under_partition (h_gamma_lt i) (distribution_concentration_property p i ∘ V)) with hY'
  obtain ⟨B, hB⟩ := proper_analytic_action_data.exists_basis_x trunc_error_bound_2
  obtain ⟨h_dense_subspace, weight_inverse_exists, -, -, -, determinant_nat_abs⟩ := p_adic_function_decomposition (W := W) trunc_error_bound_2 hB
  have finite_intersection_property : ∀ (s : Finset ℕ) (u : ℕ → W.M.F), (∀ i ∈ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W (n + 1) ![E₁, V]) h_dense_subspace (u i)) →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W (n + 1) ![E₁, V]) h_dense_subspace (span_of_finset_pairwise s u) := by
    intro s u hu
    unfold span_of_finset_pairwise
    have key : ∀ l : List ℕ, (∀ i ∈ l, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W (n + 1) ![E₁, V]) h_dense_subspace (u i)) →
        step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W (n + 1) ![E₁, V]) h_dense_subspace ((l.map u).foldr (· ⊞₂ ·) 0) := by
      intro l
      induction l with
      | nil => intro _; simpa using weight_inverse_exists.mirror_smul_x weight_inverse_exists.mirror_point_n 0
      | cons x l ih =>
        intro h
        simp only [List.map_cons, List.foldr_cons]
        exact weight_inverse_exists.between_add_closed (h x (by simp)) (ih fun i hi => h i (by simp [hi]))
    exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)
  have measurable_bdd_above_prop : ∀ i < n + 1, ∀ (δ : ℝ → ℝ≥0), measurable_bdd_above_on_Ico p δ → ∀ f : saturation_set → ZMod p, proper_analytic_action_data f →
      measurable_wrt f (fun ω α => distribution_concentration_property p i (![E₁, V] α ω)) →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W (n + 1) ![E₁, V]) h_dense_subspace (D.convolution_decomposition_under_partition δ f) :=
    fun i hi δ hδ f hf hfo => determinant_nat_abs i hi _ (((D.Z_is_equivalence hδ).eqv.span_implies hf).mono hfo)
  have h_proper_action_2 : ∀ i < n + 1, proper_analytic_action_data (pair_height_add (distribution_concentration_property p i ∘ E₁) (distribution_concentration_property p i ∘ V)) := fun i hi => frobenius_satisfies_property h_pair_rearrange hi
  have h_measurable_wrt_8 : ∀ i, measurable_wrt (distribution_concentration_property p i ∘ E₁) (fun ω α => distribution_concentration_property p i (![E₁, V] α ω)) := fun i ω ω' h => by
    simpa using congrFun h 0
  have h_tensor_measurability : ∀ i, measurable_wrt (distribution_concentration_property p i ∘ V) (fun ω α => distribution_concentration_property p i (![E₁, V] α ω)) := fun i ω ω' h => by
    simpa using congrFun h 1
  have h_measurable_wrt_3 : ∀ i (b k : ZMod p), measurable_wrt (fun ω => b * distribution_concentration_property p i (E₁ ω) + k * distribution_concentration_property p i (V ω))
      (fun ω α => distribution_concentration_property p i (![E₁, V] α ω)) := fun i b k ω ω' h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    simp only [h0, h1]
  have W_c1_eq_M1_c : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W (n + 1) ![E₁, V]) h_dense_subspace
      (span_of_finset_pairwise (Finset.range (n + 1)) fun i => D.convolution_decomposition_under_partition (h_gamma_lt i) (distribution_concentration_property p i ∘ V)) :=
    finite_intersection_property _ _ fun i hi => measurable_bdd_above_prop i (Finset.mem_range.1 hi) _ (h_gamma_bound_6 i) _ (h_proper_action_2 i (Finset.mem_range.1 hi)).snd (h_tensor_measurability i)
  have kY : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W (n + 1) ![E₁, V]) h_dense_subspace Y :=
    weight_inverse_exists.between_add_closed (finite_intersection_property _ _ fun i hi => measurable_bdd_above_prop i (Finset.mem_range.1 hi) _ (eval_produces_unit ha i) _
      (h_proper_action_2 i (Finset.mem_range.1 hi)).prod_fst_x (h_measurable_wrt_8 i)) W_c1_eq_M1_c
  have h_orthogonal_levels_2 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (multilinear_form_from_evaluations W (n + 1) ![E₁, V]) h_dense_subspace Y' :=
    weight_inverse_exists.between_add_closed (finite_intersection_property _ _ fun i hi => measurable_bdd_above_prop i (Finset.mem_range.1 hi) _ (eval_produces_unit ha i) _
      (equidistribution_linear_combination (h_proper_action_2 i (Finset.mem_range.1 hi)) (unit_mod_zero_nonzero β) _) (h_measurable_wrt_3 i _ _)) W_c1_eq_M1_c
  have imaginary_part_det : shifted_distance_infimum (multilinear_form_from_evaluations W (n + 1) ![E₁, V]) (valuation_derivation_degree ⊞₂ (F ⊞₂ domain_conditions)) (mollifier_fn ⊞₂ (F ⊞₂ domain_conditions)) = dist Y Y' := by
    rw [cast_to_complex.busemann_eq_dist_under_isometry, busemann_symm, h_chain_boxes.busemann_eq_dist_under_isometry, busemann_symm, busemann_eq_dist_on_ray weight_inverse_exists kY h_orthogonal_levels_2]
  have key : dist Y Y' ^ 2 =
      ∑ i ∈ Finset.range (n + 1), 2 * ∫ μ, ((additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i) μ - h_gamma_lt i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m :=
    convolution_distance_squared_identity D h_pair_rearrange (unit_mod_zero_nonzero β) (unit_mod_zero_nonzero κ) (eval_produces_unit ha) h_gamma_bound_6
  have arith : ∑ i ∈ Finset.range (n + 1), 2 * ∫ μ, ((additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i) μ - h_gamma_lt i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m =
      2 * ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a (m + 1) - c m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a (m + 1) - c m)) := by
    rw [dense_data_structure.dense_system_measure_is_canonical D hp, Finset.sum_range_succ', Finset.mul_sum]
    have h0 : ∫ μ, ((additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a 0) μ - h_gamma_lt 0 μ : ℝ≥0) : ℝ) ^ 2 ∂inverse_measure_on_Ico p = 0 := by
      have : ∀ μ, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a 0) μ - h_gamma_lt 0 μ = 0 := fun μ => by
        simp only [h_step_def, ite_true]
        exact tsub_eq_zero_of_le ((Set.indicator_le_self _ _ μ).trans
          ((hA 0 μ).trans (le_add_of_nonneg_right zero_le_one)))
      simp [this]
    rw [h0, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    unfold inner_product_module_map_teichmuller
    congr 1
    funext μ
    simp only [h_step_def, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    by_cases h : μ ∈ support_interval p
    · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem h, sq]
    · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem h]
  have hd : dist Y Y' ≤ dist (valuation_derivation_degree ⊞₂ (F ⊞₂ domain_conditions)) (mollifier_fn ⊞₂ (F ⊞₂ domain_conditions)) := imaginary_part_det ▸ busemann_le_dist _ _ _
  calc 2 * ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a (m + 1) - c m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a (m + 1) - c m))
      = dist Y Y' ^ 2 := by rw [key, arith]
    _ ≤ dist (valuation_derivation_degree ⊞₂ (F ⊞₂ domain_conditions)) (mollifier_fn ⊞₂ (F ⊞₂ domain_conditions)) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    _ = dist (valuation_derivation_degree ⊞₂ domain_conditions) (mollifier_function ⊞₂ domain_conditions) ^ 2 := by rw [← H_satisfies_conditions, ← h_renaming_exists, d0]

end additive_combinatorics_sieve.convolution_product_pairing
