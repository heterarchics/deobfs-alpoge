module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.carry_truncation_partition
public import Proofs.free_lattice_independence
public import Proofs.bijective_action_lattice_bound
public import Proofs.multicomplex_approximation
public import Proofs.predicate_height_bounds
public import Proofs.box_covering_update
public import Proofs.good_point_box_construction
public import Proofs.embedding_height_approximation
public import Proofs.sparse_sum_distance_bound
public import Proofs.box_packing_bound
public import Proofs.cone_divergence_independence
public import Proofs.signed_support_pairing_inverse
public import Proofs.equidistribution_density
public import Proofs.large_t_inequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.density_increment_and_box_le

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate spectral_character_approximation.path_x

def box_le_property : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q Q₂ : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure → h * sc.T ^ 2 * Q₂ ≤ Q → h_real_value ≤ Real.log integral_fixed_point_structure →
    Real.log integral_fixed_point_structure ≤ US → 2 * Real.log integral_fixed_point_structure ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → h_real_value ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    scaled_height h * total_step_count β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
      Le zmod_shift_add (combine_box_elements h Q R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (approximation_data_field_sieve_construction.scaled_cycle 1 : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂)) (C * zmod_equidistribution_main.sieve_decay_power sc 5 * Real.sqrt (Fintype.card (integral_section_main Φ β r))) ∧
      Le (fun a d => zmod_shift_add a (-d)) (combine_box_elements h Q R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (approximation_data_field_sieve_construction.scaled_cycle 1 : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂)) (C * zmod_equidistribution_main.sieve_decay_power sc 5 * Real.sqrt (Fintype.card (integral_section_main Φ β r)))

section Aux

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

private theorem le_monotonicity {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ}
    {y y' : approximation_data_field_sieve_construction w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hact : act = act') (hy : ∀ X, y.Y X = y'.Y X)
    (hδ : δ ≤ δ') : Le act' ξ y' δ' := by
  subst hact
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun A X h_mul_le_16 => ?_⟩
  rw [← hy X]
  exact (h2 A X h_mul_le_16).trans hδ

private theorem empty_type_le_zero {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ] {Q q : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
    {act : canonical_submodule_pair.Box Q → canonical_submodule_pair.Box q → canonical_submodule_pair.Box Q} {ξ : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box Q)} {y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box q)} :
    Le act ξ y 0 := by
  refine ⟨fun d => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩,
    fun A X _ => ?_⟩
  have hA : (fun o => act (A o) (X o)) = A := funext fun o => Subsingleton.elim _ _
  rw [hA, dist_self]

private theorem monotonicity_density_increment_and_box_le {Γ : Type} [Fintype Γ] {y y' : approximation_data_field_sieve_construction w Γ} {R R' o o' : ℝ} (h : approximable_by_ball y R o)
    (hy : ∀ X, y.Y X = y'.Y X) (hR : R ≤ R') (ho : o ≤ o') : approximable_by_ball y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, by rw [← hy X]; exact hd.trans ho⟩

private theorem zero_maps_to_zero_cone_evaluation_bounds_3 {Γ : Type} [Fintype Γ] : shift_invariance_bounds (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w Γ) 0 0 0 :=
  fun _ _ => ⟨0, IsRat.zero_2 w.f_prime_additive, by simp [matrix_word_data.zero_2]⟩


private theorem counting_bound_with_injective_map {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ}
    {r : ℕ} {q Q Q₂ : ℕ} [NeZero q] [NeZero Q] [NeZero Q₂] (v : option_int_type) (h_delta_bound_3 : 0 < total_step_count β r)
    (Y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q))
    (g : canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => Q₂) → canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => Q₂))
    (hg : Function.Injective g) (hρ : (ceiling_step_count β r : ℝ) + 2 * r ≤ sc.T) (hQ : (Q₂ : ℝ) * sc.T ^ 4 ≤ Q)
    (hq : Real.log (∏ _α : integral_section_main Φ β r, (q : ℝ)) + Real.log (∏ _α : integral_section_main Φ β r, (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun a d => zmod_shift_add a (g d)) (half_sum_def (β := β) v Q Y)
      (approximation_data_field_sieve_construction.scaled_cycle 1 : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂)) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  have cumulative_implication : (0 : ℝ) ≤ sc.T ^ 4 := by have := sc.sc_T_lower_bound; positivity
  have hE := sieve_equidistribution.main_le_bound_with_shifted (w := w) (q := fun _ : integral_section_main Φ β r => q) (q' := fun _ => Q) eval2_homogeneous_scaling_compatible_embedding_lifting v
    (2 * r : ℝ≥0) (by push_cast; exact hρ) (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) Y) (fun γ => sieve_equidistribution.lift (g γ))
    (fun γ α => by
      have boolean_component_weight : ((g γ α).val : ℝ) ≤ Q₂ := by exact_mod_cast (ZMod.val_lt (g γ α)).le
      have habs : (|(sieve_equidistribution.lift (g γ) α : ℤ)| : ℝ) = ((g γ α).val : ℝ) := by
        unfold sieve_equidistribution.lift
        rw [Int.cast_natCast]
        exact abs_of_nonneg (Nat.cast_nonneg _)
      rw [habs]
      exact le_trans (mul_le_mul_of_nonneg_right boolean_component_weight cumulative_implication) hQ) hq hΓ hnm
  have hS := smul_le_mono hE ((total_step_count β r : ℝ≥0)⁻¹)
  have he : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := Real.rpow_nonneg (by linarith [sc.sc_T_lower_bound]) _
  refine le_monotonicity hS ?_ ?_ ?_
  · funext a d
    funext α
    simp [sieve_equidistribution.add_int_to_zmod, sieve_equidistribution.lift, zmod_shift_add]
  · intro X
    have hinj : Function.Injective fun γ => sieve_equidistribution.lift (g γ) := by
      intro a b hab
      apply hg
      funext α
      have h1 := congrFun hab α
      simp only [sieve_equidistribution.lift, Nat.cast_inj] at h1
      exact ZMod.val_injective _ h1
    have hF : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => sieve_equidistribution.lift (g (X o))) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X :=
      W_eq_of_mutual_equiv (fun ω ω' h => by show sieve_equidistribution.lift (g (X ω)) = sieve_equidistribution.lift (g (X ω')); rw [h]) (fun ω ω' h => hinj h)
    show ((total_step_count β r : ℝ≥0)⁻¹) • ((((ceiling_step_count β r : ℕ) : ℝ≥0) + 2 * (r : ℝ≥0)) •
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => sieve_equidistribution.lift (g (X o))) = (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X
    rw [smul_smul, hF]
    congr 1
    have kernel_nonzero_2 : (total_step_count β r : ℝ≥0) ≠ 0 := by exact_mod_cast h_delta_bound_3.ne'
    rw [show ((ceiling_step_count β r : ℕ) : ℝ≥0) + 2 * (r : ℝ≥0) = (total_step_count β r : ℝ≥0) by simp [total_step_count]]
    exact inv_mul_cancel₀ kernel_nonzero_2
  · have rho_cont_diff : ((total_step_count β r : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
      have : (1 : ℝ) ≤ total_step_count β r := by exact_mod_cast h_delta_bound_3
      push_cast
      exact inv_le_one_of_one_le₀ this
    calc (((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ 1 * zmod_equidistribution_main.sieve_decay_power sc 5 :=
          mul_le_mul_of_nonneg_right rho_cont_diff he
      _ = zmod_equidistribution_main.sieve_decay_power sc 5 := one_mul _

end Aux


set_option maxHeartbeats 800000 in
theorem box_le_property_holds : box_le_property := by
  refine ⟨4000, 300, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q Q₂ _ _ _ R₀ hN hR bounded_section_degree hQ h_inv_n_pos h_inv_sq_pos h_coeff_height_bound coeff_complex_height_bound h_coeff_bound_9 h_coeff_bound
    hR₁ hR₂ J
  by_cases omega1_relation : Fintype.card (integral_section_main Φ β r) = 0
  · have : IsEmpty (integral_section_main Φ β r) := Fintype.card_eq_zero_iff.mp omega1_relation
    rw [omega1_relation, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    refine ⟨?_, ?_⟩
    · exact empty_type_le_zero (σ := integral_section_main Φ β r) (Q := fun _ => Q) (q := fun _ => Q₂)
    · exact empty_type_le_zero (σ := integral_section_main Φ β r) (Q := fun _ => Q) (q := fun _ => Q₂)
        (act := fun a d => zmod_shift_add a (-d))
  have hM1 : (1 : ℝ) ≤ Fintype.card (integral_section_main Φ β r) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr omega1_relation
  have hE := hR.env
  have h_delta_bound_3 : 0 < total_step_count β r := by
    have := hN.h_r_ge_one_2
    unfold total_step_count
    omega
  set t : ℝ≥0 := Real.toNNReal (scaled_height h * total_step_count β r) with h_t_def_2
  obtain ⟨h_t_sq_ge_9, h_bound_chain, height_product_bound, field_descent_to_valuation⟩ := power_and_bound_chain hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1 hE.t_upper_bound hE.threshold_bound_5
  obtain ⟨hu0, coeff_zero_prod_2, hu_basis, h_u_le_pow13⟩ := fractional_power_properties_large_T hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  set u : ℝ := sc.T ^ (1 / 1000 : ℝ) with hu
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_t_sq_ge_9
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_ideal_gen_prop := sc.t_upper_bound
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := analytic_approx.trans h_ideal_gen_prop
  have h_min_spec : (0 : ℝ) < sc.G := lt_of_lt_of_le one_pos wronskian_valuation_bounds_2
  have sc_t_le_g_sq : sc.T ≤ sc.G ^ 2 := h_ideal_gen_prop.trans (le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num))
  set M : ℝ := (Fintype.card (integral_section_main Φ β r) : ℝ) with matrix_def_proof
  have h_mul_vec_zero : M ≤ u := hE.size_le_t_pow
  have h_le_submodule : M ≤ sc.T := h_mul_vec_zero.trans hu_basis
  have h_max_pos : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h_log_le_u : Real.log integral_fixed_point_structure ≤ u := h_inv_sq_pos.trans hR.us_le_sc_bound
  have h_log_split : Real.log Q₂ ≤ u := h_coeff_bound.trans hR.us_le_sc_bound
  have q_pos_3 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have h_q_le_fixed : (Q : ℝ) ≤ integral_fixed_point_structure := by
    have hF : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 := by
      have h1 : (1 : ℝ) ≤ 4 ^ ceiling_step_count β r := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ ceiling_step_count β r + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (ceiling_step_count β r)]
      have h3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    calc (Q : ℝ) = 1 * Q := (one_mul _).symm
      _ ≤ 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right hF q_pos_3.le
      _ ≤ integral_fixed_point_structure := bounded_section_degree
  have h_log_eq : Real.log Q ≤ u := (Real.log_le_log q_pos_3 h_q_le_fixed).trans h_log_le_u
  have hcard : Real.log (Fintype.card (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂)) = M * Real.log Q₂ := by
    rw [show Fintype.card (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂) = Q₂ ^ Fintype.card (integral_section_main Φ β r) by
      simp [canonical_submodule_pair.Box, Fintype.card_pi, ZMod.card, Finset.prod_const]]
    rw [Nat.cast_pow, Real.log_pow]
  have h_main_hypothesis : ∀ {L : ℝ}, L ≤ u → M * L ≤ u * u := fun hL =>
    (mul_le_mul_of_nonneg_left hL h_max_pos).trans (mul_le_mul_of_nonneg_right h_mul_vec_zero hu0)
  have h_sq_le_7 : u * u ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul hu_basis hu_basis hu0 valuation_subring_integral.le
  have H_product_rule : ∀ n : ℕ, Real.log (∏ _α : integral_section_main Φ β r, (n : ℝ)) = M * Real.log n := by
    intro n
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hβ := hN.beta_pos_x
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have r_le_ceiling : (r : ℝ) ≤ ceiling_step_count β r := by
    have h1 : 60 * (r : ℝ) / β ≤ ceiling_step_count β r := Nat.le_ceil _
    have h2 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := mul_le_mul_of_nonneg_left hN.beta_bound_4 hr0
      linarith only [this, hr0]
    linarith only [h1, h2]
  have h_theta_lower : (20 : ℝ) ≤ Θ := by
    have h1 := hR.inv_beta_le_theta
    have h2 : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith only [hN.beta_bound_4]
    linarith only [h1, h2]
  have h_scaled_bound_le_threshold : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith only [h_theta_lower]) (by norm_num)) hE.theta_power_bound_5
  have h_rho_bound_7 : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by simp [total_step_count]
  have h_nonneg_product_11 : (ceiling_step_count β r : ℝ) + 2 * r ≤ sc.T := by
    have h_right_ne_zero : (ceiling_step_count β r : ℝ) ≤ Θ := hR.ceiling_step_bound
    have h3 := mul_le_mul_of_nonneg_right h_theta_lower (by linarith only [h_theta_lower] : (0 : ℝ) ≤ Θ)
    have e : Θ * Θ = Θ ^ 2 := by ring
    linarith only [h_right_ne_zero, h3, e, h_scaled_bound_le_threshold, r_le_ceiling, h_theta_lower]
  have rho_cont_diff : (1 : ℝ) ≤ total_step_count β r := by rw [h_rho_bound_7]; linarith only [r_le_ceiling, hr1]
  have h_theta_bound_2 : (total_step_count β r : ℝ) ≤ sc.T := by rw [h_rho_bound_7]; exact h_nonneg_product_11
  have h_a_eq_rho_a_prime : 0 < scaled_height h * total_step_count β r := by
    unfold scaled_height; have := hN.h_pos; positivity
  have ht : 0 < t := by rw [h_t_def_2]; exact Real.toNNReal_pos.mpr h_a_eq_rho_a_prime
  have log_bound_32 : (t : ℝ) = scaled_height h * total_step_count β r := Real.coe_toNNReal _ h_a_eq_rho_a_prime.le
  have h_t_mem_t : sc.T ≤ (t : ℝ) := by
    rw [log_bound_32]
    refine height_product_bound.trans ?_
    unfold scaled_height
    have := hN.h_pos
    nlinarith only [rho_cont_diff, this]
  have tail_sum_lower_bound : 1 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have option_equiv_eq : sc.G ^ 2 ≤ R₀ / (t : ℝ) := by
    rw [le_div_iff₀ (by rw [log_bound_32]; exact h_a_eq_rho_a_prime), log_bound_32]
    have e : sc.G ^ 2 * (scaled_height h * total_step_count β r) = scaled_height h * total_step_count β r * sc.G ^ 2 := by ring
    linarith only [e, hR₁]
  have htT : (1 / t : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := (one_div_le_one_div_of_le valuation_subring_integral h_t_mem_t).trans tail_sum_lower_bound
  have h_log_nonneg_57 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos h_min_spec).trans (by linarith only)
  have sc_t_g_simplify : sc.T / (1 / sc.G ^ 2) = sc.T * sc.G ^ 2 := by field_simp
  have gamma_reduced_eq : Real.log (sc.T / (1 / sc.G ^ 2)) ≤ 3 * sc.G := by
    rw [sc_t_g_simplify]
    have h2 : sc.T * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right h_ideal_gen_prop (sq_nonneg sc.G)
      have e : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
      linarith only [this, e]
    calc Real.log (sc.T * sc.G ^ 2) ≤ Real.log (sc.G ^ 3) := Real.log_le_log (by positivity) h2
      _ = 3 * Real.log sc.G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * sc.G := by linarith only [h_log_nonneg_57]
  have l_pos : 0 ≤ Real.log (sc.T / (1 / sc.G ^ 2)) := by
    apply Real.log_nonneg
    rw [sc_t_g_simplify]
    exact one_le_mul_of_one_le_of_one_le analytic_approx (one_le_pow₀ wronskian_valuation_bounds_2)
  have hQ₂ : (Q₂ : ℝ) * sc.T ^ 4 ≤ Q :=
    calc (Q₂ : ℝ) * sc.T ^ 4 = sc.T ^ 2 * (sc.T ^ 2 * Q₂) := by ring
      _ ≤ h * (sc.T ^ 2 * Q₂) := mul_le_mul_of_nonneg_right h_bound_chain (by positivity)
      _ = h * sc.T ^ 2 * Q₂ := by ring
      _ ≤ Q := hQ
  have hq : Real.log (∏ _α : integral_section_main Φ β r, (integral_fixed_point_structure : ℝ)) + Real.log (∏ _α : integral_section_main Φ β r, (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [H_product_rule, H_product_rule, coeff_zero_prod_2]
    linarith only [h_main_hypothesis h_log_le_u, h_main_hypothesis h_log_eq, h_u_le_pow13]
  have hΓ : Real.log (Fintype.card (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    rw [hcard, coeff_zero_prod_2]
    linarith only [h_main_hypothesis h_log_split, h_u_le_pow13, mul_nonneg hu0 hu0]
  obtain ⟨poly_ineq_result, polynomial_ineq_witness, h_poly_ineq_3_2, poly_ineq_result_2, h_poly_ineq_4⟩ := polynomial_inequalities_in_T_G (T := sc.T) (G := sc.G) (M := M) (ρ := (total_step_count β r : ℝ))
    (L := Real.log (sc.T / (1 / sc.G ^ 2))) h_t_sq_ge_9 field_descent_to_valuation h_ideal_gen_prop h_max_pos h_le_submodule rho_cont_diff h_theta_bound_2 l_pos gamma_reduced_eq
  set K : ℝ := 10 ^ 4 * (M * (sc.G + 1) + 1) * Real.log (sc.G ^ 3) with hK
  obtain ⟨hK0, h_b_ne_one, log_weighted_ineq⟩ := log_weighted_inequalities (T := sc.T) (G := sc.G) (M := M) (ρ := (total_step_count β r : ℝ))
    h_t_sq_ge_9 field_descent_to_valuation h_ideal_gen_prop h_max_pos h_le_submodule rho_cont_diff h_theta_bound_2 hK
  have e2_intertwining : sc.e ≤ (sc.T ^ 2)⁻¹ :=
    hE.linear_log_cubic_bound.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by norm_num)))
  obtain ⟨h_small_error, small_error_bound⟩ := small_error_inequalities_zmod_approximation_bounds (M := M) h_t_sq_ge_9 field_descent_to_valuation h_ideal_gen_prop h_le_submodule sc.chain_edge_lengths_positive.le e2_intertwining
  have hr : matrix_word_data.parameter_constraints_predicate_height_bounds (sc.G ^ 20) (sc.G ^ 2) (1 / sc.G ^ 2) := by
    refine ⟨?_, ?_, ?_, ?_, le_rfl, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith only [le_self_pow₀ wronskian_valuation_bounds_2 (show 20 ≠ 0 by norm_num), h_t_sq_ge_9, h_ideal_gen_prop]
    · linarith only [le_self_pow₀ wronskian_valuation_bounds_2 (show 2 ≠ 0 by norm_num), h_t_sq_ge_9, h_ideal_gen_prop]
    · exact pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    · rw [← pow_mul]; exact pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ wronskian_valuation_bounds_2
    · rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)) hE.g_power_le_omega
  have hpi := product_height_bound_zmod_approximation_bounds (w := w) (sc := sc) J (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ wronskian_valuation_bounds_2 (show 3 ≠ 0 by norm_num), h_t_sq_ge_9, h_ideal_gen_prop])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)) hE.g_power_le_omega) hK0 polynomial_ineq_witness h_b_ne_one le_rfl
  have h_shift_add : ∀ i : Fin 3, approximable_by_ball (half_sum_def (β := β) (some (three_point_finset i)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (R₀ / t) (3 * zmod_equidistribution_main.sieve_decay_power sc 5) := by
    intro i
    have hH : Real.log (∏ _α : integral_section_main Φ β r, (integral_fixed_point_structure : ℝ)) ≤ sc.T ^ 2 := by
      rw [H_product_rule]; exact (h_main_hypothesis h_log_le_u).trans h_sq_le_7
    have hl := spectral_character_approximation.main_sieve_estimate.box_covering_update_2.box_covering_update hr (some (three_point_finset i)) Q (Y := approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      (σ := sc.T) hN.h_r_ge_one_2 analytic_approx sc_t_le_g_sq hH (h_theta_bound_2.trans sc_t_le_g_sq) poly_ineq_result h_poly_ineq_3_2 log_weighted_ineq hpi
    exact monotonicity_density_increment_and_box_le (spectral_character_approximation.canonical_submodule_pair.predicate_implies_scaled_inequality_component_bounds hl) (fun _ => rfl) (poly_ineq_result_2.trans option_equiv_eq)
      (by linarith only [h_small_error, tail_sum_lower_bound])
  have coeff_in_filter_shifted : approximable_by_ball (approximation_data_field_sieve_construction.scaled_cycle 1 : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂)) (R₀ / t) (3 * zmod_equidistribution_main.sieve_decay_power sc 5) := by
    have hH : ∀ X : product_finite_type → canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => Q₂), uniform_random_variable X →
        H (fun o => id (X o)) ≤ sc.T ^ 2 := by
      intro X hX
      have h1 : H X ≤ Real.log (Fintype.card (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂)) := entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties.entropy_bound_local hX.1
      rw [hcard] at h1
      exact h1.trans ((h_main_hypothesis h_log_split).trans h_sq_le_7)
    have hz := matrix_word_data.predicate_compose_map_bound hr (1 : ℝ≥0) (by simp only [NNReal.coe_one]; exact one_le_pow₀ wronskian_valuation_bounds_2)
      (id : canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => Q₂) → _) analytic_approx sc_t_le_g_sq hH (by positivity) (by positivity)
      (zero_maps_to_zero_cone_evaluation_bounds_3 (w := w))
    refine monotonicity_density_increment_and_box_le (spectral_character_approximation.canonical_submodule_pair.predicate_implies_scaled_inequality_component_bounds hz) (fun X => midpoint_zero_left _) ?_ ?_
    · have := h_poly_ineq_4.trans option_equiv_eq
      simp only [NNReal.coe_one]
      linarith only [this]
    · simp only [NNReal.coe_one]
      linarith only [small_error_bound, tail_sum_lower_bound]
  have he : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := Real.rpow_nonneg valuation_subring_integral.le _
  have key : ∀ g : canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => Q₂) → canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => Q₂),
      Function.Injective g →
      Le (fun a d => zmod_shift_add a (g d)) (combine_box_elements h Q R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (approximation_data_field_sieve_construction.scaled_cycle 1 : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂))
        (300 * zmod_equidistribution_main.sieve_decay_power sc 5 * Real.sqrt (Fintype.card (integral_section_main Φ β r))) := by
    intro g hg
    have h_witness_5 : ∀ i : Fin 3, Le (fun a d => zmod_shift_add a (g d))
        (half_sum_def (β := β) (some (three_point_finset i)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (approximation_data_field_sieve_construction.scaled_cycle 1 : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂)) (zmod_equidistribution_main.sieve_decay_power sc 5) := fun i =>
      counting_bound_with_injective_map hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle _ h_delta_bound_3 _ g hg h_nonneg_product_11 hQ₂ hq hΓ hE.size_le_t_pow
    have hc := lattice_distance_bound_predicate_height_bounds coefficient_vector_injective good_point_condition_base_case_main_sieve_estimate (by norm_num) ht (R := R₀) (R' := R₀)
      (ξ := fun i => half_sum_def (β := β) (some (three_point_finset i)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (y := fun _ => (approximation_data_field_sieve_construction.scaled_cycle 1 : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂))) h_witness_5 h_shift_add (fun _ => coeff_in_filter_shifted)
    have hn := approximation_bound_single coefficient_vector_injective good_point_condition_base_case_main_sieve_estimate (by norm_num) ht
      (R := R₀) (approximation_data_field_sieve_construction.scaled_cycle 1 : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂)) coeff_in_filter_shifted
    have hfin := le_approximate_triangle_y hc hn
    refine le_monotone_in_delta hfin ?_
    have hsq : 1 ≤ Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hM1
    have lam_ge_hundred : (100 : ℝ) / t ≤ 100 * zmod_equidistribution_main.sieve_decay_power sc 5 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htT (by norm_num)
    have blocks_eq : (22 : ℝ) / t ≤ 22 * zmod_equidistribution_main.sieve_decay_power sc 5 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htT (by norm_num)
    calc zmod_equidistribution_main.sieve_decay_power sc 5 + 20 * (3 * zmod_equidistribution_main.sieve_decay_power sc 5) + 100 / (t : ℝ) + 2 * (2 * (3 * zmod_equidistribution_main.sieve_decay_power sc 5) + 22 / (t : ℝ))
        ≤ 300 * zmod_equidistribution_main.sieve_decay_power sc 5 * 1 := by linarith
      _ ≤ 300 * zmod_equidistribution_main.sieve_decay_power sc 5 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by gcongr
  exact ⟨key id Function.injective_id, key (fun d => -d) neg_injective⟩

end spectral_character_approximation.main_sieve_estimate.density_increment_and_box_le
