module
public import Proofs.galois_valuation_product
public import Proofs.field_sieve_construction
public import Proofs.bijective_modular_split
public import Proofs.disjoint_support_weighted_sum
public import Proofs.projection_module_properties
public import Proofs.lipschitz_approximation_predicate
public import Proofs.covering_contraction_bounds
public import Proofs.combined_jacobian_sieve
public import Proofs.density_parameter_bound
public import Proofs.automorphism_cross_term
public import Proofs.finset_sum_pair_ops

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.cone_decomposition_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

open Classical in
theorem E_is_well_formed {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n)} {V : ν → saturation_set → 𝓞 L} (h : w.evasion_condition_field_sieve_construction_2 P n ε E V)
    (i : ν × (L ≃ₐ[ℚ] L)) : proper_analytic_action_data (E i) :=
  additive_combinatorics_sieve.fiberwise_independent h.1 i

theorem cone_decomposition_bound (sc : sieve_parameter_context) (σ : L ≃ₐ[ℚ] L) {q : ℕ} [NeZero q] {a₁ a₂ : ℕ → ℝ → ℝ≥0}
    (a : Unit × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {G₀ e₀ : ℝ}
    (J₁ : w.approximation_structure_field_sieve_construction sc.ω 1 q sc.n a₁ G₀ G₀ e₀ sc.τ e₀) (J₂ : w.approximation_structure_field_sieve_construction sc.ω σ q sc.n a₂ G₀ G₀ e₀ sc.τ e₀)
    (hcone : ∀ (P : Nat.Primes) (E : Unit × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n)), (∀ i, proper_analytic_action_data (E i)) →
      (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a i) (E i)) =
        w.omega_is_good.span_membership_set P sc.n a₁ (E ((), 1)) ⊞₂ w.omega_is_good.span_membership_set P sc.n a₂ (E ((), σ)))
    (hω : w.monotone_predicate_le sc.ω) (he₀ : 0 < e₀) (he : 60 * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (log_ratio_bound_2 : Real.log (G₀ / e₀) ≤ sc.T) (hG : 200 * w.supported_by_K_only * sc.T * G₀ ≤ sc.G)
    (Y : saturation_set → uniform_ball w.D q) (hY : proper_analytic_action_data Y) :
    w.good_reduction_element sc a (fun _ => w.twisted_module_map 1 Y) (J₁.Y Y ⊞₂ J₂.Y Y) := by
  have hT := sc.sc_T_lower_bound
  have h_ideal_gen_prop := sc.t_upper_bound
  have hep := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 / 100 := sc.degree_bound_under_map_over_morphism.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have hc1 : (1 : ℝ) ≤ w.supported_by_K_only := moller_column_decomposition.trans hdc
  have h_one_le_half_div : e₀ ≤ 1 := by linarith
  have h_g0_pos : (0 : ℝ) < G₀ := by linarith
  have h_case : (100 : ℝ) ≤ w.supported_by_K_only * sc.T := by nlinarith
  obtain ⟨X, h_ratio_quantity_eq⟩ : ∃ X : ℝ, X = w.supported_by_K_only * sc.T * G₀ := ⟨_, rfl⟩
  have homogeneous_mul : 100 * G₀ ≤ X := by rw [h_ratio_quantity_eq]; nlinarith
  have hGX : 200 * X ≤ sc.G := by rw [h_ratio_quantity_eq]; linarith [hG]
  obtain ⟨S, h_s_def_3⟩ : ∃ S : ℝ, S = ((2 : ℕ) : ℝ) * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [h_s_def_3]; positivity
  have c6_norm_bound : S ≤ 6 * G₀ := by rw [h_s_def_3]; push_cast; linarith
  have hpos : 0 < 2 * S / e₀ := by rw [h_s_def_3]; positivity
  have l_pos : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by
    rw [le_div_iff₀ he₀, h_s_def_3]; push_cast; nlinarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have h_iter_le : 2 * S / e₀ ≤ 12 * (G₀ / e₀) := by
      rw [show 12 * (G₀ / e₀) = 12 * G₀ / e₀ by ring]
      exact div_le_div_of_nonneg_right (by linarith) he₀.le
    have h12 : Real.log 12 ≤ 11 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (12 * (G₀ / e₀)) := Real.log_le_log hpos h_iter_le
      _ = Real.log 12 + Real.log (G₀ / e₀) := Real.log_mul (by norm_num) (div_pos h_g0_pos he₀).ne'
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨auxiliary_structure_hypotheses_transcendence_flatness_framework, hessian_def⟩ : ∃ auxiliary_structure_hypotheses_transcendence_flatness_framework : ℝ, auxiliary_structure_hypotheses_transcendence_flatness_framework = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← hessian_def] at l_pos hL
  obtain ⟨rational_bounded_by, height_axiom⟩ : ∃ rational_bounded_by : ℝ, rational_bounded_by = ((2 : ℕ) : ℝ) * G₀ + w.supported_by_K_only * ((2 : ℕ) : ℝ) * S * auxiliary_structure_hypotheses_transcendence_flatness_framework := ⟨_, rfl⟩
  have sl_condition : S * auxiliary_structure_hypotheses_transcendence_flatness_framework ≤ (6 * G₀) * (3 * sc.T) := mul_le_mul c6_norm_bound hL l_pos (by positivity)
  have support_bound : w.supported_by_K_only * (S * auxiliary_structure_hypotheses_transcendence_flatness_framework) ≤ 18 * X := by
    have h := mul_le_mul_of_nonneg_left sl_condition (by linarith : (0 : ℝ) ≤ w.supported_by_K_only)
    have e : w.supported_by_K_only * ((6 * G₀) * (3 * sc.T)) = 18 * X := by rw [h_ratio_quantity_eq]; ring
    linarith
  have h_nonneg_product_27 : 0 ≤ w.supported_by_K_only * (S * auxiliary_structure_hypotheses_transcendence_flatness_framework) := mul_nonneg (by linarith) (mul_nonneg hS0 l_pos)
  have resolve_left_result : rational_bounded_by = 2 * G₀ + 2 * (w.supported_by_K_only * (S * auxiliary_structure_hypotheses_transcendence_flatness_framework)) := by rw [height_axiom]; push_cast; ring
  have height_nonneg_2 : 0 ≤ rational_bounded_by := by rw [resolve_left_result]; linarith
  have h_def_eq_2 : rational_bounded_by ≤ sc.G := by rw [resolve_left_result]; linarith
  have h_s_upper_bound : 2 * S ≤ sc.G := by linarith
  have h_zero_locus_nonzero : S ≤ sc.G := by linarith
  have d_hyp : (Fintype.card w.D : ℝ) ≤ sc.G := by nlinarith
  have h_scale_lower : (100 : ℝ) ≤ sc.G := hT.trans h_ideal_gen_prop
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * rational_bounded_by) / (sc.e / 4) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.scale_bound
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 4 ^ 3) = sc.G ^ 20 / (64 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have h_pow_le_one_3 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have pow_lower_bound_2 : (4096 : ℝ) ≤ sc.G ^ 17 :=
      calc (4096 : ℝ) ≤ 100 ^ 17 := by norm_num
        _ ≤ sc.G ^ 17 := pow_le_pow_left₀ (by norm_num) h_scale_lower 17
    have h_bound_17 : S * rational_bounded_by ≤ sc.G * sc.G := mul_le_mul h_zero_locus_nonzero h_def_eq_2 height_nonneg_2 (by linarith)
    have h_card_bound_43 : (Fintype.card w.D : ℝ) * (S * rational_bounded_by) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul d_hyp h_bound_17 (mul_nonneg hS0 height_nonneg_2) (by linarith)
    have z_sub_x_ne_zero : (Fintype.card w.D : ℝ) * (S * rational_bounded_by) * sc.e ^ 17 ≤ sc.G * (sc.G * sc.G) * 1 :=
      mul_le_mul h_card_bound_43 h_pow_le_one_3 (by positivity) (by positivity)
    have h_size_bound := mul_le_mul_of_nonneg_right pow_lower_bound_2 (by positivity : (0 : ℝ) ≤ sc.G ^ 3)
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * rational_bounded_by) * (64 * sc.e ^ 17) =
        4096 * ((Fintype.card w.D : ℝ) * (S * rational_bounded_by) * sc.e ^ 17) := by push_cast; ring
    have e2 : sc.G * (sc.G * sc.G) * 1 = sc.G ^ 3 := by ring
    have g_inverse_lipschitz : sc.G ^ 17 * sc.G ^ 3 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at z_sub_x_ne_zero
    rw [g_inverse_lipschitz] at h_size_bound
    linarith
  have h_lambda_nonneg_3 : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * (((2 : ℕ) : ℝ) * G₀ +
      w.supported_by_K_only * ((2 : ℕ) : ℝ) * S * Real.log (2 * S / e₀))) / (sc.e / 4) ^ 3 ≤ sc.ω.Λ := by
    rw [← hessian_def, ← height_axiom]; exact hΛ
  set u : Fin 2 → w.W.M.F := ![J₁.Y Y, J₂.Y Y] with hu
  have hu0 : ∀ i, (u i).step_mean = 0 ∧ w.approximation_sequence (u i) G₀ G₀ e₀ := by
    intro i
    fin_cases i
    exacts [⟨main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.step_mean w J₁ hY, J₁.approx Y hY⟩, ⟨main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.step_mean w J₂ hY, J₂.approx Y hY⟩]
  obtain ⟨lt_max_right, finite_prod_swap⟩ := w.approximate_linear_combination_bound (Finset.univ : Finset (Fin 2)) (N := 2) (by simp) (by norm_num) u
    (fun _ => 1) sc.ω hω (fun i _ => (hu0 i).1) (fun i _ => (hu0 i).2) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ h_one_le_half_div (by positivity) h_s_def_3 h_lambda_nonneg_3
  simp only [one_smul] at lt_max_right finite_prod_swap
  rw [← hessian_def, ← height_axiom] at lt_max_right
  have hx : (span_of_finset_pairwise Finset.univ u) = J₁.Y Y ⊞₂ J₂.Y Y := modular_pair_constructions.fin2_sum_eq_binary_op u
  rw [hx] at lt_max_right finite_prod_swap
  refine ⟨hx ▸ w.sum_vanishes Finset.univ u (fun i _ => (hu0 i).1),
    main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w lt_max_right h_s_upper_bound h_def_eq_2 (by push_cast; linarith), ?_⟩
  have hn₁ := J₁.names Y hY
  have hn₂ := J₂.names Y hY
  refine prime_weight_structure.weight_exception_sum_bound.mono (ω := sc.ω) (prime_weight_structure.weight_exception_sum_bound.tower_le_prod (ω := sc.ω) (prime_weight_structure.weight_exception_sum_bound.tower_le_prod (ω := sc.ω) hn₁ hn₂) finite_prod_swap)
    (by linarith) ?_
  rintro P _ ⟨⟨h₁, h₂⟩, hm⟩ E hE
  have fiberwise_indep : ∀ i, proper_analytic_action_data (E i) := E_is_well_formed w hE
  convert_to dist (w.truncated_composition_in_kernel P (J₁.Y Y ⊞₂ J₂.Y Y))
      (w.omega_is_good.span_membership_set P sc.n a₁ (E ((), 1)) ⊞₂ w.omega_is_good.span_membership_set P sc.n a₂ (E ((), σ))) ≤ sc.e using 2
  · exact hcone P E fiberwise_indep
  have hh₁ : w.good_reduction_condition_field_sieve_construction P sc.n sc.τ (E ((), 1)) (fun o => inv_apply_2 (w.ext_galois_basis 1) (Y o)) :=
    ⟨fiberwise_indep _, by simpa only [one_smul] using hE.2 () 1⟩
  have hh₂ : w.good_reduction_condition_field_sieve_construction P sc.n sc.τ (E ((), σ)) (fun o => inv_apply_2 (w.ext_galois_basis σ) (Y o)) := by
    refine ⟨fiberwise_indep _, ?_⟩
    have h := hE.2 () σ
    convert h using 4 with o
    exact congrArg (w.gamma_existence_2 P sc.n) (w.galois_action_equivariance σ Y o)
  have boolean_component_weight : (span_of_finset_pairwise Finset.univ fun i => w.truncated_composition_in_kernel P (u i)) = w.truncated_composition_in_kernel P (J₁.Y Y) ⊞₂ w.truncated_composition_in_kernel P (J₂.Y Y) :=
    modular_pair_constructions.fin2_sum_eq_binary_op _
  have hlip := dist_weighted_avg_le_sum_dist (Finset.univ : Finset (Fin 2)) (fun i => w.truncated_composition_in_kernel P (u i))
    ![w.omega_is_good.span_membership_set P sc.n a₁ (E ((), 1)), w.omega_is_good.span_membership_set P sc.n a₂ (E ((), σ))]
  rw [boolean_component_weight, modular_pair_constructions.fin2_sum_eq_binary_op, Fin.sum_univ_two] at hlip
  have hd₁ : dist (w.truncated_composition_in_kernel P (J₁.Y Y)) (w.omega_is_good.span_membership_set P sc.n a₁ (E ((), 1))) ≤ e₀ := h₁ _ hh₁
  have hd₂ : dist (w.truncated_composition_in_kernel P (J₂.Y Y)) (w.omega_is_good.span_membership_set P sc.n a₂ (E ((), σ))) ≤ e₀ := h₂ _ hh₂
  rw [boolean_component_weight] at hm
  calc dist (w.truncated_composition_in_kernel P (J₁.Y Y ⊞₂ J₂.Y Y))
        (w.omega_is_good.span_membership_set P sc.n a₁ (E ((), 1)) ⊞₂ w.omega_is_good.span_membership_set P sc.n a₂ (E ((), σ)))
      ≤ dist (w.truncated_composition_in_kernel P (J₁.Y Y ⊞₂ J₂.Y Y)) (w.truncated_composition_in_kernel P (J₁.Y Y) ⊞₂ w.truncated_composition_in_kernel P (J₂.Y Y)) +
          dist (w.truncated_composition_in_kernel P (J₁.Y Y) ⊞₂ w.truncated_composition_in_kernel P (J₂.Y Y))
            (w.omega_is_good.span_membership_set P sc.n a₁ (E ((), 1)) ⊞₂ w.omega_is_good.span_membership_set P sc.n a₂ (E ((), σ))) := dist_triangle _ _ _
    _ ≤ (20 * ((2 : ℕ) : ℝ) * e₀ + sc.e / 4) + (e₀ + e₀) := by
        refine add_le_add hm (hlip.trans ?_)
        exact add_le_add (by simpa [hu] using hd₁) (by simpa [hu] using hd₂)
    _ ≤ sc.e := by push_cast; linarith

theorem iterated_cone_decomposition_bound (sc sc₁ sc' : sieve_parameter_context) (g : Parameters) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T)
    (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y)
    (hc : w.supported_by_K_only ≤ sc.T) (h_indep_family_2 : sc.T ≤ sc'.T) (h_omega_ge_half : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (h_log_ratio : sc'.lo = sc.lo) (hY' : sc'.Y = sc.Y)
    (hτ' : sc'.τ ≤ sc.τ) (coroot_commutes_with_other_e : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (h_e_prime : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.supported_by_K_only * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (nonvanishing_log_representation : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (amf_construction : flat_sequence g Lp) (iA commuting_subalgebra_def : ℕ) (h_compat : iA ≤ commuting_subalgebra_def) (htA : commuting_subalgebra_def ≤ g.K) {rho_image_in_adjoin : ℕ} [NeZero rho_image_in_adjoin]
    (height_product_bound_height_invariance_and_dependence : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * rho_image_in_adjoin)
    (approx_condition : w.field_sieve_data sc₁ 1 rho_image_in_adjoin (g.interval_indicator_sum iA commuting_subalgebra_def)) (h_approx_cond : w.field_sieve_data sc σ rho_image_in_adjoin (amf_construction.truncated_indicator_sum iA))
    (Y : saturation_set → uniform_ball w.D rho_image_in_adjoin) (h_det_is_unit_3 : proper_analytic_action_data Y) :
    w.good_reduction_element sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => (combine_valuations σ (g.interval_indicator_function iA commuting_subalgebra_def) (amf_construction.truncated_function_extension iA) i.2).iterative_join)
      (fun _ => w.twisted_module_map 1 Y) (approx_condition.Y Y ⊞₂ h_approx_cond.Y Y) := by
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have hc1 : (1 : ℝ) ≤ w.supported_by_K_only := moller_column_decomposition.trans w.card_D_le_bound
  have norm_pos_2 : (0 : ℝ) < sc.G := by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]
  have hA1 : decreasing_truncated_sequence_prop 1 (g.interval_indicator_sum iA commuting_subalgebra_def) := h1 ▸ approx_condition.iterative_join
  have hAn : decreasing_truncated_sequence_prop sc'.n (g.interval_indicator_sum iA commuting_subalgebra_def) :=
    ⟨hA1.1, hA1.2.1, hA1.2.2.1, fun m hm => hA1.2.2.2 m (le_trans sc'.n_at_least_one hm)⟩
  have h_polarization : decreasing_truncated_sequence_prop sc'.n (amf_construction.truncated_indicator_sum iA) := hn' ▸ h_approx_cond.iterative_join
  have key : ∀ {ω₁ : prime_weight_structure} {n₁ : ℕ} {G₁ e₁ τ₁ : ℝ}
      (J : w.approximation_structure_field_sieve_construction ω₁ 1 rho_image_in_adjoin n₁ (g.interval_indicator_sum iA commuting_subalgebra_def) G₁ G₁ e₁ τ₁ e₁), ω₁ = sc.ω → n₁ = 1 → G₁ = sc.G →
      e₁ = sc.e → τ₁ = sc.τ →
      ∃ J' : w.approximation_structure_field_sieve_construction sc.ω 1 rho_image_in_adjoin 1 (g.interval_indicator_sum iA commuting_subalgebra_def) sc.G sc.G sc.e sc.τ sc.e, J'.Y = J.Y := by
    intro ω₁ n₁ G₁ e₁ τ₁ J h₁ h₂ h₃ h₄ h₅
    subst h₁ h₂ h₃ h₄ h₅
    exact ⟨J, rfl⟩
  obtain ⟨J₀, hJ₀⟩ := key approx_condition.toapproximation_structure_field_sieve_construction hω h1 hG he hτ
  obtain ⟨J₁', h_ideal_ne_zero⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.height_shift_x w hA1 J₀ sc.n_at_least_one
  obtain ⟨mono_result, h_mono_bound⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w J₁' le_rfl le_rfl le_rfl hτ' le_rfl
  obtain ⟨sieve_mono_result, mono_result_2⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w h_approx_cond.toapproximation_structure_field_sieve_construction le_rfl le_rfl le_rfl hτ' le_rfl
  have hJ₁ : ∃ J : w.approximation_structure_field_sieve_construction sc'.ω 1 rho_image_in_adjoin sc'.n (g.interval_indicator_sum iA commuting_subalgebra_def) sc.G sc.G sc.e sc'.τ sc.e, J.Y = approx_condition.Y := by
    rw [h_omega_ge_half, hn']
    exact ⟨mono_result, by rw [h_mono_bound, h_ideal_ne_zero, hJ₀]⟩
  have h_compat_3 : ∃ J : w.approximation_structure_field_sieve_construction sc'.ω σ rho_image_in_adjoin sc'.n (amf_construction.truncated_indicator_sum iA) sc.G sc.G sc.e sc'.τ sc.e, J.Y = h_approx_cond.Y := by
    rw [h_omega_ge_half, hn']
    exact ⟨sieve_mono_result, mono_result_2⟩
  obtain ⟨K₁, hK₁⟩ := hJ₁
  obtain ⟨K₂, hK₂⟩ := h_compat_3
  have h_extra_51 : w.monotone_predicate_le sc'.ω := h_omega_ge_half ▸ hω ▸ approx_condition.omega_is_valid
  have scaled_lambda_ge_one : 60 * sc.e ≤ sc'.e := by nlinarith [sc.chain_edge_lengths_positive]
  have modular_difference_expression_derivative : (4 : ℝ) ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have bound_on_supported : 200 * w.supported_by_K_only * sc'.T * sc.G ≤ sc'.G := by
    have h0 : 0 ≤ 50 * w.supported_by_K_only * sc'.T * sc.G := by
      have := sc'.sc_T_lower_bound
      positivity
    nlinarith
  have hres := cone_decomposition_bound w sc' σ
    (fun i : Unit × (L ≃ₐ[ℚ] L) => (combine_valuations σ (g.interval_indicator_function iA commuting_subalgebra_def) (amf_construction.truncated_function_extension iA) i.2).iterative_join) K₁ K₂
    (fun P E hE => automorphism_cross_term_decomposition.sum_over_automorphisms_decomposition w P sc'.n g σ amf_construction iA commuting_subalgebra_def h_compat htA hAn h_polarization E hE) h_extra_51 sc.chain_edge_lengths_positive scaled_lambda_ge_one
    (by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]) nonvanishing_log_representation bound_on_supported Y h_det_is_unit_3
  rw [hK₁, hK₂] at hres
  exact hres

end additive_combinatorics_sieve.Field.field_galois_approximation.cone_decomposition_bounds
