module

public import Proofs.box_lift_integral_sums
public import Proofs.modular_approximation_bounds
public import Proofs.entropy_density_lifting_bounds
public import Proofs.sparse_sum_distance_bound
public import Proofs.error_bound_adjustment
public import Proofs.rational_approx_sum
public import Proofs.projection_norm_lipschitz
public import Proofs.riemann_sum_norm_bounds
public import Proofs.step_function_integration
public import Proofs.admissible_density_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.outer_measure_and_shift_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.matrix_word_data

private theorem outer_measure_monotone_outer_measure_and_shift_bounds {A B : product_finite_type → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem outer_measure_subadditive_outer_measure_and_shift_bounds (A B : product_finite_type → Prop) : probability_x (fun ω => A ω ∨ B ω) ≤ probability_x A + probability_x B := by
  unfold probability_x
  exact measureReal_union_le _ _

private theorem independent_projection_outer_measure_and_shift_bounds {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : product_finite_type → ∀ α, ZMod (q α)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (α : τ) : uniform_random_variable fun o => Z o α := by
  have hb : uniform_fiber_cardinality (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    surjective_add_hom_is_measurable _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact one_point_weighted_sum_probabilistic_independence_bounds.comp hb

private theorem outer_measure_finite_set_bound {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : gl_index_type.probability_x P ≤ (s.card : ℝ) / n := by
  classical
  unfold gl_index_type.probability_x
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

private theorem decay_bound_inequality {T M : ℝ} (hT : 100 ≤ T) (hM : T ≤ M) :
    sqrt_three_tau_power_plus_tau_h (2 * (3 * (M ^ 4)⁻¹)) T ≤ M⁻¹ / 2 := by
  have omega1_relation : 0 < M := by linarith
  unfold sqrt_three_tau_power_plus_tau_h
  have r : (2 * (3 * (M ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (M ^ 3)⁻¹ := by
    rw [show 2 * (3 * (M ^ 4)⁻¹) = 6 * (M ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((M ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (M ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast M 4, ← Real.rpow_mul omega1_relation.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have eval_rename_sum_inr_eq_aeval_map : 2 * (3 * (M ^ 4)⁻¹) * T ≤ 6 * (M ^ 3)⁻¹ := by
    have h1 : 2 * (3 * (M ^ 4)⁻¹) * T = 6 * (M ^ 3)⁻¹ * (T / M) := by field_simp; ring
    have h2 : T / M ≤ 1 := by rw [div_le_one omega1_relation]; exact hM
    rw [h1]
    have h3 : 0 ≤ 6 * (M ^ 3)⁻¹ := by positivity
    nlinarith
  have bounded_rational_projection_from_linear_map : (M⁻¹ / 2) ^ 2 = (M ^ 3)⁻¹ * (M / 4) := by field_simp; ring
  rw [bounded_rational_projection_from_linear_map]
  have h3 : 0 < (M ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ M / 4 by linarith) h3.le
  nlinarith

private theorem shift_identity_lo {σ : Type} [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Unit Empty σ) {Q : σ → ℕ}
    (u : ℤ) (X : Box Q) : e.rel_update u X (e.lo ()) = X (e.lo ()) := by
  have group_action_jet_smoothness : e.symm (e.lo ()) = Sum.inl ((), 1) := e.symm_apply_apply _
  simp [root_continuity_and_factorization.rel_update, root_continuity_and_factorization.box_shift, group_action_jet_smoothness]

private theorem shift_collision_bound {σ : Type} [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K : ℝ} (hK : 0 < K) (hu : (|u| : ℝ) ≤ H)
    (hQ : H * K * Q (e.lo ()) ≤ Q (e.up ())) {B : product_finite_type → Box Q} (hB : uniform_random_variable B) :
    probability_x (fun o => ((e.rel_update u (B o) (e.up ())).val : ℤ) ≠
      ((B o (e.up ())).val : ℤ) + u * ((B o (e.lo ())).val : ℤ)) ≤ K⁻¹ := by
  classical
  have h_det_is_unit_2 : uniform_random_variable fun o => B o (e.up ()) := independent_projection_outer_measure_and_shift_bounds hB _
  have q_le_u : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : ((u.natAbs : ℕ) : ℝ) ≤ H := by rw [Nat.cast_natAbs]; exact_mod_cast hu
  have hfin : ((u.natAbs * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) ≤ K⁻¹ := by
    push_cast
    have log_bound_8 : (u.natAbs : ℝ) * Q (e.lo ()) * K ≤ Q (e.up ()) := by
      calc (u.natAbs : ℝ) * Q (e.lo ()) * K ≤ H * Q (e.lo ()) * K := by gcongr
        _ = H * K * Q (e.lo ()) := by ring
        _ ≤ Q (e.up ()) := hQ
    rw [div_le_iff₀ q_le_u]
    have := mul_le_mul_of_nonneg_right log_bound_8 (inv_nonneg.mpr hK.le)
    rw [mul_assoc, mul_inv_cancel₀ hK.ne', mul_one] at this
    nlinarith
  rcases le_or_gt 0 u with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have key : ∀ Z : Box Q, ¬ (Q (e.up ()) ≤ (Z (e.up ())).val + m * Q (e.lo ())) →
        ((e.rel_update (m : ℤ) Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by
      intro Z one_point_weighted_sum_probabilistic_independence_bounds
      rw [not_le] at one_point_weighted_sum_probabilistic_independence_bounds
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have h_deriv_on_ratfunc : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up ())).val + m * (Z (e.lo ())).val < Q (e.up ()) := by linarith
      rw [e.box_translation_upper_bound_shift]
      have hc : Z (e.up ()) + ((((m : ℤ) * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val + m * (Z (e.lo ())).val : ℕ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    calc _ ≤ probability_x (fun o => Q (e.up ()) ≤ (B o (e.up ())).val + m * Q (e.lo ())) :=
          outer_measure_monotone_outer_measure_and_shift_bounds (fun o h => by by_contra h'; exact h (key _ h'))
      _ = gl_index_type.probability_x (fun y : ZMod (Q (e.up ())) => Q (e.up ()) ≤ y.val + m * Q (e.lo ())) :=
          independent_family_measure.probability_of_preimage h_det_is_unit_2 (fun y => Q (e.up ()) ≤ y.val + m * Q (e.lo ()))
      _ ≤ ((Finset.Ico (Q (e.up ()) - m * Q (e.lo ())) (Q (e.up ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          outer_measure_finite_set_bound _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ ((Int.natAbs (m : ℤ) * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) := by
          rw [Nat.card_Ico, Int.natAbs_natCast]
          gcongr
          exact tsub_tsub_le
      _ ≤ K⁻¹ := hfin
  · obtain ⟨m, hm'⟩ : ∃ m : ℕ, u = -(m : ℤ) := ⟨u.natAbs, by omega⟩
    have key : ∀ Z : Box Q, ¬ ((Z (e.up ())).val < m * Q (e.lo ())) →
        ((e.rel_update u Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) := by
      intro Z one_point_weighted_sum_probabilistic_independence_bounds
      rw [not_lt] at one_point_weighted_sum_probabilistic_independence_bounds
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have h_deriv_on_ratfunc : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have fr_implies_property : (Z (e.up ())).val < Q (e.up ()) := ZMod.val_lt _
      rw [e.box_translation_upper_bound_shift]
      have hc : Z (e.up ()) + (((u * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      have hlo : (0 : ℤ) ≤ ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) := by
        rw [hm']
        have : ((m * (Z (e.lo ())).val : ℕ) : ℤ) ≤ ((Z (e.up ())).val : ℤ) := by exact_mod_cast h_deriv_on_ratfunc.trans one_point_weighted_sum_probabilistic_independence_bounds
        push_cast at this
        linarith
      have hhi : ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) < (Q (e.up ()) : ℤ) := by
        rw [hm']
        have : (0 : ℤ) ≤ (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by positivity
        have h2 : ((Z (e.up ())).val : ℤ) < (Q (e.up ()) : ℤ) := by exact_mod_cast fr_implies_property
        linarith
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt hlo hhi]
    have h_mu_bound_2 : Int.natAbs u = m := by rw [hm']; simp
    calc _ ≤ probability_x (fun o => (B o (e.up ())).val < m * Q (e.lo ())) :=
          outer_measure_monotone_outer_measure_and_shift_bounds (fun o h => by by_contra h'; exact h (key _ h'))
      _ = gl_index_type.probability_x (fun y : ZMod (Q (e.up ())) => y.val < m * Q (e.lo ())) :=
          independent_family_measure.probability_of_preimage h_det_is_unit_2 (fun y => y.val < m * Q (e.lo ()))
      _ ≤ ((Finset.range (m * Q (e.lo ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          outer_measure_finite_set_bound _ (fun y hy => Finset.mem_range.mpr hy)
      _ ≤ ((Int.natAbs u * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) := by
          rw [Finset.card_range, h_mu_bound_2]
      _ ≤ K⁻¹ := hfin

open Classical in
theorem main_approximation_existence_outer_measure_and_shift_bounds (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} (e : root_continuity_and_factorization Unit Empty σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {u : ℤ} {H : ℝ},
    1 ≤ H → (|u| : ℝ) ≤ H → H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) → sc.e ≤ (sc.T ^ c)⁻¹ →
    ∀ B : product_finite_type → Box Q, uniform_random_variable B →
      (∀ R₁ D₁ : ℝ, 2 * sc.G + 1 ≤ R₁ → 10 ^ 6 * ((c₁ : ℝ) + 3) * sc.G ^ 2 ≤ D₁ →
        w.approximation_sequence ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y B) R₁ D₁ (sc.T ^ c₁)⁻¹) ∧
      sc.ω.weight_exception_sum_bound (sc.T ^ c₁)⁻¹ (fun P =>
        ∀ E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), valid_modular_assignment sc.τ E (fun α => lift_vec_to_O fun o => B o α) →
          dist (w.A.field_map P ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y B))
              (w.parallel_set P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
                E (e.lo ()) ω) ⊞₂ w.parallel_set P sc.n (st (e.lo ())) (E (e.lo ()))) ≤ (sc.T ^ c₁)⁻¹ ∧
            |(w.parallel_set P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
                E (e.lo ()) ω) ⊞₂ w.parallel_set P sc.n (st (e.lo ())) (E (e.lo ()))).step_mean| ≤ (sc.T ^ c₁)⁻¹) := by
  refine ⟨4 * (c₁ + 2), ?_⟩
  intro c hc σ _ _ w sc e Q _ st J u H hH hu sieve_nonzero_cond he B hB
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have subordinate_pair : sc.T ≤ sc.G := sc.t_upper_bound; have he0 := sc.chain_edge_lengths_positive
  set t : ℝ := (sc.T ^ c₁)⁻¹ with ht
  have height_of_finite_family_nonneg : 0 < t := by positivity
  set M : ℝ := sc.T ^ (c₁ + 2) with matrix_def_proof
  have hM1 : sc.T ≤ M := by rw [matrix_def_proof]; exact le_self_pow₀ analytic_approx (by omega)
  have omega1_relation : 0 < M := by linarith
  have h_continuous_3 : M ^ 4 ≤ sc.T ^ c := by
    rw [matrix_def_proof, ← pow_mul]; exact pow_le_pow_right₀ analytic_approx (by omega)
  have h_pow_pos_2 : 0 < sc.T ^ c := by positivity
  have h_orth_nilp : sc.e ≤ (M ^ 4)⁻¹ := he.trans (inv_anti₀ (by positivity) h_continuous_3)
  have h_matroid_closure_3 : (M ^ 4)⁻¹ ≤ M⁻¹ / 100 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have h3 : 100 ≤ M ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) (hT.trans hM1) 3]
    have : M⁻¹ / 100 * M ^ 4 = M ^ 3 / 100 := by field_simp
    rw [this, le_div_iff₀ (by norm_num)]; linarith
  have m_eq_n_mul_two_t : M⁻¹ ≤ t / 10000 := by
    have h2 : M = sc.T ^ c₁ * sc.T ^ 2 := by rw [matrix_def_proof, pow_add]
    have h3 : 10000 ≤ sc.T ^ 2 := by nlinarith
    rw [h2, mul_inv, ht]
    have h4 : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using h3
    nlinarith [(by positivity : 0 ≤ (sc.T ^ c₁)⁻¹)]
  have h_inv_pos_4 : 0 < M⁻¹ := by positivity
  have obtain_result_2 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le analytic_approx
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one valuation_subring_integral]; linarith [sc.linear_log_cubic_bound, (div_le_one valuation_subring_integral).mpr (show (1:ℝ) ≤ sc.T from analytic_approx)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.tau_le_bound_2]
  set upper_unipotent_map : product_finite_type → ZMod (Q (e.up ())) := fun o => e.rel_update u (B o) (e.up ()) with def_product_map
  set doubly_stoch_matrix_field : product_finite_type → ZMod (Q (e.lo ())) := fun o => B o (e.lo ()) with h_def_u_value
  have hSU : uniform_random_variable fun o => e.rel_update u (B o) := matrix_word_data.composition_preserves_property_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality u) _ hB
  have h_det_unit : uniform_random_variable upper_unipotent_map := independent_projection_outer_measure_and_shift_bounds hSU (e.up ())
  have h_aeval_zero_2 : uniform_random_variable doubly_stoch_matrix_field := independent_projection_outer_measure_and_shift_bounds hB (e.lo ())
  have hY : (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y B = (J (e.up ())).Y upper_unipotent_map ⊞₂ (J (e.lo ())).Y doubly_stoch_matrix_field := by
    have h : (fun o => e.rel_update u (B o) (e.lo ())) = doubly_stoch_matrix_field := funext fun o => shift_identity_lo e u (B o)
    rw [← h]
    exact approximation_bounds.binary_tree_evaluation_decomposition e _ _
  obtain ⟨yx, hyx, hdx⟩ := (J (e.up ())).approx upper_unipotent_map h_det_unit
  obtain ⟨indexed_scalar_family, h_eval_pair, hdy⟩ := (J (e.lo ())).approx doubly_stoch_matrix_field h_aeval_zero_2
  set S : ℝ := sc.G * M with h_s_def_2
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := by linarith
  have h_log_height_4 : sc.G ≤ S := by rw [h_s_def_2]; nlinarith
  have h_height_bound_6 : 100 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have h_em_le_one : sc.e * M ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (h_orth_nilp.trans (h_matroid_closure_3.trans (by linarith)) : sc.e ≤ M⁻¹) omega1_relation.le
      rwa [inv_mul_cancel₀ omega1_relation.ne'] at this
    have h1 : S ≤ sc.G / sc.e := by
      rw [le_div_iff₀ he0, h_s_def_2]; nlinarith
    have const_fn_bound : 1 ≤ sc.G / sc.e := h_log_height_4.trans (h1.trans le_rfl) |>.trans' wronskian_valuation_bounds_2
    have h2 : S ^ 10 ≤ (sc.G / sc.e) ^ 10 := pow_le_pow_left₀ hS0.le h1 10
    have h3 : (sc.G / sc.e) ^ 10 ≤ (sc.G / sc.e) ^ 20 := pow_le_pow_right₀ const_fn_bound (by norm_num)
    linarith [sc.scale_bound]
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have hδ : 1 / S ≤ M⁻¹ / 100 := by
    rw [div_le_iff₀ hS0, h_s_def_2]
    have : M⁻¹ * M = 1 := inv_mul_cancel₀ omega1_relation.ne'
    nlinarith
  obtain ⟨z, h_coord_3, hz, h_ae_nonsingular⟩ := rational_approximation_sum_existence w.f_prime_additive sc.ω h_height_bound_6 le_rfl hδ1 h_log_height_4 h_log_height_4 h_log_height_4 h_log_height_4 hΛ hyx h_eval_pair
  have det_nonzero : dist z ((J (e.up ())).Y upper_unipotent_map ⊞₂ (J (e.lo ())).Y doubly_stoch_matrix_field) ≤ sc.e + sc.e + 1 / S := by
    calc dist z ((J (e.up ())).Y upper_unipotent_map ⊞₂ (J (e.lo ())).Y doubly_stoch_matrix_field) ≤
          dist z (yx ⊞₂ indexed_scalar_family) + dist (yx ⊞₂ indexed_scalar_family) ((J (e.up ())).Y upper_unipotent_map ⊞₂ (J (e.lo ())).Y doubly_stoch_matrix_field) := dist_triangle _ _ _
      _ ≤ 1 / S + (dist yx ((J (e.up ())).Y upper_unipotent_map) + dist indexed_scalar_family ((J (e.lo ())).Y doubly_stoch_matrix_field)) :=
          add_le_add hz (op_lipschitz _ _ _ _)
      _ ≤ sc.e + sc.e + 1 / S := by linarith
  refine ⟨fun R₁ D₁ hR₁ obtain_extra_2 => ?_, ?_⟩
  · rw [hY]
    refine ⟨z, h_coord_3.mono ?_ ?_, ?_⟩
    · linarith
    · have h_log_nonneg_57 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h_log_abs_norm : Real.log sc.T ≤ sc.G := (Real.log_le_sub_one_of_pos valuation_subring_integral).trans (by linarith)
      have h_log_le_7 : Real.log S ≤ ((c₁ : ℝ) + 3) * sc.G := by
        rw [h_s_def_2, Real.log_mul (by linarith) omega1_relation.ne', matrix_def_proof, Real.log_pow]
        push_cast
        have h1 : ((c₁ : ℝ) + 2) * Real.log sc.T ≤ ((c₁ : ℝ) + 2) * sc.G :=
          mul_le_mul_of_nonneg_left h_log_abs_norm (by positivity)
        linarith
      have h_last_bound_3 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hc3 : (0 : ℝ) ≤ (c₁ : ℝ) + 3 := by positivity
      have ceiling_quotient_formula : 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S ≤ 10 ^ 4 * (3 * sc.G) * (((c₁ : ℝ) + 3) * sc.G) := by
        apply mul_le_mul _ h_log_le_7 h_last_bound_3 (by positivity)
        linarith
      have degree_formula_local_embedding_approximation : sc.G + sc.G ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 := by
        have h1 : sc.G ≤ sc.G ^ 2 := by nlinarith
        have h2 : 3 * sc.G ^ 2 ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [hc3, (Nat.cast_nonneg c₁ : (0 : ℝ) ≤ c₁)]) (by positivity)
        linarith
      have unit_shift_lemma : 10 ^ 4 * (3 * sc.G) * (((c₁ : ℝ) + 3) * sc.G) = 3 * 10 ^ 4 * (((c₁ : ℝ) + 3) * sc.G ^ 2) := by ring
      have pair_four_eq_neg_2 : 10 ^ 6 * ((c₁ : ℝ) + 3) * sc.G ^ 2 = 10 ^ 6 * (((c₁ : ℝ) + 3) * sc.G ^ 2) := by ring
      have pair_five_eq_inv : 0 ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 := by positivity
      linarith
    · linarith
  ·
    set τ' : ℝ := 3 * (M ^ 4)⁻¹ with def_tau_prime
    have hττ' : sc.τ ≤ τ' := by
      rw [def_tau_prime]
      have : 0 ≤ (M ^ 4)⁻¹ := by positivity
      linarith
    have h_inv_le_one : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hτ2 : 2 * τ' ≤ 1 := by rw [def_tau_prime]; linarith
    have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
    have h_diag : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
      pow_le_pow_left₀ (hP0 P hP).le (sc.scaled_component_has P hP).2 _
    have hq : ∀ (Q : ℕ) [NeZero Q], 10 * sc.Y ^ sc.n ≤ sc.τ * Q →
        ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q ≤ sc.τ := by
      intro Q _ hQ P hP
      rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q))]
      linarith [h_diag P hP, pow_nonneg (hP0 P hP).le sc.n]
    have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
      intro P hP
      have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.scaled_component_has P hP).2
      exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans sc.log_bound_34
    obtain ⟨gl_group_elem, h_support_ne_univ⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.shift_error_bound w (J (e.up ())).toapproximation_structure_field_sieve_construction (J (e.up ())).iterative_join (J (e.up ())).le_one
      hττ' hτ2 (hq _ (J (e.up ())).hat) hh
    obtain ⟨ideal_of_vanishing_below, param_ineq_result⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.shift_error_bound w (J (e.lo ())).toapproximation_structure_field_sieve_construction (J (e.lo ())).iterative_join (J (e.lo ())).le_one
      hττ' hτ2 (hq _ (J (e.lo ())).hat) hh
    have h_nu_in_lattice := gl_group_elem.names upper_unipotent_map h_det_unit
    have log_abs_ideal_bound := ideal_of_vanishing_below.names doubly_stoch_matrix_field h_aeval_zero_2
    rw [h_support_ne_univ] at h_nu_in_lattice
    rw [param_ineq_result] at log_abs_ideal_bound
    have hk := decay_bound_inequality hT hM1
    have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω h_nu_in_lattice log_abs_ideal_bound) h_ae_nonsingular
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω cubic_diophantine_bound_for_helper_fn (by linarith) ?_
    rintro P - ⟨⟨hx, hy⟩, coordinate_satisfies_H, -⟩ E ⟨trunc_error_bound, h_coord_pair⟩
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    set eval_u_factorization : product_finite_type → ZMod ((P : ℕ) ^ sc.n) := fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
      E (e.lo ()) ω with h_eval
    have kernel_nonzero_2 : e.up () ≠ e.lo () := fun h => by simpa using e.injective h
    have h_proper_eval : uniform_random_variable eval_u_factorization := by
      let f : (σ → ZMod ((P : ℕ) ^ sc.n)) →+ ZMod ((P : ℕ) ^ sc.n) :=
        { toFun := fun X => X (e.up ()) + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * X (e.lo ())
          map_zero' := by simp
          map_add' := fun X X' => by simp only [Pi.add_apply]; ring }
      have hf : uniform_fiber_cardinality f := surjective_add_hom_is_measurable f (fun y => ⟨Function.update 0 (e.up ()) y, by simp [f, Function.update_of_ne kernel_nonzero_2.symm]⟩)
      exact trunc_error_bound.comp hf
    have proper_analytic_data : uniform_random_variable (E (e.lo ())) := independent_projection_outer_measure_and_shift_bounds trunc_error_bound (e.lo ())
    have eval_prob_bound : probability_x (fun o => eval_u_factorization o ≠ slice_by_fixed_q _ (lift_vec_to_O upper_unipotent_map) o) ≤ τ' := by
      calc probability_x (fun o => eval_u_factorization o ≠ slice_by_fixed_q _ (lift_vec_to_O upper_unipotent_map) o) ≤
            probability_x (fun o => (E (e.up ()) o ≠ slice_by_fixed_q _ (lift_vec_to_O fun o => B o (e.up ())) o ∨
              E (e.lo ()) o ≠ slice_by_fixed_q _ (lift_vec_to_O fun o => B o (e.lo ())) o) ∨
              ((e.rel_update u (B o) (e.up ())).val : ℤ) ≠
                ((B o (e.up ())).val : ℤ) + u * ((B o (e.lo ())).val : ℤ)) := by
            refine outer_measure_monotone_outer_measure_and_shift_bounds fun o h => ?_
            by_contra hn
            simp only [not_or, not_not] at hn
            obtain ⟨⟨h1, h2⟩, h3⟩ := hn
            apply h
            simp only [h_eval, def_product_map, slice_by_fixed_q, lift_vec_to_O] at h1 h2 ⊢
            rw [h1, h2, h3]
            push_cast
            ring
        _ ≤ (sc.τ + sc.τ) + (sc.T ^ c)⁻¹ :=
            (outer_measure_subadditive_outer_measure_and_shift_bounds _ _).trans (add_le_add ((outer_measure_subadditive_outer_measure_and_shift_bounds _ _).trans (add_le_add (h_coord_pair _) (h_coord_pair _)))
              (shift_collision_bound e h_pow_pos_2 hu sieve_nonzero_cond hB))
        _ ≤ τ' := by
            have : (sc.T ^ c)⁻¹ ≤ (M ^ 4)⁻¹ := inv_anti₀ (by positivity) h_continuous_3
            rw [def_tau_prime]; linarith
    have hxE := hx eval_u_factorization ⟨h_proper_eval, eval_prob_bound⟩
    have primitive_recursive_primitive_recursive_approximation_3 := hy (E (e.lo ())) ⟨proper_analytic_data, (h_coord_pair (e.lo ())).trans hττ'⟩
    have d1 : dist (w.A.field_map P ((J (e.up ())).Y upper_unipotent_map ⊞₂ (J (e.lo ())).Y doubly_stoch_matrix_field)) (w.A.field_map P z) ≤
        sc.e + sc.e + 1 / S := by
      refine (w.dist_nonexpanding_under P _ _).trans ?_
      rw [dist_comm]; exact det_nonzero
    have d3 : dist (w.A.field_map P yx ⊞₂ w.A.field_map P indexed_scalar_family)
        (w.A.field_map P ((J (e.up ())).Y upper_unipotent_map) ⊞₂ w.A.field_map P ((J (e.lo ())).Y doubly_stoch_matrix_field)) ≤ sc.e + sc.e :=
      (op_lipschitz _ _ _ _).trans (add_le_add ((w.dist_nonexpanding_under P _ _).trans hdx) ((w.dist_nonexpanding_under P _ _).trans hdy))
    have linear_combination_bounded_by_exponential : dist (w.A.field_map P ((J (e.up ())).Y upper_unipotent_map) ⊞₂ w.A.field_map P ((J (e.lo ())).Y doubly_stoch_matrix_field))
        (w.parallel_set P sc.n (st (e.up ())) eval_u_factorization ⊞₂ w.parallel_set P sc.n (st (e.lo ())) (E (e.lo ()))) ≤
        (sc.e + 4 * sqrt_three_tau_power_plus_tau_h (2 * τ') sc.T) + (sc.e + 4 * sqrt_three_tau_power_plus_tau_h (2 * τ') sc.T) :=
      (op_lipschitz _ _ _ _).trans (add_le_add hxE primitive_recursive_primitive_recursive_approximation_3)
    have d := dist_triangle4 (w.A.field_map P ((J (e.up ())).Y upper_unipotent_map ⊞₂ (J (e.lo ())).Y doubly_stoch_matrix_field)) (w.A.field_map P z)
      (w.A.field_map P yx ⊞₂ w.A.field_map P indexed_scalar_family) (w.parallel_set P sc.n (st (e.up ())) eval_u_factorization ⊞₂ w.parallel_set P sc.n (st (e.lo ())) (E (e.lo ())))
    have h_dist_triangle := dist_triangle (w.A.field_map P yx ⊞₂ w.A.field_map P indexed_scalar_family)
      (w.A.field_map P ((J (e.up ())).Y upper_unipotent_map) ⊞₂ w.A.field_map P ((J (e.lo ())).Y doubly_stoch_matrix_field))
      (w.parallel_set P sc.n (st (e.up ())) eval_u_factorization ⊞₂ w.parallel_set P sc.n (st (e.lo ())) (E (e.lo ())))
    have h_aeval_ne_zero_6 : sqrt_three_tau_power_plus_tau_h (2 * τ') sc.T ≤ M⁻¹ / 2 := by rw [def_tau_prime]; exact hk
    have hdist : dist (w.A.field_map P ((J (e.up ())).Y upper_unipotent_map ⊞₂ (J (e.lo ())).Y doubly_stoch_matrix_field))
        (w.parallel_set P sc.n (st (e.up ())) eval_u_factorization ⊞₂ w.parallel_set P sc.n (st (e.lo ())) (E (e.lo ()))) ≤ t := by
      linarith
    rw [hY]
    refine ⟨hdist, ?_⟩
    have sub_unit_val_eq_one : top_val ((w.A.res P).M.Sub Unit) = 1 := entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function.sub_unit_trivial (w.A.res P)
    have hm := entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.abs_val_le_dist sub_unit_val_eq_one (w.A.field_map P ((J (e.up ())).Y upper_unipotent_map ⊞₂ (J (e.lo ())).Y doubly_stoch_matrix_field))
      (w.parallel_set P sc.n (st (e.up ())) eval_u_factorization ⊞₂ w.parallel_set P sc.n (st (e.lo ())) (E (e.lo ())))
    rw [(restriction_preserves_invariants P _).1, entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (J (e.up ())).mean upper_unipotent_map h_det_unit, (J (e.lo ())).mean doubly_stoch_matrix_field h_aeval_zero_2, add_zero,
      zero_sub, abs_neg] at hm
    exact hm.trans hdist

end spectral_character_approximation.global_zeta_properties.outer_measure_and_shift_bounds
