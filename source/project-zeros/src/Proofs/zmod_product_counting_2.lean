module

public import Proofs.lwe_rounding_error
public import Proofs.empty_placeholder
public import Proofs.shear_matrix_equidistribution
public import Proofs.free_lattice_independence
public import Proofs.independence_measure_action
public import Proofs.measurable_independence_transfer
public import Proofs.equidistribution_height_bound
public import Proofs.zmod_equidistribution
public import Proofs.distance_weight_triangle_bounds
public import Proofs.entropy_distance_bounds
public import Proofs.weighted_integral_cone
public import Proofs.equidistribution_density
public import Proofs.sieve_weighted_measure
public import Proofs.transport_shift_bounds
public import Proofs.zmod_lift_independence
public import Proofs.error_amplification_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.crt_surjectivity_counting_bounds.sub_4

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve)

private theorem distance_bound_under_agreement {sc : sieve_parameter_context} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc q a) (J' : w.field_sieve_data sc q' a) {Δ : Type} [Fintype Δ] {c : product_finite_type → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : product_finite_type → ZMod q'} (hX' : uniform_random_variable X')
    (deriv_cont_on : Indep X' c) (κ : Δ → ℤ) {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) {τ₀ : ℝ} (h_tau0_nonneg : τ₀ + sc.τ ≤ 1 / 2)
    (hpr : probability_x (fun o => lift_vec_to_O X o ≠ κ (c o) + lift_vec_to_O X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c) (J'.Y X' ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c) ≤
      50 * sc.e + 4 * entropy_growth_bound (τ₀ + sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.tau_positive_2
  have h_res_eq_zero : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_ae_nonsingular : sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
      dist (w.A.field_map P (J.Y X) ⊞₂ w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c))
        (w.A.field_map P (J'.Y X') ⊞₂ w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c)) ≤ 2 * sc.e + 4 * entropy_growth_bound (τ₀ + sc.τ) sc.T := by
    have n₁ : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
    have n₂ : sc.ω.weight_exception_sum_bound sc.e _ := J'.names X' hX'
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω n₁ n₂)
      (by linarith [le_trans sc.linear_log_cubic_bound (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_remaining_assumption : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_diag) (Nat.cast_nonneg _)).trans sc.log_bound_34
    obtain ⟨E', proper_analytic_data_20, h_w_surj, h_k_exists_2, -⟩ := field_reduction_single hX' deriv_cont_on (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have h_ratio_bound_2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_res_eq_zero]
      push_cast
      have h_find_spec : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
      linarith only [h_find_spec, J'.hat]
    obtain ⟨E, h_e_def_3⟩ : ∃ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have h_approx_cond_14 := Indep.rel_update proper_analytic_data_20 h_w_surj (fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
    have trunc_error_bound : uniform_random_variable E := by rw [h_e_def_3]; exact h_approx_cond_14.1
    have span_eps_eq_span_h : exceptional_set_density_prop (sc.τ / 10) E (fun o => κ (c o) + lift_vec_to_O X' o) := by
      refine ⟨trunc_error_bound, ?_⟩
      refine le_trans (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.entropy_monotone_in_event (A := fun ω => E ω ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (fun o => κ (c o) + lift_vec_to_O X' o) ω)
        (B := fun ω => E' ω ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O X') ω) fun ω hA hB => hA ?_) (by linarith)
      simp only [slice_by_fixed_q] at hB ⊢
      rw [h_e_def_3]
      beta_reduce
      rw [hB]
      push_cast
      ring
    obtain ⟨E₀, h_disjoint_surj_4⟩ := J.extension_existence_modulus w hX P hP
    have det_w_nonzero : exceptional_set_density_prop (sc.τ / 10 + τ₀) E₀ (fun o => κ (c o) + lift_vec_to_O X' o) := exceptional_set_density_prop.parameter_addition h_disjoint_surj_4 hpr
    have kernel_nonzero_2 : probability_x (fun ω => E₀ ω ≠ E ω) ≤ τ₀ + sc.τ := (exceptional_set_density_prop.disagreement_bound_field_sieve_construction det_w_nonzero span_eps_eq_span_h).trans (by linarith)
    have hcf := w.dist_bound_nearby_mod_p P J.iterative_join J.le_one (exceptional_set_density_prop.unit_interval_measure h_disjoint_surj_4) trunc_error_bound kernel_nonzero_2 h_tau0_nonneg h_remaining_assumption
    have exceptional_set_density : exceptional_set_density_prop sc.τ E' (lift_vec_to_O X') := ⟨proper_analytic_data_20, by linarith⟩
    have d₁ := h₁ E₀ (exceptional_set_density_prop.mono h_disjoint_surj_4 (by linarith))
    have d₂ := h₂ E' exceptional_set_density
    have hcone : w.parallel_set P sc.n a E ⊞₂ kernel_quotient_path_construction (w.A.res P) c = w.parallel_set P sc.n a E' ⊞₂ kernel_quotient_path_construction (w.A.res P) c := by
      simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, h7, ↓reduceDIte]
      rw [← (w.core P).localized_construction hc, ← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds]
      congr 1
      have hs := additive_combinatorics_sieve.Cone.cone_independent_shift_invariance (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.iterative_join
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) proper_analytic_data_20 h_w_surj
      simp only [one_smul] at hs
      rw [h_e_def_3]
      exact hs
    rw [projection_commutes_with_local_section P hc]
    calc dist (w.A.field_map P (J.Y X) ⊞₂ kernel_quotient_path_construction (w.A.res P) c) (w.A.field_map P (J'.Y X') ⊞₂ kernel_quotient_path_construction (w.A.res P) c)
        ≤ dist (w.A.field_map P (J.Y X) ⊞₂ kernel_quotient_path_construction (w.A.res P) c) (w.parallel_set P sc.n a E₀ ⊞₂ kernel_quotient_path_construction (w.A.res P) c) +
          dist (w.parallel_set P sc.n a E₀ ⊞₂ kernel_quotient_path_construction (w.A.res P) c) (w.parallel_set P sc.n a E ⊞₂ kernel_quotient_path_construction (w.A.res P) c) +
          dist (w.parallel_set P sc.n a E ⊞₂ kernel_quotient_path_construction (w.A.res P) c) (w.A.field_map P (J'.Y X') ⊞₂ kernel_quotient_path_construction (w.A.res P) c) :=
          dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * entropy_growth_bound (τ₀ + sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · refine le_trans (op_lipschitz _ _ _ _) ?_
            rw [dist_self]; exact add_le_add d₁ le_rfl
          · refine le_trans (op_lipschitz _ _ _ _) ?_
            rw [dist_self]; exact add_le_add hcf le_rfl
          · rw [hcone]
            refine le_trans (op_lipschitz _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * entropy_growth_bound (τ₀ + sc.τ) sc.T := by ring
  have hH : H c ≤ sc.G := by
    have h1 := entropy_upper_bound_log_card hc
    have h2 : Real.log (Fintype.card Δ) ≤ sc.T := by
      rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith [sc.sc_T_lower_bound]
      · calc Real.log (Fintype.card Δ) ≤ Real.log (Real.exp sc.T) :=
              Real.log_le_log (by exact_mod_cast h0) hcard
          _ = sc.T := Real.log_exp _
    linarith [sc.t_upper_bound]
  have hG : 100 ≤ sc.G := le_trans sc.sc_T_lower_bound sc.t_upper_bound
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 := le_trans sc.linear_log_cubic_bound (by rw [div_le_one (by linarith [sc.sc_T_lower_bound])]; linarith [sc.sc_T_lower_bound])
  have hF0 : (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c).step_mean = 0 := (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have growth_lower_bound : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := local_field_predicate_bound w hc hsq he he1 (by rw [growth_lower_bound]; exact hH)
  rw [growth_lower_bound] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.approx_homomorphism_lipschitz_transfer sc (J.approx X hX) (J'.approx X' hX') hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_ae_nonsingular
  linarith


end spectral_character_approximation.crt_surjectivity_counting_bounds.sub_4

namespace spectral_character_approximation.crt_surjectivity_counting_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem foldr_sum_distance_bound_zmod_product_counting_bound {A : matroid_structure_entropy_decomposition_determinant_3} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

private theorem finset_sum_distance_bound_zmod_product_counting_bound {A : matroid_structure_entropy_decomposition_determinant_3} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  exact foldr_sum_distance_bound_zmod_product_counting_bound _ _ _

theorem product_map_surjective_zmod_product_counting_bound {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] :
    uniform_fiber_cardinality (fun z : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) => zmod_shift_add z.1 z.2) := by
  intro c
  have e : {z : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) // zmod_shift_add z.1 z.2 = c} ≃ (∀ α, ZMod (Q α)) :=
    { toFun := fun z => z.1.2
      invFun := fun b => ⟨(fun α => c α - ((b α).val : ZMod (Q₀ α)), b), by
        funext α; simp [zmod_shift_add]⟩
      left_inv := by
        rintro ⟨⟨W, b⟩, h⟩
        subst h
        ext α <;> simp [zmod_shift_add]
      right_inv := fun b => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private theorem zmod_product_map_surjective (M m : ℕ) [NeZero M] [NeZero m] :
    uniform_fiber_cardinality (fun z : ZMod M × ZMod m => z.1 + ((z.2.val : ℕ) : ZMod M)) := by
  intro c
  have e : {z : ZMod M × ZMod m // z.1 + ((z.2.val : ℕ) : ZMod M) = c} ≃ ZMod m :=
    { toFun := fun z => z.1.2
      invFun := fun d => ⟨(c - ((d.val : ℕ) : ZMod M), d), by simp⟩
      left_inv := by
        rintro ⟨⟨x, d⟩, h⟩
        subst h
        simp
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private def pi_zmod_prod_equiv (Q₀ Q : σ → ℕ) : (∀ α, ZMod (Q₀ α) × ZMod (Q α)) ≃ (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) where
  toFun f := (fun α => (f α).1, fun α => (f α).2)
  invFun p := fun α => (p.1 α, p.2 α)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem val_lower_bound_measure {M m : ℕ} [NeZero M] (hmM : m ≤ M) {W : product_finite_type → ZMod M} (hW : uniform_random_variable W) :
    probability_x (fun o => M - m ≤ (W o).val) ≤ (m : ℝ) / M := by
  classical
  have h := entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties.membership_density_bound hW (Finset.univ.filter fun c : ZMod M => M - m ≤ c.val)
  have hc : (Finset.univ.filter fun c : ZMod M => M - m ≤ c.val).card ≤ m := by
    have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun c : ZMod M => M - m ≤ c.val)
      (t := Finset.Ico (M - m) M) ZMod.val (fun c hc => by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact ⟨hc, ZMod.val_lt c⟩) (ZMod.val_injective M).injOn
    simpa [Nat.card_Ico, Nat.sub_sub_self hmM] using this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.card] at h
  refine h.trans ?_
  gcongr

theorem main_counting_bound_zmod_product_counting_bound (_hT : sieve_condition sc) (h_card_bound_7 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q₀ Q : σ → ℕ}
    [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (h_log_bound : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.field_sieve_data sc (Q₀ α) (a α))
    (J : ∀ α, w.field_sieve_data sc (Q α) (a α)) :
    corner_distance_structure (perturbed_element_construction 1 Prod.fst (preimage_2 _ (product_map_surjective_zmod_product_counting_bound (Q₀ := Q₀) (Q := Q)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
      (perturbed_element_construction 1 Prod.fst (preimage_2 Prod.snd prod_snd_is_valid (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
      (Fintype.card σ * (50 * sc.e + 4 * entropy_growth_bound (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T)) := by
  intro Z one_point_weighted_sum_probabilistic_independence_bounds
  have one : ∀ x : w.A.M.F, (1 : ℝ≥0) • x = x := fun x => by simp
  have h_indep_family_2 : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have cumulative_implication : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hU : uniform_random_variable fun ω α => ((Z ω).1 α, (Z ω).2 α) :=
    uniform_random_variable.comp one_point_weighted_sum_probabilistic_independence_bounds (probabilistic_independence_bounds.equiv_is_valid (pi_zmod_prod_equiv Q₀ Q).symm)
  obtain ⟨hV1, h_field_cond_2⟩ := indep_pi_iff.1 hU
  have h_unique_2 : ∀ α, uniform_random_variable fun ω => (Z ω).1 α := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (hV1 α)).1
  have hbu : ∀ α, uniform_random_variable fun ω => (Z ω).2 α := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (hV1 α)).2.1
  have h_bound_103 : ∀ α, Indep (fun ω => (Z ω).1 α) (fun ω => (Z ω).2 α) := fun α => (indep_pair_iff_probabilistic_independence_bounds_3.1 (hV1 α)).2.2
  have h_det_unit : ∀ α, uniform_random_variable fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)) := fun α =>
    uniform_random_variable.comp (hV1 α) (zmod_product_map_surjective (Q₀ α) (Q α))
  have h_transpose_mul_inv : ∀ α, Q α ≤ Q₀ α := fun α => by
    have h1 : (Q α : ℝ) ≤ Q α * sc.T ^ 4 := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith))
    exact_mod_cast h1.trans (hQ α)
  have bound_holds : ∀ α, dist ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) ⊞₂
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (Z ω).1 α))
      ((J α).Y (fun ω => (Z ω).2 α) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (Z ω).1 α)) ≤
      50 * sc.e + 4 * entropy_growth_bound (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := fun α => by
    have hcard : (Fintype.card (ZMod (Q₀ α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]
      have h_log_height_nonneg_2 : (0 : ℝ) < Q₀ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      rw [← Real.exp_log h_log_height_nonneg_2]
      refine Real.exp_le_exp.2 ((h_log_bound α).trans ?_)
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _
    have h_tau0_nonneg : 2 * (sc.T ^ 4)⁻¹ + sc.τ ≤ 1 / 2 := by
      have he := sc.chain_edge_lengths_positive
      have he1 := sc.epsilon_le_one_over_hundred
      have hτ := sc.tau_le_bound_2
      have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h2 : (sc.e / sc.T) ^ 4 ≤ 1 / 100 := by
        have h3 : sc.e / sc.T ≤ 1 / 100 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        calc (sc.e / sc.T) ^ 4 ≤ (sc.e / sc.T) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) h1 (by norm_num)
          _ ≤ 1 / 100 := by rw [pow_one]; exact h3
      have h4 : (sc.T ^ 4)⁻¹ ≤ 1 / 100 := by
        rw [inv_le_comm₀ cumulative_implication (by norm_num)]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_indep_family_2 4]
      linarith
    have hpr : probability_x (fun o => lift_vec_to_O (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) o ≠
        (fun c : ZMod (Q₀ α) => (c.val : ℤ)) ((Z o).1 α) + lift_vec_to_O (fun ω => (Z ω).2 α) o) ≤ 2 * (sc.T ^ 4)⁻¹ := by
      refine (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.entropy_monotone_in_event (B := fun o => Q₀ α - Q α ≤ ((Z o).1 α).val) fun o h => ?_).trans
        ((val_lower_bound_measure (h_transpose_mul_inv α) (h_unique_2 α)).trans ?_)
      · by_contra hlt
        push Not at hlt
        apply h
        have hb : (((Z o).2 α).val : ℕ) < Q α := ZMod.val_lt _
        have hb' : ((((((Z o).2 α).val : ℕ) : ZMod (Q₀ α))).val) = ((Z o).2 α).val :=
          ZMod.val_cast_of_lt (lt_of_lt_of_le hb (h_transpose_mul_inv α))
        simp only [lift_vec_to_O]
        rw [ZMod.val_add_of_lt (by rw [hb']; omega), hb']
        push_cast
        ring
      · have h_log_height_nonneg_2 : (0 : ℝ) < Q₀ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        rw [div_le_iff₀ h_log_height_nonneg_2]
        have h5 : (Q α : ℝ) ≤ (sc.T ^ 4)⁻¹   * Q₀ α := by
          rw [inv_mul_eq_div, le_div_iff₀    cumulative_implication]; exact hQ α
        nlinarith [inv_nonneg.2 cumulative_implication.le]
    exact sub_4.distance_bound_under_agreement w (J₀ α) (J α) (h_unique_2 α).1 hcard (hbu α) (h_bound_103 α).symm
      (fun c : ZMod (Q₀ α) => (c.val : ℤ)) (h_det_unit α) h_tau0_nonneg hpr
  have h_weight_bounded_3 : mutually_independent fun α ω => (Z ω).1 α := injective_map_composition h_field_cond_2 fun α => Prod.fst
  have h_remaining_6 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (Z ω).1) =
      span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (Z ω).1 α) := by
    have h := injective_family_expansion w.A.toadmissible_structure_entropy_decomposition_determinant ⟨(2 : ℚ), by norm_num, by norm_num⟩ h_weight_bounded_3 (fun α => (h_unique_2 α).1)
      (e := id) Function.injective_id
    refine h.trans ?_
    unfold additive_combinatorics_sieve.matrix_patch
    refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hF : ∀ α, (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (Z ω).1 α)).step_mean = 0 ∧
      stabilizer_of_coloring (fun ω => ((Z ω).1 α, (Z ω).2 α)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (Z ω).1 α)) := fun α =>
    ⟨localized_coboundary_vanishes _ (h_unique_2 α).1, (W_Z_satisfies_predicate (h_unique_2 α).1).mono fun ω ω' h => congrArg Prod.fst h⟩
  have hJ₀ : ∀ α, ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))).step_mean = 0 ∧
      stabilizer_of_coloring (fun ω => ((Z ω).1 α, (Z ω).2 α))
        ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))) := fun α =>
    ⟨(J₀ α).toapproximation_structure_field_sieve_construction.mean _ (h_det_unit α), ((J₀ α).toapproximation_structure_field_sieve_construction.fix _ (h_det_unit α)).mono fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2]⟩
  have left_kernel_of_one_minus_eps : ∀ α, ((J α).Y (fun ω => (Z ω).2 α)).step_mean = 0 ∧
      stabilizer_of_coloring (fun ω => ((Z ω).1 α, (Z ω).2 α)) ((J α).Y (fun ω => (Z ω).2 α)) := fun α =>
    ⟨(J α).toapproximation_structure_field_sieve_construction.mean _ (hbu α), ((J α).toapproximation_structure_field_sieve_construction.fix _ (hbu α)).mono fun ω ω' h => congrArg Prod.snd h⟩
  have poly_f := block_2 h_field_cond_2 hJ₀ hF
  have r1 := block_2 h_field_cond_2 left_kernel_of_one_minus_eps hF
  change dist (span_of_finset_pairwise Finset.univ (fun α => (J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α)))) ⊞₂
      (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (Z ω).1))
    (span_of_finset_pairwise Finset.univ (fun α => (J α).Y (fun ω => (Z ω).2 α)) ⊞₂
      (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (Z ω).1)) ≤ _
  rw [one, h_remaining_6, poly_f.1, r1.1]
  refine (finset_sum_distance_bound_zmod_product_counting_bound _ _ _).trans ?_
  calc ∑ α ∈ Finset.univ, dist ((J₀ α).Y (fun ω => (Z ω).1 α + ((((Z ω).2 α).val : ℕ) : ZMod (Q₀ α))) ⊞₂
          kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (Z ω).1 α))
        ((J α).Y (fun ω => (Z ω).2 α) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (Z ω).1 α))
      ≤ ∑ _α : σ, (50 * sc.e + 4 * entropy_growth_bound (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) :=
        Finset.sum_le_sum fun α _ => bound_holds α
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end spectral_character_approximation.crt_surjectivity_counting_bounds
