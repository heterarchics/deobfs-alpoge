module

public import Proofs.zmod_tuple_bijections
public import Proofs.admissibility_rescaling
public import Proofs.scaled_scheme_existence
public import Proofs.modular_decay_bound
public import Proofs.tower_shift_distance_bound
public import Proofs.shifted_convolution_bound
public import Proofs.weighted_integral_cone
public import Proofs.product_metric_decomp
public import Proofs.cone_tendsto_product_dist
public import Proofs.good_regime_eventual_bounds
public import Proofs.independent_family_props
public import Proofs.finset_sum_pair_ops
public import Proofs.entropy_sieve_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.diophantine_approximation_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds


private theorem product_metric_lipschitz_diophantine_approximation_5 {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

private def prod_forall_equiv_forall_prod_diophantine_approximation_5 {σ : Type} {Γ Δ : σ → Type} : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem dist_bound_shifted_modular_sum (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {Q Q₂ : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (Q₂ α)] {s : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.field_sieve_data sc (Q α) (s α)) (J₂ : ∀ α, w.field_sieve_data sc (Q₂ α) (s α))
    (hQ₂ : ∀ α, 4 * (Q α : ℝ) ≤ sc.τ * Q₂ α) (hcard : ∀ α, (Q₂ α : ℝ) ≤ Real.exp sc.T)
    {Γ : Type} [Fintype Γ] {B : product_finite_type → ∀ α, ZMod (Q α)} {X : product_finite_type → Γ} {D : product_finite_type → ∀ α, ZMod (Q₂ α)}
    (hU : uniform_random_variable fun ω => (B ω, X ω, D ω)) (ν : Γ → σ → ℤ) {pairwise_ord_bounded : ℝ} (hR : ∀ x α, |(ν x α : ℝ)| ≤ pairwise_ord_bounded)
    (rational_submodule_ext : ∀ α, pairwise_ord_bounded / Q α ≤ 1 / 8) :
    dist ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun ω α => B ω α + ((ν (X ω) α : ℤ) : ZMod (Q α))) ⊞₂
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D)
      ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y
          (fun ω α => D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))) ⊞₂
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) ≤
      ∑ α, (70 * sc.e + 20 * entropy_growth_bound (2 * (pairwise_ord_bounded / Q α) + 2 * sc.τ) sc.T) := by
  classical
  set A := w.A with hA
  set V : product_finite_type → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (X ω) α : ℤ) : ZMod (Q α)) with h_eval_2
  have h_shifted_pair_indep_3 : uniform_random_variable (shifted_pair B (shifted_pair X D)) := hU
  have proper_analytic_action_16 : uniform_random_variable (shifted_pair V (shifted_pair X D)) := by
    have := uniform_random_variable.add_shift h_shifted_pair_indep_3 (fun p : Γ × (∀ α, ZMod (Q₂ α)) => fun α => ((ν p.1 α : ℤ) : ZMod (Q α)))
    exact this
  obtain ⟨hV, hXD, h_indep_pair_iff⟩ := (indep_pair_iff_probabilistic_independence_bounds_3).1 proper_analytic_action_16
  obtain ⟨hX, hD, h_proper_analytic_5⟩ := (indep_pair_iff_probabilistic_independence_bounds_3).1 hXD
  have h_indep_3 : Indep V D := h_indep_pair_iff.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h; exact h.2)
  have h_third : uniform_random_variable (shifted_pair V D) := (indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨hV, hD, h_indep_3⟩
  have h_reindex : uniform_random_variable fun ω α => (V ω α, D ω α) :=
    independent_family_measure.indep_equiv_map h_third (prod_forall_equiv_forall_prod_diophantine_approximation_5 (Γ := fun α => ZMod (Q α)) (Δ := fun α => ZMod (Q₂ α)))
  obtain ⟨indep_pi_family_8, h_indep_pi_family_2⟩ := (indep_pi_iff (E := fun α ω => (V ω α, D ω α))).1 h_reindex
  have h_weakly_differentiable : ∀ α, uniform_random_variable fun ω => V ω α := fun α => ((indep_pair_iff_probabilistic_independence_bounds_3).1 (indep_pi_family_8 α)).1
  have adjoin_decomp_result : ∀ α, uniform_random_variable fun ω => D ω α := fun α => ((indep_pair_iff_probabilistic_independence_bounds_3).1 (indep_pi_family_8 α)).2.1
  have indep_v_d : ∀ α, Indep (fun ω => V ω α) (fun ω => D ω α) := fun α => ((indep_pair_iff_probabilistic_independence_bounds_3).1 (indep_pi_family_8 α)).2.2
  have indep_v_d : ∀ α, Indep (fun ω => V ω α) (fun ω => D ω α) := fun α => ((indep_pair_iff_probabilistic_independence_bounds_3).1 (indep_pi_family_8 α)).2.2
  have h_mem_ideal_3 : mutually_independent fun α ω => D ω α := ((indep_pi_iff (E := fun α ω => D ω α)).1 hD).2
  have hB : uniform_random_variable B := ((indep_pair_iff_probabilistic_independence_bounds_3).1 h_shifted_pair_indep_3).1
  have nested_projection : ∀ α, uniform_random_variable fun ω => B ω α := fun α => ((indep_pi_iff (E := fun α ω => B ω α)).1 hB).1 α
  have h_indep_shifted_pair_2 : Indep B (shifted_pair X D) := ((indep_pair_iff_probabilistic_independence_bounds_3).1 h_shifted_pair_indep_3).2.2
  set zmod_def : ∀ α, product_finite_type → ZMod (Q₂ α) := fun α ω => D ω α + ((((V ω α).val : ℤ)) : ZMod (Q₂ α)) with h_def_2
  set zmod_map : ∀ α, product_finite_type → ZMod (Q₂ α) := fun α ω => D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))
    with h_with
  have h_dvd_factor : ∀ α, uniform_random_variable (zmod_def α) := by
    intro α
    have hp : uniform_random_variable (shifted_pair (fun ω => D ω α) (fun ω => V ω α)) := (indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨adjoin_decomp_result α, h_weakly_differentiable α, (indep_v_d α).symm⟩
    exact uniform_random_variable.fst_2 (uniform_random_variable.add_shift hp (fun v : ZMod (Q α) => (((v.val : ℤ)) : ZMod (Q₂ α))))
  have shifted_pair_analytic : uniform_random_variable (shifted_pair D (shifted_pair B X)) := by
    exact independent_family_measure.indep_equiv_map h_shifted_pair_indep_3
      (Equiv.mk (fun p => (p.2.2, (p.1, p.2.1))) (fun p => (p.2.1, (p.2.2, p.1))) (fun _ => rfl) (fun _ => rfl) :
        ((∀ α, ZMod (Q α)) × Γ × (∀ α, ZMod (Q₂ α))) ≃ ((∀ α, ZMod (Q₂ α)) × (∀ α, ZMod (Q α)) × Γ))
  have h_proper_analytic_3 : ∀ α, uniform_random_variable (zmod_map α) := by
    have h1 := uniform_random_variable.fst_2 (uniform_random_variable.add_shift shifted_pair_analytic (fun p : (∀ α, ZMod (Q α)) × Γ =>
      fun α => ((((p.1 α).val : ℤ) + ν p.2 α : ℤ) : ZMod (Q₂ α))))
    exact fun α => ((indep_pi_iff (E := fun α ω => zmod_map α ω)).1 h1).1 α
  have hunit : ∀ α, dist ((J₂ α).Y (zmod_def α) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (fun ω => D ω α))
      ((J α).Y (fun ω => V ω α) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (fun ω => D ω α)) ≤ 50 * sc.e := by
    intro α
    have h_ideal_restrict_eq : Indep (fun ω => D ω α) (fun ω => V ω α) := (indep_v_d α).symm
    have w_indep : Indep (fun ω => D ω α) (lift_vec_to_O fun ω => V ω α) :=
      h_ideal_restrict_eq.mono (fun _ _ h => h) (fun ω ω' h => by simp only [lift_vec_to_O, h])
    have quadratic_form_bound_2 : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    refine spectral_character_approximation.jacobian_chart_compatibility_lifting.shifted_convolution_distance_bound_zeta_approximation_and_discrepancy w (J₂ α) (J α) (ceiling_of_N := 1) le_rfl (fun P _ => Nat.coprime_one_left _)
      (adjoin_decomp_result α).1 (by simpa [ZMod.card] using hcard α) (h_weakly_differentiable α) (indep_v_d α)
      (fun d : ZMod (Q₂ α) => ((d.val : ℕ) : ℤ)) (h_dvd_factor α) ?_
    have h_discrepancy_bound := exceptional_set_degree_bound (X := fun ω => D ω α) (V := lift_vec_to_O fun ω => V ω α) (adjoin_decomp_result α) w_indep (m := Q α) (fun ω => by
      have h1 : (((V ω α).val : ℕ) : ℝ) < Q α := by exact_mod_cast ZMod.val_lt (V ω α)
      simp only [lift_vec_to_O]
      rw [abs_of_nonneg (by positivity)]
      push_cast
      exact h1.le)
    have hle : (Q α : ℝ) / Q₂ α ≤ sc.τ / 4 := by
      rw [div_le_div_iff₀ quadratic_form_bound_2 (by norm_num)]
      linarith [hQ₂ α]
    refine le_trans (le_of_eq ?_) (h_discrepancy_bound.trans hle)
    simp [lift_vec_to_O, zmod_def, shift_label]
  have third_component_4 : ∀ α, dist ((J₂ α).Y (zmod_def α)) ((J₂ α).Y (zmod_map α)) ≤
      20 * sc.e + 20 * entropy_growth_bound (2 * (pairwise_ord_bounded / Q α) + 2 * sc.τ) sc.T := by
    intro α
    refine main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_small_disagreement w (J₂ α) (J₂ α) (h_dvd_factor α) (h_proper_analytic_3 α) (by linarith [rational_submodule_ext α]) ?_
    have h_cartan_matrix_nonneg : Indep (fun ω => B ω α) (fun ω => ν (X ω) α) :=
      h_indep_shifted_pair_2.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => by
        simp only [shifted_pair, Prod.mk.injEq] at h; rw [h.1])
    have h_discrepancy_bound := exceptional_set_degree_bound (X := fun ω => B ω α) (V := fun ω => ν (X ω) α) (nested_projection α) h_cartan_matrix_nonneg (m := pairwise_ord_bounded)
      (fun ω => hR (X ω) α)
    refine le_trans ?_ h_discrepancy_bound
    unfold probability_x
    refine measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro kernel_nonzero_2
    apply hω
    have hne' : (((shift_label (fun ω => B ω α) (fun ω => ν (X ω) α) ω).val : ℤ)) = ((B ω α).val : ℤ) + ν (X ω) α := kernel_nonzero_2
    have h_w_prime_times_w : zmod_def α ω = zmod_map α ω := by
      show D ω α + ((((V ω α).val : ℤ)) : ZMod (Q₂ α)) =
        D ω α + ((((B ω α).val : ℤ) + ν (X ω) α : ℤ) : ZMod (Q₂ α))
      rw [← hne']
      rfl
    show (((zmod_def α ω).val : ℤ)) = ((zmod_map α ω).val : ℤ)
    rw [h_w_prime_times_w]
  have h_zero_valued_2 : ∀ α, (J α).Y (fun ω => V ω α) ∈ additive_combinatorics_sieve.zero_valued_set A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨stabilizer_of_coloring.mono ((J α).fix _ (h_weakly_differentiable α)) (fun ω ω' h => congrArg Prod.fst h), (J α).mean _ (h_weakly_differentiable α)⟩
  have zero_valued_membership : ∀ α, (J₂ α).Y (zmod_def α) ∈ additive_combinatorics_sieve.zero_valued_set A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨stabilizer_of_coloring.mono ((J₂ α).fix _ (h_dvd_factor α)) (fun ω ω' h => by
      have h1 : V ω α = V ω' α := congrArg Prod.fst h
      have h2 : D ω α = D ω' α := congrArg Prod.snd h
      simp only [zmod_def, h1, h2]), (J₂ α).mean _ (h_dvd_factor α)⟩
  have h_zero_valued_3 : ∀ α, kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (fun ω => D ω α) ∈ additive_combinatorics_sieve.zero_valued_set A (fun ω => (V ω α, D ω α)) := fun α =>
    ⟨stabilizer_of_coloring.mono (W_Z_satisfies_predicate (adjoin_decomp_result α).1) (fun ω ω' h => congrArg Prod.snd h),
      spectral_character_approximation.matrix_word_data.tow_mean_of_local_zero (w := w) _ (adjoin_decomp_result α).1⟩
  have h_finite_dim : kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D = span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant fun ω => D ω α :=
    (additive_combinatorics_sieve.product_of_local_spaces A h_mem_ideal_3 (fun α => (adjoin_decomp_result α).1)).symm
  have h_valuation_conditions := (additive_combinatorics_sieve.product_dist_and_shift A h_indep_pi_family_2 h_zero_valued_2 h_zero_valued_3).2
  have h_val_cond_l := (additive_combinatorics_sieve.product_dist_and_shift A h_indep_pi_family_2 zero_valued_membership h_zero_valued_3).2
  change dist (span_of_finset_pairwise Finset.univ (fun α => (J α).Y fun ω => V ω α) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D)
    (span_of_finset_pairwise Finset.univ (fun α => (J₂ α).Y (zmod_map α)) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) ≤ _
  have h1 : dist (span_of_finset_pairwise Finset.univ (fun α => (J α).Y fun ω => V ω α) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D)
      (span_of_finset_pairwise Finset.univ (fun α => (J₂ α).Y (zmod_def α)) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) ≤ ∑ α : σ, 50 * sc.e := by
    rw [h_finite_dim, h_valuation_conditions, h_val_cond_l]
    refine (product_metric_lipschitz_diophantine_approximation_5 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [dist_comm]
    exact hunit α
  have h2 : dist (span_of_finset_pairwise Finset.univ (fun α => (J₂ α).Y (zmod_def α)) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D)
      (span_of_finset_pairwise Finset.univ (fun α => (J₂ α).Y (zmod_map α)) ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant D) ≤
      ∑ α, (20 * sc.e + 20 * entropy_growth_bound (2 * (pairwise_ord_bounded / Q α) + 2 * sc.τ) sc.T) := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact (product_metric_lipschitz_diophantine_approximation_5 _ _ _).trans (Finset.sum_le_sum fun α _ => third_component_4 α)
  calc _ ≤ _ := dist_triangle _ _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring


private theorem independent_vanishing_inner_product {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {Γ Δ : Type} {Z : product_finite_type → Γ}
    {Z' : product_finite_type → Δ} (h : Indep Z Z') {N u : W.M.F} (hN : is_nonpositive_on_special_set N) (nf_exists : stabilizer_of_coloring Z N) (hu : stabilizer_of_coloring Z' u) : inner_product_form N u = 0 := by
  have e := convex_finset_sum_and_digit_independence.inner_bary_indep h hN nf_exists (entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds Z') hu
  rwa [op_zero_right, zero_cone_shift_subtraction_properties] at e

private theorem entropy_sum_decomposition (A : matroid_structure_entropy_decomposition_determinant_3) {κ : Type} [Fintype κ] {Γ : κ → Type} {set_mapped_x : ∀ k, product_finite_type → Γ k}
    (hX : mutually_independent set_mapped_x) {x : κ → A.M.F} (hx : ∀ k, x k ∈ additive_combinatorics_sieve.zero_valued_set A (set_mapped_x k)) :
    norm_from_origin (span_of_finset_pairwise Finset.univ x) ^ 2 = ∑ k, norm_from_origin (x k) ^ 2 := by
  have h0 : ∀ k, (0 : A.M.F) ∈ additive_combinatorics_sieve.zero_valued_set A (set_mapped_x k) := fun k => ⟨entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero⟩
  have e := (additive_combinatorics_sieve.product_dist_and_shift A hX hx h0).1
  rw [entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions.sum_zero_is_zero_group_action_rational_approximation (fun _ _ => rfl)] at e
  exact e

private theorem pairing_of_sums_expansion (A : matroid_structure_entropy_decomposition_determinant_3) {κ : Type} [Fintype κ] {Γ : κ → Type} {set_mapped_x : ∀ k, product_finite_type → Γ k}
    (hX : mutually_independent set_mapped_x) {x f : κ → A.M.F} (hx : ∀ k, x k ∈ additive_combinatorics_sieve.zero_valued_set A (set_mapped_x k))
    (hf : ∀ k, f k ∈ additive_combinatorics_sieve.zero_valued_set A (set_mapped_x k)) :
    inner_product_form (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ f) = ∑ k, inner_product_form (x k) (f k) := by
  have hxf : ∀ k, x k ⊞₂ f k ∈ additive_combinatorics_sieve.zero_valued_set A (set_mapped_x k) :=
    fun k => (additive_combinatorics_sieve.admissible_set_property A (set_mapped_x k)).box (x k) (hx k) (f k) (hf k)
  have e1 := norm_sq_expansion (span_of_finset_pairwise Finset.univ x) (span_of_finset_pairwise Finset.univ f)
  rw [(additive_combinatorics_sieve.product_dist_and_shift A hX hx hf).2, entropy_sum_decomposition A hX hxf, entropy_sum_decomposition A hX hx, entropy_sum_decomposition A hX hf] at e1
  have e2 : ∀ k, norm_from_origin (x k ⊞₂ f k) ^ 2 = norm_from_origin (x k) ^ 2 + norm_from_origin (f k) ^ 2 + 2 * inner_product_form (x k) (f k) :=
    fun k => norm_sq_expansion _ _
  simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum] at e1
  linarith

theorem correlation_bound_sum_over_sigma (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {N : ℕ} [NeZero N] (F : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α))) {Γ : Type} [Fintype Γ]
    {B : product_finite_type → ∀ α, ZMod (Q α)} {E : product_finite_type → Γ} {Ξ : product_finite_type → σ → ZMod N} (hU : uniform_random_variable (shifted_pair B (shifted_pair E Ξ)))
    (ν : Γ → σ → ℤ) {o : ℝ}
    (h_morphism_eval_4 : ∀ α (B₀ : product_finite_type → ZMod (Q α)) (X₀ : product_finite_type → ZMod N), uniform_random_variable (shifted_pair B₀ X₀) →
      inner_product_form ((F α).Y (shift_label B₀ (lift_vec_to_O X₀))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) ≤ o) :
    inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x F).Y (fun ω α => B ω α + ((ν (E ω) α + ((Ξ ω α).val : ℤ) : ℤ) : ZMod (Q α))))
      (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ Fintype.card σ * o := by
  classical
  set valuation_maximal_ideal_adjoin : product_finite_type → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (E ω) α : ℤ) : ZMod (Q α)) with h_valuation_adjoin_def
  have h_proper_analytic_24 : uniform_random_variable (shifted_pair valuation_maximal_ideal_adjoin (shifted_pair E Ξ)) :=
    uniform_random_variable.add_shift hU (fun p : Γ × (σ → ZMod N) => fun α => ((ν p.1 α : ℤ) : ZMod (Q α)))
  obtain ⟨hB0, h_indep_bound_7, h_prob_indep_14⟩ := (indep_pair_iff_probabilistic_independence_bounds_3).1 h_proper_analytic_24
  obtain ⟨hE, h_stabilizer_36, h_indep_bounds⟩ := (indep_pair_iff_probabilistic_independence_bounds_3).1 h_indep_bound_7
  obtain ⟨hB, -, hBi⟩ := (indep_pair_iff_probabilistic_independence_bounds_3).1 hU
  have h_sup_le_sup : Indep B E := hBi.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h; exact h.1)
  have indep_valuation : Indep valuation_maximal_ideal_adjoin E := h_prob_indep_14.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h; exact h.1)
  have h_indep_shifted_3 : Indep E (shifted_pair valuation_maximal_ideal_adjoin Ξ) := (Indep.associativity_x h_prob_indep_14 h_indep_bounds).2
  have h_analytic_action_3 : uniform_random_variable (shifted_pair valuation_maximal_ideal_adjoin Ξ) := (indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨hB0, h_stabilizer_36, h_prob_indep_14.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h; exact h.2)⟩
  let e : (∀ α, ZMod (Q α)) × (σ → ZMod N) ≃ ∀ α, ZMod (Q α) × ZMod N :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hZU : uniform_random_variable (fun ω α => ((fun α ω => (valuation_maximal_ideal_adjoin ω α, Ξ ω α)) : ∀ α, product_finite_type → ZMod (Q α) × ZMod N) α ω) :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map h_analytic_action_3 e
  obtain ⟨proper_analytic, h_depends_on_7⟩ := indep_pi_iff.1 hZU
  obtain ⟨indep_pi_witness, h_indep_pi_6⟩ := indep_pi_iff.1 (show uniform_random_variable (fun ω α => ((fun α ω => valuation_maximal_ideal_adjoin ω α) : ∀ α, product_finite_type → ZMod (Q α)) α ω)
    from hB0)
  set V : product_finite_type → ∀ α, ZMod (Q α) := fun ω α => B ω α + ((ν (E ω) α + ((Ξ ω α).val : ℤ) : ℤ) : ZMod (Q α)) with h_eval_2
  set x : σ → w.A.M.F := fun α => (F α).Y (shift_label (fun ω => valuation_maximal_ideal_adjoin ω α) (lift_vec_to_O (fun ω => Ξ ω α))) with h_x_def
  set f : σ → w.A.M.F := fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => valuation_maximal_ideal_adjoin ω α) with hf_def
  have prime_spec : V = fun ω => valuation_maximal_ideal_adjoin ω + (fun α => (((Ξ ω α).val : ℤ) : ZMod (Q α))) := by
    funext ω α
    simp only [h_eval_2, h_valuation_adjoin_def, Pi.add_apply]
    push_cast
    ring
  have hVU : uniform_random_variable V := by
    rw [prime_spec]
    exact uniform_random_variable.fst_2 (uniform_random_variable.add_shift h_analytic_action_3 (fun ξ : σ → ZMod N => fun α => (((ξ α).val : ℤ) : ZMod (Q α))))
  have existence_special_eigenvector : (approximation_data_field_sieve_construction.iInf_mem_x F).Y V = span_of_finset_pairwise Finset.univ x := by
    show approximation_data_field_sieve_construction.max_of_equivariance_maps F V = _
    unfold approximation_data_field_sieve_construction.max_of_equivariance_maps
    refine finset_sum_congr_modular_pair_constructions (fun α _ => ?_)
    simp only [h_x_def]
    congr 1
    funext ω
    simp only [h_eval_2, h_valuation_adjoin_def, shift_label, lift_vec_to_O]
    push_cast
    ring
  have h_approx_cond_14 : ∀ α, uniform_random_variable (shift_label (fun ω => valuation_maximal_ideal_adjoin ω α) (lift_vec_to_O (fun ω => Ξ ω α))) := fun α =>
    uniform_random_variable.fst_2 (uniform_random_variable.add_shift (proper_analytic α) (fun ξ : ZMod N => ((ξ.val : ℤ) : ZMod (Q α))))
  have hx : ∀ α, x α ∈ additive_combinatorics_sieve.zero_valued_set w.A (fun ω => (valuation_maximal_ideal_adjoin ω α, Ξ ω α)) := fun α =>
    ⟨stabilizer_of_coloring.mono ((F α).fix _ (h_approx_cond_14 α)) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      simp only [shift_label, lift_vec_to_O, h.1, h.2]), (F α).mean _ (h_approx_cond_14 α)⟩
  have hf : ∀ α, f α ∈ additive_combinatorics_sieve.zero_valued_set w.A (fun ω => (valuation_maximal_ideal_adjoin ω α, Ξ ω α)) := fun α =>
    ⟨stabilizer_of_coloring.mono (W_Z_satisfies_predicate (indep_pi_witness α).1) (fun ω ω' h => by
      simp only [Prod.mk.injEq] at h
      exact h.1), spectral_character_approximation.matrix_word_data.tow_mean_of_local_zero _ (indep_pi_witness α).1⟩
  have h_frobenius_nonzero : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant valuation_maximal_ideal_adjoin = span_of_finset_pairwise Finset.univ f :=
    (additive_combinatorics_sieve.product_of_local_spaces w.A h_indep_pi_6 (fun α => (indep_pi_witness α).1)).symm
  have stabilizer_fixed_pt_23 : stabilizer_of_coloring (shifted_pair valuation_maximal_ideal_adjoin Ξ) ((approximation_data_field_sieve_construction.iInf_mem_x F).Y V) := stabilizer_of_coloring.mono ((approximation_data_field_sieve_construction.iInf_mem_x F).fix V hVU) (fun ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h
    simp only [prime_spec, h.1, h.2])
  have h1 : inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x F).Y V) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) + inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x F).Y V) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant E) ≤
      inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x F).Y V) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B E)) := by
    rw [(indep_pair_map_add_and_orthogonal h_sup_le_sup).1]
    exact normed_smul_metric_space.additive_pairing _ _ _
  have h2 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B E) = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair valuation_maximal_ideal_adjoin E) := by
    refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [shifted_pair, Prod.mk.injEq] at h ⊢
      refine ⟨?_, h.2⟩
      funext α
      have h' := congrFun h.1 α
      simp only [h_valuation_adjoin_def, h.2] at h'
      exact add_right_cancel h'
    · simp only [shifted_pair, Prod.mk.injEq] at h ⊢
      refine ⟨?_, h.2⟩
      funext α
      simp only [h_valuation_adjoin_def, h.1, h.2]
  have h3 : inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x F).Y V) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair valuation_maximal_ideal_adjoin E)) =
      inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x F).Y V) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant valuation_maximal_ideal_adjoin) := by
    rw [(indep_pair_map_add_and_orthogonal indep_valuation).1, inner_symm_normed_cone_structure, op_commutativity, inner_symm_normed_cone_structure ((approximation_data_field_sieve_construction.iInf_mem_x F).Y V)]
    exact convex_finset_sum_and_digit_independence.inner_bary_indep h_indep_shifted_3 (loc_implies_of_construction hE.1) (W_Z_satisfies_predicate hE.1)
      (stabilizer_of_coloring.mono (W_Z_satisfies_predicate hB0.1) (fun ω ω' h => by simp only [shifted_pair, Prod.mk.injEq] at h; exact h.1)) stabilizer_fixed_pt_23
  have h4 : inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x F).Y V) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant E) = 0 := by
    rw [inner_symm_normed_cone_structure]
    exact independent_vanishing_inner_product h_indep_shifted_3 (loc_implies_of_construction hE.1) (W_Z_satisfies_predicate hE.1) stabilizer_fixed_pt_23
  have h5 : inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x F).Y V) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant valuation_maximal_ideal_adjoin) = ∑ α, inner_product_form (x α) (f α) := by
    rw [existence_special_eigenvector, h_frobenius_nonzero]
    exact pairing_of_sums_expansion w.A h_depends_on_7 hx hf
  have reduction_coordinate_height_dichotomy : ∑ α, inner_product_form (x α) (f α) ≤ ∑ _α : σ, o :=
    Finset.sum_le_sum fun α _ => h_morphism_eval_4 α (fun ω => valuation_maximal_ideal_adjoin ω α) (fun ω => Ξ ω α) (proper_analytic α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at reduction_coordinate_height_dichotomy
  show inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x F).Y V) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ _
  rw [h2, h3, h4] at h1
  linarith

end spectral_character_approximation.diophantine_approximation_2
