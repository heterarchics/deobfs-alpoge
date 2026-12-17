module
public import Proofs.multidim_sieve_data
public import Proofs.convolution_distance
public import Proofs.weighted_integral_cone
public import Proofs.product_metric_decomp
public import Proofs.cone_tendsto_product_dist
public import Proofs.row_update_equidistribution
public import Proofs.conditional_expectation
public import Proofs.box_collision_error_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.pairwise_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

private theorem pairwise_swap_decomposition {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : product_finite_type → ∀ α, Γ α} {X : product_finite_type → ∀ α, Δ α} (h : uniform_random_variable (shifted_pair A X)) :
    (∀ α, uniform_random_variable fun o => (A o α, X o α)) ∧ mutually_independent fun α o => (A o α, X o α) := by
  have hu : uniform_random_variable (fun o (α : σ) => (A o α, X o α)) :=
    uniform_random_variable.comp h (f := fun p α => (p.1 α, p.2 α))
      (equiv_is_valid
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  exact indep_pi_iff.1 hu

theorem main_approximation_bound_pairwise_approximation (hS : uniform_nonempty_property) (c₂ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (sc₂ : sieve_parameter_context) (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)] (J₂ : ∀ α, w.field_sieve_data sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω → sc₂.n = sc.n → sc₂.lo = sc.lo → sc₂.Y = sc.Y → sc.T ≤ sc₂.T → sc.e ≤ sc₂.e →
      sc₂.G = sc.G → sc₂.τ = sc.τ → ∀ c' : ℕ, c₀ ≤ c' → main_hypothesis_bundle_main_sieve_estimate c' sc₂ g →
      (∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α) → (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) →
      h_j_n_bound_condition e Q₂ (H * (g.β * sc.T) ^ c) 1 →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N) (D : product_finite_type → Box Q₂), uniform_random_variable (fun o => (B' o, Z o, D o)) →
      dist ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂
          kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D)
        ((lift_zmod_to_box e (fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y
            (fun o => zmod_shift_add (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) ⊞₂
          kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) ≤ (sc.T ^ c₂)⁻¹ := by
  classical
  refine ⟨8 * c₂ + 40, ?_⟩
  intro c hc w sc g hR h_aeval_in_p Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton J u hu sc₂ Q₂ _ J₂ hω hn hlo hY hT he
    hG₂ hτ c' hc' hR₂ hQ₂ h_log_split sieve_nonzero_cond B' Z D hU
  have h_sc_lower_bound : 100 ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  set t : ℝ := (sc.T ^ c)⁻¹ with ht
  have height_of_finite_family_nonneg : 0 ≤ t := by positivity
  have h_weight_bound_12 : 1 ≤ sc.T ^ c := one_le_pow₀ analytic_approx
  have height_eq_one_when_in_ring : t ≤ 1 := inv_le_one_of_one_le₀ h_weight_bound_12
  obtain ⟨hB', h_z_eq_eval, prob_ind_bound⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := B') (E' := fun o => (Z o, D o))).1 hU
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, hD, h_prob_indep_bound_3⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := Z) (E' := D)).1 h_z_eq_eval
  have hind : Indep (shifted_pair B' Z) D := (Indep.associativity_x prob_ind_bound h_prob_indep_bound_3).1
  have h_omega_bound_2 : uniform_random_variable (shifted_pair B' Z) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hB', one_point_weighted_sum_probabilistic_independence_bounds,
    prob_ind_bound.mono (fun _ _ h => h) (fun o o' h => congrArg Prod.fst h)⟩
  set X₁ : product_finite_type → Box Q := fun o => e.rel_update u (zmod_shift_add (B' o) (Z o)) with hX₁
  set D' : product_finite_type → Box Q₂ := fun o => e.rel_update u (D o) with hD'
  set X₂ : product_finite_type → Box Q₂ := fun o => e.rel_update u (zmod_shift_add (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o))
    with hX₂
  have proper_analytic_data_14 : uniform_random_variable X₁ := uniform_random_variable.comp (uniform_random_variable.comp h_omega_bound_2 box_pair_to_product_map) (e.box_translation_preserves_uniform_fiber_cardinality u)
  have h_orthogonality_6 : uniform_random_variable D' := uniform_random_variable.comp hD (e.box_translation_preserves_uniform_fiber_cardinality u)
  have measurable_shifted_pair_5 : measurable_wrt X₁ (shifted_pair B' Z) := fun o o' h => by
    have h1 : B' o = B' o' := congrArg Prod.fst h
    have h2 : Z o = Z o' := congrArg Prod.snd h
    show e.rel_update u (zmod_shift_add (B' o) (Z o)) = e.rel_update u (zmod_shift_add (B' o') (Z o'))
    rw [h1, h2]
  have h_finite_dimensional : measurable_wrt D' D := fun o o' h => by
    show e.rel_update u (D o) = e.rel_update u (D o')
    rw [h]
  have h_finite_dim : measurable_wrt D D' := fun o o' h => (e.rel_update u).injective h
  have h_indep_15 : Indep X₁ D' := hind.mono measurable_shifted_pair_5 h_finite_dimensional
  have hDX : uniform_random_variable (shifted_pair D' X₁) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_orthogonality_6, proper_analytic_data_14, h_indep_15.symm⟩
  obtain ⟨hcu, hci⟩ := pairwise_swap_decomposition hDX
  have h_indep_pi_family_6 := (indep_pi_iff (E := fun α o => D' o α)).1 h_orthogonality_6
  have h_indep_pi_family := (indep_pi_iff (E := fun α o => X₁ o α)).1 proper_analytic_data_14
  have surjective_map : uniform_random_variable (shifted_pair D (shifted_pair B' Z)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hD, h_omega_bound_2, hind.symm⟩
  have h_proper_action_13 : uniform_random_variable (shifted_pair (fun o => D o + fun β => ((B' o β).val : ZMod (Q₂ β))) Z) := by
    obtain ⟨h_support_condition, -, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1
      (uniform_random_variable.add_shift surjective_map (fun p : Box Q × Box N => fun β => ((p.1 β).val : ZMod (Q₂ β))))
    exact indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_support_condition, one_point_weighted_sum_probabilistic_independence_bounds, hi.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)⟩
  have h_proper_action_24 : uniform_random_variable X₂ := uniform_random_variable.comp (uniform_random_variable.comp h_proper_action_13 box_pair_to_product_map) (e.box_translation_preserves_uniform_fiber_cardinality u)
  have indep_pi_family_7 := (indep_pi_iff (E := fun α o => X₂ o α)).1 h_proper_action_24
  have hT₂ : sc.T ≤ sc₂.T := hT
  have h_optimal_center_2 : 100 ≤ min (2 * sc.T) sc₂.T := le_min (by linarith) (by linarith)
  have h_min_le_right : min (2 * sc.T) sc₂.T ≤ sc₂.T := min_le_right _ _
  let sc₃ : sieve_parameter_context :=
    { ω := sc₂.ω, n := sc₂.n, T := min (2 * sc.T) sc₂.T, e := sc₂.e, τ := sc₂.τ, G := sc₂.G, lo := sc₂.lo,
      Y := sc₂.Y, scaled_component_has := sc₂.scaled_component_has, n_at_least_one := sc₂.n_at_least_one,
      log_bound_34 := le_min (by rw [hn, hY]; linarith [sc.log_bound_34]) sc₂.log_bound_34,
      sc_T_lower_bound := h_optimal_center_2, t_upper_bound := h_min_le_right.trans sc₂.t_upper_bound, chain_edge_lengths_positive := sc₂.chain_edge_lengths_positive,
      linear_log_cubic_bound := sc₂.linear_log_cubic_bound.trans (one_div_le_one_div_of_le (by linarith) h_min_le_right),
      tau_positive_2 := sc₂.tau_positive_2,
      tau_le_bound_2 := sc₂.tau_le_bound_2.trans (pow_le_pow_left₀ (div_nonneg sc₂.chain_edge_lengths_positive.le (by linarith))
        (div_le_div_of_nonneg_left sc₂.chain_edge_lengths_positive.le (by linarith) h_min_le_right) 4),
      scale_bound := sc₂.scale_bound }
  let h_approximation_conditions_3 : ∀ α, w.field_sieve_data sc₃ (Q₂ α) (st α) := fun α =>
    { toapproximation_structure_field_sieve_construction := (J₂ α).toapproximation_structure_field_sieve_construction, iterative_join := (J₂ α).iterative_join, le_one := (J₂ α).le_one, supp := (J₂ α).supp,
      hat := (J₂ α).hat, log_q_le_t := le_min (h_log_split α) (J₂ α).log_q_le_t }
  have cube_leq_square : sc₃.τ = sc.τ := hτ
  have h_loc_component : sc.τ ≤ t := by
    have h1 : sc.e ≤ t := hR.1.1
    have he1 : sc.e ≤ 1 := sc.linear_log_cubic_bound.trans (by rw [div_le_one valuation_subring_integral]; linarith)
    have h2 : sc.e / sc.T ≤ sc.e := div_le_self sc.chain_edge_lengths_positive.le analytic_approx
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) (h2.trans he1) (by norm_num)
    linarith [sc.tau_le_bound_2]
  have hres : ∀ α, ∃ J' : w.field_sieve_data sc₃ (Q α) (st α), J'.Y = (J α).Y := fun α =>
    additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w (J α) hω hn hlo hY (le_min (by linarith) hT₂) he (le_of_eq hG₂.symm) (le_of_eq hτ)
      (by show 10 * sc₂.Y ^ sc₂.n ≤ sc₂.τ * Q α; rw [hY, hn, hτ]; exact (J α).hat)
  choose linear_combination_problem_instance_parameters half_sq_le_cube using hres
  set W : ∀ α, product_finite_type → ZMod (Q₂ α) := fun α => shift_label (fun o => D' o α) (lift_vec_to_O fun o => X₁ o α) with hW
  have h_unique_2 : ∀ α, uniform_random_variable (W α) := fun α => by
    have hi : Indep (fun o => D' o α) (lift_vec_to_O fun o => X₁ o α) :=
      ((indep_pair_iff_probabilistic_independence_bounds_3 (E := fun o => D' o α) (E' := fun o => X₁ o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [lift_vec_to_O, h])
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.independent_shift_preserves_property (h_indep_pi_family_6.1 α) hi
  have hA : ∀ α, dist ((h_approximation_conditions_3 α).Y (W α) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => D' o α))
      ((linear_combination_problem_instance_parameters α).Y (fun o => X₁ o α) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => D' o α)) ≤
      50 * sc₃.e + 4 * entropy_growth_bound (t + sc₃.τ) sc₃.T := fun α => by
    have hXD : Indep (fun o => X₁ o α) (fun o => D' o α) :=
      ((indep_pair_iff_probabilistic_independence_bounds_3 (E := fun o => D' o α) (E' := fun o => X₁ o α)).1 (hcu α)).2.2.symm
    have hDiv : Indep (fun o => D' o α) (lift_vec_to_O fun o => X₁ o α) :=
      hXD.symm.mono (fun o o' h => h) (fun o o' h => by simp only [lift_vec_to_O, h])
    have h_log_height_nonneg_2 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have h_q2_pos : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    have hcard : (Fintype.card (ZMod (Q₂ α)) : ℝ) ≤ Real.exp sc₃.T := by
      rw [ZMod.card]
      calc (Q₂ α : ℝ) = Real.exp (Real.log (Q₂ α)) := (Real.exp_log h_q2_pos).symm
        _ ≤ Real.exp sc₃.T := Real.exp_le_exp.2 ((h_approximation_conditions_3 α).log_q_le_t)
    have h_tau0_nonneg : t + sc₃.τ ≤ 1 / 2 := by
      have : t ≤ 1 / 100 := by
        rw [ht]; exact (inv_anti₀ (by norm_num) (le_trans h_sc_lower_bound (le_self_pow₀ analytic_approx (by omega)))).trans
          (by norm_num)
      rw [cube_leq_square]; linarith
    refine spectral_character_approximation.zmod_equidistribution_main.convolution_distance.convolution_distance_bound w (h_approximation_conditions_3 α) (linear_combination_problem_instance_parameters α) (c := fun o => D' o α)
      (h_indep_pi_family_6.1 α).1 hcard (h_indep_pi_family.1 α) hXD (fun d => ((d.val : ℕ) : ℤ)) (h_unique_2 α) h_tau0_nonneg ?_
    have h_discrepancy_bound := exceptional_set_degree_bound (X := fun o => D' o α) (V := lift_vec_to_O fun o => X₁ o α) (h_indep_pi_family_6.1 α) hDiv (m := Q α)
      (fun o => by
        have h1 : ((X₁ o α).val : ℝ) < Q α := by exact_mod_cast ZMod.val_lt (X₁ o α)
        simp only [lift_vec_to_O]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
    have hle : (Q α : ℝ) / Q₂ α ≤ t := by
      rw [div_le_iff₀ h_q2_pos, ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hQ₂ α
    exact h_discrepancy_bound.trans hle
  have one_le_exp_beta : 1 ≤ g.β := h_weight_bound_12.trans hR.2.2.2.1
  have hN' : ∀ α, (N α : ℝ) ≤ t * Q α := fun α => by
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact h_set_eq_singleton.q_lower_bound α
  have hQ' : ∀ α, (Q α : ℝ) ≤ t * Q₂ α := fun α => by
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hQ₂ α
  have h_min_gap : ∀ π, |(u : ℝ)| * Q (e.lo π) ≤ t * Q (e.up π) := fun π => by
    have h1 := h_set_eq_singleton.j_n_bound π
    have beta_in_t : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
      pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta) c
    have hQl : (0 : ℝ) ≤ Q (e.lo π) := Nat.cast_nonneg _
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h_alg_indep_apply : 0 ≤ H := by linarith [h_set_eq_singleton.H_at_least_one]
    calc |(u : ℝ)| * Q (e.lo π) * sc.T ^ c ≤ H * Q (e.lo π) * (g.β * sc.T) ^ c :=
          mul_le_mul (mul_le_mul_of_nonneg_right hu hQl) beta_in_t (by positivity) (mul_nonneg h_alg_indep_apply hQl)
      _ = H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) := by ring
      _ ≤ Q (e.up π) := h1
  have h_inv_bound_6 : 4 * t ≤ 1 / 4 := by
    have : t ≤ 1 / 100 := by
      rw [ht]; exact (inv_anti₀ (by norm_num) (le_trans h_sc_lower_bound (le_self_pow₀ analytic_approx (by omega)))).trans
        (by norm_num)
    linarith
  have hB : ∀ α, dist ((h_approximation_conditions_3 α).Y (W α)) ((h_approximation_conditions_3 α).Y (fun o => X₂ o α)) ≤
      20 * sc₃.e + 20 * entropy_growth_bound (2 * (4 * t) + 2 * sc₃.τ) sc₃.T := fun α =>
    additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_small_disagreement w (h_approximation_conditions_3 α) (h_approximation_conditions_3 α) (h_unique_2 α) (indep_pi_family_7.1 α) h_inv_bound_6
      (spectral_character_approximation.zmod_cardinality_bounds.box_collision_bound e u height_of_finite_family_nonneg hN' hQ' h_min_gap hU α)
  have hF : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D = span_of_finset_pairwise Finset.univ fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => D' o α := by
    rw [additive_combinatorics_sieve.row_update_energy_increment.equidistribution_implies_equal_expectation h_finite_dim h_finite_dimensional]
    exact (product_of_local_spaces w.A h_indep_pi_family_6.2 fun α => (h_indep_pi_family_6.1 α).1).symm
  set x : σ → w.A.M.F := fun α => (J α).Y fun o => X₁ o α with hx
  set y : σ → w.A.M.F := fun α => (J₂ α).Y (W α) with hy
  set z : σ → w.A.M.F := fun α => (J₂ α).Y fun o => X₂ o α with hz
  set f : σ → w.A.M.F := fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => D' o α with hf
  have hgoal : dist ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D)
      ((lift_zmod_to_box e (fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y
          (fun o => zmod_shift_add (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) ⊞₂
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) =
      dist (span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ f) (span_of_finset_pairwise Finset.univ z ⊞₂ span_of_finset_pairwise Finset.univ f) := by
    rw [hF]; rfl
  rw [hgoal]
  set set_mapped_x : ∀ α, product_finite_type → ZMod (Q₂ α) × ZMod (Q α) := fun α o => (D' o α, X₁ o α) with four_k_eq
  have hmem : ∀ α, x α ∈ zero_valued_set w.A (set_mapped_x α) ∧ y α ∈ zero_valued_set w.A (set_mapped_x α) ∧
      f α ∈ zero_valued_set w.A (set_mapped_x α) := by
    intro α
    refine ⟨⟨((J α).fix _ (h_indep_pi_family.1 α)).mono fun o o' h => congrArg Prod.snd h, (J α).mean _ (h_indep_pi_family.1 α)⟩,
      ⟨((J₂ α).fix _ (h_unique_2 α)).mono fun o o' h => ?_, (J₂ α).mean _ (h_unique_2 α)⟩,
      ⟨(W_Z_satisfies_predicate (h_indep_pi_family_6.1 α).1).mono fun o o' h => congrArg Prod.fst h, ?_⟩⟩
    · have h1 : D' o α = D' o' α := congrArg Prod.fst h
      have h2 : X₁ o α = X₁ o' α := congrArg Prod.snd h
      simp only [hW, shift_label, lift_vec_to_O, h1, h2]
    · simpa using approximation_data_field_sieve_construction.mean_zero_smul_tower (w := w) (1 : ℝ≥0) _ (h_indep_pi_family_6.1 α)
  have hxf : ∀ α, x α ⊞₂ f α ∈ zero_valued_set w.A (set_mapped_x α) := fun α =>
    ⟨entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.indep_add_mem (hmem α).1.1 (hmem α).2.2.1, by
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hyf : ∀ α, y α ⊞₂ f α ∈ zero_valued_set w.A (set_mapped_x α) := fun α =>
    ⟨entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.indep_add_mem (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  have hxy := (product_dist_and_shift w.A hci hxf hyf).1
  rw [← (product_dist_and_shift w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    ← (product_dist_and_shift w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2] at hxy
  set M : ℝ := (Fintype.card σ : ℝ) with hM
  set b₁ : ℝ := 50 * sc₃.e + 4 * entropy_growth_bound (t + sc₃.τ) sc₃.T with hb₁
  set b₂ : ℝ := 20 * sc₃.e + 20 * entropy_growth_bound (2 * (4 * t) + 2 * sc₃.τ) sc₃.T with hb₂
  have h_b1_nonneg : 0 ≤ b₁ := by
    have := sc₂.chain_edge_lengths_positive
    have : 0 ≤ entropy_growth_bound (t + sc₃.τ) sc₃.T := Real.sqrt_nonneg _
    show 0 ≤ 50 * sc₂.e + 4 * entropy_growth_bound (t + sc₃.τ) sc₃.T
    positivity
  have moller_column_decomposition : dist (span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ f) (span_of_finset_pairwise Finset.univ y ⊞₂ span_of_finset_pairwise Finset.univ f) ≤
      √M * b₁ := by
    have hsq : dist (span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ f) (span_of_finset_pairwise Finset.univ y ⊞₂ span_of_finset_pairwise Finset.univ f) ^ 2 ≤
        (√M * b₁) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hxy]
      calc ∑ α, dist (x α ⊞₂ f α) (y α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, b₁ ^ 2 :=
            Finset.sum_le_sum fun α _ => by
              refine pow_le_pow_left₀ dist_nonneg ?_ 2
              have h := hA α
              rw [half_sq_le_cube α] at h
              rw [dist_comm]
              exact h
        _ = M * b₁ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have modular_difference_expression_derivative : dist (span_of_finset_pairwise Finset.univ y ⊞₂ span_of_finset_pairwise Finset.univ f) (span_of_finset_pairwise Finset.univ z ⊞₂ span_of_finset_pairwise Finset.univ f) ≤
      M * b₂ := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_weighted_avg_le_sum_dist _ _ _).trans ?_
    calc ∑ α, dist (y α) (z α) ≤ ∑ _α : σ, b₂ := Finset.sum_le_sum fun α _ => hB α
      _ = M * b₂ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_le_submodule : M ≤ sc.T := by
    have h1 := h_set_eq_singleton.card_le
    have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    rw [Real.rpow_one] at h2
    exact h1.trans h2
  have he₂ : sc₂.e ≤ (sc.T ^ c')⁻¹ :=
    hR₂.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ valuation_subring_integral.le hT₂ c'))
  have hnum := spectral_character_approximation.zmod_cardinality_bounds.sqrt_M_error_term_bound (T := sc.T) (T₃ := sc₃.T) (M := M) (e₂ := sc₂.e) (τ := sc.τ) c c₂ c' hc hc' h_sc_lower_bound
    (by show (0 : ℝ) ≤ min (2 * sc.T) sc₂.T; linarith) (min_le_left _ _) h_le_submodule
    sc₂.chain_edge_lengths_positive.le he₂ sc.tau_positive_2.le h_loc_component
  have hb : √M * b₁ + M * b₂ = √M * (50 * sc₂.e + 4 * entropy_growth_bound ((sc.T ^ c)⁻¹ + sc.τ) sc₃.T) +
      M * (20 * sc₂.e + 20 * entropy_growth_bound (2 * (4 * (sc.T ^ c)⁻¹) + 2 * sc.τ) sc₃.T) := by
    rw [hb₁, hb₂, cube_leq_square]
  calc dist (span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ f) (span_of_finset_pairwise Finset.univ z ⊞₂ span_of_finset_pairwise Finset.univ f)
      ≤ dist (span_of_finset_pairwise Finset.univ x ⊞₂ span_of_finset_pairwise Finset.univ f) (span_of_finset_pairwise Finset.univ y ⊞₂ span_of_finset_pairwise Finset.univ f) +
        dist (span_of_finset_pairwise Finset.univ y ⊞₂ span_of_finset_pairwise Finset.univ f) (span_of_finset_pairwise Finset.univ z ⊞₂ span_of_finset_pairwise Finset.univ f) :=
        dist_triangle _ _ _
    _ ≤ √M * b₁ + M * b₂ := add_le_add moller_column_decomposition modular_difference_expression_derivative
    _ ≤ (sc.T ^ c₂)⁻¹ := by rw [hb]; exact hnum

end spectral_character_approximation.global_zeta_properties.pairwise_approximation
