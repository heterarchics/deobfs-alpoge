module
public import Proofs.convolution_shift_approx
public import Proofs.box_approximation_distance
public import Proofs.fiber_cardinality_measure
public import Proofs.measure_box_edge_bounds
public import Proofs.admissible_density_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.prime_weighted_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation
open spectral_character_approximation.global_zeta_properties.measure_box_edge_bounds

open Classical in
theorem zero_of_all {ω : prime_weight_structure} {ε : ℝ} (hε : 0 ≤ ε) {R : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, R P) :
    ω.weight_exception_sum_bound ε R := by
  unfold prime_weight_structure.weight_exception_sum_bound
  rw [Finset.filter_false_of_mem (fun P hP => not_not.2 (h P hP)), Finset.sum_empty]
  exact hε

open Classical in
theorem main_approximation_bound_prime_weighted_approximation (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (analytic_tangent_kernel_series : ℝ), 2 ≤ analytic_tangent_kernel_series → h_j_n_bound_condition e N 1 analytic_tangent_kernel_series → ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N), uniform_random_variable (shifted_pair B' Z) → ∀ v : ℤ, (v = 0 ∨ v = 1) →
      sc.ω.weight_exception_sum_bound (sc.T ^ c₁)⁻¹ fun P => ∀ (h_card_bound_8 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), valid_modular_assignment sc.τ E (fun α => lift_vec_to_O fun o => zmod_shift_add (B' o) (Z o) α) →
          ∃ ev : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 ev ∧
            dist (w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v Z) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v B')))
              ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ
                (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) sc.n (truncate_at_j sc.n fun _ => 1) 0 (E (e.up π)) (E (e.lo π))
                  (((v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ⊞₂ ev)) ≤
              √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + (sc.T ^ c₁)⁻¹ := by
  classical
  refine ⟨8 * c₁ + 64, ?_⟩
  intro c hc w sc g parameter_constraints_main hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC analytic_tangent_kernel_series left_kernel_of_one_minus_eps sieve_nonzero_cond Θ hΘ B' Z hU v boolean_component_weight
  apply zero_of_all (inv_nonneg.2 (pow_nonneg (by linarith [sc.sc_T_lower_bound]) _))
  intro P h_weighted_homog_sum h_card_bound_8 _ E hE
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := parameter_constraints_main.2.2.2.1
  have beta_in_t : sc.T ^ c ≤ (g.β * sc.T) ^ c := by
    apply pow_le_pow_left₀ valuation_subring_integral.le
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx) hβ
    nlinarith
  have threshold_x : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine le_trans hC.card_le ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_card_le : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective (fun π => e.up π) (embedding_up_injective e)
  have h_diag : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.scaled_component_has P h_weighted_homog_sum).2
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := hU.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  let Φ : Box Q × Box N ≃ Box Q × Box N :=
    (Equiv.prodComm _ _).trans ((Equiv.prodShear (Equiv.refl (Box N))
      (fun z => Equiv.addRight (fun α => (((z α).val : ℕ) : ZMod (Q α))))).trans (Equiv.prodComm _ _))
  have h_omega_bound_2 : uniform_random_variable (shifted_pair (fun o => zmod_shift_add (B' o) (Z o)) Z) := hU.comp (equiv_is_valid Φ)
  have sep_implies_finite : uniform_random_variable (shifted_pair (zmod_from_box_at_up e v fun o => zmod_shift_add (B' o) (Z o)) (zmod_from_box_at_up e v Z)) := by
    have h2 := h_omega_bound_2.comp (equiv_is_valid ((e.rel_update (q := Q) v).prodCongr (e.rel_update (q := N) v)))
    exact h2.comp (box_pair_surjective e (Q := Q) (N := N))
  have morphism_eq_z : uniform_random_variable (shifted_pair (zmod_from_box_at_up e v Z) (zmod_from_box_at_up e v B')) := by
    have h1 := hU.comp (equiv_is_valid (Equiv.prodComm (Box Q) (Box N)))
    have h2 := h1.comp (equiv_is_valid ((e.rel_update (q := N) v).prodCongr (e.rel_update (q := Q) v)))
    exact h2.comp (box_pair_surjective e (Q := N) (N := Q))
  have beta_ne_zero : 0 < g.β := lt_of_lt_of_le (pow_pos valuation_subring_integral c) hβ
  have j_eq_formula : (0 : ℝ) < (g.β * sc.T) ^ c := pow_pos (mul_pos beta_ne_zero valuation_subring_integral) c
  have h_intro_34 : (Fintype.card Pl : ℝ) ≤ sc.T := h_card_le.trans threshold_x
  have h_continuous_3 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ analytic_approx
  have h_inv_weight_continuous : ((g.β * sc.T) ^ c)⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (by positivity) beta_in_t
  have hLHS : w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v Z) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (zmod_from_box_at_up e v B')) =
      kernel_quotient_path_construction (w.A.res P) (shifted_pair (zmod_from_box_at_up e v Z) (zmod_from_box_at_up e v B')) := by
    rw [← (indep_pair_map_add_and_orthogonal (W := w.A.toadmissible_structure_entropy_decomposition_determinant) morphism_eq_z.indep_2).1, projection_commutes_with_local_section (A := w.A) P morphism_eq_z.1]
  have h_distance_bound_2 : h_j_n_bound_condition e N (|v| * analytic_tangent_kernel_series) 1 := by
    intro π
    have h1 := sieve_nonzero_cond π
    rcases boolean_component_weight with rfl | rfl
    · simp
    · simpa using h1
  have h_z_power_bound : (100 : ℝ) ≤ sc.T ^ (c₁ + 2) := le_trans hT (le_self_pow₀ analytic_approx (by omega))
  have h_iterate_lower_bound : ∀ α, (N α : ℝ) * (sc.T ^ (c₁ + 2)) ^ 8 ≤ Q α := by
    intro α
    have z_sub_x_ne_zero : (sc.T ^ (c₁ + 2)) ^ 8 ≤ sc.T ^ c := by
      rw [← pow_mul]; exact pow_le_pow_right₀ analytic_approx (by omega)
    exact le_trans (mul_le_mul_of_nonneg_left z_sub_x_ne_zero (Nat.cast_nonneg _)) (hC.q_lower_bound α)
  have d1 := spectral_character_approximation.global_zeta_properties.box_approximation_distance.dist_bound_box_approximation (w.A.res P) e v left_kernel_of_one_minus_eps h_z_power_bound h_distance_bound_2 h_iterate_lower_bound B' Z hU
  have h_left_kernel_2 : ∑ π : Pl, ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) / (Q (e.up π) : ℝ) ≤
      Fintype.card Pl * ((g.β * sc.T) ^ c)⁻¹ := by
    calc ∑ π : Pl, ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) / (Q (e.up π) : ℝ) ≤ ∑ h_perm : Pl, ((g.β * sc.T) ^ c)⁻¹ := by
          apply Finset.sum_le_sum
          intro π _
          have h_log_height_nonneg_2 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
          have hq := hC.q_lower_bound_4 (e.up π)
          have hpn : (((P : ℕ) : ℝ)) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_diag _
          rw [div_le_iff₀ h_log_height_nonneg_2, inv_mul_eq_div, le_div_iff₀ j_eq_formula]
          push_cast
          nlinarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have card_times_inv_bound : (Fintype.card Pl : ℝ) * ((g.β * sc.T) ^ c)⁻¹ ≤ 3 * sc.T * (sc.T ^ c)⁻¹ := by
    have h0 : (0 : ℝ) ≤ ((g.β * sc.T) ^ c)⁻¹ := by positivity
    have h1 : (0 : ℝ) ≤ (sc.T ^ c)⁻¹ := by positivity
    nlinarith
  obtain ⟨h_tau_bound_7, hfB⟩ := small_tau_bound hT hc (by positivity) card_times_inv_bound
  have h_log_height_nonneg_2 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have valuation_bound_submodule_2 : ∀ α, (0 : ℝ) < N α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hcard : Real.log (Fintype.card ((∀ π, ZMod (Q (e.up π))) × (∀ π, ZMod (N (e.up π))))) ≤ sc.T ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun π _ => (h_log_height_nonneg_2 _).ne')
      (Finset.prod_ne_zero_iff.2 fun π _ => (valuation_bound_submodule_2 _).ne'),
      Real.log_prod (fun π _ => (h_log_height_nonneg_2 _).ne'), Real.log_prod (fun π _ => (valuation_bound_submodule_2 _).ne')]
    have hb : ∀ π : Pl, Real.log (Q (e.up π)) + Real.log (N (e.up π)) ≤ 2 * (sc.T / 100) := by
      intro π
      have h_val_integrality : (N (e.up π) : ℝ) ≤ Q (e.up π) := by
        have := hC.q_lower_bound (e.up π)
        nlinarith [valuation_bound_submodule_2 (e.up π)]
      have := Real.log_le_log (valuation_bound_submodule_2 _) h_val_integrality
      have := hC.log_q_bound_4 (e.up π)
      linarith
    have hs := Finset.sum_le_sum fun (π : Pl) (_ : π ∈ Finset.univ) => hb π
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    nlinarith
  obtain ⟨k, weakly_in_subalgebra, mul_inv_cancel_2, d2⟩ := spectral_character_approximation.global_zeta_properties.fiber_cardinality_and_measure_bounds.approximation_by_finite_set (w.A.res P) ((P : ℕ) ^ sc.n)
    (zmod_from_box_at_up e v fun o => zmod_shift_add (B' o) (Z o)) (zmod_from_box_at_up e v Z) sep_implies_finite h_left_kernel_2 h_tau_bound_7 hcard
  have h_bound_71 : h_j_n_bound_condition e Q (|v| * (g.β * sc.T) ^ c) 1 := by
    intro π
    have h1 := hC.j_n_bound π
    have hH := hC.H_at_least_one
    have hx : (0 : ℝ) ≤ (g.β * sc.T) ^ c * Q (e.lo π) := mul_nonneg j_eq_formula.le (h_log_height_nonneg_2 _).le
    rcases boolean_component_weight with rfl | rfl
    · simp
    · simp only [abs_one, Int.cast_one, one_mul, mul_one] at h1 ⊢
      nlinarith
  have b_le_approximation : uniform_random_variable (fun o => zmod_shift_add (B' o) (Z o)) := h_omega_bound_2.fst_2
  have hpr := box_approximation_bound e (fun o => zmod_shift_add (B' o) (Z o)) b_le_approximation v j_eq_formula h_bound_71 E hE
  have div_mul_cancel_3 : (Fintype.card Pl : ℝ) * (1 / (g.β * sc.T) ^ c + 2 * sc.τ) ≤ 3 * sc.T * (sc.T ^ c)⁻¹ := by
    have he := parameter_constraints_main.1.1
    have he0 := sc.chain_edge_lengths_positive
    have h_ramification_tower : sc.e / sc.T ≤ 1 := by
      rw [div_le_one valuation_subring_integral]
      have := sc.linear_log_cubic_bound
      have : 1 / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; linarith
      linarith
    have h_scaling : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_ramification_tower (by norm_num)
    have hτ1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le analytic_approx
    have hτ := sc.tau_le_bound_2
    have hinv : 1 / (g.β * sc.T) ^ c ≤ (sc.T ^ c)⁻¹ := by rw [one_div]; exact h_inv_weight_continuous
    have hsum : 1 / (g.β * sc.T) ^ c + 2 * sc.τ ≤ 3 * (sc.T ^ c)⁻¹ := by linarith
    have hpos : 0 ≤ 1 / (g.β * sc.T) ^ c + 2 * sc.τ := by
      have := sc.tau_positive_2
      positivity
    calc (Fintype.card Pl : ℝ) * (1 / (g.β * sc.T) ^ c + 2 * sc.τ) ≤ sc.T * (3 * (sc.T ^ c)⁻¹) :=
          mul_le_mul h_intro_34 hsum hpos valuation_subring_integral.le
      _ = 3 * sc.T * (sc.T ^ c)⁻¹ := by ring
  obtain ⟨tau_bound_exists, hfC⟩ := small_tau_bound hT hc (by have := sc.tau_positive_2; positivity) div_mul_cancel_3
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (Fact.out : (P : ℕ).Prime).pos
  have forall_approx_cond_d : Real.log (Fintype.card (Pl → ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T ^ 2 := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    have nonvanishing_log_representation : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log hP0 h_diag
    have hnl := sc.log_bound_34
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have h_remaining_assumption : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := le_trans (mul_le_mul_of_nonneg_left nonvanishing_log_representation quadratic_form_real_part_nonnegativity) hnl
    have h_root_subfield : 0 ≤ Real.log ((P : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Fact.out : (P : ℕ).Prime).one_lt.le)
    have h_nonneg_product_41 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg quadratic_form_real_part_nonnegativity h_root_subfield
    calc (Fintype.card Pl : ℝ) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) ≤ sc.T * sc.T :=
          mul_le_mul h_intro_34 h_remaining_assumption h_nonneg_product_41 valuation_subring_integral.le
      _ = sc.T ^ 2 := by ring
  have h_loc_bound : Loc (fun o π => (((zmod_from_box_at_up e v (fun o => zmod_shift_add (B' o) (Z o)) o π).val : ℕ) :
      ZMod ((P : ℕ) ^ sc.n))) :=
    hloc (fun p π => (((e.rel_update v (zmod_shift_add p.1 p.2) (e.up π)).val : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
  have h_box_checks : Loc (fun o π => E (e.up π) o + (v : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) o) :=
    hE.1.1.comp (fun set_indicator_representation π => set_indicator_representation (e.up π) + (v : ZMod ((P : ℕ) ^ sc.n)) * set_indicator_representation (e.lo π))
  have d3 := additive_combinatorics_sieve.local_zeta_distance_bound (w.A.res P) h_loc_bound h_box_checks hpr tau_bound_exists forall_approx_cond_d
  have integrality_under_hasse_derivative_property : ((((v : ZMod (P : ℕ))).val : ℕ) : ZMod ((P : ℕ) ^ sc.n)) = (v : ZMod ((P : ℕ) ^ sc.n)) := by
    haveI : Fact (1 < (P : ℕ)) := ⟨(Fact.out : (P : ℕ).Prime).one_lt⟩
    rcases boolean_component_weight with rfl | rfl
    · simp
    · simp [ZMod.val_one]
  refine ⟨kernel_quotient_path_construction (w.core P).W' weakly_in_subalgebra, stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer (W_Z_satisfies_predicate mul_inv_cancel_2) mul_inv_cancel_2, ?_⟩
  rw [hLHS, core_eval_product_edge_linear_identity w P h_card_bound_8 sc.n e E hE.1 (v : ZMod (P : ℕ)) weakly_in_subalgebra mul_inv_cancel_2, integrality_under_hasse_derivative_property]
  refine le_trans (dist_triangle _ (kernel_quotient_path_construction (w.A.res P)
    (shifted_pair (zmod_from_box_at_up e v fun o => zmod_shift_add (B' o) (Z o)) (zmod_from_box_at_up e v Z))) _) ?_
  refine le_trans (add_le_add d1 (le_trans (dist_triangle _ _ _) (add_le_add d2
    (dist_add_right_le_measure_box_edge_bounds (w.A.res P) _ _ _ d3)))) ?_
  have hA : √(Fintype.card σ : ℝ) * (4 * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series)) ≤
      √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) := by
    refine mul_le_mul_of_four_le_theta (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_
    rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α⟩⟩
    · left; simp [Fintype.card_eq_zero]
    · right
      exact log_q_lower_bound_measure_box_edge_bounds hT (by omega) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α)))
        (hC.q_lower_bound α) (hΘ α)
  have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
  have hsq : √(Fintype.card σ : ℝ) ≤ sc.T :=
    (Real.sqrt_le_sqrt (threshold_x.trans h_indep_family_2)).trans_eq (Real.sqrt_sq valuation_subring_integral.le)
  exact nested_sqrt_bound hT (Real.sqrt_nonneg _) hsq hA hfB hfC

end spectral_character_approximation.global_zeta_properties.prime_weighted_approximation
