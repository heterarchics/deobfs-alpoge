module
public import Proofs.diophantine_approximation_majorant
public import Proofs.probabilistic_independence_4
public import Proofs.interval_indicator_bounds
public import Proofs.measure_scaling_bounds
public import Proofs.linear_combination_nonvanishing

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem dense_convolution_decomposition {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (D : dense_data_structure W) (hp : 7 ≤ p)
    {η l : ℝ} (h_cc_nonzero : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l) (h_ball_bound_2 : probabilistic_independence_bounds.holds_for_small_eta η l ⊆ Set.Ico 1 (p : ℝ))
    {U : ℝ → ℝ≥0} (hU : measurable_bdd_above_on_Ico p U) (extension_defect : ∀ μ, U μ ≤ 1) (h_u_first : ∀ μ ∈ probabilistic_independence_bounds.holds_for_small_eta η l, U μ = 1) :
    ∃ weight_fn_2 γ₂ : ℝ → ℝ≥0, Measurable weight_fn_2 ∧ Measurable γ₂ ∧ (∀ μ, (weight_fn_2 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧ (∀ μ ∈ Set.Ico 1 (p : ℝ), weight_fn_2 μ - probabilistic_independence_bounds.scaled_length η l = probabilistic_independence_bounds.min_gap_nnreal η l μ) ∧
      ∀ e₁ e₂ : saturation_set → ZMod p, proper_analytic_action_data (pair_height_add e₁ e₂) →
        one_point_weighted_sum_probabilistic_independence_bounds p (fun i => ((degree_triple i : ℕ) : ℤ)) (fun v => D.convolution_decomposition_under_partition (l.toNNReal • U) fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod p) * e₂ ω) 6 =
          D.convolution_decomposition_under_partition weight_fn_2 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ D.convolution_decomposition_under_partition γ₂ (fun ω => e₁ ω + 2 * e₂ ω) := by
  classical
  have prob_indep_lo_eq : probabilistic_independence_bounds.lo η l = l * (1 - η / 4) := rfl
  have h_embedding_eq_4 : probabilistic_independence_bounds.hi_expand η l = l * (1 + η / 2) := rfl
  have h_bound_66 : probabilistic_independence_bounds.lo η l < probabilistic_independence_bounds.hi_expand η l := by rw [prob_indep_lo_eq, h_embedding_eq_4]; nlinarith
  have h_lo_le_one : 1 ≤ probabilistic_independence_bounds.lo η l := by
    by_contra h
    push_neg at h
    have hx : (probabilistic_independence_bounds.lo η l + min 1 (probabilistic_independence_bounds.hi_expand η l)) / 2 ∈ probabilistic_independence_bounds.holds_for_small_eta η l := by
      constructor
      · have := lt_min h h_bound_66; linarith
      · have := min_le_right 1 (probabilistic_independence_bounds.hi_expand η l); have := lt_min h h_bound_66; linarith
    have := (h_ball_bound_2 hx).1
    have := min_le_left 1 (probabilistic_independence_bounds.hi_expand η l)
    have := lt_min h h_bound_66
    linarith
  have h_embedding_le : probabilistic_independence_bounds.hi_expand η l ≤ p := by
    by_contra h
    push_neg at h
    have hx : (max (p : ℝ) (probabilistic_independence_bounds.lo η l) + probabilistic_independence_bounds.hi_expand η l) / 2 ∈ probabilistic_independence_bounds.holds_for_small_eta η l := by
      constructor
      · have := max_lt h h_bound_66; have := le_max_right (p : ℝ) (probabilistic_independence_bounds.lo η l); linarith
      · have := max_lt h h_bound_66; linarith
    have := (h_ball_bound_2 hx).2
    have := le_max_left (p : ℝ) (probabilistic_independence_bounds.lo η l)
    have := max_lt h h_bound_66
    linarith
  set N : Finset (OnePoint (ZMod p)) := small_primes_finset p with hN
  set e6_weight_finset : OnePoint (ZMod p) := ((6 : ZMod p) : OnePoint (ZMod p)) with h_dual_pair_2
  set t2 : OnePoint (ZMod p) := ((2 : ZMod p) : OnePoint (ZMod p)) with height_of_pair_u_one
  set γ : ℝ → ℝ≥0 := l.toNNReal • U with h_gcd_def
  have hγ : measurable_bdd_above_on_Ico p γ := hU.smul _
  have hcard : N.card = 3 := lipschitz_homomorphism_fiber_function.special_set_card_three_modular_pair_constructions_3 hp
  set a : ℝ → ℝ≥0 := lipschitz_homomorphism_fiber_function.hom (lipschitz_homomorphism_fiber_function.lift_to_extended_index N) γ with a_norm_sq
  set b : OnePoint (ZMod p) → ℝ → ℝ≥0 := fun t => lipschitz_homomorphism_fiber_function.hom (lipschitz_homomorphism_fiber_function.val_power_bound N e6_weight_finset t) γ with b_def_2
  have ha : measurable_bdd_above_on_Ico p a := (lipschitz_homomorphism_fiber_function.half_deficit_satisfies_property N).hom_preserves_property_hom_lipschitz_continuity_properties_3 hγ
  have hb : ∀ t, measurable_bdd_above_on_Ico p (b t) := fun t => (lipschitz_homomorphism_fiber_function.satisfies_property_lipschitz_homomorphism_fiber_function N e6_weight_finset t).hom_preserves_property_hom_lipschitz_continuity_properties_3 hγ
  have gamma_locally_integrable : ∀ μ, (γ μ : ℝ) ≤ l := by
    intro μ
    have h1 : (U μ : ℝ) ≤ 1 := by exact_mod_cast extension_defect μ
    have h0 : (0 : ℝ) ≤ U μ := (U μ).2
    simp only [h_gcd_def, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    nlinarith
  have hsum : ∀ μ, 0 < μ → ∀ t, ((a + b t) μ : ℝ) =
      μ * ((3 * ((γ μ / μ.toNNReal : ℝ≥0) : ℝ) - limit_delta_constant_weight N (γ μ / μ.toNNReal)) / 2) +
        μ * (lipschitz_homomorphism_fiber_function.val_power_bound N e6_weight_finset t (γ μ / μ.toNNReal) : ℝ) := by
    intro μ hμ t
    simp only [Pi.add_apply, NNReal.coe_add, a_norm_sq, b_def_2, lipschitz_homomorphism_fiber_function.hom_coe_real hμ.le,
      lipschitz_homomorphism_fiber_function.half_deficit_coeq, hcard]
    push_cast
    ring
  have dist_bound_2 : ∀ t ω, (lipschitz_homomorphism_fiber_function.val_power_bound N e6_weight_finset t ω : ℝ) ≤ limit_delta_constant_weight N ω := by
    intro t ω
    unfold lipschitz_homomorphism_fiber_function.val_power_bound
    split_ifs <;> simp
  have add_order_bound : ∀ ω : ℝ≥0, (limit_delta_constant_weight N ω : ℝ) ≤ 3 * ω := by
    intro ω
    have := lipschitz_homomorphism_fiber_function.le_card_mul N ω
    rw [hcard] at this
    exact_mod_cast this
  have h_gamma_identity : ∀ μ, 0 < μ → μ * ((γ μ / μ.toNNReal : ℝ≥0) : ℝ) = γ μ := by
    intro μ hμ
    rw [lipschitz_homomorphism_fiber_function.nnreal_div_coe hμ.le]
    field_simp
  have hbound : ∀ t μ, ((a + b t) μ : ℝ) ≤ 3 * l := by
    intro t μ
    rcases le_or_gt μ 0 with hμ | hμ
    · have : μ.toNNReal = 0 := Real.toNNReal_of_nonpos hμ
      simp [a_norm_sq, b_def_2, lipschitz_homomorphism_fiber_function.hom, this]
      nlinarith
    · rw [hsum μ hμ t]
      have h1 := dist_bound_2 t (γ μ / μ.toNNReal)
      have h2 := add_order_bound (γ μ / μ.toNNReal)
      have h3 := h_gamma_identity μ hμ
      have h4 := gamma_locally_integrable μ
      have m1 := mul_le_mul_of_nonneg_left h1 hμ.le
      have double_poly_map := mul_le_mul_of_nonneg_left h2 hμ.le
      nlinarith
  refine ⟨a + b e6_weight_finset, a + b t2, (ha.add (hb e6_weight_finset)).1, (ha.add (hb t2)).1, fun μ => hbound e6_weight_finset μ,
    fun μ => hbound t2 μ, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨hμ1, hμp⟩ := hμ
    have hμ0 : 0 < μ := by linarith
    have boolean_component_weight := hsum μ hμ0 e6_weight_finset
    have elim_mem_z_a := h_gamma_identity μ hμ0
    set ω : ℝ≥0 := γ μ / μ.toNNReal with hω
    have hθ : (probabilistic_independence_bounds.scaled_length η l : ℝ) = l * (2 - η / 2) := Real.coe_toNNReal _ (by nlinarith)
    by_cases hw : μ ∈ probabilistic_independence_bounds.holds_for_small_eta η l
    · have mul_u_le_mul_mu : U μ = 1 := h_u_first μ hw
      have h_card_sum_le_g : (γ μ : ℝ) = l := by simp [h_gcd_def, mul_u_le_mul_mu, Real.coe_toNNReal _ hl.le]
      have h_extend_not_mem : μ * (ω : ℝ) = l := by rw [elim_mem_z_a, h_card_sum_le_g]
      obtain ⟨hW, h_z_eval⟩ := measure_equality_mu_in_set hp h_cc_nonzero hη hl hw h_extend_not_mem
      rw [← hN] at hW h_z_eval
      have sieve_nonzero_cond : (lipschitz_homomorphism_fiber_function.val_power_bound N e6_weight_finset e6_weight_finset ω : ℝ) = limit_delta_constant_weight N ω := by
        unfold lipschitz_homomorphism_fiber_function.val_power_bound; rw [if_pos (h_z_eval e6_weight_finset)]
      have complex_sign_to_zmod2 : ((a + b e6_weight_finset) μ : ℝ) = min (3 * l - μ) (2 * μ) := by
        rw [boolean_component_weight, sieve_nonzero_cond, ← hW]; ring
      obtain ⟨h1, h2⟩ := hw
      rw [prob_indep_lo_eq] at h1
      rw [h_embedding_eq_4] at h2
      have m1 := mul_le_mul_of_nonneg_left hη hl.le
      have independent_on_Z : probabilistic_independence_bounds.scaled_length η l ≤ (a + b e6_weight_finset) μ := by
        rw [← NNReal.coe_le_coe, hθ, complex_sign_to_zmod2]; apply le_min <;> nlinarith
      apply NNReal.eq
      rw [NNReal.coe_sub independent_on_Z, hθ, complex_sign_to_zmod2]
      unfold probabilistic_independence_bounds.min_gap_nnreal
      rw [Real.coe_toNNReal _ (by rw [prob_indep_lo_eq, h_embedding_eq_4]; apply le_min <;> nlinarith), prob_indep_lo_eq, h_embedding_eq_4,
        ← min_sub_sub_right]
      congr 1 <;> ring
    · have hψ : probabilistic_independence_bounds.min_gap_nnreal η l μ = 0 := by
        unfold probabilistic_independence_bounds.min_gap_nnreal
        apply Real.toNNReal_of_nonpos
        simp only [probabilistic_independence_bounds.holds_for_small_eta, Set.mem_Ioo, not_and_or, not_lt] at hw
        rcases hw with h | h
        · exact (min_le_right _ _).trans (by linarith)
        · exact (min_le_left _ _).trans (by linarith)
      rw [hψ]
      apply tsub_eq_zero_of_le
      rw [← NNReal.coe_le_coe, hθ, boolean_component_weight]
      have hle := measure_inequality_mu_not_in_set hp h_cc_nonzero hη hl h_lo_le_one h_embedding_le hμ1 hμp hw (ω := ω) (by rw [elim_mem_z_a]; exact gamma_locally_integrable μ)
      rw [← hN] at hle
      have h1 := dist_bound_2 e6_weight_finset ω
      have m1 := mul_le_mul_of_nonneg_left h1 hμ0.le
      nlinarith
  · have almost_every : ∀ i, lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations (D.B (Function.Embedding.refl ℕ)) γ (canonical_submodule_pair.negated_fin_embedding p ((degree_triple i : ℕ) : ℤ)) =
        D.convolution_decomposition_under_partition γ fun ω => submodule_finite_support_basis p 0 ω + ((degree_triple i : ℕ) : ZMod p) * submodule_finite_support_basis p 1 ω := by
      intro i
      have := dense_subspace_counting_identity D hγ ((degree_triple i : ℕ) : ZMod p)
      simp only [canonical_submodule_pair.negated_fin_embedding, Int.cast_natCast]
      exact this
    have h0 : ∀ u, u ≠ e6_weight_finset → u ≠ t2 → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0 := by
      intro u hu1 hu2 μ _
      simp only [b_def_2, lipschitz_homomorphism_fiber_function.hom]
      rw [(lipschitz_homomorphism_fiber_function.weight_sum_and_vanishing hp _).2 u hu1 hu2, mul_zero]
    have hypothesis_name : one_point_weighted_sum_probabilistic_independence_bounds p (fun i => ((degree_triple i : ℕ) : ℤ))
        (fun v => D.convolution_decomposition_under_partition γ fun ω => submodule_finite_support_basis p 0 ω + ((degree_triple v : ℕ) : ZMod p) * submodule_finite_support_basis p 1 ω) 6 =
        D.convolution_decomposition_under_partition (a + b e6_weight_finset) (fun ω => submodule_finite_support_basis p 0 ω + 6 * submodule_finite_support_basis p 1 ω) ⊞₂
          D.convolution_decomposition_under_partition (a + b t2) (fun ω => submodule_finite_support_basis p 0 ω + 2 * submodule_finite_support_basis p 1 ω) := by
      calc _ = fibonacci_map_zmod_p p (canonical_submodule_pair.onepoint_image_finset_probabilistic_independence_bounds p fun i => ((degree_triple i : ℕ) : ℤ)) (lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations (D.B (Function.Embedding.refl ℕ)) γ)
              (canonical_submodule_pair.negated_fin_embedding p 6) := canonical_submodule_pair.one_point_weighted_sum_evaluation_identity almost_every 6
        _ = fibonacci_map_zmod_p p N (lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations (D.B (Function.Embedding.refl ℕ)) γ) e6_weight_finset := by
              rw [canonical_submodule_pair.coefficient_map_equals_small_primes_finset]; simp only [canonical_submodule_pair.negated_fin_embedding, Int.cast_ofNat]; rfl
        _ = lipschitz_homomorphism_fiber_function.Z_F_family (D.B (Function.Embedding.refl ℕ)) N e6_weight_finset γ := lipschitz_homomorphism_fiber_function.operator_equals_alternative_formulation _ N e6_weight_finset hγ
        _ = lipschitz_homomorphism_fiber_function.field (D.B (Function.Embedding.refl ℕ)) a b := rfl
        _ = lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations (D.B (Function.Embedding.refl ℕ)) (a + b e6_weight_finset) e6_weight_finset ⊞₂
              lipschitz_homomorphism_fiber_function.linear_combination_of_evaluations (D.B (Function.Embedding.refl ℕ)) (a + b t2) t2 :=
            (lipschitz_homomorphism_fiber_function.field_holds_lipschitz_homomorphism_fiber_function N e6_weight_finset hγ).field_decomposition_vanishing_sites _ (lipschitz_homomorphism_fiber_function.six_ne_two_zmod_onepoint hp) h0
        _ = _ := congrArg₂ (· ⊞₂ ·) (dense_subspace_counting_identity D (ha.add (hb e6_weight_finset)) 6) (dense_subspace_counting_identity D (ha.add (hb t2)) 2)
    intro e₁ e₂ he
    obtain ⟨g, hg1, hg2⟩ := proper_analytic_action_data.exists_equiv_pair exists_local_function_product he
    have h1 : ∀ ω, submodule_finite_support_basis p 0 (g.1.symm ω) = e₁ ω := fun ω => congrFun hg1 ω
    have h2 : ∀ ω, submodule_finite_support_basis p 1 (g.1.symm ω) = e₂ ω := fun ω => congrFun hg2 ω
    have has_deriv_at_smul_single : ∀ {γ' : ℝ → ℝ≥0}, measurable_bdd_above_on_Ico p γ' → ∀ c : ZMod p,
        g • D.convolution_decomposition_under_partition γ' (fun ω => submodule_finite_support_basis p 0 ω + c * submodule_finite_support_basis p 1 ω) = D.convolution_decomposition_under_partition γ' (fun ω => e₁ ω + c * e₂ ω) := by
      intro γ' hγ' c
      rw [D.eqv γ' hγ' g _ (single_update_comb_eq c)]
      congr 1
      funext ω
      simp only [loc_action, Function.comp_apply, h1, h2]
    have height_product_bound_height_invariance_and_dependence : ∀ y z : W.M.F, g • (y ⊞₂ z) = g • y ⊞₂ g • z := fun y z => W.action_preserves_addition_admissible_group_action g y z
    have key := congrArg (fun y => g • y) hypothesis_name
    beta_reduce at key
    have e1 : (fun v => g • (D.convolution_decomposition_under_partition γ fun ω => submodule_finite_support_basis p 0 ω + ((degree_triple v : ℕ) : ZMod p) * submodule_finite_support_basis p 1 ω)) =
        fun v => D.convolution_decomposition_under_partition γ fun ω => e₁ ω + ((degree_triple v : ℕ) : ZMod p) * e₂ ω := funext fun v => has_deriv_at_smul_single hγ _
    rw [weighted_sum_commutes_with_group_action (coefficients_injective_mod_p hp) g, e1, height_product_bound_height_invariance_and_dependence, has_deriv_at_smul_single (ha.add (hb e6_weight_finset)), has_deriv_at_smul_single (ha.add (hb t2))] at key
    exact key

end additive_combinatorics_sieve
