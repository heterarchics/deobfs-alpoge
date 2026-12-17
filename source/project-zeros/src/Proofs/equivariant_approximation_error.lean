module

public import Proofs.weighted_triple_approximation_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space sieve_projection_bounds weighted_triple_approximation

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Γ Δ : Type} {n : ℕ}

theorem approx_condition_A.Z_satisfies_relation {lam η : ℝ} {T : flat_sequence W n lam η} {q : ℕ} [NeZero q] {j δ e}
    {yo h_y_in_o : (product_finite_type → ZMod q) → W.M.F} (h : approx_condition_A T j δ yo) (h' : Eqv h_y_in_o) {X : product_finite_type → ZMod q}
    (hX : uniform_random_variable X) (hd : dist (yo X) (h_y_in_o X) ≤ e) : approx_condition_A T j (δ + 2 * e) h_y_in_o := by
  have d : ∀ X', uniform_random_variable X' → dist (yo X') (h_y_in_o X') ≤ e := fun X' hX' =>
    (equiv_distance_independent_of_process h.eqv h' hX hX').trans_le hd
  refine ⟨h', fun X' hX' E hE hi => ?_, fun E E' hE => ?_⟩
  · set a := T.q j fun ω => E ω + ((X' ω).val : ZMod (p ^ n))
    linarith [h.eval_composed_with_w_nonzero X' hX' E hE hi, dist_triangle4 (a ⊞₂ h_y_in_o X') (a ⊞₂ yo X') (T.q j E ⊞₂ yo X')
      (T.q j E ⊞₂ h_y_in_o X'), add_left_lipschitz a (h_y_in_o X') (yo X'),
      add_left_lipschitz (T.q j E) (yo X') (h_y_in_o X'), d X' hX', dist_comm (yo X') (h_y_in_o X')]
  · set F := epsilon_bound_v2 η lam • kernel_quotient_path_construction W E'
    set y := yo fun ω => E ω + E' ω
    linarith [h.up E E' hE, dist_triangle4 (h_y_in_o (fun ω => E ω + E' ω) ⊞₂ F) (y ⊞₂ F) (yo E ⊞₂ F)
      (h_y_in_o E ⊞₂ F), binary_op_lipschitz_left (h_y_in_o fun ω => E ω + E' ω) y F, binary_op_lipschitz_left (yo E) (h_y_in_o E) F,
      d _ (pairwise_indep_sum hE), d E (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).1, dist_comm y (h_y_in_o fun ω => E ω + E' ω)]

namespace weighted_triple_approximation
variable [W.IsDense]
private theorem box_projection_property {q q' m : ℕ} (B : Box q q') (E : product_finite_type → ZMod m) :
    (∀ v, measurable_wrt (def_height_bounds_and_constructions_4 B v) (shifted_pair B.X (shifted_pair E B.Y))) ∧ measurable_wrt E (shifted_pair B.X (shifted_pair E B.Y)) :=
  ⟨indexed_family_preserves_relation B (indep_left _ _) fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).2,
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩

omit [NeZero p] in
theorem group_action_invariance_weighted_triple_approximation [Fintype Γ] [AddCommGroup Γ] (hp : 7 ≤ p) {l θ ϱ : ℝ≥0} (h_kernel_cond : θ + ϱ = 3 * l)
    {X₀ C : product_finite_type → Γ} {Z : product_finite_type → Δ} (h₀ : uniform_random_variable X₀) (hi : Indep X₀ Z) (hC : measurable_wrt C Z)
    {y : Fin 3 → W.M.F} (hy : ∀ v, stabilizer_of_coloring Z (y v)) {g : equiv_relabeling_as_monodromy_matrix} (g₀ : loc_action g X₀ = X₀)
    (gap_expression : loc_action g C = fun ω => C ω + X₀ ω)
    (gy : ∀ v, g • (l • kernel_quotient_path_construction W X₀ ⊞₂ y v) = l • kernel_quotient_path_construction W X₀ ⊞₂ y v) :
    g • preserves_truncation C (weighted_triple_map_definition θ y) ⊞₂ ϱ • kernel_quotient_path_construction W X₀ = preserves_truncation C (weighted_triple_map_definition θ y) ⊞₂ ϱ • kernel_quotient_path_construction W X₀ := by
  have key : g • (ϱ • kernel_quotient_path_construction W X₀ ⊞₂ weighted_triple_map_definition θ y) = ϱ • kernel_quotient_path_construction W X₀ ⊞₂ weighted_triple_map_definition θ y := by
    have split : weighted_triple_map_definition θ (fun v => l • kernel_quotient_path_construction W X₀ ⊞₂ y v) = ϱ • kernel_quotient_path_construction W X₀ ⊞₂ weighted_triple_map_definition θ y := by
      rw [weighted_triple_map_definition, weighted_sum_scalar_independent_direction (coefficients_injective_mod_p hp) h₀ hi hy, Nat.cast_ofNat, flow_shift_identity h₀ hi (weighted_sum_preserves_independence (coefficients_injective_mod_p hp) hy 6)
        (by rw [← h_kernel_cond]; exact le_self_add), ← h_kernel_cond, add_tsub_cancel_left]
    rw [← split, scaled_family_group_equivariance hp (h₀.1.shifted_pair hi.2.1) fun v =>
      indep_add_mem (scalar_mul_preserves_vanishing ((W_Z_satisfies_predicate h₀.1).mono (indep_left _ _)) _) ((hy v).mono (indep_right _ _))]
    simp only [gy]
  have proj := projection_commutes_with_addition hi hC ((loc_implies_of_construction h₀.1).smul ϱ) (scalar_mul_preserves_vanishing (W_Z_satisfies_predicate h₀.1) ϱ)
    (scaled_family_satisfies_condition hp hi.2.1 hy θ)
  have e := congrArg (g • ·) proj
  rw [barycenter_equivariance_probabilistic_independence_bounds_3, key, show loc_action g (shifted_pair X₀ C) = shifted_pair (loc_action g X₀) (loc_action g C) from rfl, g₀, gap_expression,
    barycenter_eq_of_equivalent (Z' := shifted_pair X₀ C) ?_ ?_, proj, smul_add_distributive, smul_comm g ϱ, W_equivariance g h₀.1, g₀] at e
  · rw [op_commutativity, ← e, op_commutativity]
  · main_implication_chain_3_holds_equivalence_block_matrix_properti
  · intro ω ω' h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    simp only [shifted_pair, h₁] at h₂ ⊢
    rw [add_right_cancel h₂]

variable {s : Sc} {T : flat_sequence W n s.lam s.sc_v_eq_inv_log_j_sq} {κ ℓ : ℝ}
  (ok : valid_encoding_structure_conditional_midpoint_protocol (p ^ n) s.lam s.sc_v_eq_inv_log_j_sq (2 * s.J⁻¹ ^ 4) κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ}
  [NeZero q] [NeZero q'] (B : Box q q') (sz : lifting_structure_weighted_triple_approximation s (p ^ n) q q')
include ok hj
omit hp in
theorem dist_scaled_g_bound {E E' : product_finite_type → ZMod (p ^ n)} {V : product_finite_type → ℤ} (h : zmod_equidistribution_main s E V) (h' : zmod_equidistribution_main s E' V) :
    dist (s.lam_eq • T.G j E) (s.lam_eq • T.G j E') ≤ s.lam * κ := by
  have := ok.entropy_growth_bound.le_distance_bound_with_threshold (equivariant_smul_preserves_equivariance (T.G_satisfies_property j hj.le).eqv s.lam_eq) ((T.g_monotone_in_gamma_and_level j hj.le).smul s.lam_eq) h.1 h'.1
    (two_approximations_agree_mostly h h')
  rwa [Sc.lam_eq, ok.lam_toNNReal_coe_eq] at this

include hp sz
section vanishing_on_fh
variable {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) (hi : Indep B.X (shifted_pair E B.Y)) {Y_sum_component : W.M.F}
  (unique_derivation_implies_homogeneous_irreducibility : Y_sum_component = weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds s.sc_v_eq_inv_log_j_sq s.lam) fun v => s.lam_eq • kernel_quotient_path_construction W (def_height_bounds_and_constructions_4 B (degree_triple v)) ⊞₂ s.lam_eq • T.G j E)
include hE hi unique_derivation_implies_homogeneous_irreducibility
theorem covering_bound (h_winding_integral : probability_x (fun ω => E ω ≠ slice_by_fixed_q _ (lift_vec_to_O B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ}
    (hπ : norm_from_origin (proj_onto_set Y_sum_component) ≤ π) :
    approx_shift_invariance (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (def_height_bounds_and_constructions_4 B 6)
      (fun x => (x.val : ZMod (p ^ n))) (preserves_truncation (def_height_bounds_and_constructions_4 B 6) Y_sum_component) := by
  obtain ⟨maps_to_approx, hD⟩ := box_projection_property B E
  have hV : measurable_wrt (slice_by_fixed_q (p ^ n) (lift_vec_to_O B.X)) (shifted_pair B.X (shifted_pair E B.Y)) := fun _ _ e => by
    simp only [slice_by_fixed_q, lift_vec_to_O, (Prod.mk.inj e).1]
  have tau : ∀ v : ℕ, v ≤ 6 →
      probability_x (fun ω => span_scaled_element (slice_by_fixed_q (p ^ n) (lift_vec_to_O B.X)) E v ω ≠ slice_by_fixed_q (p ^ n) (lift_vec_to_O (def_height_bounds_and_constructions_4 B v)) ω) ≤ 2 * s.J⁻¹ ^ 4 :=
    fun v boolean_component_weight => by
    linarith [sz.combined_exceptional_bound B (E₁ := slice_by_fixed_q (p ^ n) (lift_vec_to_O B.X)) (a := 0) (by simp [probability_x]) h_winding_integral boolean_component_weight, sz.share,
      sz.inverse_j_fifth_nonneg]
  refine main_counting_estimate_with_move ok hp hj (.inl rfl) (hi.1.shifted_pair hi.2.1) hE hD hV
    (c := fun v => s.lam_eq • kernel_quotient_path_construction W (def_height_bounds_and_constructions_4 B (degree_triple v))) (δ := s.lam * κ)
    (fun v => scalar_mul_preserves_vanishing ((W_Z_satisfies_predicate (indep_pair_iff_probabilistic_independence_bounds_3.1 (sz.polynomial_y_is_valid B _)).1.1).mono (maps_to_approx _)) _)
    (fun v L hL ik_le_jk_plus_lk => ?_) unique_derivation_implies_homogeneous_irreducibility hπ (maps_to_approx 6) ?_
  rotate_left
  · have tau_six := tau 6 le_rfl
    simp only [Nat.cast_ofNat] at tau_six
    exact (entropy_monotone_in_event fun ω h e => h (by rw [e]; simp [slice_by_fixed_q, lift_vec_to_O])).trans tau_six
  have hx := equivariant_smul_preserves_equivariance (T.transform_G_has_property j hj).eqv s.lam_eq
  have hl := (T.f_eval_valuation_le_one j hj).smul s.lam_eq
  have eval_sum_poly := le_implies_shift_invariance hx hl hL (indep_of_measurable_left ik_le_jk_plus_lk (maps_to_approx (degree_triple v))) fun x => (x.val : ZMod (p ^ n))
  have entropy_growth_bound := ok.entropy_growth_bound.le_distance_bound_with_threshold hx hl (shift hL ik_le_jk_plus_lk (scaled_difference_preserves_property hV hD (degree_triple v))).1
    (shift (f := fun ω => ((def_height_bounds_and_constructions_4 B (degree_triple v) ω).val : ZMod (p ^ n))) hL ik_le_jk_plus_lk fun ω ω' e => by
      simp only [maps_to_approx (degree_triple v) ω ω' e]).1
    ((entropy_monotone_in_event fun ω h e => h (by rw [e]; simp [slice_by_fixed_q, lift_vec_to_O])).trans (tau _ (fin_three_bounded_by_six v)))
  simp only [Sc.lam_eq, ok.lam_toNNReal_coe_eq] at eval_sum_poly entropy_growth_bound ⊢
  rw [← eval_sum_poly]
  exact (binary_op_lipschitz_left _ _ _).trans entropy_growth_bound

theorem zero_condition : approx_pair_shift_probabilistic_independence_bounds_2 0 (transport_y_along_coloring (def_height_bounds_and_constructions_4 B 6) (preserves_truncation (def_height_bounds_and_constructions_4 B 6) Y_sum_component)) fun X => epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • kernel_quotient_path_construction W X := by
  obtain ⟨maps_to_approx, hD⟩ := box_projection_property B E
  have hG := T.G_satisfies_property j hj.le
  have matrix_of_pair_index : ∀ v, uniform_random_variable (def_height_bounds_and_constructions_4 B v) := fun v => (indep_pair_iff_probabilistic_independence_bounds_3.1 (sz.polynomial_y_is_valid B v)).1
  obtain ⟨hx, h₆⟩ := section_action_is_equiv_and_identity (matrix_of_pair_index 6) (holds_for_shifted (def_height_bounds_and_constructions_4 B 6) Y_sum_component)
  obtain ⟨X₀, u₀, i₀⟩ := exists_independent_rename (ZMod q) (hi.1.shifted_pair hi.2.1)
  obtain ⟨g, variable_inl, seq_toM⟩ := exists_shift_fixing_independent (indep_pair_iff_probabilistic_independence_bounds_3.1 (B.unit_interval_measure sz.two sz.exists_equiv_pair_condition)).1
    (indep_of_finite_family hi i₀.symm) (indep_right _ _)
  have weighted_support_sup := shifted_poly_additive_correction B variable_inl (funext fun ω => congrArg (·.1.2) (congrFun seq_toM ω))
  have g₀ : loc_action g X₀ = X₀ := funext fun ω => congrArg Prod.snd (congrFun seq_toM ω)
  have key := group_action_invariance_weighted_triple_approximation hp (l := s.lam_eq) ok.epsilon_bound_sum_equals_three_lambda u₀ i₀ (maps_to_approx 6)
    (fun v => indep_add_mem (scalar_mul_preserves_vanishing ((W_Z_satisfies_predicate (matrix_of_pair_index (degree_triple v)).1).mono (maps_to_approx _)) s.lam_eq)
      (scalar_mul_preserves_vanishing ((hG.eqv.span_implies hE).mono hD) s.lam_eq)) g₀ (weighted_support_sup 6) fun v => by
    rw [(dist_add_indep_eq (indep_of_measurable_left i₀ (weak_dependence_of_pair (maps_to_approx _) hD)) ((loc_implies_of_construction u₀.1).smul _)
      (scalar_mul_preserves_vanishing (W_Z_satisfies_predicate u₀.1) _) (scalar_mul_preserves_vanishing ((W_Z_satisfies_predicate (matrix_of_pair_index _).1).mono (indep_left _ _)) _)
      (scalar_mul_preserves_vanishing ((hG.eqv.span_implies hE).mono (indep_right _ _)) _)).2, smul_add_distributive, smul_add_distributive, smul_comm g _ (kernel_quotient_path_construction W X₀),
      W_equivariance g u₀.1, g₀, smul_comm g _ (kernel_quotient_path_construction W _), W_equivariance g (matrix_of_pair_index _).1, weighted_support_sup, smul_comm g _ (T.G j E),
      hG.eqv g E hE, show loc_action g E = E from funext fun ω => congrArg (·.1.1) (congrFun seq_toM ω),
      op_commutativity (_ • kernel_quotient_path_construction W X₀), ((le_constant_map (W := W) (Γ := ZMod q)).smul s.lam_eq) _ X₀
        (indep_pair_uniform (matrix_of_pair_index _) u₀ (indep_of_measurable_left i₀ (maps_to_approx _)).symm)]
    exact congrArg (· ⊞₂ _) (op_commutativity _ _)
  rw [← unique_derivation_implies_homogeneous_irreducibility] at key
  refine equiv_dist_bound_under_addition hx (equivariant_smul_preserves_equivariance W_is_equiv _) (indep_pair_uniform (matrix_of_pair_index 6) u₀ (indep_of_measurable_left i₀ (maps_to_approx 6)).symm) ?_
  rw [← weighted_support_sup, ← hx g _ (matrix_of_pair_index 6), h₆, key, dist_self]

theorem approximation_error_bound_weighted_triple_approximation (h_winding_integral : probability_x (fun ω => E ω ≠ slice_by_fixed_q _ (lift_vec_to_O B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ}
    (hπ : norm_from_origin (proj_onto_set Y_sum_component) ≤ π) :
    approx_condition_A T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (transport_y_along_coloring (def_height_bounds_and_constructions_4 B 6) (preserves_truncation (def_height_bounds_and_constructions_4 B 6) Y_sum_component)) := by
  have u₆ : uniform_random_variable (def_height_bounds_and_constructions_4 B 6) := (indep_pair_iff_probabilistic_independence_bounds_3.1 (sz.polynomial_y_is_valid B 6)).1
  obtain ⟨hx, h₆⟩ := section_action_is_equiv_and_identity u₆ (holds_for_shifted (def_height_bounds_and_constructions_4 B 6) Y_sum_component)
  refine ⟨hx, fun X hX => ?_, fun E₁ E₂ h => (zero_condition ok hp hj B sz hE hi unique_derivation_implies_homogeneous_irreducibility E₁ E₂ h).trans
    (by linarith [mul_nonneg ok.log_sum_nonneg ok.kappa_is_nonnegative, Real.sqrt_nonneg (20 * s.lam * ℓ * π)])⟩
  obtain ⟨g, rfl⟩ := equiv_basis_exists u₆ hX
  have eval_composed_with_w_nonzero := equiv_invariance_under_group_action (T.h_eqv_measurable j hj).eqv (covering_bound ok hp hj B sz hE hi unique_derivation_implies_homogeneous_irreducibility h_winding_integral hπ) g
  rw [← hx g _ u₆, h₆]
  exact fun E' h_k_exists_2 hi' => (eval_composed_with_w_nonzero E' h_k_exists_2 hi').trans (le_of_eq (by ring))

end vanishing_on_fh

theorem existence_approximation_with_error : ∃ z : W.M.F, stabilizer_of_coloring (shifted_pair B.X B.Y) z ∧
    (∀ E, zmod_equidistribution_main s E (lift_vec_to_O B.Y) → dist z (s.lam_eq • kernel_quotient_path_construction W B.X ⊞₂ s.lam_eq • T.G j E) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, norm_from_origin (proj_onto_set (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.sc_v_eq_inv_log_j_sq s.lam) B z)) ≤ π →
      approx_condition_A T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (transport_y_along_coloring B.Box_g6_eval (preserves_truncation B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.sc_v_eq_inv_log_j_sq s.lam) B z))) := by
  rw [show B.Box_g6_eval = def_height_bounds_and_constructions_4 B 6 from rfl]
  have uXY := B.unit_interval_measure sz.two sz.exists_equiv_pair_condition
  obtain ⟨prob_indep_bound_2, h_indep_19, prob_indep_bounds_third⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 uXY
  have hG := T.G_satisfies_property j hj.le
  obtain ⟨E₀, u₀, p₀⟩ := sz.invariant_submodule_complement B.Y h_indep_19
  obtain ⟨E, hE, hi, pE⟩ := exists_uniform_disagreeing (V := slice_by_fixed_q (p ^ n) (lift_vec_to_O B.Y)) prob_indep_bounds_third.symm
    (fun _ _ e => by simp only [slice_by_fixed_q, lift_vec_to_O, e]) u₀
  have hat : zmod_equidistribution_main s E (lift_vec_to_O B.Y) := ⟨hE, by linarith [pE.trans p₀, sz.share, sz.inverse_j_fifth_nonneg]⟩
  set u := s.lam_eq • kernel_quotient_path_construction W B.X ⊞₂ s.lam_eq • T.G j E
  have Z_satisfies_relation : ∀ E', zmod_equidistribution_main s E' (lift_vec_to_O B.Y) →
      dist (preserves_truncation (shifted_pair B.X B.Y) u) (s.lam_eq • kernel_quotient_path_construction W B.X ⊞₂ s.lam_eq • T.G j E') ≤ 2 * (s.lam * κ) :=
    fun E' h_k_exists_2 => ((dist_triangle_left _ _ u).trans (add_le_add
    (is_lipschitz_uniform_random_variable_action_projections _ u fun g hg => by
      rw [smul_add_distributive, smul_comm g, W_equivariance g prob_indep_bound_2.1, stabilizer_preserves_compatible hg (indep_left _ _), smul_comm g,
        hG.eqv g E hE]
      exact (add_left_lipschitz _ _ _).trans (dist_scaled_g_bound ok hj (group_action_preserves_lift hat uXY.1 (by main_implication_chain_3_holds_equivalence_block_matrix_properti) hg) hat))
    ((add_left_lipschitz _ _ _).trans (dist_scaled_g_bound (T := T) ok hj hat h_k_exists_2)))).trans_eq (two_mul _).symm
  refine ⟨_, holds_for_shifted _ _, Z_satisfies_relation, fun π hπ => ?_⟩
  obtain ⟨maps_to_approx, hD⟩ := box_projection_property B E
  set Y_sum_component := weighted_triple_map_definition (epsilon_bound_probabilistic_independence_bounds s.sc_v_eq_inv_log_j_sq s.lam) fun v => s.lam_eq • kernel_quotient_path_construction W (def_height_bounds_and_constructions_4 B (degree_triple v)) ⊞₂ s.lam_eq • T.G j E with unique_derivation_implies_homogeneous_irreducibility
  have close : dist Y_sum_component (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.sc_v_eq_inv_log_j_sq s.lam) B (preserves_truncation (shifted_pair B.X B.Y) u)) ≤ 6 * (s.lam * κ) :=
    (scaled_family_lipschitz_bound hp (hi.2.1.shifted_pair hi.1) uXY.1 (fun v => indep_add_mem
      (scalar_mul_preserves_vanishing ((W_Z_satisfies_predicate (indep_pair_iff_probabilistic_independence_bounds_3.1 (sz.polynomial_y_is_valid B _)).1.1).mono (maps_to_approx _)) _)
      (scalar_mul_preserves_vanishing ((hG.eqv.span_implies hE).mono hD) _)) (fun v => group_action_stabilizer_invariance B (holds_for_shifted _ _) _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => by
        have := Z_satisfies_relation _ (sz.group_action_preserves_approximation_y B hat (degree_triple v))
        rwa [← _root_.dist_smul (B.g (degree_triple v)), smul_add_distributive, smul_comm (B.g _), smul_comm (B.g _),
          W_equivariance _ prob_indep_bound_2.1, hG.eqv _ _ (hE.loc_action _), stabilizer_double_action_identity, dist_comm] at this).trans_eq (by simp; ring))
  have u₆ : uniform_random_variable (def_height_bounds_and_constructions_4 B 6) := (indep_pair_iff_probabilistic_independence_bounds_3.1 (sz.polynomial_y_is_valid B 6)).1
  have e₁ := section_action_is_equiv_and_identity u₆ (holds_for_shifted _ Y_sum_component)
  have e₂ := section_action_is_equiv_and_identity u₆ (holds_for_shifted (def_height_bounds_and_constructions_4 B 6) (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.sc_v_eq_inv_log_j_sq s.lam) B (preserves_truncation (shifted_pair B.X B.Y) u)))
  refine ((approximation_error_bound_weighted_triple_approximation ok hp hj B sz hE hi.symm unique_derivation_implies_homogeneous_irreducibility (pE.trans p₀) ((norm_of_projection_le_self _ _).trans
    (add_le_add hπ close))).Z_satisfies_relation e₂.1 u₆ (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [e₁.2, e₂.2]
  exact (conditional_expectation_is_contraction _ _ _).trans close

end weighted_triple_approximation
end entropy_decomposition_determinant.probabilistic_independence_bounds
