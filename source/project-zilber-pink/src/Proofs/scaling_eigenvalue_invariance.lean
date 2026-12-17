import Proofs.char_hom_extension_radical
import Proofs.bounded_freeness_reduction
import Proofs.bounded_representation_torus
import Proofs.bordered_det_interpolation
import Proofs.hermitian_matrix_properties

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open Matrix Filter Topology W.weighted_homogeneous_constructions smoothness_elimination_density.A
open MvPolynomial (eval X aeval)
open matrix_quadratic_form_bounds (triplet_structure matrix_over symm_implies extract_row_from_torus conjugate_tau helper_lemma rational_theta_series valid_params_probabilistic_independence_bounds separating_model_data)
open W (over_morphism_component_properties symplectic_structure irreducibility_and_nonzero Int derivation_as_end theta_functoriality)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up integer_cast_bound_at_level)
open smoothness_elimination_density (scaled_y0 saturation_set)
open smoothness_elimination_density.K (local_chart_structure_nonvanishing_interpolation)
open H (weight_positive_phragmen_lindelof_decay)
open descent_approximation_framework.filtered_ring_approximation (equivariant_function_characterization_filtered_ring_approximation gamma_in_level3_implies_L_property)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B M N p b k Y d : ℕ} {q : ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x y : vec_2 D.n ℝ} {𝒥 f : vec_2 D.n ℝ → ℂ}
  {Γ : Subgroup (gl_int D.n)} {γ : gl_int D.n} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ} {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ}

def up (n : 0 < N) (c : separating_model_data g M) : separating_model_data g (M * N) := fun i => ⟨c i * N, Nat.mul_lt_mul_of_pos_right (c i).2 n⟩
theorem scale_invariance_main_reduction_assembly (n : 0 < N) (σ : triplet_structure g) (c : separating_model_data g M) : rational_theta_series (M * N) σ (up n c) = rational_theta_series M σ c := congrArg (matrix_quadratic_form_bounds.coefficient_true_branch σ) (funext fun i => by
  simp only [up, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 n.ne'))
theorem lagrange_interp_poly {A κ κ' : Type} {S : Set A} {z : A → κ → ℂ} {j f : A → ℂ} (ε : κ' → κ) (n : ∀ y ∈ S, j y ≠ 0)
    (h : Int S Set.univ k f fun y i => j y * z y (ε i) ^ b) : Int S Set.univ (b * k) (fun y => f y / j y ^ k) z := by
  obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := h
  refine ⟨P.map (aeval fun i => X (ε i) ^ b : _ →ₐ[ℂ] MvPolynomial κ ℂ).toRingHom, p1.map _, fun m => ⟨?_, fun _ => trivial⟩, fun y a => ?_⟩
  · rw [p1.natDegree_map, Polynomial.coeff_map, mul_left_comm]
    exact (p2 m).1.aeval _ fun i => MvPolynomial.isHomogeneous_X_pow _ _
  refine mul_left_cancel₀ (pow_ne_zero (P.natDegree * k) (n y a)) (.trans ?_ ((two_pow_le_ack_three y a).trans (mul_zero _).symm))
  rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m l => ?_
  obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.1 (Finset.mem_range.1 l))
  have := n y a
  rw [show eval (fun i => j y * z y (ε i) ^ b) _ = _ * eval _ _ from W.scaled_power_adjoin_integral.linear_bound_by_E (RingHom.id ℂ) (p2 m).1 _ _, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_evaluation_formula, e, Nat.add_sub_cancel, div_pow, mul_div_assoc', mul_div_assoc',
    div_eq_iff (pow_ne_zero _ (pow_ne_zero _ this))]
  simp only [map_pow, MvPolynomial.eval_X]
  ring
theorem scaling_property_j (coefficient_true_branch : section_retraction_structure D 1 τ p b 𝒥) (j : ℕ) : section_retraction_structure D 1 τ (p * j) (b * j) (𝒥 ^ j) :=
  ⟨⟨(smoothness_elimination_density.K.theta_submodule D).pow_mem coefficient_true_branch.jet_implies.1 j, coefficient_true_branch.jet_implies.2⟩, coefficient_true_branch.p_adic_norm_formula.elim fun C a => ⟨C ^ j, pow_pos a.1 j, fun y m => by
    rw [Pi.pow_apply, norm_pow, pow_right_comm, pow_mul, pow_mul, ← mul_pow, ← mul_pow, a.2 y m]⟩, fun γ a δ c e h y m => by
    rw [Pi.pow_apply, Pi.pow_apply, pow_mul, pow_mul, ← mul_pow, ← mul_pow, coefficient_true_branch.eqv γ a δ c e h y m]⟩
variable (D τ p b 𝒥) in
def projector_pair_structure (M : ℕ) (γ : gl_int D.n) : Prop := ∀ y ∈ D.X, ∃ s : ℂ, s ≠ 0 ∧ rational_theta_series M (τ (multiplicative_action_instance γ y)) = s • rational_theta_series M (τ y) ∧
  𝒥 (multiplicative_action_instance γ y) * s ^ (2 * b) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ p * 𝒥 y

variable (h : transfer_structure_embedding_tower_proportionality D 1 r τ B q)
include h
theorem image_property (c : local_chart_structure_nonvanishing_interpolation D β cd) (ho : ∀ i j, D.smooth_decay_condition (τ · i j)) (m : y ∈ D.X) : matrix_quadratic_form_bounds.refined_local_solution_data ((fun v => τ (scaled_y0 D β (cd y + v))) ''
    ((cd y + ·) ⁻¹' saturation_set D β)) (τ y) (derivation_as_end D) ((cd y + ·) ⁻¹' saturation_set D β) fun v => τ (scaled_y0 D β (cd y + v)) := by
  have m0 := X_in_W_level_set (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V (D := D))
  obtain ⟨L, hL⟩ : ∃ L : (Fin (derivation_as_end D) → ℂ) →ₗ[ℂ] triplet_structure g, ∀ x ∈ D.X, (τ x - conjugate_tau (τ D.y₀)) * (1 + L (cd x)) = τ D.y₀ - conjugate_tau (τ D.y₀) :=
    ⟨Fintype.linearCombination ℂ fun i => (R.int_to_real_add_hom r (β i) * extract_row_from_torus (τ D.y₀)).toRows₂, fun x a => by
      obtain ⟨V, v1, v2⟩ := R.co_exp_ad_eq_xi h (X_in_W_level_set a) m0
      replace v1 := congrArg toRows₂ v1
      rw [show (extract_row_from_torus (τ x) * V).toRows₂ = V by rw [extract_row_from_torus, fromRows_mul, toRows₂_fromRows, Matrix.one_mul], ← c.co x a] at v1
      rw [← v2, ← v1]
      congr 1
      ext i j
      simp only [Fintype.linearCombination_apply, map_sum, map_smul, Matrix.add_mul, Matrix.one_mul, Matrix.sum_mul, Matrix.smul_mul,
        toRows₂_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
      rfl⟩
  have op := c.op.preimage (continuous_const_add (cd y))
  have z0 : 0 ∈ (cd y + ·) ⁻¹' saturation_set D β := by simpa using (c.inv y m).1
  have e0 : scaled_y0 D β (cd y + 0) = y := by rw [add_zero, (c.inv y m).2]
  have ln : ∀ v, ∀ᶠ t : ℂ in 𝓝 0, cd y + t • v ∈ saturation_set D β := fun v =>
    (show Continuous fun t : ℂ => cd y + t • v by fun_prop).continuousAt.eventually_mem (c.op.mem_nhds (by simpa using (c.inv y m).1))
  have u := fun x a => (R.tau_difference_nonsingular h (X_in_W_level_set (y := x) a) m0).isUnit
  obtain ⟨L', l1⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun v e => by
    obtain ⟨t, a, t0⟩ := (((ln v).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    have k := hL _ (c.mem _ a).1
    rw [(c.mem _ a).2, map_add, map_smul, e, smul_zero, add_zero, ← hL y m] at k
    have := congrArg cd (R.inj h (X_in_W_level_set (c.mem _ a).1) (X_in_W_level_set m) (sub_left_injective (((isUnit_iff_isUnit_det _).2 (right_ne_zero_of_mul
      (by rw [← det_mul, hL y m]; exact (u _ m0.1).ne_zero)).isUnit).mul_right_cancel k)))
    rw [(c.mem _ a).2, add_eq_left] at this
    exact (smul_eq_zero.1 this).resolve_left t0)
  have hd : DifferentiableOn ℂ (fun v i j => τ (scaled_y0 D β (cd y + v)) i j) ((cd y + ·) ⁻¹' saturation_set D β) := differentiableOn_pi.2 fun i =>
    differentiableOn_pi.2 fun j => (c.jet_implies.1 (ho i j)).comp (differentiableOn_id.const_add _) fun _ a => a
  refine ⟨op, c.matrix_map_subtype.translate_preimage_right _, z0, congrArg τ e0, hd, rfl, ⟨fun σ => L' (matrix_quadratic_form_bounds.co (τ D.y₀) σ * (τ D.y₀ - conjugate_tau (τ D.y₀))) - cd y,
    ((L'.continuous_of_finiteDimensional.comp (continuous_id.matrix_mul continuous_const)).comp_continuousOn
      (matrix_quadratic_form_bounds.cayley_transform_continuity_main g _ (linear_poly_eval h m0.1)).2.2.2.2.2.1).sub continuousOn_const, fun v a => ?_⟩, (injective_iff_map_eq_zero _).2 fun v e => ?_⟩
  · have k := hL _ (c.mem _ a).1
    beta_reduce
    rw [matrix_quadratic_form_bounds.co, sub_mul, nonsing_inv_mul _ (u _ m0.1), ← k, nonsing_inv_mul_cancel_left _ _ (u _ (c.mem _ a).1), add_sub_cancel_left,
      (c.mem _ a).2, show L' (L _) = _ from LinearMap.congr_fun l1 _, LinearMap.id_apply, add_sub_cancel_left]
  have d1 := (hd.differentiableAt (op.mem_nhds z0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const v) (by simp)
  rw [one_smul, e] at d1
  have : (τ y - conjugate_tau (τ D.y₀)) * L v = 0 := Matrix.ext fun i j => by
    have d2 := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) l).sub_const
      (conjugate_tau (τ D.y₀) i l)).fun_mul (((hasDerivAt_id (0 : ℂ)).mul_const (L v l j)).const_add ((1 + L (cd y)) l j))
    have := d2.unique ((hasDerivAt_const (0 : ℂ) ((τ D.y₀ - conjugate_tau (τ D.y₀)) i j)).congr_of_eventuallyEq ((ln v).mono fun t a => by
      rw [← hL _ (c.mem _ a).1, (c.mem _ a).2, map_add, map_smul, ← add_assoc]
      rfl))
    simpa [mul_apply, (c.inv y m).2] using this
  exact (LinearMap.congr_fun l1 v).symm.trans ((congrArg L' (((isUnit_iff_isUnit_det _).2 (u y m)).mul_right_eq_zero.1 this)).trans
    (map_zero _))

variable (coefficient_true_branch : section_retraction_structure D 1 τ p b 𝒥)
include coefficient_true_branch
theorem vec_concat (m : y ∈ D.X) : 𝒥 y ≠ 0 := coefficient_true_branch.p_adic_norm_formula.elim fun _ a => R.nonvanishing_of_jacobian h a.1 a.2 (X_in_W_level_set m)
theorem projector_pair_structure.of_Over_pair (v : projector_pair_structure D p b τ 𝒥 M γ) (L : Γ ≤ D.tag_of 3) (a : γ ∈ Γ) (hf : poly_degree_bound_structure D Γ 1 (p * k) f) (m : y ∈ D.X) : ∃ s : ℂ, s ≠ 0 ∧
    rational_theta_series M (τ (multiplicative_action_instance γ y)) = s • rational_theta_series M (τ y) ∧ f (multiplicative_action_instance γ y) / 𝒥 (multiplicative_action_instance γ y) ^ k = s ^ (2 * b * k) * (f y / 𝒥 y ^ k) :=
  (v y m).imp fun s c => ⟨c.1, c.2.1, by
    rw [mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (vec_concat h coefficient_true_branch (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset (gamma_in_level3_implies_L_property (L a)) m))) (pow_ne_zero _ (vec_concat h coefficient_true_branch m)),
      (equivariant_function_characterization_filtered_ring_approximation.1 hf).2 γ a y m, mul_right_comm, pow_mul, ← mul_pow, ← c.2.2]
    ring⟩

theorem compact_covering_existence (bp : existence_of_spanning_family_with_growth_bound) (pr : compact_escape_bound) (s : irreducibility_and_nonzero D) (c : local_chart_structure_nonvanishing_interpolation D β cd) (p0 : 0 < p) (L : filtration_pair D Γ Y)
    (ball_norm_equivalence : ∀ k f, D.symplectic_change_of_basis 3 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖trace_sequence D τ M b 𝒥 y‖ ^ k) (ρ : ℝ) :
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, nonunit_iff_valuation_lt_one M (τ y) ≤ ρ → ∃ y' ∈ K, ∃ γ ∈ Γ, y = multiplicative_action_instance γ y' := by
  obtain ⟨_, bp⟩ := bp D.n
  obtain ⟨w, n, w_is_grade_zero, -, ζ, bound_iterated, k_leq_R_bound⟩ := bp D _ le_rfl s (Int.natCast_natAbs _).ge 3 three_pos dvd_rfl
  obtain ⟨ξ, card_le_two_pow_T, block_matrix_assembly⟩ : ∃ ξ : vec_2 D.n ℝ → Fin (n + 1) → ℂ, (∀ i, D.symplectic_change_of_basis 3 w (ξ · i)) ∧ ∀ y, ‖ζ y‖ ≤ ‖ξ y‖ := ⟨fun y => Fin.cons 0 (ζ y),
    Fin.forall_fin_succ.2 ⟨smoothness_elimination_density.K.bounded_fn_sum (ι := Unit) (F := 0) ∅ (by simp), bound_iterated⟩, fun y => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      fun i => norm_le_pi_norm (Fin.cons 0 (ζ y) : Fin (n + 1) → ℂ) i.succ⟩
  choose C hC using fun i => ball_norm_equivalence w _ (smoothness_elimination_density.K.power_of_bounded_function_q_submodule_and_formal_series (card_le_two_pow_T i) p)
  obtain ⟨C₀, c0, e⟩ := coefficient_true_branch.p_adic_norm_formula
  obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := (pr D 3 w _ ξ β 0 three_pos dvd_rfl card_le_two_pow_T c.bs).2.2 (‖C‖ ^ 2 * (C₀ * |ρ| ^ b) ^ w + 1) w_is_grade_zero fun k f a =>
    (k_leq_R_bound k f a).elim fun A hA => ⟨|A|, fun y m => (hA y m).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (norm_nonneg _) (block_matrix_assembly y) k)
      (by positivity) (abs_nonneg A))⟩
  obtain ⟨S, -, hS⟩ := bounded_coset_covering L
  refine ⟨⋃ δ ∈ (S : Set (gl_int D.n)) ∩ (D.tag_of 3 : Set (gl_int D.n)), multiplicative_action_instance δ '' K, Set.iUnion₂_subset fun δ a => Set.image_subset_iff.2 fun x m =>
    matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset (gamma_in_level3_implies_L_property a.2) (matrix_right_inverse m), (S.finite_toSet.inter_of_left _).isCompact_biUnion fun δ _ =>
      matrix_left_inverse.image (continuous_const.matrix_mulVec continuous_id), fun y m l => ?_⟩
  obtain ⟨γ, g1, x, g2, rfl⟩ : y ∈ jet_universe_contains_special_set (D.tag_of 3) K := by_contra fun o => by
    have pair_four_eq_neg_2 := unit_shift_lemma y ⟨m, o⟩
    have boolean_component_weight := fun i => hC i y m
    generalize ξ y = v at pair_four_eq_neg_2 boolean_component_weight
    have bounded_isotropic_set_cardinality := pow_step v 1 p
    simp only [norm_one, one_mul] at bounded_isotropic_set_cardinality
    have g_at_base := weight_positive_phragmen_lindelof_decay m
    have n0 := (linear_poly_eval h m).2.det_pos
    have K_difference_in_span : ‖v‖ ^ p ≤ ‖C‖ * (‖𝒥 y‖ * ‖rational_theta_series M (τ y)‖ ^ (2 * b)) ^ w := (bounded_isotropic_set_cardinality.trans
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ((boolean_component_weight i).trans (mul_le_mul
        ((le_abs_self _).trans (norm_le_pi_norm C i)) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2
          fun j => by rw [trace_sequence, norm_mul, norm_pow]; gcongr; exact norm_le_pi_norm _ j) w) (by positivity) (norm_nonneg _)))))
    refine (lt_add_one _).not_ge (pair_four_eq_neg_2.trans ((le_self_pow₀ (le_trans (le_add_of_nonneg_left (by positivity)) pair_four_eq_neg_2)
      (mul_pos two_pos p0).ne').trans ?_))
    calc _ = (‖v‖ ^ p) ^ 2 * (inner_product_of_Z_up D y ^ p) ^ w := by rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ (‖C‖ * (‖𝒥 y‖ * ‖rational_theta_series M (τ y)‖ ^ (2 * b)) ^ w) ^ 2 * (inner_product_of_Z_up D y ^ p) ^ w := by gcongr
      _ = ‖C‖ ^ 2 * (‖𝒥 y‖ ^ 2 * inner_product_of_Z_up D y ^ p * ‖rational_theta_series M (τ y)‖ ^ (4 * b)) ^ w := by ring
      _ = ‖C‖ ^ 2 * (C₀ * nonunit_iff_valuation_lt_one M (τ y) ^ b) ^ w := by rw [e y (X_in_W_level_set m), nonunit_iff_valuation_lt_one]; ring
      _ ≤ _ := by
        have : 0 ≤ nonunit_iff_valuation_lt_one M (τ y) := by rw [nonunit_iff_valuation_lt_one]; positivity
        have := l.trans (le_abs_self ρ)
        gcongr
  obtain ⟨δ, d1, d2, d3⟩ := hS _ (inv_mem g1)
  exact ⟨_, Set.mem_biUnion ⟨d1, d2⟩ ⟨x, g2, rfl⟩, _, inv_mem d3, by rw [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩

variable {𝒯 : _} (L' : matrix_quadratic_form_bounds.filtration_pair g (M * N) 𝒯) (n0 : 0 < N) (graded_alg_hom_iterated : theta_transformation_determinant_condition g M b)
include L' n0 graded_alg_hom_iterated
theorem psi_equality_under_galois (a : γ ∈ D.tag_of 3) {δ : matrix_quadratic_form_bounds.multiplicative_submultiplicative g} (s : ∀ σ ∈ symm_implies g, valid_params_probabilistic_independence_bounds (rational_theta_series (M * N) σ) (rational_theta_series (M * N) (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ))) (c : matrix_quadratic_form_bounds.approx_mod_integer 3 δ.1 1)
    (e : ∀ y ∈ symplectic_structure D (over_morphism_component_properties 1), τ (multiplicative_action_instance γ y) = matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 (τ y)) : projector_pair_structure D p b τ 𝒥 (M * N) γ := fun y m => by
  have bounded_of_succ : ∀ σ (t : ℂ), rational_theta_series (M * N) (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ) = t • rational_theta_series (M * N) σ → rational_theta_series M (matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ) = (t : ℂ) • rational_theta_series M σ := fun σ t e =>
    funext fun i => by simpa only [Pi.smul_apply, scale_invariance_main_reduction_assembly] using congrFun e (up n0 i)
  refine (s _ (linear_poly_eval h m)).imp fun t v => ⟨v.1, e y (X_in_W_level_set m) ▸ v.2, ?_⟩
  rw [graded_alg_hom_iterated δ t _ (linear_poly_eval h m) (Subgroup.subset_closure fun σ o => (s σ o).imp fun t => And.imp_right (bounded_of_succ σ t)) (bounded_of_succ _ t v.2)]
  exact coefficient_true_branch.eqv γ a δ c (by simp) e y (X_in_W_level_set m)

theorem etale_orthogonality (L : Γ ≤ D.tag_of 3) (bounded_of_succ : d * 3 ∣ N) (sp : good_element_structure_valuation_integral_closure_convergence D 1 τ (fun _ => Γ) D.X d) (m : x ∈ D.X) (m' : y ∈ D.X)
    (e : valid_params_probabilistic_independence_bounds (rational_theta_series (M * N) (τ x)) (rational_theta_series (M * N) (τ y))) : ∃ γ ∈ Γ, multiplicative_action_instance γ x = y ∧ projector_pair_structure D p b τ 𝒥 (M * N) γ := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, mul_e2_eq_self⟩ := id L'
  obtain ⟨δ, d1, d2⟩ := mul_e2_eq_self.sep _ (linear_poly_eval h m) _ (linear_poly_eval h m') e
  obtain ⟨δ', c, a⟩ : ∃ δ' : matrix_quadratic_form_bounds.multiplicative_submultiplicative g, matrix_quadratic_form_bounds.approx_mod_integer (2 * (M * N)) δ'.1 1 ∧ ∀ σ ∈ symm_implies g, matrix_quadratic_form_bounds.multiplicative_action_instance δ'.1 σ = matrix_quadratic_form_bounds.multiplicative_action_instance δ.1 σ := by
    refine (mul_e2_eq_self.gamma_component_divisibility δ d1).elim (fun c => ⟨δ, c, fun _ _ => rfl⟩) fun c => ⟨⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩, fun i j => ?_, fun σ o => ?_⟩
    · rw [← dvd_neg]
      convert c i j using 1
      simp [add_comm]
    obtain ⟨l1, choice_q_H_pi_bound, m_divisible_by_three, choice_cp_log_q_bound⟩ := helper_lemma g
    rw [l1, l1, ← (m_divisible_by_three (matrix_quadratic_form_bounds.mobius_transform_matrix_quadratic_form_bounds (matrix_quadratic_form_bounds.omega_is_good δ.1) σ)).2, ← ((choice_cp_log_q_bound _ (choice_q_H_pi_bound δ).1).2 σ o).2.2 _ (SymplecticGroup.neg_mem (one_mem _)), neg_one_mul]
    exact congrArg (matrix_quadratic_form_bounds.mobius_transform_matrix_quadratic_form_bounds · σ) (Matrix.ext fun _ _ => Int.cast_neg _)
  have c' : matrix_quadratic_form_bounds.approx_mod_integer (d * 3) δ'.1 1 := fun i j => (Int.natCast_dvd_natCast.2 ((bounded_of_succ.mul_left M).mul_left 2)).trans (c i j)
  obtain ⟨γ, g1, -, -, g2, eta2_over_eta3_cubed⟩ := sp.2 3 three_pos dvd_rfl x m y m' δ' c' (d2.trans (a _ (linear_poly_eval h m)).symm)
  exact ⟨γ, g1, g2, psi_equality_under_galois h coefficient_true_branch L' n0 graded_alg_hom_iterated (L g1) (fun σ o => a σ o ▸ ((matrix_quadratic_form_bounds.index_type_option_holds g _ 𝒯 L').1 δ).1 d1 σ o)
    (fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro_left d rfl)).trans (c' i j)) eta2_over_eta3_cubed⟩

omit h coefficient_true_branch L' n0 graded_alg_hom_iterated
theorem determinant_existence {κ : Type} {z : vec_2 D.n ℝ → κ → ℂ} (inverse_determinant_scalar : rank_transfer_property) (s : irreducibility_and_nonzero D) (ir : D.irreducible_set_property D.X) (L : filtration_pair D Γ Y) (index_three : 0 < b) (p0 : 0 < p)
    (hz : ∀ i, D.smooth_decay_condition (z · i)) (nz : z D.y₀ ≠ 0) (vec_concat : ∀ y ∈ D.X, 𝒥 y ≠ 0) (property_embedding_monotone_in_R : ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous (b * j) →
      poly_degree_bound_structure D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P) : ∃ Δ, filtered_ring_structure_witt_verschiebung_filtration D.X 1 z (derivation_as_end D) Δ := by
  obtain ⟨c, inverse_determinant_scalar⟩ := inverse_determinant_scalar D s D.n
  obtain ⟨i, hi⟩ := Function.ne_iff.1 nz
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero index_three.ne'
  refine ⟨((transpose_relation D.L ℤ).det.natAbs + 2) ^ c * Y * p ^ derivation_as_end D, fun j n P u li => (inverse_determinant_scalar D 1 ((transpose_relation D.L ℤ).det.natAbs) Γ Y _ n _ s le_rfl
    ⟨⟨1, one_pos, Int.natAbs_pos.2 ((Int.cast_ne_zero (α := ℝ)).1 (det_D_nonzero (D := D))), fun i j => by rw [one_apply]; split_ifs <;> simp⟩, by simp, by simp,
      fun y m => (one_power_is_identity y).symm ▸ m, (Int.natCast_natAbs _).ge, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ L
    (fun a => property_embedding_monotone_in_R j (X i ^ (b * j) * P a) (add_one_mul b j ▸ (MvPolynomial.isHomogeneous_X_pow i _).mul (u a)))
    (Fintype.linearIndependent_iff.2 fun t e => Fintype.linearIndependent_iff.1 li t (funext fun y => ?_))).trans ?_⟩
  · have := (ir _ _ ((smoothness_elimination_density.K.theta_submodule D).pow_mem (hz i) (b * j)) (smoothness_elimination_density.K.mvPoly_eval_analytic (RingHom.id ℂ) hz (∑ a, t a • P a)) fun y m =>
      mul_left_cancel₀ (pow_ne_zero j (vec_concat y m)) (by
        simpa [Finset.mul_sum, mul_left_comm] using congrFun e ⟨y, m⟩)).resolve_left (fun o => pow_ne_zero _ hi (o _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)) y y.2
    simpa using this
  · rw [mul_assoc _ (p ^ _), ← mul_pow]
    gcongr
    rw [mul_add]
    omega

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
