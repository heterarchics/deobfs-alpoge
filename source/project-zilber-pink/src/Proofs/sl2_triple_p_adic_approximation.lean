import Proofs.sl2_subgroup_invariance
import Proofs.exp_closure_submonoid
import Proofs.descent_approximation
import Proofs.polynomial_growth_valuation_injectivity

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
open Matrix Filter Topology almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.p_adic_complete_regular MeasureTheory RealInnerProductSpace
open W (height_growth_structure over_morphism_component_properties integrality_conditions_main compatible_subring_structure section_data)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2 (rho_structure)
open H.valuation_injectivity_ring_hom (polynomial_growth_power)

theorem p_adic_approximation_main_sl2_triple_approximation {D : data_bundle_almost_complex_lattice_automorphic} {r : ℕ} [hr : Fact r.Prime] [gp : Fact gl_n_over_l] (tau : main_approximation_property_padic_exponential_subring_norm) (matrix_eval_at_one : density_of_submonoid_orbit) (map_preserves_matrix : nilpotent_exp_approximation) (sp : W.irreducibility_and_nonzero D) (ackermann_growth_bound_theta_height_main_proofs : 16 ≤ r) {Z}
    (T : irreducible_triple_structure D Z) {ν : sq_matrix D.n ℚ_[r] → ℝ → Prop} {b : ℝ} (n1 : ν 1 1) (shift_two : ∀ g a k b, ν g a → ν k b → ν (g * k) (a * b))
    (degree_triple : ∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (root_group_element D (t • Z i j)) b) (hu : ∀ α ∈ submodule_extension_structure D r 3, over_morphism_component_properties α ∈ height_growth_structure D) {y} (hy : y ∈ D.X)
    (h : special_matrix_group D) {c c' V R E W : ℕ} (one_le_y_x : evaluation_norm_bound D y y ≤ c') (E2 : 16 * c' * W + 2 ≤ E)
    (op : ∀ g : special_matrix_group D, coercion_difference D y (g.1 *ᵥ y) ≤ c ^ 2 → growth_bound_structure (D.real_quadratic_operator y) R g.1 ∧ growth_bound_structure (D.real_quadratic_operator y) R g⁻¹.1)
    (combine_tori : ∀ x, x = y ∨ x = h.1 *ᵥ y → ∀ γ ∈ D.tag_of 3, γ ≠ 1 → 1 ≤ W * coercion_difference D x (multiplicative_action_instance γ x)) {p : ℕ → vec_2 D.n ℝ} {m : ℕ → ℕ}
    (v1 : ∀ y ∈ D.X, ∃ γ ∈ D.tag_of 3, ∃ i, 0 < m i ∧ compatible_subring_structure D 1 (multiplicative_action_instance γ y) (p i))
    (v2 : ∀ i, p i ∈ D.X ∧ ∀ y, compatible_subring_structure D 1 y (p i) → m i ≤ {γ ∈ D.tag_of 3 | compatible_subring_structure D c (multiplicative_action_instance γ y) (p i)}.encard)
    (v3 : ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ V) {j : ℕ}
    (hj : 2 * ((2 * ((2 * D.n ^ 4 * R * E + 1) * R) + 1) ^ D.n) ^ D.n * V < 2 ^ j) :
    ∃ α ∈ submodule_extension_structure D r 3, ∃ g, ν g ((b ^ 4) ^ (j + 1)) ∧ ‖le_pow_base_bound ℚ_[r] α‖ ≤ ‖g‖ + 1 ∧
      ∀ v, evaluation_norm_bound D (h.1 *ᵥ y) ((over_morphism_component_properties α - h.1) *ᵥ v) ≤ (4 / E) ^ 2 * evaluation_norm_bound D y v := by
  letI : MeasurableSpace (special_matrix_group D) := borel _
  haveI : BorelSpace (special_matrix_group D) := ⟨rfl⟩
  obtain ⟨N, hN⟩ := exists_norm_for_posdef (X_mem_domain_of_L hy).2
  have lie_adjugation_intertwining : (16 * c' * W + 2 : ℝ) ≤ E := by exact_mod_cast E2
  have A_succ2_E1 : (2 : ℝ) ≤ E := le_trans (by simp; positivity) lie_adjugation_intertwining
  have mu_prime_at_base : (0 : ℝ) < E := by linarith
  have nn : ∀ v, 0 ≤ evaluation_norm_bound D y v := fun v => (X_mem_domain_of_L hy).2.posSemidef.dotProduct_mulVec_nonneg v
  have om : ∀ (A) (a : ℝ) v, N A ≤ a → evaluation_norm_bound D y (A *ᵥ v) ≤ a ^ 2 * evaluation_norm_bound D y v := fun A a v l =>
    (hN.op A v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hN.nn A) l 2) (nn v))
  obtain ⟨κ, hκ⟩ : ∃ κ : special_matrix_group D → ℝ, ∀ g, κ g = max 0 (1 - E * N (g.1 - 1)) := ⟨_, fun _ => rfl⟩
  have matrix_right_inverse : Continuous κ := funext hκ ▸ continuous_const.max (continuous_const.sub (continuous_const.mul
    (hN.matrix_entry_bound_conjTranspose.comp (continuous_subtype_val.sub continuous_const))))
  have matrix_left_inverse : ∀ g, κ g ≠ 0 → N (g.1 - 1) < 1 / E := fun g n => (lt_div_iff₀' mu_prime_at_base).2 (by_contra fun l =>
    n ((hκ g).trans (max_eq_left (by linarith))))
  have unit_shift_lemma : ∀ g, 0 ≤ κ g ∧ κ g ≤ 1 := fun g => hκ g ▸ ⟨le_max_left _ _, max_le zero_le_one (by nlinarith [hN.nn (g.1 - 1)])⟩
  have kappa_injective : κ 1 ≠ 0 := by rw [hκ, show (1 : special_matrix_group D).1 - 1 = 0 from sub_self _, hN.z]; simp
  have pair_four_eq_neg_2 : HasCompactSupport κ := .intro ((gp.out D).1.isClosedEmbedding_subtypeVal.isCompact_preimage
    (((gp.out D).2.2.2.2 y hy).1 ((1 / E) ^ 2 * evaluation_norm_bound D y y))) fun g n => by_contra fun z => n ⟨g.2, by
      simpa only [sub_mulVec, one_mulVec, coercion_difference] using om _ _ y (matrix_left_inverse g z).le⟩
  have K_difference_in_span : ∀ (g w x : special_matrix_group D) v, κ x ≠ 0 → κ (g⁻¹ * w * x) ≠ 0 → evaluation_norm_bound D (g.1 *ᵥ y) ((w.1 - g.1) *ᵥ v) ≤ (4 / E) ^ 2 * evaluation_norm_bound D y v :=
    fun g w x v a b => by
    rw [show w.1 - g.1 = g.1 * ((g⁻¹ * w).1 - 1) by
      rw [mul_sub, mul_one]; exact congrArg (·.1 - g.1) (mul_inv_cancel_left g w).symm, ← mulVec_mulVec, gamma_invariance, div_eq_mul_one_div]
    exact om _ _ v (hN.Z_satisfies_relation (one_div_le_one_div_of_le two_pos A_succ2_E1) (matrix_left_inverse x a) (matrix_left_inverse _ b))
  have fr : ∀ g : special_matrix_group D, g = 1 ∨ g = h → ∀ γ ∈ subgroup_from_level_set_M D 3, ∀ x, κ x ≠ 0 → κ (g⁻¹ * γ * g * x) ≠ 0 → γ = 1 := by
    rintro g e w ⟨γ, m, hw⟩ x a b
    by_contra n
    have l := combine_tori (g.1 *ᵥ y) (by rcases e with rfl | rfl; exacts [.inl (one_mulVec y), .inr rfl]) γ m fun e =>
      n (Subtype.ext (hw.trans ((congrArg (gl_int_to_matrix_R ℝ) e).trans gl_int_to_matrix_R_one)))
    rw [mul_assoc g⁻¹] at b
    have u := K_difference_in_span g (w * g) x y a b
    rw [sub_mulVec, show (w * g).1 *ᵥ y = multiplicative_action_instance γ (g.1 *ᵥ y) from (mulVec_mulVec y w.1 g.1).symm.trans (congrArg (· *ᵥ g.1 *ᵥ y) hw)] at u
    replace l := l.trans (mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left one_le_y_x (sq_nonneg _))) (Nat.cast_nonneg W))
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ (by positivity)] at l
    nlinarith
  have : DiscreteTopology (subgroup_from_level_set_M D 3) := discreteTopology_of_isOpen_singleton_one (by
    rw [show ({1} : Set (subgroup_from_level_set_M D 3)) = {γ | κ γ.1 ≠ 0} from Set.ext fun γ => ⟨fun e : γ = 1 => e ▸ kappa_injective, fun e =>
      Subtype.ext (fr 1 (.inl rfl) γ γ.2 1 kappa_injective (by simpa using e))⟩]
    exact isOpen_ne_fun (matrix_right_inverse.comp continuous_subtype_val) continuous_const)
  obtain ⟨F, fd, fiber_measure_def⟩ := existence_of_fundamental_domain_with_measure_bound Measure.haar hu hy v1 v2 v3
  replace fiber_measure_def := fiber_measure_def.trans (mul_le_mul_left (tensor_step_sup Measure.haar hN (U := {g | 1 / 2 ≤ κ g}) (M := 2 * D.n ^ 4 * R * E + 1) (Nat.succ_pos _) op
    fun g l => (hκ g).ge.trans' (le_max_of_le_right (by
      rw [← div_eq_mul_inv, mul_div_assoc', le_div_iff₀ (by positivity)] at l
      push_cast at l
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * D.n ^ 4 * R * E + 1 by positivity)
      nlinarith [mul_le_mul_of_nonneg_left l mu_prime_at_base.le]))) _)
  generalize ((2 * ((2 * D.n ^ 4 * R * E + 1) * R) + 1) ^ D.n) ^ D.n = K at hj fiber_measure_def
  have fin : K * Measure.haar {g | 1 / 2 ≤ κ g} * V ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ((measure_mono fun g (a : _ ≤ _) =>
    subset_tsupport κ (one_half_pos.trans_le a).ne').trans_lt pair_four_eq_neg_2.isCompact.measure_lt_top).ne) (by simp)
  obtain ⟨Q, k, e, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := rep _ Measure.haar (subgroup_from_level_set_M D 3) (subgroup_from_alpha_set D r) (fun j => subgroup_from_level_set_M D (3 * r ^ j)) F κ (mem_filter_decreasing dvd_rfl) rfl
    (fun i j l g m => m.imp fun γ => And.imp_left fun a => set_antitone_in_M (mul_dvd_mul_left 3 (pow_dvd_pow r l)) a) (relative_index_nonzero_and_conjugation_convergence (by omega) hu) fd
    (fiber_measure_def.trans_lt fin.lt_top) matrix_right_inverse pair_four_eq_neg_2 unit_shift_lemma
  have := finsupp_of_tuple (subgroup_from_level_set_M D 3)
  have ackermann_13 : 0 < Measure.haar.real F := ENNReal.toReal_pos (fd.measure_ne_zero (NeZero.ne _)) (fiber_measure_def.trans_lt fin.lt_top).ne
  have s1 : 1 ≤ 2 * K * V * ⟪k 1, e⟫ := le_of_mul_le_mul_right (by
    have a := ENNReal.toReal_mono fin fiber_measure_def
    have b := mul_meas_ge_le_integral_of_nonneg (μ := Measure.haar) (.of_forall fun g => (unit_shift_lemma g).1)
      (matrix_right_inverse.integrable_of_hasCompactSupport pair_four_eq_neg_2) (1 / 2)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at a
    rw [mul_assoc, (four_arg_typed_product 1).2.1]
    nlinarith [mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ K * V by positivity)]) ackermann_13
  obtain ⟨a, a1, a2, a3⟩ := existence_of_rational_homomorphism hu
  obtain ⟨δ, g, d1, d2⟩ := convex_combination_probabilistic_independence_bounds_3 tau matrix_eval_at_one map_preserves_matrix sp ackermann_growth_bound_theta_height_main_proofs T n1 shift_two degree_triple a a2 Q (by simpa only [a3] using q_bracket_bound) pm_identity ev_negation_identity (u := k 1) (v := k h) (j := j)
    (fun w j f d => ((four_arg_typed_product 1).2.2.2 h).2 w j (by simpa only [a3] using f) (Subtype.dense_iff.2 (d.trans (closure_mono (by
      rintro _ ⟨_, ⟨δ, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨δ, m, rfl⟩, (a1 δ).symm⟩))))) (by
      have bound_iterated := (four_arg_typed_product 1).2.2.1 (fr 1 (.inl rfl))
      have k_leq_R_bound := (four_arg_typed_product h).2.2.1 (fr h (.inr rfl))
      rw [mul_right_cancel₀ ackermann_13.ne' ((four_arg_typed_product h).2.1.trans (four_arg_typed_product 1).2.1.symm)] at k_leq_R_bound
      have card_le_two_pow_T : (2 * K * V : ℝ) < 2 ^ j := by exact_mod_cast hj
      have block_matrix_assembly : 0 < ⟪k 1, e⟫ := pos_of_mul_pos_right (one_pos.trans_le s1) (by positivity)
      nlinarith [sq_nonneg (‖k 1‖ - ‖k h‖), mul_lt_mul_of_pos_right card_le_two_pow_T (mul_pos block_matrix_assembly block_matrix_assembly), mul_le_mul_of_nonneg_right s1 block_matrix_assembly.le])
  obtain ⟨γ, m, γ', m', x, x1, c0_prime_bound⟩ := ((four_arg_typed_product 1).2.2.2 h).1 δ d1
  have z : ∀ ε : subgroup_from_alpha_set D r, ε.1 ∈ subgroup_from_level_set_M D 3 → ‖le_pow_base_bound ℚ_[r] (a ε)‖ ≤ 1 := fun ε m => ((a3 3 ε).1 m).elim fun γ e => by
    rw [← e.2, show le_pow_base_bound ℚ_[r] (map_int_to_rat γ) = integer_cast_bound_at_level ℚ_[r] γ.1 from rat_cast_int_matrix_compat _]; exact nz _
  obtain ⟨ε, rfl⟩ : ∃ ε : subgroup_from_alpha_set D r, ε.1 = γ := ⟨⟨γ, mem_filter_decreasing dvd_rfl m⟩, rfl⟩
  obtain ⟨ε', rfl⟩ : ∃ ε : subgroup_from_alpha_set D r, ε.1 = γ' := ⟨⟨γ', mem_filter_decreasing dvd_rfl m'⟩, rfl⟩
  refine ⟨a (ε' * δ * ε), (a2 _).2 ⟨_, rfl⟩, g, d2.1, ?_, fun v => ?_⟩
  · rw [map_mul, map_mul, map_mul, map_mul]
    exact (fiber_norm_scaling (z ε m) _).trans ((coordinate_cell (z ε' m') _).trans ((norm_le_insert' _ g).trans (add_le_add_right d2.2.le _)))
  rw [show over_morphism_component_properties (a (ε' * δ * ε)) = _ from a1 _]
  exact K_difference_in_span h _ x v x1 (by rwa [mul_one] at c0_prime_bound)

theorem seminorm_group_action_bound (proj_second_component : domain_regular_axiom) (gp : gl_n_over_l) (num : ackermann_growth_bounds_3) (fromBlocks_anti_commutator_with_J : spectral_and_orbit_bound) (property_downward : descent_approximation_framework.joint_property_prop) (tr : lie_algebra_padic_definitions) (theta_specialization : isomorphism_existence) (gamma_existence_2 : matrix_quadratic_form_bounds.self_referential_property) (choice_q_H_pi_bound : matrix_quadratic_form_bounds.symplectic_action_axiom) (matrix_eval_at_one : density_of_submonoid_orbit)
    (map_preserves_matrix : nilpotent_exp_approximation) (atom_2 : covering_bound_for_group_action) : bounded_element_norm_inequality := by
  intro D₀ y₀ t₀ cut n
  obtain ⟨s₀, -, linear_form_in_ideal, y0_in_domain_X⟩ := cut.exists_decomposition
  obtain ⟨r, hr, ackermann_growth_bound_theta_height_main_proofs, Z₀, T₀⟩ := prime_field_solution_existence linear_form_in_ideal
  obtain ⟨abs_le_one_cases, quarter_min⟩ := toAffine_a3_eq_phi_a3 T₀
  obtain ⟨d, coefficient_true_branch⟩ := perturbed_point num tr theta_specialization s₀ y0_in_domain_X n
  obtain ⟨c1, -, num⟩ := num n
  obtain ⟨c2, fromBlocks_anti_commutator_with_J⟩ := fromBlocks_anti_commutator_with_J n
  obtain ⟨main_result_step_three, atom_2⟩ := atom_2 n
  have := Fact.mk gp
  have k := matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2.rho_structure.const
  have i := matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2.rho_structure.identity_is_polynomial_growth
  have pE := (((k (16 * c1)).mul (polynomial_growth_power c2 (i.add ((k 2).mul (polynomial_growth_power 2 ((k d).mul i)))))).add (k 2)).add ((k 16).mul i)
  obtain ⟨c, hc⟩ := (((polynomial_growth_power (abs_le_one_cases * 4) ((k 4).mul (((k 2).mul (polynomial_growth_power n (polynomial_growth_power n (((k 2).mul ((((k (2 * n ^ 4 * (1 + main_result_step_three) ^ c1)).mul pE).add
    (k 1)).mul (k ((1 + main_result_step_three) ^ c1)))).add (k 1))))).mul (polynomial_growth_power main_result_step_three i)))).mul (polynomial_growth_power abs_le_one_cases i)).add (k 1)).mul (k r)
  refine ⟨c, (), trivial, fun D ι X t sp le b _ Z h hh real_commutation_property => ?_⟩
  obtain ⟨Z', ν, T, n1, shift_two, degree_triple, square_cubic_bound⟩ := quarter_min D ι X b
  replace coefficient_true_branch := coefficient_true_branch D ι X sp le b
  replace fromBlocks_anti_commutator_with_J := fromBlocks_anti_commutator_with_J D X le sp b.2.2.2.2.1 3
  obtain ⟨p, m, v1, v2, v3⟩ := atom_2 D X le sp b.2.2.2.2.1
  have hu := fun α => map_into_target_under_integral_condition (r := r) (α := α) (by omega) fun α q => property_downward D α q sp
  replace hc := hc (X + Z + 2) (by omega)
  generalize integrality_conditions_main ι y₀ = y at coefficient_true_branch real_commutation_property ⊢
  have hy := coefficient_true_branch.1
  have nn : ∀ v, 0 ≤ evaluation_norm_bound D y v := fun v => (X_mem_domain_of_L hy).2.posSemidef.dotProduct_mulVec_nonneg v
  dsimp only at hc
  generalize hW : (X + Z + 2 + 2 * (d * (X + Z + 2)) ^ 2) ^ c2 = W at hc
  generalize hE : 16 * c1 * W + 2 + 16 * (X + Z + 2) = E at hc
  generalize hY : 2 * ((2 * ((2 * n ^ 4 * (1 + main_result_step_three) ^ c1 * E + 1) * (1 + main_result_step_three) ^ c1) + 1) ^ n) ^ n * (X + Z + 2) ^ main_result_step_three = Y at hc
  have op : ∀ x ∈ D.X, ∀ x' ∈ D.X, coercion_difference D x' x ≤ main_result_step_three ^ 2 → ∀ v, 0 ≤ evaluation_norm_bound D x' v → evaluation_norm_bound D x v ≤ ((1 + main_result_step_three) ^ c1 : ℕ) ^ 2 * evaluation_norm_bound D x' v :=
    fun x a x' b l v p => ((num D le x a x' b).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (le_trans (by
      have := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg main_result_step_three, l⟩
      push_cast; gcongr) (le_self_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) two_ne_zero)) p)
  have combine_tori : ∀ (Z' : ℕ) x, section_data D Z' x → X + Z' + 2 ≤ X + Z + 2 + 2 * (d * (X + Z + 2)) ^ 2 → ∀ γ ∈ D.tag_of 3, γ ≠ 1 →
      1 ≤ W * coercion_difference D x (multiplicative_action_instance γ x) := fun Z' x a l γ m n => (((fromBlocks_anti_commutator_with_J Z' x a).2 γ m n dvd_rfl).1).trans (mul_le_mul_of_nonneg_right
    (by rw [← hW]; exact_mod_cast Nat.pow_le_pow_left l c2) ((X_mem_domain_of_L a.1).2.posSemidef.dotProduct_mulVec_nonneg _))
  obtain ⟨α, a1, g, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := p_adic_approximation_main_sl2_triple_approximation (main_approximation_holds gamma_existence_2 choice_q_H_pi_bound) matrix_eval_at_one map_preserves_matrix sp ackermann_growth_bound_theta_height_main_proofs T n1 shift_two degree_triple hu hy ⟨h, hh⟩ (c := main_result_step_three) (V := (X + Z + 2) ^ main_result_step_three)
    (R := (1 + main_result_step_three) ^ c1) (E := E) (W := W) (num D le y hy y hy).2.2.2.2.2.2.1 (by omega) (fun g l => by
      have gy := (gamma_in_level3_implies_L_property g).2 y hy
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have := op y hy _ gy (((proj_second_component D y hy).2.2.1 _ gy).2.2.1 ▸ l) (g.1 *ᵥ v)
        rw [gamma_invariance] at this
        exact this (nn v)
      exact (group_action_analytic_chart_data.rho_structure.diag_inv_congruence (gamma_in_level3_implies_L_property g).1 y v).ge.trans (op _ gy y hy l v (nn v)))
    (fun x e => e.elim (fun e => e ▸ combine_tori _ y coefficient_true_branch (by
      have : 2 * (d * X) ^ 2 ≤ 2 * (d * (X + Z + 2)) ^ 2 := by gcongr; omega
      omega)) fun e => e ▸ combine_tori Z _ real_commutation_property (by omega)) v1 v2 (fun s => (v3 s).trans (by push_cast; gcongr; simp))
    (j := Nat.log 2 Y + 1) (lt_of_le_of_lt (by
      rw [← hY]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow (pow_le_pow (by gcongr) (by omega) le)
        (Nat.one_le_pow _ _ (by omega)) le))) (Nat.lt_pow_succ_log_self one_lt_two Y))
  refine ⟨α, ⟨member_implies_condition a1, hu α a1, (norm_bound_implies_membership a1 (Nat.succ_ne_zero _) (a3.trans ?_)).imp fun q h => ⟨h.1, h.2.1.trans hc, h.2.2⟩⟩, fun v => ?_⟩
  · have : ((2 ^ abs_le_one_cases) ^ 4) ^ (Nat.log 2 Y + 1 + 1) * (X + 2) ^ abs_le_one_cases ≤ (4 * Y) ^ (abs_le_one_cases * 4) * (X + Z + 2) ^ abs_le_one_cases := by
      have := Nat.pow_log_le_self 2 (show Y ≠ 0 by rw [← hY]; positivity)
      rw [← pow_mul 2, pow_right_comm]
      gcongr <;> omega
    rw [Nat.cast_succ]
    exact add_le_add_left ((square_cubic_bound g _ a2).trans (by exact_mod_cast this)) 1
  have A_succ2_E1 : (16 * Z + 1 : ℝ) ≤ E := by exact_mod_cast (by omega : 16 * Z + 1 ≤ E)
  have edge_valuation_dichotomy : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  refine (mul_le_mul_of_nonneg_left (a_le_t_minus_invR_times_J_with_Q v) edge_valuation_dichotomy).trans (mul_assoc _ _ (evaluation_norm_bound D y v) ▸ mul_le_of_le_one_left (nn v) ?_)
  rw [div_pow, mul_div_assoc', div_le_one (pow_pos (by linarith) 2)]
  nlinarith

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
