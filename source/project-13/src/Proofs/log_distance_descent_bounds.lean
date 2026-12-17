import Proofs.sieve_bilinear_implication
import Proofs.q_power_monotonicity

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.E.ultrafilter_data (pair_bounded_nontrivial)
open bounded_height_framework.G (partition_block is_norm_on_R2)

private theorem log_distance_lower_bound_main_estimates_and_descent {A : masking_structure} {c : ℝ} (hL : entropy_admissibility A c) {q : Nat.Primes} {p : A.X q}
    (hp : (A.prime_subgroup q).atom_2 p = 0) {T T' : A.M.Sub Unit} (total_coeff_degree : A.degree_2 T' = A.degree_2 T) :
    A.submodule_e q p T - Real.log (q : ℕ) * (√(valued_lattice.join_meet_val_diff T T') * dist p chain_of_boxes.o) ≤ A.submodule_e q p T' := by
  have h := (hL.twist.realized_L_lipschitz q p p hp hp).2.2 T T'
  have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 nonvanishing_log_representation
  rw [mul_sub] at hb
  simp only [masking_structure.submodule_e, total_coeff_degree]
  linarith

private theorem scaled_log_inequality {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hN : K.parameter_bounds_structure) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.scaled_lambda 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by have := hN.q_pow_pos 15; positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have nonvanishing_log_representation : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have z_sub_x_ne_zero : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have h_m_bound_2 := (hN.q_pow_pos 8).ne'
  have mul_le_scaled_2 := (hN.q_pow_pos 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg nonvanishing_log_representation hr0) (by have := hN.q_pow_pos 15; positivity)
    _ = K.scaled_lambda 7 * K.J := by
        rw [growth_data_sorting_network_permutation_bounds.scaled_lambda, growth_data_sorting_network_permutation_bounds.lam, z_sub_x_ne_zero]
        field_simp

private theorem distance_upper_bound_main_estimates_and_descent (level_weight : finite_evaluation_and_pair_bound) {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : main_data_structure_sieve_bilinear_intersection_axioms_3 K dep τ) (hN : K.parameter_bounds_structure)
    (hS : monomial_kind K dep τ) {T T' : A.M.Sub Unit} {U : trivial_module_condition K dep}
    (h : a.growth_bounds_and_global_properties T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.growth_bounds_and_global_properties T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    valued_lattice.join_meet_val_diff T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.hundred_times_pow_Q_le_pow_Q_nat (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (level_weight a hN hS).2 T T' U _ _ 3 3 h h' hc
  have h_div_le_self : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.q_pow_pos 32) (hN.pow_Q_monotone (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 :=
    hN.div_pow_Q_antitone zero_le_one (by norm_num)
  have t_pow_bound : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.q_pow_pos 30) (hN.pow_Q_monotone (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.q_pow_pos 32)).le
  linarith

private theorem weighted_sum_bound_main_estimates_and_descent_3 {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hN : K.parameter_bounds_structure) :
    K.scaled_lambda 4 * K.J + K.scaled_lambda 7 * K.J + K.scaled_lambda 10 * K.J ≤ K.scaled_lambda 2 * K.J := by
  have h1 := hN.w_antitone (i := 4) (j := 7) (by norm_num)
  have h2 := hN.w_antitone (i := 7) (j := 10) (by norm_num)
  have h3 := hN.w_strict_shrink (i := 2) (j := 4) (by norm_num)
  have h4 := hN.w_pos 4
  have h := mul_le_mul_of_nonneg_right (show K.scaled_lambda 4 + K.scaled_lambda 7 + K.scaled_lambda 10 ≤ K.scaled_lambda 2 by linarith)
    hN.j_positive.le
  rw [add_mul, add_mul] at h
  exact h

theorem main_result_21 : implication_chain_o_sieve_bilinear_intersection_axioms := by
  intro _ level_weight total_variation_distance A n ι _ _ K dep τ a hN hS V z x hz hx p_j_eq_two_false
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  have hL := K.S.f_is_additive
  set l := V.tag_of x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have lin_form_lower_bnd : -(K.scaled_lambda 4 * K.J) ≤ A.submodule_e a.q a.Λ T₀ := V.kernel_trivial_on_subspace _ _ _ hb
  have hadm : ∀ w, a.good_sequence_properties w → coefficient_growth_bound_sieve_bilinear_intersection_axioms K a.q a.algebraic_structure_data_centralizer_adjoin_approximation 2 w := fun w hw l I => by
    have h1 := hw l I
    have hX : 0 ≤ ((a.q : ℕ) : ℝ) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by positivity
    push_cast at h1 ⊢
    linarith
  have h_good_seq_props : a.good_sequence_properties 0 := fun i I => by
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := total_variation_distance a hN hS V
  have house_one_le_one_house_function_and_theta_polynomials : ∀ T, A.act_on_subgroup (a.mv 0) T = T := fun T => by
    rw [a.action_fixes_zero]
    exact A.base_tag_true.one Unit T
  have h_intro_32 : A.sub_module_closure_inductive T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.twisted_step_bound 0 (hadm 0 h_good_seq_props))).1.1
    rwa [house_one_le_one_house_function_and_theta_polynomials] at this
  have hinv : ∀ g : exists_renaming_subgroup, A.submodule_e a.q (g • a.Λ) (A.act_on_subgroup g T₀) = A.submodule_e a.q a.Λ T₀ :=
    fun g => (hL.twist.inv a.q g a.Λ).1 T₀ h_intro_32
  have total_coeff_degree : ∀ g : exists_renaming_subgroup, A.degree_2 (A.act_on_subgroup g T₀) = A.degree_2 T₀ := fun g => A.annihilator_group_action_invariant g h_intro_32
  have hvol : ∀ g : exists_renaming_subgroup, (A.prime_subgroup a.q).atom_2 (g • a.Λ) = 0 :=
    fun g => (A.degree_scalar_mult a.q g a.Λ).1.trans a.atom_2
  have hsum := weighted_sum_bound_main_estimates_and_descent_3 hN
  have left_kernel_of_one_minus_eps := hN.j_positive
  have w_pos_seven := hN.w_pos 7
  have h_e_le_e_pow_10 := hN.w_pos 10
  have mul_pos_kernel := mul_pos h_e_le_e_pow_10 left_kernel_of_one_minus_eps
  change -(K.scaled_lambda 2 * K.J) ≤ A.submodule_e a.q (a.mv z • a.Λ) (A.act_on_subgroup (a.mv x.y) T₀)
  rcases p_j_eq_two_false with hy | ⟨hy, hst⟩ | ⟨norm_nonneg_z, aeval_homogeneous_scaling_span_integrality_transcendence⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, house_one_le_one_house_function_and_theta_polynomials]
    have analytic_approx := (hv1 (a.mv z) z x.s x.t l hW (a.twisted_step_bound z (hadm z hz))).2 hst
    have valuation_subring_integral_2 := (hv1 (a.mv 0) 0 x.s x.t l hW (a.twisted_step_bound 0 (hadm 0 h_good_seq_props))).2 hst
    rw [house_one_le_one_house_function_and_theta_polynomials] at valuation_subring_integral_2
    have hd : valued_lattice.join_meet_val_diff (A.act_on_subgroup (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 :=
      distance_upper_bound_main_estimates_and_descent level_weight a hN hS analytic_approx valuation_subring_integral_2
    have hc := log_distance_lower_bound_main_estimates_and_descent hL (hvol (a.mv z)) (T := A.act_on_subgroup (a.mv z) T₀) (T' := T₀)
      (total_coeff_degree (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) chain_of_boxes.o = dist a.Λ chain_of_boxes.o := by
      calc dist (a.mv z • a.Λ) chain_of_boxes.o = dist (a.mv z • a.Λ) (a.mv z • (chain_of_boxes.o : A.X a.q)) := by
            rw [(A.degree_scalar_mult a.q (a.mv z) chain_of_boxes.o).2]
        _ = dist a.Λ chain_of_boxes.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) chain_of_boxes.o ≤
        (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.realized_L_lipschitz
    have hm : Real.log (a.q : ℕ) * (√(valued_lattice.join_meet_val_diff (A.act_on_subgroup (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) chain_of_boxes.o) ≤ K.scaled_lambda 7 * K.J := scaled_log_inequality hN hd dist_nonneg hlip
    clear hv1 analytic_approx valuation_subring_integral_2 hlip hdist hinv total_coeff_degree hvol house_one_le_one_house_function_and_theta_polynomials h_intro_32
    linarith
  · rw [norm_nonneg_z, a.action_fixes_zero, one_smul]
    obtain ⟨h, h_div_case, hoff⟩ := a.small x.y aeval_homogeneous_scaling_span_integrality_transcendence
    have height_product_bound := (hv1 h x.y x.s x.t l hW hoff).1
    have h_threshold_le_t := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.twisted_step_bound x.y (hadm _ hxa))).1
    have hd : valued_lattice.join_meet_val_diff (A.act_on_subgroup h T₀) (A.act_on_subgroup (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      distance_upper_bound_main_estimates_and_descent level_weight a hN hS height_product_bound h_threshold_le_t
    have hc := log_distance_lower_bound_main_estimates_and_descent hL a.atom_2 (T := A.act_on_subgroup h T₀) (T' := A.act_on_subgroup (a.mv x.y) T₀)
      ((total_coeff_degree (a.mv x.y)).trans (total_coeff_degree h).symm)
    have hm := scaled_log_inequality hN hd dist_nonneg a.realized_L_lipschitz
    have homogeneous_component_preserved_under_move := (hL.twist.realized_L_lipschitz a.q a.Λ (h • a.Λ) a.atom_2 (hvol h)).1 (A.act_on_subgroup h T₀)
    rw [hinv, dist_comm] at homogeneous_component_preserved_under_move
    have alg_hom_result := (abs_le.1 homogeneous_component_preserved_under_move).1
    clear hv1 height_product_bound h_threshold_le_t hoff hinv total_coeff_degree hvol house_one_le_one_house_function_and_theta_polynomials h_intro_32 homogeneous_component_preserved_under_move
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system

namespace valuation_exp_bounds_2

theorem val_scalar_mul_valuation_exp_bounds_3 {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n) (k : ℤ) (f : K.C → ℤ) :
    K.val (fun I => k * f I) = (k : A.computable_with_exp_bound) * K.val f := by
  simp only [growth_data_sorting_network_permutation_bounds.val, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem exp_bound_from_log_inequality {A : masking_structure} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds A n} (hK : K.parameter_bounds_structure) {Q' : ℕ} (hQ : K.Q ^ 13 ≤ Q')
    {q x : ℝ} (hq : 0 < q) (e : ℕ) (h : (Q' : ℝ) * (x - e * Real.log q) ≤ K.J) :
    Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have h_q_prime_pos : (0 : ℝ) < (Q' : ℝ) := (hK.q_pow_pos 13).trans_le hQR
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hK.j_positive (hK.q_pow_pos 13)).le
  have h1 : x - e * Real.log q ≤ K.J / (K.Q : ℝ) ^ 13 :=
    ((le_div_iff₀' h_q_prime_pos).2 h).trans (div_le_div_of_nonneg_left hK.j_positive.le (hK.q_pow_pos 13) hQR)
  have h2 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hK.div_pow_Q_antitone hK.j_positive.le (by norm_num)
  calc Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ Real.exp (e * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
        Real.exp_le_exp.2 (by linarith)
    _ = q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq]

end valuation_exp_bounds_2

theorem alias_main_estimates_and_descent_2 : condition_d_as_auxiliary_vanishing := by
  classical
  intro A T K a Q' M decode_dyadic_level y e hK hQ rules_z hι hV
  have hN := hK.num
  have zero_character_bounded_denominator : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have nonvanishing_log_representation : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  obtain ⟨m, c', hm0, hm, hc'⟩ :=
    hK.small_set_annihilator (Fin decode_dyadic_level.length × T.ι) (fun p => y (decode_dyadic_level.get p.1) p.2) (by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul rules_z hι)
  let d : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ decode_dyadic_level then c' ((List.mem_iff_get.1 h).choose, l) else 0
  have hd : ∀ v ∈ decode_dyadic_level, ∀ l, m * y v l = K.val (d v l) ∧ (y v l = 0 → d v l = 0) ∧
      ∀ I, |(d v l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + log_house (y v l)) := by
    intro v boolean_component_weight l
    have hs := (List.mem_iff_get.1 boolean_component_weight).choose_spec
    have := hc' ((List.mem_iff_get.1 boolean_component_weight).choose, l)
    simp only [hs] at this
    simp only [d, boolean_component_weight, ↓reduceDIte]
    exact this
  have hb : ∀ v l I,
      |(d v l I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l I
    have hx := valuation_exp_bounds_2.exp_bound_from_log_inequality hN hQ zero_character_bounded_denominator (e v l) (hV.adm v l).2
    by_cases boolean_component_weight : v ∈ decode_dyadic_level
    · exact ((hd v boolean_component_weight l).2.2 I).trans hx
    · simp only [d, boolean_component_weight, ↓reduceDIte, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  have he : ∀ v l, e v l ≤ a.algebraic_structure_data_centralizer_adjoin_approximation l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.height_max_height_cardinality_instances l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.j_positive.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.algebraic_structure_data_centralizer_adjoin_approximation l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 nonvanishing_log_representation
  refine ⟨m, fun v l I => ((a.q : ℕ) : ℤ) ^ (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l) * d v l I,
    ⟨⟨hm0, hm⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v boolean_component_weight => ?_, fun v boolean_component_weight l => ?_⟩⟩
  ·
    show |(((((a.q : ℕ) : ℤ) ^ (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l) * d v l I : ℤ)) : ℝ)| ≤
      ((1 : ℕ) : ℝ) * (((a.q : ℕ) : ℝ) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
    push_cast
    rw [one_mul, abs_mul, abs_of_nonneg (pow_nonneg zero_character_bounded_denominator.le _)]
    calc ((a.q : ℕ) : ℝ) ^ (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l) * |(d v l I : ℝ)|
        ≤ ((a.q : ℕ) : ℝ) ^ (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l) *
            (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) :=
          mul_le_mul_of_nonneg_left (hb v l I) (pow_nonneg zero_character_bounded_denominator.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.algebraic_structure_data_centralizer_adjoin_approximation l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [← mul_assoc, pow_sub_mul_pow _ (he v l)]
  ·
    have h0 : d v l = 0 := by
      by_cases boolean_component_weight : v ∈ decode_dyadic_level
      · exact (hd v boolean_component_weight l).2.1 hy
      · funext I
        simp only [d, boolean_component_weight, ↓reduceDIte, Pi.zero_apply]
    funext I
    simp [h0]
  ·
    have hs : e v = 0 := hV.small v boolean_component_weight
    refine ⟨d v, fun l I => ?_, ?_⟩
    · simpa [hs] using hb v l I
    · funext l I
      simp [hs, mul_comm]
  ·
    have h1 := (hd v boolean_component_weight l).1
    rw [valuation_exp_bounds_2.val_scalar_mul_valuation_exp_bounds_3, ← h1]
    push_cast
    ring

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.G (partition_block is_norm_on_R2)

namespace matrix_unit_factorization

variable {ι : Type} {dep : ι → ℕ}

def dep_lift_to_monoid {R : Type} [One R] (u : ι → R) : is_norm_on_R2 dep → R
  | (_, false) => 1
  | (β, true) => u (G.partition_block.fst_2 β)

theorem dep_lift_preserves_units {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : is_norm_on_R2 dep) :
    IsUnit (dep_lift_to_monoid u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _

theorem row_scale_preserves_det_ne_zero {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (witt_vector_over_Zp p))
    (c : σ → witt_vector_over_Zp p) (hc : ∀ α, IsUnit (c α)) (hw : matrix_submodule_retraction w) :
    matrix_submodule_retraction (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold matrix_submodule_retraction
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]

end matrix_unit_factorization

open matrix_unit_factorization in
theorem main_result_36 : condition_f_frame_to_modular_transform := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => dep_lift_to_monoid u α * P.2 (K.prodLift_x (is_norm_on_R2 dep) α l),
    row_scale_preserves_det_ne_zero _ _ (dep_lift_preserves_units hu) (((hR K).1 (is_norm_on_R2 dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.step_update dep y fun α l => dep_lift_to_monoid u α * P.2 (K.prodLift_x (is_norm_on_R2 dep) α l)) =
      Matrix.of fun α l => dep_lift_to_monoid u α * P.2 (module_element_from_integers K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.step_update, module_element_from_integers, dep_lift_to_monoid, ← hy]
      ring
    · rfl
  simp only [step_map_x, construct_submodule_family, algebraic_cocycle_data.scaled_y0, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).construct_jacket_instance.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (dep_lift_preserves_units hu))

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

private theorem parameter_lower_bounds_main_estimates_and_descent {n Q V U p r : ℕ} (hQ : 100 ≤ Q) (hV : 1 ≤ V) (hn : 0 < n)
    (hc : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    10000 ≤ U ∧ V ≤ U ∧ Q ≤ U ∧ r + 1 ≤ U := by
  have h_q_plus_one_bound : 1 ≤ Q := by omega
  have hB : 0 < (p + 1) ^ n * (r + 1) ^ n := by positivity
  have hA : Q ^ 100 * V ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_right _ hB
  have lam_ge_hundred : 0 < Q ^ 100 := by positivity
  have dvr_unique : V ≤ Q ^ 100 * V := Nat.le_mul_of_pos_left _ lam_ge_hundred
  have bounded_section_degree : Q ^ 100 ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  have h_q_ge_100 : Q ≤ Q ^ 100 := le_self_pow h_q_plus_one_bound (by norm_num)
  have h2 : 100 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
  have h2' : Q ^ 2 ≤ Q ^ 100 := Nat.pow_le_pow_right h_q_plus_one_bound (by norm_num)
  have hr : r + 1 ≤ (r + 1) ^ n := le_self_pow (by omega) hn.ne'
  have h_ih_result : (r + 1) ^ n ≤ (p + 1) ^ n * (r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
  have hAB : (p + 1) ^ n * (r + 1) ^ n ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  norm_num at h2
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem real_parameter_bounds {J u v x z : ℝ} (hu : 0 < u) (boolean_component_weight : v ≤ u ^ 4) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (hx : x ≤ z) (hz : z * u ^ 4 ≤ v * J) : x ≤ z ∧ z ≤ 2 * J ∧ z ≤ v * J / u ^ 4 := by
  have eta_in_interval : 0 < u ^ 4 := by positivity
  have h1 : z ≤ v * J / u ^ 4 := (le_div_iff₀ eta_in_interval).2 hz
  have h2 : v * J / u ^ 4 ≤ J := by
    rw [div_le_iff₀ eta_in_interval, mul_comm J]
    exact mul_le_mul_of_nonneg_right boolean_component_weight left_kernel_of_one_minus_eps
  exact ⟨hx, by linarith, h1⟩

private theorem bound_z_prime_and_product {W u x z z' : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp₁ : 4 * u ^ 4 ≤ 2 ^ p)
    (hp₂ : 2 ^ p ≤ 8 * u ^ 4) (xu4_le_z : 8 * x * u ^ 4 ≤ z) (h_witness_34 : z ≤ W)
    (hlo : z / 2 ^ p ≤ z') (hhi : z' ≤ z / 2 ^ p + 6 * x) :
    x ≤ z' ∧ z' * u ^ 4 ≤ W := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hap : z / 2 ^ p * 2 ^ p = z := div_mul_cancel₀ z h2p.ne'
  have norm_nonneg_z : 0 ≤ z := le_trans (by positivity) xu4_le_z
  have ha0 : 0 ≤ z / 2 ^ p := div_nonneg norm_nonneg_z h2p.le
  constructor
  · have h1 : x * 2 ^ p ≤ x * (8 * u ^ 4) := mul_le_mul_of_nonneg_left hp₂ hx
    have h2 : x * 2 ^ p ≤ z / 2 ^ p * 2 ^ p := by linarith
    have : x ≤ z / 2 ^ p := le_of_mul_le_mul_right h2 h2p
    linarith
  · have h1 : z / 2 ^ p * (4 * u ^ 4) ≤ z / 2 ^ p * 2 ^ p := mul_le_mul_of_nonneg_left hp₁ ha0
    have h2 : z' * u ^ 4 ≤ (z / 2 ^ p + 6 * x) * u ^ 4 :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    linarith

theorem main_result_condition_h_holds : condition_h_dyadic_partition_to_configuration_bound := by
  intro hL F _ _ n Q V U p j₀ J t G hP
  obtain ⟨hQ, hn, n_lt_q, hV, hUt⟩ := hP.q_lower_bound
  obtain ⟨hp₁, hp₂, -⟩ := hP.depth
  obtain ⟨left_kernel_of_one_minus_eps, -, -, -⟩ := hP.size
  obtain ⟨-, hKW, -⟩ := hP.level
  obtain ⟨hU, hVU, h_pow_le_2, ball_subset_x⟩ := parameter_lower_bounds_main_estimates_and_descent hQ (by omega) hn (hP.count G.r G.r_le)
  obtain ⟨hℓ, ell_r_le_ell_r⟩ := G.weight
  have hu : (10000 : ℝ) ≤ U := by exact_mod_cast hU
  have hu0 : (0 : ℝ) < U := by linarith
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have deriv_u_eq_one : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have h_vol_lower_bound : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have norm_sq_eq_2 : (n : ℝ) ≤ U := by exact_mod_cast n_lt_q.trans h_pow_le_2
  have h_reduce : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast ball_subset_x
  have hP₁ : 4 * (U : ℝ) ^ 4 ≤ 2 ^ p := by exact_mod_cast hp₁
  have hP₂ : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hp₂
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := (one_le_pow₀ hu1).trans hUt
  have analytic_approx : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ height_eq_one_when_in_ring
  have hV4 : (V : ℝ) ≤ (U : ℝ) ^ 4 := deriv_u_eq_one.trans (le_self_pow₀ hu1 (by norm_num))
  have hK : 4 ≤ E.main_result_estimates.exponent_bound_formula_main_result_estimates n * 530 := by
    unfold E.main_result_estimates.exponent_bound_formula_main_result_estimates
    omega
  have conjecture_main_2 : t ^ 4 ≤ J := (pow_le_pow_right₀ height_eq_one_when_in_ring hK).trans hKW
  have l_pos_pow5 : 100 * (U : ℝ) ^ 5 ≤ t :=
    calc 100 * (U : ℝ) ^ 5 ≤ U * (U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (U : ℝ) ^ 6 := by ring
      _ ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
      _ ≤ t := hUt
  have h_norm_sq_nonneg : t ≤ t ^ 2 := le_self_pow₀ height_eq_one_when_in_ring (by norm_num)
  have equiv_invariance : 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ J :=
    calc 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ t ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (l_pos_pow5.trans h_norm_sq_nonneg) (sq_nonneg t)
      _ = t ^ 4 := by ring
      _ ≤ J := conjecture_main_2
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (by positivity) equiv_invariance
  have h_mul_le_mul_2 : J ≤ V * J := le_mul_of_one_le_left j_squared_eq_neg_one (by linarith)
  have ut_sq_leq_u5t2 : (U : ℝ) * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hu1 (by norm_num)) (sq_nonneg t)
  have u_pow4_t2_le_u_pow5_t2 : (U : ℝ) ^ 4 * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have h_nonneg_prod_3 : 0 ≤ (U : ℝ) ^ 4 * t ^ 2 := by positivity
  have hW : 8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J := by linarith
  have hstart : ∀ i ∈ Finset.range (G.r + 1),
      8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J - (G.ℓ + 4 * t ^ 2) * i ∧
        V * J - (G.ℓ + 4 * t ^ 2) * i ≤ V * J := by
    intro i hi
    have hi' : (i : ℝ) ≤ G.r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc0 : 0 ≤ G.ℓ + 4 * t ^ 2 := by positivity
    have h1 : (G.ℓ + 4 * t ^ 2) * i ≤ (G.ℓ + 4 * t ^ 2) * G.r :=
      mul_le_mul_of_nonneg_left hi' hc0
    have h2 : t ^ 2 * G.r ≤ t ^ 2 * U := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h3 : 0 ≤ (G.ℓ + 4 * t ^ 2) * i := by positivity
    constructor <;> nlinarith
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [exponent_set, Finset.mem_insert, Finset.mem_biUnion] at hz
    rcases hz with rfl | rfl | ⟨i, hi, hz'⟩
    · exact real_parameter_bounds hu0 hV4 j_squared_eq_neg_one le_rfl (by linarith)
    · exact real_parameter_bounds hu0 hV4 j_squared_eq_neg_one (by linarith) (by linarith)
    · obtain ⟨hlo, hhi⟩ := (hL (t ^ 2) p _ analytic_approx (by linarith [hstart i hi])).2 z hz'
      obtain ⟨h1, h2⟩ := bound_z_prime_and_product (sq_nonneg t) hP₁ hP₂ (hstart i hi).1
        (hstart i hi).2 hlo hhi
      exact real_parameter_bounds hu0 hV4 j_squared_eq_neg_one h1 h2
  · have hcard : (exponent_set p G.r (V * J) G.ℓ t).card ≤ 2 + U * (8 * U ^ 4) := by
      unfold exponent_set
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
      have hb := Finset.card_biUnion_le_card_mul (Finset.range (G.r + 1))
        (fun i : ℕ => auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset (t ^ 2) p (V * J - (G.ℓ + 4 * t ^ 2) * i)) (2 ^ p)
        fun i hi =>
        (hL (t ^ 2) p _ analytic_approx (by linarith [hstart i hi])).1
      rw [Finset.card_range] at hb
      have hm : (G.r + 1) * 2 ^ p ≤ U * (8 * U ^ 4) := Nat.mul_le_mul ball_subset_x hp₂
      omega
    have h_antidiag_card_bound : ((exponent_set p G.r (V * J) G.ℓ t).card : ℝ) ≤ 2 + U * (8 * (U : ℝ) ^ 4) := by
      exact_mod_cast hcard
    have H_product_rule : 100 * (n : ℝ) * (exponent_set p G.r (V * J) G.ℓ t).card ≤
        100 * U * (2 + U * (8 * (U : ℝ) ^ 4)) :=
      mul_le_mul (by linarith) h_antidiag_card_bound (Nat.cast_nonneg _) (by positivity)
    have reduction_coordinate_height_dichotomy : (U : ℝ) ≤ (U : ℝ) ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h7 : 1000 * (U : ℝ) ^ 6 ≤ (U : ℝ) ^ 7 :=
      calc 1000 * (U : ℝ) ^ 6 ≤ U * (U : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 7 := by ring
    have h_div_le_self : (U : ℝ) ^ 7 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
    have max_coefficient_norm : t ≤ t ^ 3 := le_self_pow₀ height_eq_one_when_in_ring (by norm_num)
    have e : 100 * (U : ℝ) * (2 + U * (8 * (U : ℝ) ^ 4)) = 200 * U + 800 * (U : ℝ) ^ 6 := by ring
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end
