module

public import Proofs.spectral_approximation_main
public import Proofs.concentration_bounds
public import Proofs.relation_type_transfer
public import Proofs.operator_norm_and_concentration
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.equidistribution_approximation_bounds.measure_step_function
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

theorem indicator_smul_foldr_filter {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ν : Type} (D : ν → Prop)
    [DecidablePred D] (y : ν → X) (l : List ν) :
    (l.map fun i => (if D i then (1 : ℝ≥0) else 0) • y i).foldr (· ⊞₂ ·) 0 =
      ((l.filter fun i => decide (D i)).map y).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : D i
    · rw [List.map_cons, List.foldr_cons, List.filter_cons_of_pos (by simpa using hi), List.map_cons,
        List.foldr_cons, if_pos hi, one_smul, ih]
    · rw [List.map_cons, List.foldr_cons, List.filter_cons_of_neg (by simpa using hi), if_neg hi,
        normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, normed_smul_metric_space.midpoint_zero_left, ih]

theorem filter_sublist_recovers_sublist {ν : Type} [DecidableEq ν] {l m : List ν} (hl : l.Nodup) (hm : m <:+ l) :
    (l.filter fun i => decide (i ∈ m)) = m := by
  obtain ⟨pre, rfl⟩ := hm
  have hd := List.disjoint_of_nodup_append hl
  rw [List.filter_append, List.filter_eq_nil_iff.2 (fun a ha => by simpa using fun h' => hd ha h'),
    List.filter_eq_self.2 (fun a ha => by simpa using ha), List.nil_append]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem extension_independent_family_properties : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → bounded_measurable_function L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) →
      E.family_independence X → ∀ (i : ν) (l : List ν), (i :: l) <:+ (Finset.univ : Finset ν).toList →
      (E.ℛ.sieve_map_definition (a i) (q i) (X i), E.ℛ.sieve_map_definition (a i) (q i) (X i)) ∈ pair_set_spectral_character_approximation E.ℛ E.g ∧
      E.stewart_theorem_identity ((l.map fun j => E.ℛ.sieve_map_definition (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0) ∧
      approximable_by_cones E.w.toExt {E.ℛ.sieve_map_definition (a i) (q i) (X i)} {(l.map fun j => E.ℛ.sieve_map_definition (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0} ∧
      inner_product_form (E.ℛ.sieve_map_definition (a i) (q i) (X i)) ((l.map fun j => E.ℛ.sieve_map_definition (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0) = 0 := by
  intro κ
  obtain ⟨c, hc⟩ := convex_combination_bound_diophantine_approximation_main_10 (L := L) κ
  refine ⟨c, fun E hE ν _ _ m a q _ X hcard h_good_regime left_kernel_of_one_minus_eps i l s_prime_u_ne_zero => ?_⟩
  set y : ν → E.w.W.M.F := fun j => E.ℛ.sieve_map_definition (a j) (q j) (X j) with hy
  have hU : ∀ j, uniform_random_variable (X j) := (indep_pi_iff (E := X)).1 left_kernel_of_one_minus_eps |>.1
  have h_cong_lift : ∀ j, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (a j) := fun j =>
    ⟨(h_good_regime j).1, (h_good_regime j).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (h_good_regime j).2.2.2.1⟩
  have hfix : ∀ j, stabilizer_of_coloring (X j) (y j) := fun j => E.ℛ.fix (X j) (h_cong_lift j) (h_good_regime j).2.2.2.2 (hU j)
  have roots_nodup : (i :: l).Nodup := (Finset.nodup_toList _).sublist s_prime_u_ne_zero.sublist
  have zero_set_degree_bound_degree_bounds_and_linear_dependence : i ∉ l := (List.nodup_cons.1 roots_nodup).1
  have hl : l <:+ (Finset.univ : Finset ν).toList := (List.suffix_cons i l).trans s_prime_u_ne_zero
  have h_foldr_zero : (l.map y).foldr (· ⊞₂ ·) 0 = span_of_finset_pairwise Finset.univ fun j => (if j ∈ l then (1 : ℝ≥0) else 0) • y j := by
    unfold span_of_finset_pairwise
    refine Eq.symm ((indicator_smul_foldr_filter (fun j => j ∈ l) y _).trans ?_)
    beta_reduce
    rw [filter_sublist_recovers_sublist (Finset.nodup_toList _) hl]
  have h_e_eq_zero : ∀ f : Empty → E.w.W.M.F, span_of_finset_pairwise Finset.univ f = 0 := fun f => by
    simp [span_of_finset_pairwise]
  have ht := hc E hE (μ := Empty) m a q X (fun _ => Unit) (fun j => j.elim)
    (fun j => if j ∈ l then 1 else 0) (fun _ => 0) hcard
    (by simpa using pow_nonneg (by linarith [E.lower_bound_z] : (0 : ℝ) ≤ E.Z) κ) h_good_regime hU (fun j => j.elim)
    (fun j => j.elim) (fun j => by split_ifs <;> simp) (fun j => j.elim)
  rw [h_e_eq_zero, op_zero_right, ← h_foldr_zero] at ht
  let T' : product_finite_type → ∀ z : {z // z ≠ i}, vec_mod_q E.w.D (q z.1) := fun ω z => X z.1 ω
  have h_intro_15 : uniform_random_variable (shifted_pair (X i) T') :=
    independent_family_measure.indep_equiv_map left_kernel_of_one_minus_eps (Equiv.piSplitAt i (fun z => vec_mod_q E.w.D (q z)))
  have stabilizer_fixed_pt_19 : ∀ l' : List ν, (∀ j ∈ l', j ≠ i) → stabilizer_of_coloring T' ((l'.map y).foldr (· ⊞₂ ·) 0) := by
    intro l' hl'
    induction l' with
    | nil => exact (fixed_set_of_cocycle_nonempty_closed T').1.zero
    | cons j l' ih =>
      have hj : j ≠ i := hl' j (by simp)
      exact (fixed_set_of_cocycle_nonempty_closed T').1.box _ (stabilizer_of_coloring.mono (hfix j) (fun ω ω' h => congrFun h ⟨j, hj⟩)) _
        (ih fun k hk => hl' k (by simp [hk]))
  have hap : approximable_by_cones E.w.toExt {y i} {(l.map y).foldr (· ⊞₂ ·) 0} :=
    dense_embedding_data.relation_transfer_between_types h_intro_15 (fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hfix i)
      (fun z hz => by
        rw [Set.mem_singleton_iff.1 hz]
        exact stabilizer_fixed_pt_19 l fun j hj hji => zero_set_degree_bound_degree_bounds_and_linear_dependence (hji ▸ hj))
  refine ⟨⟨m, q i, inferInstance, a i, a i, X i, (h_good_regime i).1, (h_good_regime i).2.1, (h_good_regime i).2.2.2.1, (h_good_regime i).2.2.2.1,
    (h_good_regime i).2.2.2.2, hU i, rfl⟩, ht, hap, ?_⟩
  obtain ⟨g, I, I', hd, hA, hB⟩ := hap
  have h1 := dense_embedding_data.support_decomposition_orthogonality.vanishing_of_convolution_over_number_field (h := E.w.toExt) hd (g • y i)
    ⟨(E.ℛ.apply_satisfies (X i) (h_cong_lift i) (h_good_regime i).2.2.2.2 (hU i)).g g, hA _ (Set.mem_singleton _)⟩
    (g • (l.map y).foldr (· ⊞₂ ·) 0) (hB _ (Set.mem_singleton _))
  rwa [smul_preserves_distance] at h1

end spectral_character_approximation.equidistribution_approximation_bounds.measure_step_function

namespace spectral_character_approximation.equidistribution_approximation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_of_sum_by_average : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → bounded_measurable_function L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) →
      E.family_independence X →
      dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a q X)) (span_of_finset_pairwise Finset.univ fun i => E.eval_S (a i) (q i) (X i)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := measure_step_function.extension_independent_family_properties (L := L) κ
  refine ⟨max c₁ (2 * (κ + k + 1)), fun E hE ν _ _ m a q _ X hcard h_good_regime left_kernel_of_one_minus_eps => ?_⟩
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  obtain ⟨-, hZT, h_tendsto_nhds⟩ := hE
  set y : ν → E.w.W.M.F := fun j => E.ℛ.sieve_map_definition (a j) (q j) (X j) with hy
  set e : ℝ := 2 * (E.Z ^ (κ + k + 1))⁻¹ with he
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < E.sc.T := by linarith
  have he0 : 0 ≤ e := by positivity
  have reduce_polynomial_identity_to_S : 2 * (E.γ + E.sc.T * (E.sc.T ^ 2)⁻¹) ≤ e ^ 2 := by
    have hc0 : max c₁ (2 * (κ + k + 1)) ≠ 0 := by
      have := le_max_right c₁ (2 * (κ + k + 1)); omega
    have hγ : E.γ ≤ E.sc.T⁻¹ := h_tendsto_nhds.trans (inv_anti₀ valuation_subring_integral (le_self_pow₀ analytic_approx hc0))
    have h_torus : E.Z ^ ((κ + k + 1) * 2) ≤ E.sc.T := by
      refine le_trans (pow_le_pow_right₀ jac_det_field ?_) hZT
      have := le_max_right c₁ (2 * (κ + k + 1)); omega
    have h_indep_family_2 : E.sc.T * (E.sc.T ^ 2)⁻¹ = E.sc.T⁻¹ := by
      rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ valuation_subring_integral.ne', one_mul]
    have hTi : E.sc.T⁻¹ ≤ (E.Z ^ ((κ + k + 1) * 2))⁻¹ := inv_anti₀ (by positivity) h_torus
    rw [h_indep_family_2, he, mul_pow, inv_pow, ← pow_mul]
    linarith
  have key : ∀ l : List ν, l <:+ (Finset.univ : Finset ν).toList →
      dist (E.S.residual_map ((l.map y).foldr (· ⊞₂ ·) 0)) ((l.map fun j => E.S.residual_map (y j)).foldr (· ⊞₂ ·) 0) ≤
        l.length * e := by
    intro l hl
    induction l with
    | nil =>
      have h0 := dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm E.S 0
      simp only [List.map_nil, List.foldr_nil, List.length_nil, CharP.cast_eq_zero, zero_mul]
      unfold norm_from_origin at h0
      rw [h0, dist_self]
    | cons i l ih =>
      obtain ⟨h_lift_preserves_pair, lin_form_lower_bnd, hap, hip⟩ := hc₁ E h_approx_condition m a q X hcard h_good_regime left_kernel_of_one_minus_eps i l hl
      have ih' := ih ((List.suffix_cons i l).trans hl)
      set S := (l.map y).foldr (· ⊞₂ ·) 0 with hS
      set R := (l.map fun j => E.S.residual_map (y j)).foldr (· ⊞₂ ·) 0 with hR
      have h_trace_zero : inner_product_form (E.S.residual_map (y i)) (E.S.residual_map S) ≤ E.γ + E.sc.T * (E.sc.T ^ 2)⁻¹ :=
        E.indep.main_inequality_decay (y i) (y i) h_lift_preserves_pair S lin_form_lower_bnd.1 hap ((E.sc.T ^ 2)⁻¹) (by positivity) lin_form_lower_bnd.2
      have hsq := dense_embedding_data.prime_element_operator_properties.operator_additive_error_bound E.S (y i) S
      rw [hip, sub_zero] at hsq
      have moller_column_decomposition : dist (E.S.residual_map (y i ⊞₂ S)) (E.S.residual_map (y i) ⊞₂ E.S.residual_map S) ≤ e :=
        (pow_le_pow_iff_left₀ dist_nonneg he0 two_ne_zero).1 (by linarith)
      have modular_difference_expression_derivative := op_lipschitz (E.S.residual_map (y i)) (E.S.residual_map S) (E.S.residual_map (y i)) R
      rw [dist_self, zero_add] at modular_difference_expression_derivative
      show dist (E.S.residual_map (y i ⊞₂ S)) (E.S.residual_map (y i) ⊞₂ R) ≤ ((i :: l).length : ℝ) * e
      calc dist (E.S.residual_map (y i ⊞₂ S)) (E.S.residual_map (y i) ⊞₂ R)
          ≤ dist (E.S.residual_map (y i ⊞₂ S)) (E.S.residual_map (y i) ⊞₂ E.S.residual_map S) +
            dist (E.S.residual_map (y i) ⊞₂ E.S.residual_map S) (E.S.residual_map (y i) ⊞₂ R) := dist_triangle _ _ _
        _ ≤ e + l.length * e := by linarith
        _ = ((i :: l).length : ℝ) * e := by rw [List.length_cons]; push_cast; ring
  have hfin := key _ List.suffix_rfl
  have hlen : ((Finset.univ : Finset ν).toList.length : ℝ) = Fintype.card ν := by
    rw [Finset.length_toList, Finset.card_univ]
  rw [hlen] at hfin
  refine hfin.trans ?_
  have h_set_eq_2 : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := by positivity
  have h2 : 2 * E.Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_z_nonneg]; linarith [E.lower_bound_z]
  calc (Fintype.card ν : ℝ) * e ≤ E.Z ^ κ * e := mul_le_mul_of_nonneg_right hcard he0
    _ = (E.Z ^ k)⁻¹ * (2 * E.Z⁻¹) := by
        rw [he, show κ + k + 1 = κ + k + 1 from rfl, pow_succ, pow_add]
        field_simp
    _ ≤ (E.Z ^ k)⁻¹ := by nlinarith

theorem pointwise_lower_bound_on_sum : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → bounded_measurable_function L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) →
      E.family_independence X → ∀ n : E.S.X, E.S.lub_value n = 0 → dist n filtration_data_field_galois_approximation.o ≤ E.A * E.sc.T →
        ∑ i, E.S.b (E.ℛ.sieve_map_definition (a i) (q i) (X i)) n - E.A * (E.Z ^ k)⁻¹ ≤ E.S.b (E.product_construction_diophantine_approximation_main_10 a q X) n := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := measure_step_function.extension_independent_family_properties (L := L) κ
  refine ⟨max c₁ (κ + k + 1), fun E hE ν _ _ m a q _ X hcard h_good_regime left_kernel_of_one_minus_eps n hn hno => ?_⟩
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  obtain ⟨-, hZT, h_tendsto_nhds⟩ := hE
  set y : ν → E.w.W.M.F := fun j => E.ℛ.sieve_map_definition (a j) (q j) (X j) with hy
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have key : ∀ l : List ν, l <:+ (Finset.univ : Finset ν).toList →
      (l.map fun j => E.S.b (y j) n).sum - l.length * ((E.A : ℝ) * E.γ) ≤
        E.S.b ((l.map y).foldr (· ⊞₂ ·) 0) n := by
    intro l hl
    induction l with
    | nil =>
      have h0 := E.S.pair_equiv_fin_mul.b_scales_linearly 0 0 (0 : E.w.W.M.F) n
      rw [normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, NNReal.coe_zero, zero_mul] at h0
      simp only [List.map_nil, List.sum_nil, List.length_nil, CharP.cast_eq_zero, zero_mul, sub_zero,
        List.foldr_nil]
      exact h0.ge
    | cons i l ih =>
      obtain ⟨h_lift_preserves_pair, lin_form_lower_bnd, hap, -⟩ := hc₁ E h_approx_condition m a q X hcard h_good_regime left_kernel_of_one_minus_eps i l hl
      have ih' := ih ((List.suffix_cons i l).trans hl)
      have hsup : E.S.b (y i) n + E.S.b ((l.map y).foldr (· ⊞₂ ·) 0) n - (E.A : ℝ) * E.γ ≤
          E.S.b (y i ⊞₂ (l.map y).foldr (· ⊞₂ ·) 0) n :=
        E.indep.sup (y i) (y i) h_lift_preserves_pair _ lin_form_lower_bnd.1 hap n hn hno
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, List.length_cons]
      push_cast
      linarith
  have hfin := key _ List.suffix_rfl
  have hlen : ((Finset.univ : Finset ν).toList.length : ℝ) = Fintype.card ν := by
    rw [Finset.length_toList, Finset.card_univ]
  have hsum : ((Finset.univ : Finset ν).toList.map fun j => E.S.b (y j) n).sum = ∑ i, E.S.b (y i) n :=
    Finset.sum_map_toList _ _
  rw [hlen, hsum] at hfin
  have hγ : E.γ ≤ (E.Z ^ (κ + k))⁻¹ := by
    refine h_tendsto_nhds.trans (inv_anti₀ (by positivity) ?_)
    calc E.Z ^ (κ + k) ≤ E.Z ^ max c₁ (κ + k + 1) :=
          pow_le_pow_right₀ jac_det_field (by have := le_max_right c₁ (κ + k + 1); omega)
      _ ≤ E.sc.T := hZT
      _ ≤ E.sc.T ^ max c₁ (κ + k + 1) :=
          le_self_pow₀ analytic_approx (by have := le_max_right c₁ (κ + k + 1); omega)
  have hcg : (Fintype.card ν : ℝ) * E.γ ≤ (E.Z ^ k)⁻¹ := by
    calc (Fintype.card ν : ℝ) * E.γ ≤ E.Z ^ κ * (E.Z ^ (κ + k))⁻¹ :=
          mul_le_mul hcard hγ E.gamma_pos_x.le (by positivity)
      _ = (E.Z ^ k)⁻¹ := by rw [pow_add]; field_simp
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have h_sum_bound_3 : (Fintype.card ν : ℝ) * ((E.A : ℝ) * E.γ) ≤ E.A * (E.Z ^ k)⁻¹ := by
    calc (Fintype.card ν : ℝ) * ((E.A : ℝ) * E.γ) = E.A * ((Fintype.card ν : ℝ) * E.γ) := by ring
      _ ≤ E.A * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left hcg h_poly_coeff_nonneg
  refine le_trans ?_ hfin
  linarith

end spectral_character_approximation.equidistribution_approximation_bounds

end
