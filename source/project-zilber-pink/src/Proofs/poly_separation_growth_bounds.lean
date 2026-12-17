import Proofs.lie_algebra_lindemann
import Proofs.lie_algebra_filtration_rank
import Proofs.opaque_bound_implication

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_polynomial_separation
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric MvPolynomial theta_series_lie_algebra.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open good_triples_height (is_bounded_matrix analytic_continuation_principle_good_triples_height OpSubgroupStructure size_bound_condition_good_triples_height main_prop_statement_good_triples_height dimensional_cardinality_bound)
open good_triples_height.S (ad proj_omega_action eight_times_le_E1)
open approximation_growth_bounds (E growth_param_conditions Le)
attribute [local irreducible] approximation_growth_bounds.E approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness

theorem eval_monomial_eq_theta {M : ℕ} {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) (T : triplet_structure (g + r)) :
    (fun i => eval (co M T) (monomial (D.α i) (1 : ℂ))) = D.θ T := funext fun i => by rw [cell_lifting_data.θ, eval_monomial_eq]
theorem homogeneous_polynomial_separation (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (X : theta_series_lie_algebra.B.growth_data_sorting_network_permutation_bounds) {M : ℕ} (hM : 0 < M) (hd : 2 ∣ M) {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) {R δ : ℕ}
    (d1 : ∀ i, (D.α i).degree ≤ R) {V : Set (triplet_structure (g + r))} (hV : approximation_growth_bounds.definable_set_via_polynomials (extended_siegel_domain g r) D.θ Set.univ R V) {γ : multiplicative_submultiplicative (g + r)}
    (hγ : fixes_low_vectors γ) (Z : poly_degree_bound_structure g r M 𝔲) (d2 : ∀ i, (Z.β' i).degree ≤ δ) (d3 : R * R ≤ δ) :
    ∃ (β : Type) (f : β → MvPolynomial (coefficient_sum_type g r M) ℂ), (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧
      ∀ T ∈ extended_siegel_domain g r, (∀ k, eval (co M T) (f k) = 0) ↔ T ∈ multiplicative_action_instance γ.1 '' V ∩ Z.Z := by
  obtain ⟨𝒢, h1, rfl⟩ := hV
  obtain ⟨n, n1, shift_two⟩ : ∃ n ≤ R, ∀ i, (D.α i).degree = n := by
    rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
    exacts [⟨0, R.zero_le, isEmptyElim⟩, ⟨_, d1 i, fun j => (D.hom j i).1⟩]
  choose k matrix_right_inverse matrix_left_inverse using fun P : 𝒢 => (h1 P.1 P.2).1
  have hh : ∀ P : 𝒢, (bind₁ (fun i => monomial (D.α i) (1 : ℂ)) P.1).IsHomogeneous (n * k P) := fun P => by
    rw [← aeval_eq_bind₁]
    exact (matrix_left_inverse P).aeval _ fun i => isHomogeneous_monomial 1 (shift_two i)
  choose f f1 f2 using fun P : 𝒢 => X.homogeneous_polynomial_transfer hM hd (units_inv l hγ) (hh P)
  refine ⟨_, Sum.elim f fun i => monomial (Z.β i) 1 - monomial (Z.β' i) 1, ?_, fun T hT => ?_⟩
  · rintro (P | i)
    exacts [⟨_, (Nat.mul_le_mul n1 (matrix_right_inverse P)).trans d3, f1 P⟩,
      ⟨_, d2 i, (isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)⟩]
  have e := action_inv_right G l (units_inv l hγ) hT
  rw [inv_inv] at e
  have l_fixes_vector_c : ∀ P, eval (co M T) (f P) = 0 ↔ eval (D.θ (multiplicative_action_instance γ⁻¹.1 T)) P.1 = 0 := fun P => by
    rw [f2 P T hT, eval_bind_eval, eval_monomial_eq_theta]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, map_sub, theta_series_lie_algebra.C.eval_monomial_symmetric_algebra_coefficients, one_mul, sub_eq_zero, l_fixes_vector_c]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨⟨multiplicative_action_instance γ⁻¹.1 T, ⟨group_action_preserves_subset G l (units_inv l hγ) hT, fun P c => a ⟨P, c⟩⟩, e⟩, hT, funext b⟩
  · rintro ⟨⟨T', a, rfl⟩, b⟩
    refine ⟨fun P => ?_, congrFun b.2⟩
    rw [action_inv_right G l hγ a.1]
    exact a.2 P.1 P.2

theorem one_over_E_positive {R : ℕ} (hR : growth_param_conditions R) : (0 : ℝ) < 1 / E 1 R :=
  one_div_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (hR.E 1)))
theorem exists_gamma_with_bounded_degree (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (fin_n_vector : matrix_quadratic_form_bounds.N.reduction_main_conjunction) {R : ℕ} (hR : growth_param_conditions R) (h : g ≤ R) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    ∃ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ ∧ is_bounded_matrix (multiplicative_action_instance γ.1 T) ∧ bounded_element_condition (1 / E 1 R) (multiplicative_action_instance γ.1 T) :=
  (theta_series_lie_algebra.pade_approximation_main.existence_delta_property G.f.gram_det_bounds l.seminorm_axioms_2 l.symplectic_embedding_axioms_2 l.orbit_decomposition_axioms_2 fin_n_vector hT).imp fun _ a => ⟨a.1, a.2, a.2.1, shrinking_constant_preserves_property (one_over_E_positive hR)
    (one_div_le_one_div_of_le (by unfold matrix_quadratic_form_bounds.N.truncated_composition_in_kernel; positivity) (Nat.cast_le.2 (eight_times_le_E1 hR h))) ((fin_n_vector g).2 _ a.2.2.1), a.2.2.2⟩
theorem enumeration_index_lt_card {n : ℕ} (U : Set (matrix_over n ℂ)) (T : triplet_structure n) : module_finite_bound U T < 4 * (n * n) + 1 ∧ bilinear_rank U T < 4 * (n * n) + 1 := by
  have height_zero_real : module_finite_bound U T ≤ n * n := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
  have r1 : bilinear_rank U T ≤ 4 * (n * n) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
  omega
theorem l_function_monotone_under_subsets {R N : ℕ} (h : 1 ≤ N) : N + R ≤ (1 + R) * N := by nlinarith
theorem poly_bound_succ_power (R m : ℕ) {N : ℕ} (h : 1 ≤ N) : ((1 + R) * N + 2) ^ m ≤ ((R + 3) * N) ^ (m + 1) :=
  (Nat.pow_le_pow_left (by nlinarith) m).trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) h) m.le_succ)
theorem root_bound_real (R N m : ℕ) {e : ℕ} (h : 0 < e) : ((((R + 3) * N) ^ (m + 1) : ℕ) : ℝ) ^ (1 / (((m + 1) * e : ℕ) : ℝ)) ≤
    (R + 3 : ℕ) * (N : ℝ) ^ (1 / (e : ℝ)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul (m + 1), one_div, mul_inv,
    mul_inv_cancel_left₀ (by positivity), Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), one_div]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega))
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 h))).trans_eq (Real.rpow_one _)) (by positivity)
theorem bound_consequences_from_degree {R n M i x r e m c B ι : ℕ} (hR : growth_param_conditions R) (hn : n ≤ R + R) (hM : M ≤ R) (hi : i ≤ R) (hr : r ≤ R)
    (hx : x ≤ r * r + 1) (he : e ≤ R) (hm : m ≤ E 11 R) (hc : c ≤ i.factorial * (4 * M) ^ (x * i)) (hB : B = 4 * (n * n) + 1)
    (hι : ι = (n + n) * (n + n) * ((n + n) * (n + n))) : c * i ^ x * (B * B) *
      units_subgroup ι (R * R + 4 * M + (B + B + 1) * 3 + (m + 1) * e) R * (R + 3) ≤ E 30 R := by
  rw [units_subgroup]
  have mu := @good_triples_height.S.filter_mul_step
  have A : ∀ {k a}, a ≤ R → Le 0 (E k R) a := fun a => .le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ a)
  have n1 : ∀ {k}, Le 0 (E k R) 1 := .rational_num_bound
  have degree_triple : ∀ {k}, Le 0 (E k R) 3 := .rational_num_bound
  have square_cubic_bound : ∀ {k}, Le 0 (E k R) 4 := .rational_num_bound
  have cn : ∀ {k}, Le 1 (E k R) n := (ad (A le_rfl) (A le_rfl)).Le_antitone hn
  have inverse_jacobian_column : ∀ {k}, Le 4 (E k R) B := ((ad (mu square_cubic_bound (mu cn cn)) n1).Le_antitone hB.le).mono (by norm_num)
  have ci : Le 4 (E 11 R) ι := ((mu (mu (ad cn cn) (ad cn cn)) (mu (ad cn cn) (ad cn cn))).Le_antitone hι.le).mono (by norm_num)
  have large_bound_formula := ((approximation_growth_bounds.iterated_op_monotone (approximation_growth_bounds.approximate_function hR ((ad ci (Le.rational_num_bound (j := 0) (a := 40))).mono (by norm_num))) _).trans
    (approximation_growth_bounds.mono_right_2 _ (approximation_growth_bounds.approximate_function hR ((ad (ad (ad (ad (ad (mu (A le_rfl) (A le_rfl)) (mu square_cubic_bound (A hM))) (mu (ad (ad inverse_jacobian_column inverse_jacobian_column) n1) degree_triple))
      (mu (ad (Le.le_of_le_R (j := 0) hm) n1) (A he))) ci) (Le.le_of_le_R (j := 0) (approximation_growth_bounds.E_mono_left (show 9 ≤ 11 by norm_num) R))).mono
        (by norm_num))))).trans (approximation_growth_bounds.E_succ_eq 12 R).ge
  have cast_to_complex : Le 2 (E 13 R) x := (ad (mu (A hr) (A hr)) n1).Le_antitone hx
  have cg : Le 6 (E 13 R) c := ((mu (A hi).le_factorial (proj_omega_action (mu square_cubic_bound (A hM)) (mu cast_to_complex (A hi)))).Le_antitone hc).mono (by norm_num)
  exact (approximation_growth_bounds.approximate_function hR ((mu (mu (mu (mu cg (proj_omega_action (A hi) cast_to_complex)) (mu inverse_jacobian_column inverse_jacobian_column)) (Le.le_of_le_R (j := 0) large_bound_formula)) (ad (A le_rfl) degree_triple)).mono
    (by norm_num))).trans (approximation_growth_bounds.E_mono_left (by norm_num) R)

attribute [local irreducible] units_subgroup

theorem opaque_group_theorem_with_bounded_parameters (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (fin_n_vector : matrix_quadratic_form_bounds.N.reduction_main_conjunction) (gl_int_to_matrix_R : main_prop_statement_good_triples_height) (cn : analytic_continuation_principle_good_triples_height) {κ₁ κ₂ κ₃ : ℕ} (al : spectral_and_dimension_conditions κ₁)
    (ju : condition_derivative_vanishing_criterion κ₂) (cons_vector_def : condition_group_action_invariance κ₃) (ms : lie_algebra_dual_basis_bound) (hκ : κ₁ ≤ 7 ∧ κ₂ ≤ 7 ∧ κ₃ ≤ 7 := by norm_num) : dimensional_cardinality_bound :=
    fun g M lv r 𝔲 D R amf_construction g₁ r₁ e V gg rr e0 modular_e6 cut s hs' n N S height_bound_implications h1 h2 h3 => by
  classical
  have choice_H_plus_one_le_2_b : OpSubgroupStructure 6 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨amf_construction, -, f2, snoc_extend⟩ := amf_construction
  have hg := (gl_int_to_matrix_R g M choice_H_plus_one_le_2_b).good
  obtain ⟨m1, double_poly_map⟩ := (gl_int_to_matrix_R g M choice_H_plus_one_le_2_b).pure.1.1.le
  have hR : growth_param_conditions R := lv.product_with_multiplier.mono (m1.trans amf_construction.1)
  have seq_E6_toM : g ≤ R := le_self_add.trans amf_construction.2
  have rR : r ≤ R := le_add_self.trans amf_construction.2
  have galois_root_adjoin : R + R ≤ E 1 R := approximation_growth_bounds.le_one_of_le_enum hR (Le.add (.le_of_le_R le_rfl) (.le_of_le_R le_rfl))
  have ha := al g M (lv.mono hκ.1 le_rfl)
  replace ju := ju g M (lv.mono hκ.2.1 le_rfl)
  replace cons_vector_def := cons_vector_def g M (lv.mono hκ.2.2 le_rfl)
  have hV : F.ring_like_structure_on_relation (extended_siegel_domain g r) D.theta_specialization V := cut.root_map_closed_map subset_rfl
  have hd : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hg.compatible_structure_canonical_family.2.1
  have X := lie_representation_data G l b
  have graded_alg_hom_iterated := b.ps_val_galois g r M _ _ hg
  have hs := (ha r 𝔲 D).1
  obtain ⟨Γ, h_chi_ne_zero, hΓ⟩ := X.finite_transversal_existence_galois_action_height_bounds (g := g) (r := r) lv.1 hd
  have s2 := (b.local_analytic_stratification g r M _ _ hg 𝔲 D).2
  choose Z₀ integer_matrix_one total_scale using theta_series_lie_algebra.C.symmetric_subgroup_cover (g := g) (M := M) D.symm
  have property_N := lie_algebra_double_extension (g := g) G l D.symm snoc_extend g₁ r₁
  obtain ⟨m, right_mul_end, ms⟩ : ∃ m ≤ E 11 R, lie_algebra_integer_span_property (g₁ + g) (r₁ + r) (1 / E 1 R) m := by
    obtain ⟨m, a1, a2⟩ := ms (g₁ + g) (r₁ + r) _ (one_over_E_positive hR) (E 1 R) (hR.E 1) ((Nat.add_le_add (gg.trans seq_E6_toM) seq_E6_toM).trans galois_root_adjoin)
      ((Nat.add_le_add (rr.trans rR) rR).trans galois_root_adjoin) (by rw [one_div, inv_inv])
    refine ⟨m, a1.trans_eq (approximation_growth_bounds.E_add_cancel 10 1 R), fun 𝔥 T N a b c => ?_⟩
    obtain ⟨H, _, d1, d2, -⟩ := a2 𝔥 T N a b c
    exact ⟨H, fun k i j => (d1 k i j).1, d2⟩
  obtain ⟨B, eB⟩ : ∃ B, B = 4 * ((g₁ + g + (r₁ + r)) * (g₁ + g + (r₁ + r))) + 1 := ⟨_, rfl⟩
  have hB : ∀ U (T : triplet_structure (g₁ + g + (r₁ + r))), module_finite_bound U T < B ∧ bilinear_rank U T < B := eB ▸ enumeration_index_lt_card
  have fintype_instance : ∀ γ : Γ.filter fixes_low_vectors, fixes_low_vectors γ.1 := fun γ => (Finset.mem_filter.1 γ.2).2
  choose Z power_p_minus_one_in_closure one_point_weighted_sum_probabilistic_independence_bounds using fun (γ : Γ.filter fixes_low_vectors) (o : optional_ordered_pair r → separating_model_data g M) => degree_scaling_under_multiplication G l X lv.1 hd graded_alg_hom_iterated (Z₀ o) (fintype_instance γ)
  obtain ⟨γ₁, r1, -, r2⟩ := exists_gamma_with_bounded_degree G l fin_n_vector hR (gg.trans seq_E6_toM) hs'
  obtain ⟨K, hK⟩ : ∃ K, K = units_subgroup (Fintype.card (det_delta_matrix (g₁ + g + (r₁ + r)))) (R * R + 4 * M + (B + B + 1) * 3 + (m + 1) * e) R :=
    ⟨_, rfl⟩
  have nu : Fintype.card ((Γ.filter fixes_low_vectors × (optional_ordered_pair r → separating_model_data g M)) × Fin B × Fin B) * K * (R + 3) ≤ E 30 R := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_fun (α := optional_ordered_pair r), hK]
    exact bound_consequences_from_degree hR (by have := amf_construction.2; omega) (m1.trans amf_construction.1) (by simpa [two_mul] using double_poly_map.trans amf_construction.1) rR (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) modular_e6 right_mul_end
      ((Finset.card_filter_le _ _).trans (h_chi_ne_zero.trans_eq (by rw [Fintype.card_prod]))) eB
      (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin])
  replace h3 : (∑ _ : (Γ.filter fixes_low_vectors × (optional_ordered_pair r → separating_model_data g M)) × Fin B × Fin B, (K : ℝ)) *
      ((((R + 3) * N) ^ (m + 1) : ℕ) : ℝ) ^ (1 / (((m + 1) * e : ℕ) : ℝ)) < S.card := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul]
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (root_bound_real R N m e0) (Nat.cast_nonneg _)).trans ?_) h3
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 nu) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  clear nu eB h_chi_ne_zero
  obtain ⟨x, S', t1, t2, sum_bounded_by_next_growth⟩ := adic_cover_finite_subcover (β := (Γ.filter fixes_low_vectors × (optional_ordered_pair r → separating_model_data g M)) × Fin B × Fin B) (fun _ => (K : ℝ)) (fun x p => ∃ q ∈ extended_siegel_domain g r, valid_params_probabilistic_independence_bounds (D.θ p) (D.θ q) ∧ multiplicative_action_instance x.1.1.1.1 q ∈ (Z x.1.1 x.1.2).main_hypotheses_bundle_automorphic_transfer_framework_2 ∧
      (is_bounded_matrix (multiplicative_action_instance x.1.1.1.1 q) ∧ bounded_element_condition (1 / E 1 R) (multiplicative_action_instance x.1.1.1.1 q)) ∧ multiplicative_action_instance x.1.1.1.1 q ∈ multiplicative_action_instance x.1.1.1.1 '' V ∩ (Z x.1.1 x.1.2).Z ∧
      D.good_dim (D.closure_transfer_across_spans (multiplicative_action_instance x.1.1.1.1 q)) = n ∧ ∃ 𝔥, good_sequence_properties 𝔥 (combine_integrals (multiplicative_action_instance γ₁.1 s) (multiplicative_action_instance x.1.1.1.1 q)) ∧ spectral_gap_data 𝔥 ((1 + R) * N) ∧
        module_finite_bound (cons_bit 𝔥) (combine_integrals (multiplicative_action_instance γ₁.1 s) (multiplicative_action_instance x.1.1.1.1 q)) = x.2.1 ∧ bilinear_rank (cons_bit 𝔥) (combine_integrals (multiplicative_action_instance γ₁.1 s) (multiplicative_action_instance x.1.1.1.1 q)) = x.2.2 ∧
        ∀ T ∈ extended_siegel_domain g r, good_sequence_properties 𝔥 (combine_integrals (multiplicative_action_instance γ₁.1 s) T) → T ∈ D.closure_transfer_across_spans (multiplicative_action_instance x.1.1.1.1 q)) (fun p hp => by
    obtain ⟨a1, a2, 𝔥, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := h1 p hp
    have m := subset_X hV a1
    choose o ho using (graded_alg_hom_iterated.off p m).2
    obtain ⟨card_le_two_pow_T, -, -, _, -, block_matrix_assembly⟩ := s2 _ p (total_scale o p m ho)
    obtain ⟨-, n1, -, shift_two⟩ := ((l.orbit_stabilizer_axioms_2 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, q_bracket_bound, pm_identity⟩ : ∃ q ∈ shifted_set (pair_well_formed g 𝔲) p, q ∈ (Z₀ o).Z :=
      ⟨_, shift_two.ge ⟨_, (block_matrix_assembly.self_of_nhdsWithin m).1, rfl⟩, (block_matrix_assembly.self_of_nhdsWithin m).2⟩
    obtain ⟨γ, g1, g2⟩ := exists_gamma_with_bounded_degree G l fin_n_vector hR seq_E6_toM q_bracket_bound.1
    obtain ⟨γ', eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ := hΓ γ g1
    have existence_bound_lie_auxiliary := group_action_preserves_subset G l (bounded_element_satisfies_condition l integer_null_vector_existence_result) q_bracket_bound.1
    have main_hypotheses_implication_lie_lattice_entry_bounds : multiplicative_action_instance γ'.1 (multiplicative_action_instance (γ'⁻¹ * γ).1 q) = multiplicative_action_instance γ.1 q := by
      rw [← action_composition_group_action_height_bounds_2 G l (bounded_element_satisfies_condition l integer_null_vector_existence_result) analytic_zeta_polynomial_dependence_result q_bracket_bound.1, mul_inv_cancel_left]
    have secondary_hypotheses_implication := (D.sep p m _ existence_bound_lie_auxiliary).2 ⟨_, integer_null_vector_existence_result, q, q_bracket_bound, rfl⟩
    have esymm_small_valuation_identity_gaussian_sum_period_domain := one_point_weighted_sum_probabilistic_independence_bounds ⟨γ', Finset.mem_filter.2 ⟨eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩⟩ o _ integer_null_vector_existence_result q ⟨card_le_two_pow_T q_bracket_bound, pm_identity⟩
    rw [mul_inv_cancel_left] at esymm_small_valuation_identity_gaussian_sum_period_domain
    have cl := (hs.sub _ (hs.least p m).1.1).1.1
    have e1 : D.closure_transfer_across_spans (multiplicative_action_instance γ.1 q) = multiplicative_action_instance γ.1 '' D.closure_transfer_across_spans p := by
      rw [((cons_vector_def r 𝔲 D V hV q q_bracket_bound.1).2 γ g1).2.1, ((cons_vector_def r 𝔲 D V hV p m).1 q q_bracket_bound.1 ((D.sep p m q q_bracket_bound.1).2 (element_in_closure _ q_bracket_bound))).1]
    obtain ⟨w_exists, d1, d2⟩ := property_N 𝔥 _ N a3 a_le_t_minus_invR_times_J_with_Q
    obtain ⟨δ, d3, -, D4_vec_mul_injective⟩ := (l.pair_product_compat g₁ r₁ g r).2.1 γ₁ γ r1 g1
    obtain ⟨witness_action, complex_sum_bounded_by⟩ := exists_equivariant_conjugate G δ w_exists
    have derivation_six_is_zero := (d2 s hs' q q_bracket_bound.1).2 ⟨p, ((l.orbit_topology g r _ p n1).2.1 q q_bracket_bound).2.1.ge (y_in _ m), a3⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩⟩, o), ⟨_, (hB (cons_bit witness_action) (combine_integrals (multiplicative_action_instance γ₁.1 s) (multiplicative_action_instance γ.1 q))).1⟩,
      ⟨_, (hB (cons_bit witness_action) (combine_integrals (multiplicative_action_instance γ₁.1 s) (multiplicative_action_instance γ.1 q))).2⟩), _, existence_bound_lie_auxiliary, secondary_hypotheses_implication, ?_⟩
    rw [main_hypotheses_implication_lie_lattice_entry_bounds, e1]
    refine ⟨esymm_small_valuation_identity_gaussian_sum_period_domain.1, g2, ⟨⟨_, F_equivalence_transfer hV a1 existence_bound_lie_auxiliary secondary_hypotheses_implication, main_hypotheses_implication_lie_lattice_entry_bounds⟩, esymm_small_valuation_identity_gaussian_sum_period_domain.2⟩, (measure_preserving_image_and_measure G b hg D g1 cl).2.2.trans a2, witness_action,
      D4_vec_mul_injective s hs' q q_bracket_bound.1 ▸ ((approx_trace_zero G l d3 complex_sum_bounded_by).2.2 _ derivation_six_is_zero.1).2.1 derivation_six_is_zero, counting_function_monotone_in_k ((approx_trace_zero G l d3 complex_sum_bounded_by).1 _ d1) (l_function_monotone_under_subsets height_bound_implications), rfl, rfl,
      fun T hT h => ?_⟩
    have f1 := group_action_preserves_subset G l (units_inv l g1) hT
    have f2 := action_inv_right G l (units_inv l g1) hT
    rw [inv_inv] at f2
    have l_fixes_vector_c := ((approx_trace_zero G l (units_inv l d3) (divisibility_symmetry δ complex_sum_bounded_by)).2.2 _ h.1).2.1 h
    rw [← f2, ← D4_vec_mul_injective s hs' _ f1, action_inv_right G l d3 (((l.pair_product_compat g₁ r₁ g r).1 _ _).1.2 ⟨hs', f1⟩)] at l_fixes_vector_c
    obtain ⟨T', bracket_mul_vec_commute_phi, bracket_c_a_zero⟩ := (d2 s hs' _ f1).1 l_fixes_vector_c
    exact ⟨_, F_equivalence_transfer cl (ackermann_bound_by_A T' bracket_mul_vec_commute_phi.1 bracket_c_a_zero) f1 (frac_ring_poly_relation_is_symmetric ((D.sep _ f1 _ bracket_mul_vec_commute_phi.1).2 (element_in_closure _ bracket_mul_vec_commute_phi))), f2⟩) h3
  choose! q q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product using t2
  obtain ⟨β, f, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := homogeneous_polynomial_separation G l X lv.1 hd D f2 cut (fintype_instance x.1.1) (Z x.1.1 x.1.2) (δ := R * R + 4 * M + (B + B + 1) * 3)
    (fun i => ((power_p_minus_one_in_closure _ _ i).trans (by rw [integer_matrix_one, mul_one])).trans_le (le_add_self.trans le_self_add)) (le_self_add.trans le_self_add)
  subst hK
  obtain ⟨T, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, h_snd_bound⟩ := parametric_subspace_nonconstant_existence G l cn choice_H_plus_one_le_2_b amf_construction (ha r 𝔲 D) l_fixes_vector_c bracket_mul_vec_commute_phi ms (Nat.mul_pos m.succ_pos e0)
    ((Nat.mul_le_mul_right 3 (Nat.succ_le_succ (Nat.add_le_add x.2.1.2.le x.2.2.2.le))).trans le_add_self) r2
    (Nat.cast_le.2 (poly_bound_succ_power R m height_bound_implications)) (S := S'.image fun p => multiplicative_action_instance x.1.1.1.1 (q p))
    (Finset.forall_mem_image.2 four_arg_typed_product) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (t1 hp) p' (t1 hp') (by
        obtain ⟨a, a0, a1⟩ := pm_identity p hp
        obtain ⟨a', a2, a3⟩ := frac_ring_poly_relation_is_symmetric (pm_identity p' hp')
        rw [← action_inv_right G l (fintype_instance x.1.1) (q_bracket_bound p' hp'), ← show _ = multiplicative_action_instance _ (q p') from e, action_inv_right G l (fintype_instance x.1.1) (q_bracket_bound p hp), a1,
          smul_smul] at a3
        exact ⟨_, mul_ne_zero a2 a0, a3⟩)])
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 u1
  exact ⟨p, t1 hp, ((cons_vector_def r 𝔲 D V hV p (subset_X hV (h1 p (t1 hp)).1)).1 _ (q_bracket_bound p hp) (pm_identity p hp)).2 (((cons_vector_def r 𝔲 D V hV _ (q_bracket_bound p hp)).2
    _ (fintype_instance x.1.1)).2.2 (e ▸ ju r 𝔲 D _ _ T (measure_preserving_image_and_measure G b hg D (fintype_instance x.1.1) hV).1 double_submodule_via_product (e ▸ ev_negation_identity p hp) triple_product_of_t_minus_one_is_zero u4 h_snd_bound))⟩

end theta_series_lie_algebra.lie_algebra_polynomial_separation
