import Proofs.analytic_deformation_zeros
import Proofs.matrix_cover_decomp
import Proofs.level_bound_cardinality
import Proofs.number_field_height_bounds_2
import Proofs.davenport_construction

set_option autoImplicit false
noncomputable section
namespace good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
open Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra Filter Topology
open MvPolynomial (aeval rename)
open approximation_growth_bounds (growth_param_conditions E iterated_power_tower_bounded_height_finiteness Le approximate_function le_one_of_le_enum E_geq_R_monotone_lower_bound up E_add_cancel)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions ht normalized_log_discriminant_height_bounds_and_theta_series_approximation p_adic_condition algebraic_structure_data_centralizer_adjoin_approximation poly_size_bound coercion_difference two_pow_d_le_D scaling_factor_existence toroidal_decomposition_data quotient_ker_one_minus_sigma_mod_range)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
open good_triples_height.H (sqrt_trace_subharmonic unit_conjugate bounded_degree_algebraic_closure derivative_ideal_existence coefficient_matrix_bound integer_vector_existence_bijection polynomial_substitution_consistency height_bound_algebraic_values product_in_number_field)
variable {g r M : ℕ}

theorem linear_combination_preserves_congruence {𝔲 : theta_series_lie_algebra.Sub r} {ι : Type} (s : Finset ι) {χ : optional_ordered_pair r → ℤ} {e : ι → optional_ordered_pair r → ℤ} (n : ℤ) (a : ι → ℤ) (h : eigenvector_equation 𝔲 χ)
    (he : ∀ i, eigenvector_equation 𝔲 (e i)) : eigenvector_equation 𝔲 fun o => n * χ o - ∑ i ∈ s, a i * e i o := by
  refine ⟨?_, fun S hS => ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [← Finset.mul_sum, h.1, (he _).1, mul_zero, Finset.sum_const_zero, sub_zero]
  · push_cast
    simp only [sub_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [← Finset.mul_sum, h.2 S hS, (he _).2 S hS, mul_zero, Finset.sum_const_zero, sub_zero]
theorem aeval_zero_equiv_after_scaling {σ : Type} {N : ℕ} {f : MvPolynomial σ ℚ} {P : MvPolynomial σ ℤ}
    (h : MvPolynomial.map (Int.castRingHom ℚ) P = 2 ^ N * f) (z : σ → ℂ) : aeval z P = 0 ↔ aeval z f = 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, h, map_mul, map_pow, map_ofNat]
  exact mul_eq_zero_iff_left (pow_ne_zero _ two_ne_zero)
theorem cardinality_bounds_for_finite_types {R μ n : ℕ} (h_block_diag_support : growth_param_conditions R) (hg : g ≤ R) (hr : r ≤ R) (hM : M ≤ R) (hμ : μ ≤ R) (hn : n ≤ R) (T : triplet_structure (g + r)) :
    2 * Fintype.card (congruent_mod_n M T × (coefficient_sum_type g r M ⊕ algebraic_structure_data_centralizer_adjoin_approximation r ⊕ Fin n)) + Fintype.card (Fin μ ⊕ has_base_supp g r M (algebraic_structure_data_centralizer_adjoin_approximation r ⊕ Fin n)) ≤ E 11 R ∧
    iterated_power_tower_bounded_height_finiteness 5 R ≤ E 11 R ∧ 2 * iterated_power_tower_bounded_height_finiteness 2 R ≤ E 11 R ∧ E 10 R ≤ E 11 R ∧ Fintype.card (coefficient_sum_type g r M × coefficient_sum_type g r M) * (4 * (E 3 (E 11 R) *
      (Fintype.card (Option (Fin 4 × separating_model_data g M)) * E 20 R + 1))) ≤ E 30 R := by
  classical
  have a : Le 5 R (iterated_power_tower_bounded_height_finiteness 5 R) := fun _ => le_rfl
  have b : Le 2 R (iterated_power_tower_bounded_height_finiteness 2 R) := fun _ => le_rfl
  have c : E 3 (E 11 R) ≤ E 20 R := by rw [E_add_cancel]; exact up le_rfl
  have d := le_refl (E 20 R)
  generalize E 3 (E 11 R) = x at c
  refine ⟨approximate_function (k := 10) h_block_diag_support ?_, up (le_one_of_le_enum h_block_diag_support a.mono), up (le_one_of_le_enum h_block_diag_support (Le.mul Le.rational_num_bound b).mono), up le_rfl,
    up (approximate_function (k := 20) h_block_diag_support ?_)⟩ <;>
  repeat' first | (apply Le.mu_applied_to_base; with_reducible assumption) | (apply Le.le_of_le_R; with_reducible assumption) | (apply Le.self_2; decide) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.le_fin_card | apply Le.le_sum_card_x | apply Le.le_prod_card | apply Le.le_option_card | apply Le.le_subtype_card | apply Le.le_fun_card)

attribute [local irreducible] approximation_growth_bounds.E approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness in
theorem top (h0 : quotient_ker_one_minus_sigma_mod_range) (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (go : existence_of_cover 7) (level_three_matrix_membership : bounded_degree_algebraic_closure) (cons_vector : derivative_ideal_existence) (matrix_factorization_bound_theta_galois_valuation_bounds : coefficient_matrix_bound) (Z_F_family : integer_vector_existence_bijection) (par : polynomial_substitution_consistency) (iterated_triple_composition_bound : height_bound_algebraic_values)
    (inv : product_in_number_field) (tan : symmetric_determinant_vanishing) : goal_g := by
  classical
  rintro core g M lv r 𝔲 D R amf_construction μ hμ 𝒢 pr k k₁ _ _ a T conjecture_implies_weak_conjecture y t conditional_vector_map rk special_mu_set ⟨s, c, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ le_add_dup wt
  have hT : T ∈ extended_siegel_domain g r := special_mu_set.1
  have transfer_relation_at_N : M ≤ R := (E_geq_R_monotone_lower_bound 95 M).trans amf_construction.1.1
  have h_block_diag_support : growth_param_conditions R := lv.product_with_multiplier.mono transfer_relation_at_N
  have seq_E6_toM : g ≤ R := (Nat.le_add_right g r).trans amf_construction.1.2
  have rR : r ≤ R := (Nat.le_add_left r g).trans amf_construction.1.2
  have h4 : 4 ∣ M := lv.relation_energy_divides_M (by norm_num) (le_trans (by norm_num) ((OpSubgroupStructure.tower_one_lower_bound g).E 7))
  obtain ⟨c₀, nm⟩ : ∃ c₀ : congruent_mod_n M T, ∀ m ∈ s, theta_series_lie_algebra.co M T (some m, c₀.1 (some m)) = theta_series_lie_algebra.co M T (none, c₀.1 none) := by
    obtain ⟨_, 𝒯, hg⟩ := go g M lv
    choose c' hc' using ((graded_alg_hom_iterated g r M _ 𝒯 hg).off T hT).2
    refine ⟨⟨fun o => if theta_series_lie_algebra.co M T (o, c o) = 0 then c' o else c o, fun o => ?_⟩, fun m hm => ?_⟩
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg k_leq_R_bound, if_neg ((card_le_two_pow_T m hm).trans_ne k_leq_R_bound), card_le_two_pow_T m hm]
  obtain ⟨f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, bracket_c_a_zero⟩ := cardinality_bounds_for_finite_types h_block_diag_support seq_E6_toM rR transfer_relation_at_N hμ amf_construction.2.1 T
  obtain ⟨n, e₁, n0, nb, he₁, relation_B_unique⟩ := Z_F_family r R 𝔲 s h_block_diag_support rR amf_construction.2.2.2 bound_iterated
  obtain ⟨e₂, he₂, par⟩ := par g r M 𝔲 D R h_block_diag_support amf_construction μ 𝒢 c₀.1 pr
  have pp : ∀ χ, eigenvector_equation 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun m => (he₁ m).1, fun i => (he₂ i).1⟩
  have integrable_fderiv_smul := fun c => constructed_element_in_field (fun e => inv g M lv r 𝔲 D R amf_construction T hT k e conditional_vector_map rk) c pp
  have cn := co_none_eq (M := M) hT.1
  obtain ⟨x, hx⟩ : ∃ x : congruent_mod_n M T × (coefficient_sum_type g r M ⊕ algebraic_structure_data_centralizer_adjoin_approximation r ⊕ Fin D.n) → k, ∀ c j, (x (c, j) : ℂ) = combined_gauge_map c.1 (Sum.elim e₁ e₂) T j :=
    ⟨fun j => ⟨_, integrable_fderiv_smul j.1.1 j.2⟩, fun _ _ => rfl⟩
  have root_of_unity_or_theta : ∀ b, (x (c₀, .inl (none, b)) : ℂ) = growth_factor_growth_sequence_moments M (c₀.1 none) (delta_i T) b := fun b => by
    rw [hx, combined_gauge_map, Sum.elim_inl, cn, cn, growth_factor_growth_sequence_moments]
  have gt : ∀ (c : congruent_mod_n M T) o b, (x (c, .inl (o, b)) : ℂ) = poly_size_bound M (delta_i T) b (cross_block_apply T o) / poly_size_bound M (delta_i T) (c.1 o) (cross_block_apply T o) :=
    fun c o b => (hx c _).trans (show theta_series_lie_algebra.co M T (o, b) / theta_series_lie_algebra.co M T (o, c.1 o) = _ by
      rw [co_gaussian_formula hT.1 o b, co_gaussian_formula hT.1 o (c.1 o), mul_div_mul_right _ _ (torus_fourier_theta_series.complex_exp_ne_zero_torus_fourier_theta_series _)])
  have om : ∀ (v : AbsoluteValue k ℝ) E' (c : congruent_mod_n M T) o, ultrametric_bounded_ultrametric_germ_davenport v E' → v 2⁻¹ ≤ E' →
      (∀ b, v (x (c₀, .inl (none, b))) ≤ E' ∧ v (x (c₀, .inl (none, b)))⁻¹ ≤ E') → (∀ p, v (x (c, .inl p)) ≤ 1) →
      ∃ A : separating_model_data g M → separating_model_data g M → k, (∀ a b, v (A a b) ≤ E' ^ E 11 R) ∧
        ∀ w b, coercion_difference M (delta_i T) (c₀.1 none) 0 w b = ∑ a, A b a * coercion_difference M (delta_i T) (c.1 o) (cross_block_apply T o) w a :=
    fun v E' c o a1 a2 a3 a_le_t_minus_invR_times_J_with_Q => (matrix_factorization_bound_theta_galois_valuation_bounds g M R h4 lv.1 h_block_diag_support seq_E6_toM transfer_relation_at_N _ hT.2 k (c₀.1 none) (c.1 o) (cross_block_apply T o)
      (fun b => x (c₀, .inl (none, b))) (fun b => x (c, .inl (o, b))) v E' conditional_vector_map (cn _ ▸ c₀.2 none)
      (left_ne_zero_of_mul (co_gaussian_formula (M := M) hT.1 o _ ▸ c.2 o)) a1 a2 fun b => ⟨root_of_unity_or_theta b, gt c o b, a_le_t_minus_invR_times_J_with_Q _, a3 b⟩).imp
      fun A h => ⟨fun a b => (h.1 a b).trans (pow_le_pow_right₀ a1.1 f2), h.2⟩
  obtain ⟨v, v1, v2⟩ := triv k
  choose A _ hA using fun o => om v 1 c₀ o ⟨le_rfl, Real.exp_zero ▸ v2⟩ (v1 _) (fun _ => ⟨v1 _, v1 _⟩) fun _ => v1 _
  obtain ⟨𝒟, W, sq, cons_vector_def⟩ := cons_vector g M R h4 lv.1 h_block_diag_support seq_E6_toM transfer_relation_at_N {c | rational_theta_series M (delta_i T) c = 0} (c₀.1 none)
  have ok : bound_predicate.base_change_data ⟨T, c₀, Sum.elim e₁ e₂, 𝒟, W, a, ⟨_, conditional_vector_map⟩, fun b => x (c₀, .inl (none, b)), x, A, toroidal_decomposition_data M 𝔲 T⟩ (E 11 R) := by
    refine ⟨h_block_diag_support.E 11, f1, hT, rfl, root_of_unity_or_theta, hx, cons_vector_def _ hT.2 rfl fun h => c₀.2 none ((cn _).trans h),
      fun c => ⟨(level_three_matrix_membership _ _ _ _ 0).1 (sq c).1 f2, fun a b => (level_three_matrix_membership _ _ _ _ 0).1 ((sq c).2 a b) f2⟩,
      fun χ => ⟨(pp χ).1, fun o => ?_⟩, ⟨n, sᶜ, .inl, n0, nb.trans f2, fun χ o => sub_eq_zero.1 (congrFun (relation_B_unique _
        (linear_combination_preserves_congruence sᶜ n (fun m => Sum.elim e₁ e₂ χ (some m)) (pp χ) fun m => (he₁ m).1) fun m hm => ?_) o)⟩, hA,
      fun w ⟨z, integer_matrix_one, total_scale, power_p_minus_one_in_closure, four_vector_interleave⟩ => tan g M lv r R amf_construction.1 T hT c₀.1 c₀.2 w ⟨z, integer_matrix_one, total_scale, power_p_minus_one_in_closure, fun f h => four_vector_interleave f (h.mono bracket_mul_vec_commute_phi)⟩, om,
      fun v c χ O hb hV h => is_unit_mod_p_adic v O hV (by_contra fun hn => h ⟨fun m => Sum.elim e₁ e₂ χ (some m), c.1, fun Z one_point_weighted_sum_probabilistic_independence_bounds => ?_,
        fun o c' => ?_, ?_⟩), fun Δ S a1 a2 a3 a_le_t_minus_invR_times_J_with_Q => par _ T conjecture_implies_weak_conjecture c₀.2 Δ S a1 a2 a3 le_add_dup ?_ _ _ pp⟩
    · rcases χ with m | i
      exacts [((he₁ m).2.1 o).trans f2, ((he₂ i).2 o).trans (E_geq_R_monotone_lower_bound 11 R)]
    · simp only [(he₁ _).2.2 m hm, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_compl, hm, not_false_eq_true, if_true]
      ring
    · have := (pp χ).2 Z one_point_weighted_sum_probabilistic_independence_bounds
      rwa [Fintype.sum_option, Option.elim_none, mul_zero, zero_add] at this
    · have := (O.valuation_le_one_iff _).2 ((hV _).2 (hb (o, c')))
      rwa [hx, combined_gauge_map, Sum.elim_inl, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (c.2 o)))] at this
    · have e := prod_div_pow_eq_prod_pow_when_exponents_sum_zero (fun o => theta_series_lie_algebra.co M T (o, c.1 o)) _ (pp χ).1 (c.2 none)
      rw [Fintype.prod_option, div_self (c.2 none), _root_.one_zpow, one_mul] at e
      rw [e]
      exact fun z => hn ((congrArg _ (hx c (.inr χ))).trans z)
    · rintro f ⟨⟨P, p1, p2⟩, two_pow_le_ack_three⟩
      have e : ∀ T' : triplet_structure (g + r), aeval (Sum.elim (unit_conjugate a) (combined_gauge_map c₀.1 (Sum.elim e₁ e₂) T')) (rename (Sum.map id (Sum.map id .inr)) P) = 0 ↔
          aeval (Sum.elim (fun i => (a i : ℂ)) (combined_gauge_map c₀.1 e₂ T')) f = 0 := fun T' => by
        rw [MvPolynomial.aeval_rename, ← aeval_zero_equiv_after_scaling p1]
        exact iff_of_eq (congrArg (aeval · P = 0) (funext (by rintro (_ | _ | _) <;> rfl)))
      exact (a_le_t_minus_invR_times_J_with_Q _ ((rank_preserved_under_injective_rename p2 _).mono (by omega) (by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; exact pow_le_pow_right₀ one_le_two l_fixes_vector_c)) ((e T).2 two_pow_le_ack_three)).mono
        fun s h => (e _).1 h
  have e1 : ht x ≤ _ := core g r M k _ _ _ _ _ _ ok subset_rfl t wt
  obtain ⟨p1, p2, two_pow_le_ack_three⟩ := height_module_rank_nonneg k wt
  have e2 := (schmidt_subspace_height_bound_ultrametric_germ_davenport (c₀ := c₀.1) h0 special_mu_set.2.2 c₀.2 (fun χ => (pp χ).1) (fun j => x (c₀, j)) (hx c₀)).2 (by
    rintro (_ | m)
    · exact .inl rfl
    by_cases hm : m ∈ s
    · exact .inl (nm m hm)
    refine .inr ⟨.inl m, (((he₁ m).2.2 m hm).trans (if_pos rfl)).trans_ne n0, ?_⟩
    rintro (_ | m') h
    · exact .inr rfl
    by_cases hm' : m' ∈ s
    · exact .inr (nm m' hm')
    · exact .inl (((he₁ m).2.2 m' hm').trans (if_neg fun e => h (congrArg some e))))
  have g_inverse_lipschitz : ht (fun j => x (c₀, j)) ≤ ht x := by
    rw [ht_eq_sum x, Fintype.sum_prod_type, ht_eq_sum]
    exact Finset.single_le_sum (f := fun c => ∑ j, recursive_sequence_def (x (c, j))) (fun _ _ => Finset.sum_nonneg fun _ _ => normalized_log_height_nonneg_ultrametric_germ_davenport _)
      (Finset.mem_univ c₀)
  have trace_zero_sl2_subalgebra : ∀ b, recursive_sequence_def (x (c₀, .inl (none, b))) ≤ E 20 R * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + Module.finrank ℚ k) := fun b => by
    obtain ⟨u, hu⟩ : ∃ u : separating_model_data g M × separating_model_data g M → k, ∀ c, (u c : ℂ) = scaling_factor_existence (rational_theta_series M (delta_i T)) c :=
      ⟨fun c => ⟨_, by
        have := integrable_fderiv_smul (fun _ => c.2) (.inl (none, c.1))
        rwa [combined_gauge_map, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show x (c₀, .inl (none, b)) = u (b, c₀.1 none) from Subtype.ext ((root_of_unity_or_theta b).trans (hu (b, c₀.1 none)).symm)]
    exact (component_height_bounded_by_tuple_height u _).trans (iterated_triple_composition_bound g M lv R ⟨amf_construction.1.1, seq_E6_toM⟩ _ hT.2 k u conditional_vector_map hu)
  have s0 := (normalized_log_height_nonneg_ultrametric_germ_davenport _).trans (trace_zero_sl2_subalgebra (c₀.1 none))
  have z0 : recursive_sequence_def (0 : k) = 0 := by rw [recursive_sequence_def, Height.logHeight₁_zero, zero_div]
  have integer_matrix_one : recursive_sequence_def (⟨_, conditional_vector_map⟩ : k) = 0 := by
    have := (good_triples_height.P.factorization_exponent_stability_result h0 (n := 8 * M ^ 2) (by have := lv.1; positivity)).2
    push_cast at this
    exact (good_triples_height.P.matrix_block_inverse_formula h0 k ⟨_, conditional_vector_map⟩).symm.trans this
  have eventually_property_c_at_top := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => option_eval_selector_preserves_property (ζ := (⟨_, conditional_vector_map⟩ : k)) (p := 0) (q := 0)
    (fun w => recursive_sequence_def w ≤ E 20 R * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + Module.finrank ℚ k)) (integer_matrix_one.trans_le s0)
    (fun b => ⟨trace_zero_sl2_subalgebra b, by rw [recursive_sequence_def, Height.logHeight₁_inv]; exact trace_zero_sl2_subalgebra b⟩) (fun _ => z0.trans_le s0) (fun _ => z0.trans_le s0) i
  rw [ht_eq_sum (bound_predicate.int_matrix_to_ring_hom _), Fintype.sum_sum_type] at e1
  replace e1 := e1.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (ht_eq_sum a).ge eventually_property_c_at_top) le_rfl) (Nat.cast_nonneg _))
  have a0 : 0 ≤ ht a := (Finset.sum_nonneg fun i _ => normalized_log_height_nonneg_ultrametric_germ_davenport (a i)).trans (ht_eq_sum a).ge
  refine e2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 bracket_c_a_zero) (by positivity)))
  rw [nsmul_eq_mul, Finset.card_univ] at e1
  push_cast
  rw [mul_assoc, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (g_inverse_lipschitz.trans (e1.trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))) (by norm_num)) (Nat.cast_nonneg _)
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Option (Fin 4 × separating_model_data g M))))
    (Nat.cast_nonneg (E 20 R))) (add_nonneg p2 a0)]
end good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
