import Proofs.resultant_countability
import Proofs.odd_decomposition_height

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open Module reduced_basis_valuation IntermediateField special_subvariety_dynamical_conjectures scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.ultraproduct_transfer_framework
open scheme_height_bounds.binary_tree (valuation_to_absolute_value_valuation_norm_height_bounds)
open scoped Classical

namespace indexed_bundle_construction

structure sieve_parameter_conditions where
  S : hyperbolic_graph_data
  (n J a n' : ℕ)
  (A₀ ε : ℝ)
  p : Fin n' → MvPolynomial (Fin S.s) ℤ
  hp : ∀ j, mv_poly_size (p j) ≤ a
  le : S.s ≤ S.L ∧ S.r ≤ S.L ∧ n' ≤ S.L ∧ S.L' ≤ S.L * S.m * S.L + S.L
  le' : S.M ≤ S.L * S.L * (S.L + 1) * S.L ∧ S.M' ≤ S.L * S.L * (S.L' + 1) * S.L ∧ S.M₁ ≤ S.L * S.L * (S.L₁ + 1) * S.L

def sieve_parameter_conditions.frame_K_nonzero (π : sieve_parameter_conditions) : ℕ × ℝ × positive_real :=
  (π.S.g + π.n + π.S.n₀ + π.S.n₁ + π.S.A + π.S.L + π.S.L₁ + π.J + π.S.m + π.a, π.A₀, mk_positive_real π.ε)

instance : has_nat_size sieve_parameter_conditions := ⟨fun π => sz π.frame_K_nonzero⟩

def sieve_parameter_conditions.epsilon_bound (π : sieve_parameter_conditions) : ℝ := π.ε / (Nat.card (independent_pair_structure π.S π.n) * (π.A₀ + 1) + 1)

theorem projections_are_well_founded : admissible_growth sieve_parameter_conditions.S ∧ admissible_growth sieve_parameter_conditions.n ∧ admissible_growth sieve_parameter_conditions.J ∧ admissible_growth sieve_parameter_conditions.a ∧ admissible_growth sieve_parameter_conditions.n' ∧ admissible_growth fun π : sieve_parameter_conditions => π.epsilon_bound⁻¹ := by
  have k : admissible_growth sieve_parameter_conditions.frame_K_nonzero := admissible_growth.id' (α := sieve_parameter_conditions)
  have t {f : sieve_parameter_conditions → ℕ} (h : ∀ π : sieve_parameter_conditions, f π ≤ π.S.g + π.n + π.S.n₀ + π.S.n₁ + π.S.A + π.S.L + π.S.L₁ + π.J + π.S.m +
    π.a) : admissible_growth f := k.fst_3.weight_dominate h
  have L : admissible_growth fun π : sieve_parameter_conditions => π.S.L := t fun _ => by omega
  have L₁ : admissible_growth fun π : sieve_parameter_conditions => π.S.L₁ := t fun _ => by omega
  have m : admissible_growth fun π : sieve_parameter_conditions => π.S.m := t fun _ => by omega
  have L' : admissible_growth fun π : sieve_parameter_conditions => π.S.L' := admissible_growth.weight_dominate (by fun_prop) fun π => π.le.2.2.2
  have M : admissible_growth fun π : sieve_parameter_conditions => π.S.M := admissible_growth.weight_dominate (by fun_prop) fun π => π.le'.1
  have M' : admissible_growth fun π : sieve_parameter_conditions => π.S.M' := admissible_growth.weight_dominate (by fun_prop) fun π => π.le'.2.1
  have M₁ : admissible_growth fun π : sieve_parameter_conditions => π.S.M₁ := admissible_growth.weight_dominate (by fun_prop) fun π => π.le'.2.2
  have n : admissible_growth sieve_parameter_conditions.n := t fun _ => by omega
  have S : admissible_growth sieve_parameter_conditions.S := ((((((k.fst_3.add L).add L).add L').add M).add M').add M₁).of_size_dominated fun π => by
    have := π.le
    rw [size_decomposition, size_nat_eq_self, sieve_parameter_conditions.frame_K_nonzero]
    omega
  refine ⟨S, n, t fun _ => by omega, t fun _ => by omega, L.weight_dominate fun π => π.le.2.2.1, ?_⟩
  simp only [sieve_parameter_conditions.epsilon_bound, inv_div]
  exact (((type_nonempty_indexed_bundle_construction_3 S n).2.nat_coe_real.real_mul (k.snd.fst_3.real_add (.const 1))).real_add (.const 1)).measurable_div_positive_real k.snd.snd

theorem top_sub_contains_all {k : Type} [Field k] {S : hyperbolic_graph_data} (z : solution_data_main_conjecture_and_valuation_frame k S) : z.weight_predicate (⊤ : Subfield k) := by
  simp [solution_data_main_conjecture_and_valuation_frame.weight_predicate, coefficient_bundle.weight_predicate]

theorem delta_image_ideal (ol : valuation_frame_bundle) (perturbation_weight : main_hypotheses_bundle_transcendence_main_implications) (wl : main_transfer_properties) (reflection_fixes_v : countability_condition) (gt : mapped_vector_sum_property) (mv_poly_add_coeff : permutation_agreement_data) (norm_ratio_bound_special : field_setup.integral_coefficient_property)
    (linear_combination_nonnegativity : field_setup.main_structure_unitary_approximation_setup) : ∃ B : ℕ → ℕ, admissible_growth B ∧ ∀ π : sieve_parameter_conditions, 0 < π.epsilon_bound → field_setup.main_property_statement π.S.g π.S.n₀ π.S.n₁ π.S.A →
      ∀ (σ : dual_algebraic_closure_Q →+* ℂ) (c : independent_pair_structure π.S π.n → dual_algebraic_closure_Q) (z : solution_data_main_conjecture_and_valuation_frame dual_algebraic_closure_Q π.S), uniform_shift_bound_section_bundle_quotient π.p (σ ∘ Sum.elim c (mv_polynomial_var_image z)) →
        main_approximation_theorem.universally_over_number_fields fun E _ _ _ => ∀ T : Ext E, (∀ i, is_rational_over E (c i)) → z.weight_predicate (algebraMap E dual_algebraic_closure_Q).fieldRange →
          finite_support_adelic_weight T (fun v => z.final_bound_expression π.J v) ∧
            -(finrank ℚ E * (π.epsilon_bound * ht c + B (sz π.frame_K_nonzero))) ≤ T.sum_phi fun v => z.final_bound_expression π.J v := by
  obtain ⟨S, n, J, a, n', scaled_lambda⟩ := projections_are_well_founded
  obtain ⟨C, theta_diff_in_valuation_subring, hC⟩ := perturbation_weight.transfer sieve_parameter_conditions (fun π => independent_pair_structure π.S π.n ⊕ configuration_type_transcendence_size_parameter_2 π.S) (fun π => independent_pair_structure π.S π.n) (fun _ => .inl)
    (fun π => uniform_shift_bound_section_bundle_quotient π.p) (type_nonempty_indexed_bundle_construction_3 S n) (bounded_degree_multivariate_construction perturbation_weight wl S n n' a sieve_parameter_conditions.p sieve_parameter_conditions.hp) (fun π => exists_frame_bound perturbation_weight wl mv_poly_add_coeff reflection_fixes_v π.p) _ sieve_parameter_conditions.epsilon_bound
    (gt sieve_parameter_conditions _ sieve_parameter_conditions.S (fun π => (identity_basis π.S).map .inr) sieve_parameter_conditions.J S J) scaled_lambda
  obtain ⟨B, auxiliary_expr_a23, -, hB⟩ := theta_diff_in_valuation_subring.bound
  refine ⟨B, auxiliary_expr_a23, fun π h0 hn σ c z hR E _ _ _ T hc hz => ?_⟩
  obtain ⟨h1, h2⟩ := hC π h0 (fun L τ hL x ⟨ht, C, _, _, X, e, _, f, Q, o, hx⟩ => by
    simp only [map_inr_unique x _ hx]
    refine linear_combination_nonnegativity _ ℂ C.K _ o L τ π.J π.n' π.p hL hn ht ?_
    obtain ⟨n, n0, h⟩ := (norm_ratio_bound_special ℂ ⊤ _ (build_structured_object (x ∘ .inl) X e f Q).color_count π.J (top_sub_contains_all _)).1
    have := (ol.term.local_existence_main ℂ L ℂ τ hL (.id ℂ)).1 ⊤ _ h
    have h2 := (ol.extended_scheme_structure_instance.combined_axioms.mean L ℂ τ hL).map₂ (fun a _ => (n : ℝ)⁻¹ * a) _ _ (by simp) this this
    simp only [ne_eq, Nat.cast_eq_zero, n0, not_false_eq_true, inv_mul_cancel_left₀] at h2
    exact h2) σ _ hR E T (by
      rintro (i | i)
      exacts [hc i, RingHom.mem_fieldRange.mp (xi_l_in_extended_set hz i)])
  refine ⟨h1, le_trans (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) h2⟩
  exact add_le_add le_rfl ((le_abs_self _).trans (hB π))

end indexed_bundle_construction

open indexed_bundle_construction scheme_height_bounds.matrix_step_function_data_structure.field_setup in
theorem main_implication_to_multivariate_bound : main_implication_to_multivariate_polynomial_frame_bound := by
  intro ol perturbation_weight wlo wf wl reflection_fixes_v en li gt
  have ⟨k, twisted_coeval_term, v, hp, t, sp⟩ := ol
  have re := final_result_implies_prop_h k.def_X v.index_indicator
  have proj_omega_action := lattice_axioms_imply_valuation_lift k.def_X v.entropy_admissibility_2 re (lattice_reduction_implies_frame_valuation_bound k.def_X v re) (implies_to_holds k.def_X v v.poly_eval_formula (valuation_extension_implies_schmidt_subspace v.poly) re)
  have no := main_result_module_statement t.row_at_label proj_omega_action
  have ce := uniform_height_bound_conclusion wlo.1 t proj_omega_action (nonarchimedean_valuation_approximation_property_height_bound_main_theorems_2 k.def_X t re)
  have coefficient_true_branch := equivalence_property_height_bound_main_theorems_2 k.def_X re
  have ta := main_structure_implies_jacobian_condition t.row_at_label
  have value_group_s := valuation_lift_implies_adelic_height v.entropy_admissibility_2 hp
  have reverse_zero_set_lift := digit_value t.row_at_label proj_omega_action no ce coefficient_true_branch value_group_s (prop_a11_holds k.def_X v.index_indicator t.row_at_label)
  have mv_poly_add_coeff := modular_form_frame_isomorphism_consequence wlo.1 sp proj_omega_action (main_result_93 k.def_X v.index_indicator) no
  obtain ⟨B, auxiliary_expr_a23, hB⟩ := indexed_bundle_construction.delta_image_ideal ol perturbation_weight wl reflection_fixes_v gt mv_poly_add_coeff (integral_coefficient_property_conclusion t (master_properties_imply_boundedness_under_galois t) (prop_a1_main_theorem t (master_properties_imply_boundedness_under_galois t)))
    (linear_combination_nonnegativity k twisted_coeval_term wlo.1 wlo.2.2.1 wf ce coefficient_true_branch ta (lattice_axioms_imply_separable_derivation k.def_X) (main_theorem_inter_prop_a k.combined_axioms wlo.2.1 t proj_omega_action))
  refine ⟨fun x => B (sz x), (auxiliary_expr_a23.comp (admissible_growth.size .id')).nat_coe_real, ?_⟩
  intro g n n₀ n₁ A N L₁ J m s n' A₀ ε p hA hn hm hε a ha
  refine ⟨_, rfl, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V hf hL hV hb hs f h_deformation => ?_⟩
  have h (c : field_setup.data_bundle_height_bound_main_theorems g n n₀ n₁ N L₁ J m s r n' A₀ p) (hE : ∀ t, is_rational_over c.E (c.a t)) :
      c.l ≤ m * (m - 1) / 2 * c.y + finrank ℚ c.E * (c.V + ε * (c.C.H + 1) +
        (B (sz (g + n + n₀ + n₁ + A + N + L₁ + J + m + a, A₀, mk_positive_real ε)) : ℝ) + ε * c.h) := by
    have hN := c.fixed.card
    have hr := c.construction_for_polynomial_evaluation.1
    obtain ⟨M, hM, M', hM', M₁, hM₁, σ, σ', σ₁, f, f₁, Q, Q', Q₁, hD⟩ := dependent_sequence_existence sp en no dual_algebraic_closure_Q c.K g n₀ n₁ m s r N N _ L₁
      c.C.z c.X c.b c.e c.u c.fixed hm (existence_bound_main_conjecture_and_valuation_frame hN m).1 ((existence_bound_main_conjecture_and_valuation_frame hN m).2 _ hL) A c.q c.c
      fun ν => ⟨(c.hc ν).1, fun w hw => ((c.hc ν).2 w hw).1⟩
    obtain ⟨h1, h2⟩ := c.upper A M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁ _ rfl hD
    have le (L : ℕ) : s * s * (L + 1) * degree_2 c.X ≤ N * N * (L + 1) * N := by gcongr <;> omega
    let π : sieve_parameter_conditions := ⟨⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩, n, J, a, n', A₀, ε, p, ha,
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, le_rfl⟩,
      hM.trans (le _), hM'.trans (le _), hM₁.trans (le _)⟩
    obtain ⟨h3, h4⟩ := geometric_setup_linear_recurrence_and_polynomial_bounds.swap _ (fun ν w i => ∑ j, image_subalgebra_adjoin (S := π.S) c.a ν w i j • c.e w j) (fun ν w hw => by
      funext i
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [image_subalgebra_adjoin, dite_eq_left hw]
      rfl) hD
    obtain ⟨τ, hR⟩ := ring_homomorphism_existence_for_evaluation li (hypothesis_implies_opaque_result2_holds sp) (main_result_83 sp) ta (S := π.S) (c := c.a) (p := p) c.C.half_module.1 c.construction_for_polynomial_evaluation
      ⟨coefficients_satisfy_vanishing_predicate c.C.half_module, c.X, c.e, c.fixed, Sum.elim f f₁, Sum.elim Q (Sum.elim Q' Q₁), h3,
        congrArg mv_polynomial_var_image h4.symm⟩
    obtain ⟨h5, reduction_coordinate_height_dichotomy, h7⟩ := c.height_bound_of_coefficients hp (base_and_condition_implies_reduction hp value_group_s) hA
    set κ : ℝ := Fintype.card (field_setup.auxiliary_structure_hensel_lift_main_2 g n n₀ n₁ s r) * (A₀ + 1) with hκ
    have h_nonneg_expression : 0 ≤ κ := by positivity
    have he : π.epsilon_bound = ε / (κ + 1) := by rw [sieve_parameter_conditions.epsilon_bound, Nat.card_eq_fintype_card]
    obtain ⟨z_sub_x_ne_zero, h_sub_ne_zero⟩ := hB π (he ▸ by positivity) hn τ c.a _ hR c.E c.T hE h1
    rw [← mul_assoc, ← hκ] at h7
    have eval_sum_result_2 : π.epsilon_bound * ht c.a ≤ ε * (c.C.H + 1 + c.h) := by
      rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h7.trans (by nlinarith)) hε.le
    have hd_one_one := mul_le_mul_of_nonneg_left eval_sum_result_2 (Nat.cast_nonneg (finrank ℚ c.E))
    have h12 := (add_le_add h_sub_ne_zero le_rfl).trans (h2 z_sub_x_ne_zero)
    change _ ≤ _ + _ * (_ + (B (sz π.frame_K_nonzero) : ℝ) + _)
    linarith
  have scaled_transcendence_basis : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X m f := by
    obtain ⟨-, -, h3⟩ := sp.dim dual_algebraic_closure_Q K X m (hf.genus_2 ▸ hf.low.1)
    refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_, h_deformation⟩
    rw [Set.finrank, h_deformation, h3 hm, hf.genus_2, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := mv_poly_add_coeff dual_algebraic_closure_Q K g n₀ n₁ m s _ N N _ L₁ C.z X b e u hf.top hm (existence_bound_main_conjecture_and_valuation_frame hf.card m).1
    ((existence_bound_main_conjecture_and_valuation_frame hf.card m).2 _ hL) f f₁ scaled_transcendence_basis hV.1
  let a₀ : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s ⊕ (Fin r × Fin s) → dual_algebraic_closure_Q :=
    Sum.elim (fun t => C.G.coeff (box t)) (Sum.elim b fun t => u t.1 t.2)
  refine ⟨Z' ∪ Z ∪ Finset.univ.image a₀, fun E _ _ _ T c q h' y l morphism_evaluation_at_points hc hq hu hy hl hvol hinf hfin => ?_⟩
  have h₀ (i) : is_rational_over E (a₀ i) := morphism_evaluation_at_points _ (by simp)
  refine h ⟨F, K, E, C, X, b, e, u, T, fun ν w i j => up (c ν w i j), fun ν => up (q ν), h', V, T.sum_phi y, T.sum_phi l,
    hf.top, hb, hs, fun ν => ⟨by simpa using (hc ν).1, fun w hw => ⟨?_, ((hc ν).2 w hw).2⟩⟩, hq, hu, ?_⟩ ?_
  · have := (algebraMap E dual_algebraic_closure_Q).map_det (c ν w)
    exact fun h0 => ((hc ν).2 w hw).1 ((map_eq_zero _).mp (this.trans h0))
  · intro A M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ D hD h_open_cover_2
    obtain ⟨h1, h2, h3⟩ := hZ' (algebraMap E dual_algebraic_closure_Q).fieldRange (fun a ha => morphism_evaluation_at_points a (by simp [ha])) A _ _
      M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ (fun ν => ⟨_, rfl⟩) (fun ν w i j => ⟨_, rfl⟩) D hD h_open_cover_2
    subst hD
    have h4 := reverse_zero_set_lift E T ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ K _ N J f f₁ Z V y l h_open_cover_2
      le_rfl scaled_transcendence_basis hV (fun a ha => morphism_evaluation_at_points a (by simp [ha])) (fun i j => RingHom.mem_fieldRange.mp (h2 i j))
      fun i j => RingHom.mem_fieldRange.mp (h3 i j)
    exact ⟨h1, h4 ⟨⟨hy, hl⟩, hvol, hinf, hfin⟩⟩
  · rintro (t | t | t | t | t)
    exacts [h₀ (.inl t), h₀ (.inr (.inl t)), h₀ (.inr (.inr t)), ⟨_, rfl⟩, ⟨_, rfl⟩]

end bounded_height_framework.algebraic_independence_bounding
