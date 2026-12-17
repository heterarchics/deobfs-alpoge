import Proofs.complexity_height_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure.field_setup

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

section

variable {K : Type} [Field K] {A : Subfield K} (tr : log_valuation_class A) {f g : valuation_data_valuation_norm_height_bounds K → ℝ}

theorem integrality_condition_height_bound_main_theorems.of_fintype_sum (h : is_log_ratio_of_suprema A f) : integrality_condition_height_bound_main_theorems A f := ⟨1, one_ne_zero, by simpa using h⟩

include tr

theorem integrality_condition_height_bound_main_theorems.all {ι : Type} [Finite ι] {f : ι → valuation_data_valuation_norm_height_bounds K → ℝ} (h : ∀ i, integrality_condition_height_bound_main_theorems A (f i)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ i, is_log_ratio_of_suprema A fun τ => n * f i τ := by
  have := Fintype.ofFinite ι
  choose n h0 h using h
  refine ⟨∏ i, n i, Finset.prod_ne_zero_iff.mpr fun i _ => h0 i, fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  convert tr.int _ c (h i) using 2
  rw [hc]
  push_cast
  ring

theorem integrality_condition_height_bound_main_theorems.pair_satisfies (hf : integrality_condition_height_bound_main_theorems A f) (hg : integrality_condition_height_bound_main_theorems A g) :
    ∃ n : ℕ, n ≠ 0 ∧ (is_log_ratio_of_suprema A fun τ => n * f τ) ∧ is_log_ratio_of_suprema A fun τ => n * g τ :=
  (integrality_condition_height_bound_main_theorems.all tr (f := ![f, g]) (Fin.forall_fin_two.mpr ⟨hf, hg⟩)).imp fun _ h => ⟨h.1, h.2 0, h.2 1⟩

theorem integrality_condition_height_bound_main_theorems.add (hf : integrality_condition_height_bound_main_theorems A f) (hg : integrality_condition_height_bound_main_theorems A g) : integrality_condition_height_bound_main_theorems A fun τ => f τ + g τ :=
  (hf.pair_satisfies tr hg).imp fun _ h => ⟨h.1, by simpa only [mul_add] using tr.add _ _ h.2.1 h.2.2⟩

theorem integrality_condition_height_bound_main_theorems.sub_2 (hf : integrality_condition_height_bound_main_theorems A f) (hg : integrality_condition_height_bound_main_theorems A g) : integrality_condition_height_bound_main_theorems A fun τ => f τ - g τ := (hf.pair_satisfies tr hg).imp fun _ h =>
  ⟨h.1, by simpa only [sub_eq_add_neg, mul_add, mul_neg] using tr.add _ _ h.2.1 (tr.neg _ h.2.2)⟩

theorem integrality_condition_height_bound_main_theorems.sup_2 (hf : integrality_condition_height_bound_main_theorems A f) (hg : integrality_condition_height_bound_main_theorems A g) : integrality_condition_height_bound_main_theorems A fun τ => max (f τ) (g τ) := (hf.pair_satisfies tr hg).imp fun n h =>
  ⟨h.1, by simpa only [mul_max_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) n)] using tr.max _ _ h.2.1 h.2.2⟩

theorem integrality_condition_height_bound_main_theorems.combine_2 (hf : integrality_condition_height_bound_main_theorems A f) (hg : integrality_condition_height_bound_main_theorems A g) : integrality_condition_height_bound_main_theorems A fun τ => min (f τ) (g τ) := (hf.pair_satisfies tr hg).imp fun n h =>
  ⟨h.1, by simpa only [mul_min_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) n)] using tr.min _ _ h.2.1 h.2.2⟩

theorem integrality_condition_height_bound_main_theorems.measurable_infi_finite {ι : Type} [Finite ι] {f : ι → valuation_data_valuation_norm_height_bounds K → ℝ} (h : ∀ i, integrality_condition_height_bound_main_theorems A (f i)) : integrality_condition_height_bound_main_theorems A fun τ => ⨅ i, f i τ :=
  (integrality_condition_height_bound_main_theorems.all tr h).imp fun n h =>
    ⟨h.1, by simpa only [Real.mul_iInf_of_nonneg (Nat.cast_nonneg n)] using tr.inf _ _ h.2⟩

theorem integrality_condition_height_bound_main_theorems.lattice_span_set (hf : integrality_condition_height_bound_main_theorems A f) (q : ℚ) {c : ℝ} (e : c = q) : integrality_condition_height_bound_main_theorems A fun τ => c * f τ := by
  obtain ⟨n, h0, h⟩ := hf
  refine ⟨q.den * n, mul_ne_zero q.den_ne_zero h0, ?_⟩
  convert tr.int _ q.num h using 2
  rw [e, Rat.cast_def]
  push_cast
  field_simp

end

theorem measurable_mapped_coefficient (cartan_element_bracket_action : binary_tree.entropy_admissibility) {S : hyperbolic_graph_data} {K : Type} [Field K] {A : Subfield K} {z : coefficient_bundle K S} (ν : ℕ)
    (m : ℕ → ℕ) (hz : z.weight_predicate A) : is_log_ratio_of_suprema A fun τ => (z.map τ.φ).perturbed_point τ.v ν m := by
  obtain ⟨m1, double_poly_map, implication_chain_7, galois_division_valuation, transfer_integral_closure, galois_analytic_div, -⟩ := hz
  have al := cartan_element_bracket_action.alg K A
  have deg_lex_monomial_order := cartan_element_bracket_action.mon K A
  have a0 : polynomial_data_structure A fun _ => 0 := by simpa using al.nat 0
  have h1 (i t) : polynomial_data_structure A fun τ => (z.map τ.φ).eval_term ν i t := by
    rcases t with t | t | t
    · exact al.mul _ _ (al.sub _ _ (al.mul _ _ (al.atom _ (implication_chain_7 _ _).1) (al.atom _ (implication_chain_7 _ _).2))
        (al.mul _ _ (al.atom _ (implication_chain_7 _ _).1) (al.atom _ (implication_chain_7 _ _).2))) (al.atom _ (galois_division_valuation _ _))
    · simp only [coefficient_bundle.eval_term, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (double_poly_map _ _)) (al.atom _ (transfer_integral_closure _ _)), a0]
    · exact al.mul _ _ (al.atom _ m1) (al.atom _ (galois_analytic_div _ _))
  refine (cartan_element_bracket_action.trop K A).log _ (deg_lex_monomial_order.max _ _ deg_lex_monomial_order.one (deg_lex_monomial_order.sup _ _ fun ⟨t, j⟩ => deg_lex_monomial_order.mul _ _ (deg_lex_monomial_order.atom _ (al.div _ _
    (al.det _ _ fun i l => ?_) (al.det _ _ fun i l => al.atom _ (galois_analytic_div _ _)))) ?_))
  · simp only [Matrix.updateRow_apply]
    split_ifs
    exacts [h1 _ _, al.atom _ (galois_analytic_div _ _)]
  · rcases t with t | t | t
    exacts [deg_lex_monomial_order.inv _ (deg_lex_monomial_order.pow _ _ (deg_lex_monomial_order.atom _ (al.atom _ m1))), deg_lex_monomial_order.inv _ (deg_lex_monomial_order.atom _ (al.atom _ m1)), deg_lex_monomial_order.zero]

theorem integral_coefficient_property_conclusion (cartan_element_bracket_action : binary_tree.entropy_admissibility) (ce : boundedness_under_galois_maps) (norm_ratio_bound_special : algebraic_integrality_boundedness) : integral_coefficient_property := by
  intro K _ A S z J ⟨m1, double_poly_map, implication_chain_7, galois_division_valuation, transfer_integral_closure, galois_analytic_div, stabilizer_axioms, chart_existence⟩
  have al := cartan_element_bracket_action.alg K A
  have deg_lex_monomial_order := cartan_element_bracket_action.mon K A
  have tr := cartan_element_bracket_action.trop K A
  have h1 := (norm_ratio_bound_special K A).1
  have h2 (n) : integrality_condition_height_bound_main_theorems A fun τ => sup_det_log_bound τ.v (z.map τ.φ).b (z.map τ.φ).u n := .of_fintype_sum <|
    tr.log _ (deg_lex_monomial_order.sup _ _ fun q => deg_lex_monomial_order.sup _ _ fun σ => deg_lex_monomial_order.atom _ (al.det _ _ fun i j => al.div _ _
      (al.sub _ _ (al.atom _ (double_poly_map _ _)) (al.atom _ (double_poly_map _ _))) (al.sub _ _ (al.atom _ (m1 _)) (al.atom _ (m1 _)))))
  have h3 (x) : integrality_condition_height_bound_main_theorems A fun τ => (z.map τ.φ).complexity_expression_complexity_and_height_bounds_3 J τ.v x := by
    obtain ⟨ν, κ⟩ := x
    obtain ⟨c1, c2⟩ := ce S K A (z.c ν) κ.ν (fun τ => wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ) (chart_existence ν)
      fun w j => h1 _ _ w _ _ m1 implication_chain_7 j
    have matrix_divisibility_implies_subspace_preservation : integrality_condition_height_bound_main_theorems A fun τ => power_ring_hom τ.v ((z.map τ.φ).c ν).q :=
      .of_fintype_sum (tr.max _ _ tr.zero (tr.neg _ (tr.log _ (deg_lex_monomial_order.atom _ (al.atom _ (chart_existence ν).1)))))
    have four_element_fin_vector := matrix_divisibility_implies_subspace_preservation.lattice_span_set tr ((κ.2.2 : ℕ) / (J + 1)) (c := κ.α) (by simp [has_int_sieve_bilinear_intersection_axioms_2.α])
    have shifted_cl_index := matrix_divisibility_implies_subspace_preservation.lattice_span_set tr (3 * (((κ.2.2 : ℕ) / (J + 1)) ^ 2 * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℚ))) (c := 3 * κ.z)
      (by simp [has_int_sieve_bilinear_intersection_axioms_2.z, has_int_sieve_bilinear_intersection_axioms_2.α])
    exact ((((((integrality_condition_height_bound_main_theorems.of_fintype_sum c1).sup_2 tr ((h2 1).sub_2 tr four_element_fin_vector)).add tr (h2 _)).sub_2 tr (h2 1)).lattice_span_set tr (2 * S.g - 2)
      (by simp)).add tr shifted_cl_index).add tr ((integrality_condition_height_bound_main_theorems.of_fintype_sum (tr.add _ _ c2 (measurable_mapped_coefficient cartan_element_bracket_action κ.ν κ.m (chart_existence ν)))).lattice_span_set tr S.A (by simp))
  have h4 : integrality_condition_height_bound_main_theorems A fun τ => (z.map τ.φ).minimum_complexity_bound J τ.v := ((h2 _).lattice_span_set tr (2 * S.g - 2) (by simp)).combine_2 tr (.measurable_infi_finite tr h3)
  exact ⟨h4, ((h4.lattice_span_set tr (S.m * (S.m - 1) / 2) (by simp)).add tr (.of_fintype_sum
    (tr.log _ (cartan_element_bracket_action.mat K _ A _ (fun τ => z.V.map τ.φ) _ (fun i j => al.atom _ (galois_analytic_div i j)) (h1 _ _ _ _ _ m1 galois_division_valuation)).1))).sub_2 tr
    (.of_fintype_sum (tr.log _ (cartan_element_bracket_action.mat K _ A _ (fun τ => z.V₁.map τ.φ) _ (fun i j => al.atom _ (stabilizer_axioms i j)) (h1 _ _ _ _ _ m1 transfer_integral_closure)).1))⟩

theorem delta_image_ideal (ad : combined_axioms_bundle) (drop_prefix_x : binary_tree.entropy_admissibility) (sp : ultraproduct_transfer_framework.entropy_admissibility) (value_group_s : adelic_height_axioms) (norm_ratio_bound_special : integral_coefficient_property) (ta : trivial_square_zero_spec) (linear_combination_nonnegativity : main_structure_unitary_approximation_setup)
    (instance_schmidt_bass_valuation_theory_3 : ultraproduct_pushforward_property) : bounded_to_subring := by
  intro I U K _ _ _ φ κ _ a hφ halg S F _ _ _ D J n' p A hD hn htan hmem ε hε
  obtain ⟨h0, n, n0, h⟩ := norm_ratio_bound_special K A S D.color_count J hmem
  have n1 : (0 : ℝ) < n := by positivity
  obtain ⟨C, Z, morphism_evaluation_at_points, hC⟩ := drop_prefix_x.transfer I U K φ κ a hφ halg A _ h (fun L Ω _ _ _ t hB i => by
    have := hB.closed
    have convolution_shift_identity_witt_vector_measure := ad.mean L Ω t hB
    have pointwise_sum_lift {f} (h : integrality_condition_height_bound_main_theorems A f) : finite_dg_structure fun b : ring_hom_data L t => f ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ := by
      obtain ⟨n, n0, h⟩ := h
      have := (drop_prefix_x.local_existence_main K L Ω t hB i).1 A _ h
      simpa [n0] using convolution_shift_identity_witt_vector_measure.map₂ (fun a _ => (n : ℝ)⁻¹ * a) _ _ (by simp) this this
    obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend K F).1 Ω i
    obtain ⟨X, hX⟩ := sp.frames _ _ K F Ω _ _ _ hl D.X
    obtain ⟨σ, hσ⟩ := sp.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ K F Ω _ _ _ hl
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := ((instance_schmidt_bass_valuation_theory_3 _ _ K F Ω _ _ _ hl D.X X σ hX hσ S D rfl hD).and
      ((ta K S.s S.r n' p D.b D.u).2 _ Ω _ _ hl.const)).exists
    have h4 := linear_combination_nonnegativity S Ω F' _ h1 L t J n' p hB hn (h3.mpr htan)
    rw [h2] at h4
    exact (mul_nonneg n1.le (h4 (pointwise_sum_lift h0))).trans_eq (convolution_shift_identity_witt_vector_measure.integral_axioms_2.smul n _ (pointwise_sum_lift ⟨n, n0, h⟩)).symm) (n * ε) (by positivity)
  refine ⟨C / n, Z, morphism_evaluation_at_points, hC.mono fun i hi E _ _ _ T hT => ?_⟩
  obtain ⟨h1, h2⟩ := hi E T hT
  have h3 : finite_support_adelic_weight T fun v => (D.color_count.map (φ i)).final_bound_expression J v := h1.subset fun v frame_derivative_formula => mul_ne_zero n1.ne' frame_derivative_formula
  refine ⟨h3, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h2.trans_eq ((value_group_s E T).2.2.1 _ n h3).2)) n1⟩
  field_simp

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure.field_setup
