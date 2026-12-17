import Proofs.symbol_genus_slope_bounds
import Proofs.volume_divisor_height
import Proofs.schmidt_frame_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures main_approximation_theorem IsDedekindDomain
open scoped Classical

def bounded_family_of_sections : Prop := ∀ g d : ℕ, 2 ≤ g → ∃ B : ℝ, ∀ (m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A A' : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (C : smooth_proper_integral_curve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.genus_2 = g → C.good_outside_finset S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, scheme_height_bound_property C (l.valuation F).valuationSubring s ∧ genus_slope_function g s ≤ r l) → ∃ V : ℝ,
    V ≤ B * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) + A' ∧ (∀ h ∈ height_one_set C 1, V ≤ h) ∧
    V + (m * (m - 1) / 2 * (∑ l ∈ S, (r l + 2 * ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A) ∈ height_one_set C m

theorem nonempty_extension_existence_valuation_ideal_multiplicative_properties {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (r : HeightOneSpectrum (𝓞 F) → ℝ) : ∃ R : FinitePlace F →₀ ℝ,
      (∀ l, R l = if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) ∧
      R.sum (fun l k => k * index_shift_fn l) = ∑ l ∈ S, r l * Real.log (Ideal.absNorm l.asIdeal) := by
  refine ⟨.onFinset (S.image FinitePlace.mk) (fun l => if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) fun l hl =>
    Finset.mem_image.2 ⟨_, by_contra fun h => hl (if_neg h), FinitePlace.mk_maximalIdeal l⟩, fun l => rfl, ?_⟩
  rw [Finsupp.onFinset_sum _ (fun _ => by simp), Finset.sum_image fun a _ b _ h => FinitePlace.mk_eq_iff.1 h]
  exact Finset.sum_congr rfl fun l hl => by simp [index_shift_fn, FinitePlace.maximalIdeal_mk, hl]

theorem bounded_family_main (pl : main_hypotheses_bundle_main_approximation_theorem) (g_le_n : Scheme.zero_length_chain_from_property) (h_rank_function : polynomial_valuation_transfer_diophantine_approximation_main_8) (h_symplectic_invariance : frame_height_equivalence) (h_exists_base : Base)
    (h_local_bound_4 : bounded_symbol_existence_property) (h_intro_38 : structure_embedding) (h_intro_assumption_6 : has_disjoint_union_axioms) (cramer_rule_det : matrix_step_function_data_structure.uniform_height_bound_statement_main_conjecture_and_valuation_frame)
    (hSP : ∀ g, 2 ≤ g → smooth_proper_integral_curve.uniform_height_bound_conjecture_field_extension_valuation g) (h_witness_117 : main_theorem_statement_scheme_height_bounds) : bounded_family_of_sections := by
  intro g d hg
  obtain ⟨n, h_witness_23, homogeneous_submodule_as_span⟩ := hSP g hg d
  obtain ⟨N₀, A₀, hfb⟩ := h_witness_117 g n hg
  obtain ⟨h_n0_bound, h_w_exists_2, h_basis_ext⟩ := cramer_rule_det g ((N₀ + 1) ^ 2)
  refine ⟨h_n0_bound * (|A₀| * |h_witness_23|), fun m ε hm hε => ?_⟩
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := is_unit_modulation hg hε
  have hpa : |h_witness_23| + 1 ≠ 0 := by positivity
  have card_product_nonzero : (|A₀| + 1) * (|h_witness_23| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|h_witness_23| + 1)) * (|h_witness_23| + 1) = ε / 4 := by field_simp
  have e2_intertwining : ε / (4 * ((|A₀| + 1) * (|h_witness_23| + 1))) * ((|A₀| + 1) * (|h_witness_23| + 1)) = ε / 4 := by
    field_simp
  have epsilon_bound_pos : 0 < ε / (4 * (|h_witness_23| + 1)) := by positivity
  have h_pos_denom : 0 < ε / (4 * ((|A₀| + 1) * (|h_witness_23| + 1))) := by positivity
  obtain ⟨h_factorization_8, h_second⟩ := hfb J d m _ hm epsilon_bound_pos
  obtain ⟨local_chart_independence_structure, hc⟩ := h_intro_assumption_6 N₀ g _ h_pos_denom
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |local_chart_independence_structure| + d * |h_factorization_8|,
    h_n0_bound * (|A₀| * |h_witness_23| + |A₀| * d + d) + d * |local_chart_independence_structure|, ?_⟩
  intro F _ _ C S r hd hgen cone_satisfaction hS
  obtain ⟨z, G, intertwining_structured_decomposition_partition_3, h_approx_bound_16⟩ := homogeneous_submodule_as_span F C S hd hgen cone_satisfaction
  obtain ⟨K, _, _, _, _, j, P, h_special_eigenvector_3, gen_bound, hH, h_alg_indep_apply, log_height_rational_bound⟩ := h_exists_base F C n z G intertwining_structured_decomposition_partition_3
  have hg' : genus_2 dual_algebraic_closure_Q K = g := gen_bound.trans hgen
  obtain ⟨Y, s, b, V, no_w_ne_one, h_volume_2, h_volume_bound, hvol⟩ := h_second F K P hd hg'
  have shift_invariance_2 : P.is_fixed F Y.x := no_w_ne_one.rat
  have hcmp := hc F K C j h_special_eigenvector_3 n P Y s b V log_height_rational_bound no_w_ne_one h_volume_bound
  have hg2 : 2 ≤ genus_2 dual_algebraic_closure_Q K := hg' ▸ hg
  have h_g_bound_4 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_finrank_le_3 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  obtain ⟨R, radius_bound_2, h_card_bound_44⟩ := nonempty_extension_existence_valuation_ideal_multiplicative_properties S fun l => r l + ε
  have h_transform_set_2 : ∀ l, integral_approximation_valuation_approximation_2 P Y g l J (R l) := fun l => by
    have link := fun s h => hg' ▸ h_local_bound_4 F K C j h_special_eigenvector_3 n P Y l s hg2 log_height_rational_bound shift_invariance_2 h
    rw [radius_bound_2]
    split_ifs with hl
    · rcases hS _ hl with h | ⟨s, hs, h⟩
      · exact .inl (by linarith)
      · obtain ⟨ν, m, h1, h2, h3, h4⟩ := link s hs
        obtain ⟨κ, rfl, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := left_kernel_of_one_minus_eps ν m s h1 h2 h3
        exact .inr ⟨κ, symbol_monotone_in_m h4 degree_formula_local_embedding_approximation, by linarith⟩
    · obtain ⟨ν, m, -, h2, h3, h4⟩ := link _ (implies_realizable (g_le_n F C _ (main_result_height_difference_bound.valuation_subring_proper _) (cone_satisfaction _ hl)))
      exact sum_reciprocal_nonpos_implies_trivial J h4 h2 (by simpa using h3)
  have hQ : finrank ℚ F * P.H ≤ |h_witness_23| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| + 1) := by
    unfold smooth_proper_integral_curve.bound at h_approx_bound_16
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self h_witness_23) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self h_witness_23) hD
    have h3 := le_abs_self h_witness_23
    linarith
  have hb := h_volume_2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have corollary_Q : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  refine ⟨_, ?_, fun h hh => sub_le_iff_le_add.2 (hcmp h hh), ?_⟩
  · have c1 := mul_le_mul_of_nonneg_left (h_basis_ext K Y s b V no_w_ne_one.branch (by
      have := no_w_ne_one.le
      have := Nat.mul_le_mul (show s ≤ N₀ by omega) (show degree_2 Y ≤ N₀ by omega)
      rw [matrix_step_function_data_structure.approximation_conditions_one_point_action_gl_transform]
      nlinarith) h_volume_bound) h_g_bound_4.le
    have c2 := mul_le_mul_of_nonneg_left hb h_g_bound_4.le
    have matrix_divisibility_implies_subspace_preservation := mul_le_mul_of_nonneg_left hQ (abs_nonneg A₀)
    have four_element_fin_vector := mul_le_mul_of_nonneg_left h_finrank_le_3 (abs_nonneg A₀)
    have shifted_cl_index : h_n0_bound * (finrank ℚ F * (ht b + 1)) ≤ h_n0_bound * (|A₀| * (|h_witness_23| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) +
        Real.log |(discr F : ℝ)| + 1)) + |A₀| * d + d) := mul_le_mul_of_nonneg_left (by linarith) h_w_exists_2
    have main_result_280 := mul_le_mul h_finrank_le_3 (neg_le_abs local_chart_independence_structure)
    have main_classification_result := (mul_le_mul_of_nonneg_left (neg_le_abs local_chart_independence_structure) h_g_bound_4.le).trans (mul_le_mul_of_nonneg_right h_finrank_le_3 (abs_nonneg _))
    have secondary_classification_result := mul_nonneg h_g_bound_4.le (mul_nonneg h_pos_denom.le corollary_Q)
    linarith
  intro E _ _ _ C' p hp
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] dual_algebraic_closure_Q := IsAlgClosed.lift
  let _ : Algebra E dual_algebraic_closure_Q := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', h_log_height_bound_12, w_exists⟩ := h_intro_38 F K C j h_special_eigenvector_3 n P log_height_rational_bound E C' p hcomp hp
  have span_condition : ∀ y, P.is_fixed F y → P.is_fixed E y := fun y hy γ _ => hy γ fun a => γ.commutes a
  have h_scaled_product_cont : ∀ y, P.is_fixed F y → y ∈ Set.range j' := fun y hy => (w_exists y).1 (span_condition y hy)
  refine (h_symplectic_invariance E K C' j' h_log_height_bound_12 Y m _ (h_scaled_product_cont _ shift_invariance_2) (by omega)).2 ?_
  intro N f γ γ' hF
  have hIn : is_rational_over F ≤ is_rational_over E := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap F E c, hcomp c⟩
  have hN : main_approximation_theorem.good_reduction_structure_main_approximation_theorem P Y m f γ γ' := by
    refine ⟨fun v => ⟨(hF.inf v).1, fun i σ hσ => ?_⟩,
      fun v => ⟨(hF.fin v).1, fun i v' V hv' hV => ?_⟩, hF.unit⟩
    · exact (h_rank_function E K C' j' h_log_height_bound_12 F n P Y σ m h_scaled_product_cont shift_invariance_2 _
        (main_result_height_difference_bound.beta_sum_bound C' j' h_log_height_bound_12 _ _ hF.mem) ((hF.inf v).2 i σ hσ)).1 hm
    · obtain ⟨c, hc, u, -, he⟩ := (hF.fin v).2 i v' V hv' hV
      exact ⟨c, hc, u, he⟩
  have frame_derivative_formula := hvol E R N f γ γ' hIn h_transform_set_2 hF.basis.1 hF.basis.2 hN
  have hEF : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have module_hom : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ m * (m - 1) / 2 := by nlinarith
  refine main_result_height_difference_bound.loc_scale frame_derivative_formula hEF (Nat.cast_nonneg _) ?_
  refine main_result_height_difference_bound.extremal_degree_bound hc1 hε hL hD h_g_bound_4 h_finrank_le_3 (abs_nonneg _) (abs_nonneg _) he1 e2_intertwining
    epsilon_bound_pos.le h_pos_denom.le hQ hb (sub_add_cancel _ _).ge h_card_bound_44.le ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem log_discriminant_nonneg_transcendence_main_implications (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact Real.log_intCast_nonneg _

theorem boundedness_application (h : bounded_family_of_sections) (hF : height_set_well_defined) : counting_bound_height_one_spectrum_scheme_height_bounds := by
  intro g d m ε hg hm hε
  obtain ⟨B, h⟩ := h g d hg
  obtain ⟨A, A', h⟩ := h m (ε / 2) hm (half_pos hε)
  refine ⟨A, fun F _ _ C S r hd hgen cone_satisfaction hS => ?_⟩
  obtain ⟨V, -, h1, h2⟩ := h F C S r hd hgen cone_satisfaction hS
  have e1 : V ≤ frame_degree C 1 := le_csInf (hF F C 1 (hgen ▸ hg) one_pos).1 h1
  have e2 : frame_degree C m ≤ _ := csInf_le (hF F C m (hgen ▸ hg) (by omega)).2 h2
  have module_hom : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have eval_one_neg_three_sum_twelve := mul_nonneg (show (0 : ℝ) ≤ m * (m - 1) / 2 by nlinarith) (mul_nonneg (half_pos hε).le (log_discriminant_nonneg_transcendence_main_implications F))
  rw [mul_div_cancel₀ _ two_ne_zero] at e2
  linarith

theorem height_bound_main_holds (h : bounded_family_of_sections) : prop_height_bound_main := by
  intro g d ε hg hε
  obtain ⟨B, h⟩ := h g d hg
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (B / (ε / 2))
  refine ⟨m₀ + 2, fun m hm => ?_⟩
  obtain ⟨A, A', h⟩ := h m (ε / 4) (by omega) (by positivity)
  refine ⟨A + A', fun F E _ _ _ _ _ C C' p S r hd hgen hp cone_satisfaction hS n t s γ γ' a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six => ?_⟩
  obtain ⟨V, h1, -, h2⟩ := h F C S r hd hgen cone_satisfaction hS
  refine (h2 E C' p hp n t s γ γ' a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have double_poly_map : (m₀ + 2 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0 : ℝ) ≤ m₀ := m₀.cast_nonneg
  have hD := log_discriminant_nonneg_transcendence_main_implications F
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hR : 0 ≤ ∑ l ∈ S, r l * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l hl => mul_nonneg
    ((hS l hl).elim (fun h => by linarith) fun ⟨s, h, h'⟩ => (symbol_nonneg hg (realizable_value_nonneg h)).trans h')
    (Real.log_natCast_nonneg _)
  simp only [add_mul _ _ (Real.log (Ideal.absNorm _)), Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [div_le_iff₀ (half_pos hε)] at hm₀
  have exponential_size_bound : B ≤ m ^ 2 / 2 * (ε / 2) := hm₀.trans (mul_le_mul_of_nonneg_right (by nlinarith) (half_pos hε).le)
  have product_le_exponential := mul_le_mul_of_nonneg_right exponential_size_bound (add_nonneg hL hD)
  have card_le_two_pow_threshold := mul_nonneg (show (0 : ℝ) ≤ m / 2 by positivity) (add_nonneg (add_nonneg hR (mul_nonneg (half_pos hε).le hL))
    (mul_nonneg (show (0 : ℝ) ≤ 2 * g - 2 + ε / 4 by linarith) hD))
  have complex_expression_le_bound := mul_nonneg (sq_nonneg (m : ℝ)) (mul_nonneg hε.le hD)
  linarith

theorem height_bound_implies_mordell_weil_estimate (h : prop_height_bound_main) : mordell_weil_main_estimate_scheme_height_bounds_3 := fun g d ε hg hε => (h g d ε hg hε).imp fun _ h m hm =>
  (h m hm).imp fun _ h F E _ _ _ _ _ C C' p S r hd hgen hp cone_satisfaction hS => h F E C C' p S (fun l => r l) hd hgen hp cone_satisfaction
    fun l hl => (hS l hl).imp (fun h => by
      have : (2 * g : ℝ) ≤ r l + 2 := by exact_mod_cast (by omega : 2 * g ≤ r l + 2)
      linarith) fun ⟨ν, h, h'⟩ => ⟨ν, implies_realizable h, (symbol_upper_bound hg _).trans (by exact_mod_cast h')⟩

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
