import Proofs.box_constraint_existence
import Proofs.sin_arctan_identities
import Proofs.analytic_relation_lift

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.function_class_and_bijections
open good_triples_height good_triples_height.C matrix_quadratic_form_bounds approximation_growth_bounds approximation_growth_bounds.P approximation_growth_bounds.analysis_matrix_tools Matrix Complex Finset
open good_triples_height.C.adjoin_generation_property hiding j_invariant_like theta_ratio_finset
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper)
open theta_series_lie_algebra (extended_siegel_domain delta_i)
open zero_count_main (bracket_structure list_is_alpha_good pull W)
open fast_growing_bounds_algebraic.analytic_diophantine_approximation (V)
open scoped ContDiff
variable {g r a : ℕ}

def map_to_V (u : Fin a ⊕ Fin a → ℝ) : V a := fun j => ⟨Q_a_le_J (u (.inl j)), bound_qa_le_j_negation_vector_bounds_3 (u (.inr j)) - 7 / 12⟩
theorem map_to_V_lands_in_set (u : Fin a ⊕ Fin a → ℝ) : map_to_V u ∈ fast_growing_bounds_algebraic.analytic_diophantine_approximation.bounded_strip_region a := fun j => ⟨abs_lt_one _, by
  show _ < bound_qa_le_j_negation_vector_bounds_3 _ - 7 / 12; linarith [opaque_fn2_lower_bound (u (.inr j))]⟩
theorem map_to_V_surjective {w : V a} (h : w ∈ fast_growing_bounds_algebraic.analytic_diophantine_approximation.bounded_strip_region a) : ∃ u, map_to_V u = w := by
  choose x hx using fun j => opaque_fn_surjective_onto_interval (h j).1
  refine ⟨Sum.elim x fun j => Real.sinh (Real.log ((w j).im + 1 / 4)), funext fun j => Complex.ext ((one_mul _).symm.trans (hx j)) ?_⟩
  show bound_qa_le_j_negation_vector_bounds_3 (Real.sinh _) - 7 / 12 = _
  rw [eq_exp_arsinh, Real.arsinh_sinh, Real.exp_log (by linarith [(h j).2])]
  ring
theorem map_to_V_injective {u v : Fin a ⊕ Fin a → ℝ} (h : map_to_V u = map_to_V v) : u = v := funext fun l => by
  rcases l with j | j
  · exact injective_analysis_matrix_tools (congrArg re (congrFun h j))
  · have e : bound_qa_le_j_negation_vector_bounds_3 (u (.inr j)) - 7 / 12 = bound_qa_le_j_negation_vector_bounds_3 (v (.inr j)) - 7 / 12 := congrArg im (congrFun h j)
    rw [eq_exp_arsinh, eq_exp_arsinh] at e
    exact Real.arsinh_injective (Real.exp_injective (by linarith))

theorem prod_pow_units_mem_subgroup {J : Type} [Fintype J] (l : J) : (fun x : J → ℝ => (√(1 + x l * x l))⁻¹) ∈ inverse_norm_list J :=
  List.mem_map.2 ⟨l, mem_toList.2 (mem_univ l), rfl⟩
theorem function_class_preserved_under_composition {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (e : I → J) {D : ℕ} {f : complex_valued_function I} (h : re_im_in_power_of_W (inverse_norm_list I) D f) :
    re_im_in_power_of_W (inverse_norm_list J) D fun x => f (x ∘ e) := by
  have p := (zero_count_main.A.number_field_extension_bound_main.1 I (inverse_norm_list I) 0 D).2.2.1 J e
  have s : ∀ u ∈ (inverse_norm_list I).map (pull e), u ∈ inverse_norm_list J := fun u hu => by
    obtain ⟨_, h1, rfl⟩ := List.mem_map.1 hu
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 h1
    exact prod_pow_units_mem_subgroup (e l)
  exact ⟨zero_count_main.A.sub_2 s (p _ h.1), zero_count_main.A.sub_2 s (p _ h.2)⟩
theorem function_class_implies_smooth {J : Type} [Fintype J] : ∀ f ∈ inverse_norm_list J, ContDiff ℝ ω f := fun f hf => by
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hf
  exact (ContDiff.sqrt (by fun_prop) fun x => (one_plus_sq_positive _).ne').inv fun x => (Real.sqrt_pos.2 (one_plus_sq_positive _)).ne'

def slice_by_bool (o : Fin a ⊕ Fin a ⊕ Fin a) (z : V a) : ℂ := o.elim (2 * z ·) (Sum.elim (-2 * z ·) fun j => I * (z j).im)

theorem degree_three_bound {J : Type} [Fintype J] (e : Fin a ⊕ Fin a → J) (j : Fin a) : re_im_in_power_of_W (inverse_norm_list J) 3 fun x => map_to_V (x ∘ e) j :=
  ⟨zero_count_main.A.up (show 2 ≤ 3 by norm_num) (Set.mem_of_eq_of_mem (funext fun _ => (one_mul _).symm) (scaled_basis_function_in_weight_space prod_pow_units_mem_subgroup 1 (e (.inl j)))),
    sub_mem (basis_function_in_weight_space_three prod_pow_units_mem_subgroup (e (.inr j))) (zero_count_main.A.coeq_mem_span _)⟩
theorem box_condition_function_class_and_bijections (τ : triplet_structure g) {z : V a} (h : z ∈ fast_growing_bounds_algebraic.analytic_diophantine_approximation.bounded_strip_region a) (o : Fin a ⊕ Fin a ⊕ Fin a) (c : Bool) : Box τ 0 (cond c 0 (slice_by_bool o z)) := by
  have g_at_base : (0 : ℝ) ≤ g := g.cast_nonneg
  refine ⟨0, by simp, by simp [funext_iff], fun i => by simp [sq_nonneg], le_trans (b := 2) ?_ (by nlinarith)⟩
  rcases c with _ | _
  · rcases o with j | j | j
    · simpa [slice_by_bool, abs_mul] using (h j).1.le
    · simpa [slice_by_bool, abs_mul] using (h j).1.le
    · simp [slice_by_bool]
  · simp
theorem exp_identities (z : V a) (j : Fin a) : ex (slice_by_bool (.inl j) z / 2) = fast_growing_bounds_algebraic.analytic_diophantine_approximation.exp_decay_factor z j ∧ ex (slice_by_bool (.inr (.inl j)) z / 2) = (fast_growing_bounds_algebraic.analytic_diophantine_approximation.exp_decay_factor z j)⁻¹ ∧
    Real.exp (-Real.pi * (z j).im) = (ex (slice_by_bool (.inr (.inr j)) z / 2)).re := by
  rw [fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_relation_lift_and_torus.inverse_torus_coord_is_neg_exp, ← exp_ofReal_re]
  refine ⟨congrArg exp ?_, congrArg exp ?_, congrArg (fun u => (exp u).re) ?_⟩ <;> simp only [slice_by_bool, Sum.elim_inl, Sum.elim_inr]
  · ring
  · ring
  · push_cast
    linear_combination (-(Real.pi : ℂ) * (z j).im) * I_mul_I

theorem existence_of_covering_family_function_class_and_bijections (weighted_step_sum : analytic_framework_hypotheses) (analytic_framework_implies_fourier_decomposition : fourier_decomposition_existence) (twisted_eval_hom : p_henselian_separation_property) (adj : list_extension_degree_bound) (h_degree_bound_3 : degree_bound_closure_properties_approximation_growth_bounds) (main_parametrization_existence_analytic_parametrization_3 : main_parametrization_existence_analytic_parametrization_2) (ch : arc_relation_property) (complement_mul_mu : strong_lift_property) (nz : nonvanishing_on_set_homogeneous_polynomial_nonvanishing) (coe : coefficient_integral_formula)
    (main_construction_result_analytic_quotient_approximant_construction : analytic_quotient_approximant_construction) (norm_bound_via_real_span : heat_kernel_expansion) (lim : parametric_extension_lemma) {M b R B : ℕ} (h_mu_property : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds (g + 1) M b) (hb : b ≤ R) (hr : g + r + a ≤ R) (hB : E 4 R ≤ B) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (bracket_structure I)) (Y : (I → ℝ) → triplet_structure (g + r)) (z : (I → ℝ) → V a) (s : complex_valued_function I),
      Fintype.card I ≤ B ∧ bounded_degree_property_approximation_growth_bounds L 14 B ∧ fast_growing_bounds_algebraic.analytic_diophantine_approximation.analytic_relation_lift_and_torus.cartan_matrix_condition L z B ∧ (Function.Injective fun t => (Y t, z t)) ∧
      (∀ t, Y t ∈ extended_siegel_domain g r ∧ s t ≠ 0) ∧ (∀ p, witt_congruence_pair R p → ∀ w ∈ fast_growing_bounds_algebraic.analytic_diophantine_approximation.bounded_strip_region a, ∃ t, Y t = p ∧ z t = w) ∧
      (∀ i j, re_im_in_power_of_W L B fun t => Y t i j) ∧ ∀ k, re_im_in_power_of_W L B fun t => s t * theta_series_lie_algebra.co M (Y t) k := by
  classical
  have hM : auxiliary_structure_hypotheses_transcendence_flatness_framework g M := ⟨(mono_right_2 3 (by omega)).trans h_mu_property.low, dvd_trans ⟨16, rfl⟩ h_mu_property.dvd⟩
  obtain ⟨I₀, _, _, Y, one_le_y_x, -, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2, h_pred⟩ := ch g r
  have pair_relation_def : 65536 ≤ R := h_mu_property.tower_one_lower_bound.mono hb
  have is_real_vector : 65536 * R ≤ R * R := Nat.mul_le_mul_right R pair_relation_def
  have shift_two := (theta_ratio_finset h_mu_property hb (Nat.zero_le _) (Nat.zero_le _)).2.1
  have nat_seq_to_real_seq : Fintype.card (I₀ ⊕ Fin a ⊕ Fin a) ≤ 9 * (R * R) := by
    have := one_le_y_x.trans (Nat.mul_le_mul_left 2 (sq R ▸ Nat.pow_le_pow_left (show g + r ≤ R by omega) 2))
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have cN : Fintype.card (Option (finset_inr_univ r) ⊕ Fin a ⊕ Fin a ⊕ Fin a) ≤ R * R + 1 := by
    have h1 : Fintype.card (finset_inr_univ r) ≤ r * r := by simpa using Fintype.card_subtype_le fun p : Fin r × Fin r => p.1 ≤ p.2
    have h2 := Nat.mul_le_mul_left r (show r ≤ R by omega)
    have h3 := Nat.mul_le_mul_left a (show 3 ≤ R by omega)
    have h4 := Nat.mul_le_mul_right R (show r + a ≤ R by omega)
    rw [add_mul] at h4
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]; omega
  have y2 : list_is_alpha_good 4 (inverse_norm_list (I₀ ⊕ Fin a ⊕ Fin a)) := inverse_sqrt_function_witnesses_property prod_pow_units_mem_subgroup fun f hf => let ⟨l, _, e⟩ := List.mem_map.1 hf; ⟨l, e⟩
  have bound_g_by_beta_J := fun i j => function_class_preserved_under_composition (J := I₀ ⊕ Fin a ⊕ Fin a) .inl (def_delta_weighted_term i j)
  have z_in_valuation_subring := degree_three_bound (a := a) (J := I₀ ⊕ Fin a ⊕ Fin a) Sum.inr
  obtain ⟨L, l1, choice_q_H_pi_bound, m_divisible_by_three, gamma_existence_2, le_H_plus_one_times_pi, choice_H_plus_one_le_2_b⟩ := gen weighted_step_sum analytic_framework_implies_fourier_decomposition twisted_eval_hom adj h_degree_bound_3 main_parametrization_existence_analytic_parametrization_3 complement_mul_mu nz main_construction_result_analytic_quotient_approximant_construction norm_bound_via_real_span lim h_mu_property hb nat_seq_to_real_seq cN y2 (τ := fun x => delta_i (Y (x ∘ Sum.inl)))
    (Z := fun k x => k.1.elim (fun o => conditional_vector_map (o, k.2) (Y (x ∘ Sum.inl))) fun _ => 0)
    (U := fun k x => k.1.elim (fun o => option_degree_weight (o, k.2) (Y (x ∘ Sum.inl))) fun o => cond k.2 0 (slice_by_bool o (map_to_V (x ∘ Sum.inr))))
    (fun i j => bound_g_by_beta_J _ _) (by
      rintro ⟨o | o, _ | _⟩ i
      exacts [constant_function_is_bounded_analysis_matrix_tools _ 0, finite_sum_of_bounded_functions univ fun j => product_of_bounded_functions_analysis_matrix_tools (bound_g_by_beta_J _ _) (constant_function_is_bounded_analysis_matrix_tools 0 (map_submodule_by_linear o j)), constant_function_is_bounded_analysis_matrix_tools _ 0, constant_function_is_bounded_analysis_matrix_tools _ 0])
    (by
      rintro ⟨o | j | j | j, _ | _⟩
      exacts [finite_sum_of_bounded_functions univ fun i => scalar_mult_of_bounded_function (map_submodule_by_linear o i) (finite_sum_of_bounded_functions univ fun j => product_of_bounded_functions_analysis_matrix_tools (bound_g_by_beta_J _ _) (constant_function_is_bounded_analysis_matrix_tools 0 (map_submodule_by_linear o j))), constant_function_is_bounded_analysis_matrix_tools _ 0,
        degree_monotonicity_analysis_matrix_tools (scalar_mult_of_bounded_function 2 (z_in_valuation_subring j)) (by omega), constant_function_is_bounded_analysis_matrix_tools _ 0, degree_monotonicity_analysis_matrix_tools (scalar_mult_of_bounded_function (-2) (z_in_valuation_subring j)) (by omega), constant_function_is_bounded_analysis_matrix_tools _ 0,
        degree_monotonicity_analysis_matrix_tools (scalar_mult_of_bounded_function I (lattice_element_is_bounded (z_in_valuation_subring j).2)) (by omega), constant_function_is_bounded_analysis_matrix_tools _ 0])
    (fun x => (h_self_of_nhds_2 _).2.1) (by
      rintro ⟨o | o, c⟩ x
      exacts [box (h_self_of_nhds_2 _) (o, c), box_condition_function_class_and_bijections _ (map_to_V_lands_in_set _) o c])
    (by rintro (o | o) x <;> rfl) (by rintro (o | o) x <;> rfl) (.inl none)
    fun x => by simp only [Sum.elim_inl, option_degree_weight, cond, show map_submodule_by_linear (r := r) none = 0 from rfl, zero_dotProduct]
  refine ⟨_, inferInstance, inferInstance, L, fun x => Y (x ∘ Sum.inl), fun x => map_to_V (x ∘ Sum.inr),
    fun x => (P.spec_condition_a M (restrict_upper (delta_i (Y (x ∘ Sum.inl)))))⁻¹, by omega, property_monotone_in_cardinality m_divisible_by_three hB,
    ⟨monotonicity_of_relation_in_D choice_q_H_pi_bound hB, contDiff_pi.2 fun j => bounded_implies_smooth_analysis_matrix_tools function_class_implies_smooth (z_in_valuation_subring j), Set.ext fun w => ⟨fun ⟨x, e⟩ => e ▸ map_to_V_lands_in_set _, fun h => ?_⟩,
      fun j => ⟨degree_monotonicity_analysis_matrix_tools (lattice_extension l1 (z_in_valuation_subring j)) (by omega), ?_, ?_, ?_⟩⟩, fun x x' h => funext fun l => ?_,
    fun x => ⟨⟨(h_self_of_nhds_2 _).1, show delta_i (Y _) ∈ symm_implies g from sym_is_symm_inv (h_self_of_nhds_2 _).2.1.1 ▸ member_implies_in_span weighted_step_sum (gamma_existence_2 x)⟩, inv_ne_zero (nonvanishing_of_opaque_evaluation twisted_eval_hom hM (gamma_existence_2 x) 0)⟩,
    fun p hp w h => ?_, fun i j => degree_monotonicity_analysis_matrix_tools (lattice_extension l1 (bound_g_by_beta_J i j)) (by omega), fun k => ?_⟩
  · obtain ⟨u, e⟩ := map_to_V_surjective h
    exact ⟨Sum.elim 0 u, e⟩
  · exact Eq.mp (congrArg _ (funext fun x => (exp_identities _ j).1)) (degree_monotonicity_analysis_matrix_tools (choice_H_plus_one_le_2_b (.inr (.inl j))) (show 1 ≤ B by omega))
  · exact Eq.mp (congrArg _ (funext fun x => (exp_identities _ j).2.1)) (degree_monotonicity_analysis_matrix_tools (choice_H_plus_one_le_2_b (.inr (.inr (.inl j)))) (show 1 ≤ B by omega))
  · exact Set.mem_of_eq_of_mem (funext fun x => (exp_identities _ j).2.2) (degree_monotonicity_analysis_matrix_tools (choice_H_plus_one_le_2_b (.inr (.inr (.inr j)))) (show 1 ≤ B by omega)).1
  · rcases l with l | l
    exacts [congrFun (h_zero_set_cover (congrArg Prod.fst h)) l, congrFun (map_to_V_injective (congrArg Prod.snd h)) l]
  · obtain ⟨x, e⟩ := h_pred R (hM.1.trans (h_mu_property.le.1.trans hb)) p hp
    obtain ⟨u, e'⟩ := map_to_V_surjective h
    exact ⟨Sum.elim x u, e, e'⟩
  · refine Eq.mp (congrArg _ (funext fun x => ?_))
      (degree_monotonicity_analysis_matrix_tools (product_of_bounded_functions_analysis_matrix_tools (choice_H_plus_one_le_2_b (.inl k.1)) (le_H_plus_one_times_pi (.inl k.1) (k.2, none, none))) (show 1 + 1 ≤ B by omega))
    simp only [coe g r M _ k (h_self_of_nhds_2 _).1, Sum.elim_inl, monomial_to_poly, basis_product, Option.elim, one_mul, conditional_vector_map, option_degree_weight, cond]
    ring

end diophantine_approximation_bounds_7.function_class_and_bijections
