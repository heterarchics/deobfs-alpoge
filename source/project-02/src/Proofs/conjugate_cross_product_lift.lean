import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace main_theorem_66

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation minimal_poly_product complex_holomorphic_derivative standard_basis_vector_main_multivariable_approximation compact_support_test_function)

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ}

def conjugate_cross_product_vector (θ : lifting_data_valuation_ring_axioms n → ℂ) (j k : Fin n) (z : lifting_data_valuation_ring_axioms n) : lifting_data_valuation_ring_axioms n :=
  conj (complex_holomorphic_derivative θ z (standard_basis_vector_main_multivariable_approximation j)) • standard_basis_vector_main_multivariable_approximation k - conj (complex_holomorphic_derivative θ z (standard_basis_vector_main_multivariable_approximation k)) • standard_basis_vector_main_multivariable_approximation j

lemma pairing_of_conjugate_cross_product (w : lifting_data_valuation_ring_axioms n) (θ : lifting_data_valuation_ring_axioms n → ℂ) (j k : Fin n) (z : lifting_data_valuation_ring_axioms n) :
    prod_mk_2 w (conjugate_cross_product_vector θ j k z) = w k * complex_holomorphic_derivative θ z (standard_basis_vector_main_multivariable_approximation j) - w j * complex_holomorphic_derivative θ z (standard_basis_vector_main_multivariable_approximation k) := by
  simp [prod_mk_2, conjugate_cross_product_vector, standard_basis_vector_main_multivariable_approximation, Pi.single_apply, mul_sub, Finset.sum_sub_distrib,
    apply_ite (starRingEnd ℂ), mul_ite]

def lifted_set_of_maps (C : open_cover_compatible_family Y n) : Set (Y → lifting_data_valuation_ring_axioms n) :=
  {t | ∃ (O : Set (lifting_data_valuation_ring_axioms n)) (σ : lifting_data_valuation_ring_axioms n → Y) (θ : lifting_data_valuation_ring_axioms n → ℂ) (j k : Fin n),
    C.local_section O σ ∧ compact_support_test_function O θ ∧ t = C.lift O σ (conjugate_cross_product_vector θ j k)}

lemma integral_change_of_variables_lift (C : open_cover_compatible_family Y n) (hG : C.good_function_structure_probabilistic_independence_bounds) (hm : C.measure_structure_fiber_bundle_lifts_and_structures) (hg : C.manifold_structure) {O : Set (lifting_data_valuation_ring_axioms n)}
    {σ : lifting_data_valuation_ring_axioms n → Y} (hs : C.local_section O σ) (f : lifting_data_valuation_ring_axioms n → lifting_data_valuation_ring_axioms n) (w : Y → lifting_data_valuation_ring_axioms n) :
    ∫ x, prod_mk_2 (w x) (C.lift O σ f x) ∂C.μ = ∫ y in O, prod_mk_2 (w (σ y)) (f y) := by
  have := hG.borel
  have hmeas : MeasurableSet (σ '' O) := (hg.lintegral_tsum_ite_eq_change_of_vars O σ hs).1.measurableSet
  have h_sum_elim_eq_2 : (fun x => prod_mk_2 (w x) (C.lift O σ f x)) =
      (σ '' O).indicator (fun x => prod_mk_2 (w x) (f (C.p x))) := by
    funext x
    by_cases hx : x ∈ σ '' O
    · simp [open_cover_compatible_family.lift, Set.indicator_of_mem hx]
    · simp [open_cover_compatible_family.lift, Set.indicator_of_notMem hx, prod_mk_2]
  rw [h_sum_elim_eq_2, integral_indicator hmeas, (hm.lintegral_tsum_ite_eq_change_of_vars ℂ O σ _ hs).1]
  refine setIntegral_congr_fun hs.1.measurableSet (fun y hy => ?_)
  simp [hs.2.2.2 y hy]


lemma integral_lift_commutation (C : open_cover_compatible_family Y n) (hG : C.good_function_structure_probabilistic_independence_bounds) (hm : C.measure_structure_fiber_bundle_lifts_and_structures) (hg : C.manifold_structure) {O : Set (lifting_data_valuation_ring_axioms n)}
    {σ : lifting_data_valuation_ring_axioms n → Y} (hs : C.local_section O σ) (θ : lifting_data_valuation_ring_axioms n → ℂ) (j k : Fin n) (w : Y → lifting_data_valuation_ring_axioms n) :
    ∫ x, prod_mk_2 (w x) (C.lift O σ (conjugate_cross_product_vector θ j k) x) ∂C.μ =
      ∫ y in O, (w (σ y) k * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) - w (σ y) j * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation k)) := by
  rw [integral_change_of_variables_lift C hG hm hg hs]
  simp only [pairing_of_conjugate_cross_product]

lemma orthogonality_of_killed_vectors (C : open_cover_compatible_family Y n) (hG : C.good_function_structure_probabilistic_independence_bounds) (hm : C.measure_structure_fiber_bundle_lifts_and_structures) (hg : C.manifold_structure) {v : Y → lifting_data_valuation_ring_axioms n}
    (frame_derivative_formula : C.ring_like_structure_on_relation v) : ∀ t ∈ lifted_set_of_maps C, ∫ x, prod_mk_2 (v x) (t x) ∂C.μ = 0 := by
  rintro t ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  rw [integral_lift_commutation C hG hm hg hs]
  have h := frame_derivative_formula O σ hs θ hθ j k
  simp only [Function.comp_apply, Pi.zero_apply, zero_mul, integral_zero] at h
  exact neg_eq_zero.mp h.symm

lemma kernel_membership_from_orthogonality (C : open_cover_compatible_family Y n) (hG : C.good_function_structure_probabilistic_independence_bounds) (hm : C.measure_structure_fiber_bundle_lifts_and_structures) (hg : C.manifold_structure) {α : Y → lifting_data_valuation_ring_axioms n}
    (hα : ∀ t ∈ lifted_set_of_maps C, ∫ x, prod_mk_2 (α x) (t x) ∂C.μ = 0) : C.ring_like_structure_on_relation α := by
  intro O σ hs θ hθ j k
  have h := hα _ ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  rw [integral_lift_commutation C hG hm hg hs] at h
  simp only [Function.comp_apply, Pi.zero_apply, zero_mul, integral_zero]
  rw [h, neg_zero]

lemma bump_function_smoothness (cone_witt_cond : second_order_derivative_properties) {O : Set (lifting_data_valuation_ring_axioms n)} (hO : IsOpen O) {θ : lifting_data_valuation_ring_axioms n → ℂ}
    (hθ : compact_support_test_function O θ) (j k : Fin n) :
    ContDiff ℝ ∞ (conjugate_cross_product_vector θ j k) ∧ HasCompactSupport (conjugate_cross_product_vector θ j k) ∧
      tsupport (conjugate_cross_product_vector θ j k) ⊆ O := by
  have hc : ∀ i : Fin n, compact_support_test_function O (fun z => conj (complex_holomorphic_derivative θ z (standard_basis_vector_main_multivariable_approximation i))) := fun i =>
    (cone_witt_cond.parts n O (fun _ => 1) (fun z => complex_holomorphic_derivative θ z (standard_basis_vector_main_multivariable_approximation i)) 0 hO contDiffOn_const
      (cone_witt_cond.parts n O (fun _ => 1) θ (standard_basis_vector_main_multivariable_approximation i) hO contDiffOn_const hθ).2.2.2.1).2.1
  refine ⟨((hc j).1.smul contDiff_const).sub ((hc k).1.smul contDiff_const),
    ((hc j).2.1.smul_right (f' := fun _ => standard_basis_vector_main_multivariable_approximation k)).sub
      ((hc k).2.1.smul_right (f' := fun _ => standard_basis_vector_main_multivariable_approximation j)), ?_⟩
  refine (tsupport_sub _ _).trans (union_subset ?_ ?_)
  · exact (tsupport_smul_subset_left _ _).trans (hc j).2.2
  · exact (tsupport_smul_subset_left _ _).trans (hc k).2.2

lemma annihilator_elements_are_Lp (C : open_cover_compatible_family Y n) (cone_witt_cond : second_order_derivative_properties) (hm : C.measure_structure_fiber_bundle_lifts_and_structures) (hg : C.manifold_structure) :
    ∀ t ∈ lifted_set_of_maps C, MemLp t 2 C.μ := by
  rintro t ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  obtain ⟨h1, h2, h3⟩ := bump_function_smoothness cone_witt_cond hs.1 hθ j k
  have hl := hg.lift (lifting_data_valuation_ring_axioms n) O σ (conjugate_cross_product_vector θ j k) hs h1 h2 h3
  exact (hm.cont (lifting_data_valuation_ring_axioms n) _ (hg.smooth (lifting_data_valuation_ring_axioms n) _ hl.1).1).2.1 _ 2 hl.2.1

lemma taylor_series_well_defined {g g' : lifting_data_valuation_ring_axioms n → ℂ} {y : lifting_data_valuation_ring_axioms n} (h : g =ᶠ[𝓝 y] g') : braid_vector g y = braid_vector g' y := by
  funext j
  simp only [braid_vector, complex_holomorphic_derivative, h.fderiv_eq]

lemma conjugate_preserves_smooth_support (cone_witt_cond : second_order_derivative_properties) {O : Set (lifting_data_valuation_ring_axioms n)} (hO : IsOpen O) {θ : lifting_data_valuation_ring_axioms n → ℂ}
    (hθ : compact_support_test_function O θ) : compact_support_test_function O (fun z => conj (θ z)) :=
  (cone_witt_cond.parts n O (fun _ => 1) θ 0 hO contDiffOn_const hθ).2.1

lemma lift_conjugate_Lp_and_kernel (C : open_cover_compatible_family Y n) (hm : C.measure_structure_fiber_bundle_lifts_and_structures) (hg : C.manifold_structure) (group_convolution_form : C.differential_operator_structure) (cone_witt_cond : second_order_derivative_properties)
    {O : Set (lifting_data_valuation_ring_axioms n)} {σ : lifting_data_valuation_ring_axioms n → Y} (hs : C.local_section O σ) {θ : lifting_data_valuation_ring_axioms n → ℂ} (hθ : compact_support_test_function O θ) :
    MemLp (C.pulled_back_tangent (C.lift O σ (fun z => conj (θ z)))) 2 C.μ ∧
      C.ring_like_structure_on_relation (C.pulled_back_tangent (C.lift O σ (fun z => conj (θ z)))) := by
  have hc := conjugate_preserves_smooth_support cone_witt_cond hs.1 hθ
  have hl := hg.lift ℂ O σ (fun z => conj (θ z)) hs hc.1 hc.2.1 hc.2.2
  have hf := group_convolution_form.pulled_back_tangent _ hl.1
  have hex := group_convolution_form.exact _ hf.1
  exact ⟨(hm.cont (lifting_data_valuation_ring_axioms n) _ (hg.smooth (lifting_data_valuation_ring_axioms n) _ hex.1).1).2.1 _ 2 (hf.2 _ hl.2.1), hex.2⟩

lemma integral_lift_conjugate_formula (C : open_cover_compatible_family Y n) (hG : C.good_function_structure_probabilistic_independence_bounds) (hm : C.measure_structure_fiber_bundle_lifts_and_structures) (hg : C.manifold_structure) (cone_witt_cond : second_order_derivative_properties)
    (first_map_eq : directional_derivative_properties) {O : Set (lifting_data_valuation_ring_axioms n)} {σ : lifting_data_valuation_ring_axioms n → Y} (hs : C.local_section O σ)
    {θ : lifting_data_valuation_ring_axioms n → ℂ} (hθ : compact_support_test_function O θ) (w : Y → lifting_data_valuation_ring_axioms n) :
    ∫ x, prod_mk_2 (C.pulled_back_tangent (C.lift O σ (fun z => conj (θ z))) x) (w x) ∂C.μ =
      conj (∫ y in O, ∑ j, w (σ y) j * minimal_poly_product θ y (standard_basis_vector_main_multivariable_approximation j)) := by
  have := hG.borel
  have hc := conjugate_preserves_smooth_support cone_witt_cond hs.1 hθ
  have hl := hg.lift ℂ O σ (fun z => conj (θ z)) hs hc.1 hc.2.1 hc.2.2
  have hmeas : MeasurableSet (σ '' O) := (hg.lintegral_tsum_ite_eq_change_of_vars O σ hs).1.measurableSet
  have hae : (fun x => prod_mk_2 (C.pulled_back_tangent (C.lift O σ (fun z => conj (θ z))) x) (w x)) =ᵐ[C.μ]
      (σ '' O).indicator (fun x => prod_mk_2 (braid_vector (fun z => conj (θ z)) (C.p x)) (w x)) := by
    filter_upwards [hm.h_measure_vanishing] with x hx
    by_cases h_x_ne_zero : x ∈ σ '' O
    · rw [Set.indicator_of_mem h_x_ne_zero, open_cover_compatible_family.pulled_back_tangent, taylor_series_well_defined ((hl.2.2 x hx).1 h_x_ne_zero)]
    · rw [Set.indicator_of_notMem h_x_ne_zero, open_cover_compatible_family.pulled_back_tangent, taylor_series_well_defined ((hl.2.2 x hx).2 h_x_ne_zero)]
      simp [braid_vector, complex_holomorphic_derivative, prod_mk_2]
  rw [integral_congr_ae hae, integral_indicator hmeas, (hm.lintegral_tsum_ite_eq_change_of_vars ℂ O σ _ hs).1, ← integral_conj]
  refine setIntegral_congr_fun hs.1.measurableSet (fun y hy => ?_)
  have hst : ∀ v, complex_holomorphic_derivative (fun z => conj (θ z)) y v = conj (minimal_poly_product θ y v) :=
    fun v => (first_map_eq.star n θ y v).2
  simp only [hs.2.2.2 y hy, prod_mk_2, braid_vector, hst, map_sum, map_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end main_theorem_66

theorem main_theorem_66 : decompose_prop_main_implication := by
  intro extended_scheme_structure_instance project n Y _ _ C ψ c a v b hG hψ h_compact_support_2 ha gauss_valuation_on_polynomials frame_derivative_formula hvc
  have hg : C.manifold_structure := extended_scheme_structure_instance.germ n Y C hG
  have hm : C.measure_structure_fiber_bundle_lifts_and_structures := extended_scheme_structure_instance.mass n Y C hG
  have group_convolution_form : C.differential_operator_structure := extended_scheme_structure_instance.form n Y C hG
  obtain ⟨α, top_val_lt_top, alpha_in_extend, alpha_n_bound, h_alpha_eq_p⟩ := project n Y C.μ ψ c (main_theorem_66.lifted_set_of_maps C)
    a (hm.cont ℝ ψ hψ).1 (hm.h_measure_vanishing.mono fun x hx => h_compact_support_2 x hx)
    (main_theorem_66.annihilator_elements_are_Lp C extended_scheme_structure_instance.second hm hg) ha
  refine ⟨α, top_val_lt_top, main_theorem_66.kernel_membership_from_orthogonality C hG hm hg alpha_in_extend, ?_, alpha_n_bound,
    h_alpha_eq_p v frame_derivative_formula (main_theorem_66.orthogonality_of_killed_vectors C hG hm hg hvc)⟩
  intro O σ hs θ hθ
  obtain ⟨hL, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := main_theorem_66.lift_conjugate_Lp_and_kernel C hm hg group_convolution_form extended_scheme_structure_instance.second hs hθ
  have key := h_alpha_eq_p _ hL (main_theorem_66.orthogonality_of_killed_vectors C hG hm hg nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat)
  rw [main_theorem_66.integral_lift_conjugate_formula C hG hm hg extended_scheme_structure_instance.second extended_scheme_structure_instance.first hs hθ,
    main_theorem_66.integral_lift_conjugate_formula C hG hm hg extended_scheme_structure_instance.second extended_scheme_structure_instance.first hs hθ] at key
  have F_a_relation := (starRingEnd ℂ).injective key
  rw [gauss_valuation_on_polynomials O σ hs θ hθ]
  simp only [Function.comp_apply] at F_a_relation ⊢
  rw [F_a_relation]

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
