import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace opaque_main_theorem_2

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate Manifold
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation complex_hessian_quadratic_form_main_multivariable_approximation minimal_poly_product complex_holomorphic_derivative standard_basis_vector_main_multivariable_approximation compact_support_test_function admissible_exhaustion)

theorem bump_function {n : ℕ} {K O : Set (lifting_data_valuation_ring_axioms n)} (hK : IsCompact K) (hO : IsOpen O) (h_k_prop : K ⊆ O) :
    ∃ ζ : lifting_data_valuation_ring_axioms n → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ O ∧
      ∀ y ∈ K, ∀ᶠ z in 𝓝 y, ζ z = 1 := by
  obtain ⟨δ, hδ, h_open_set_4⟩ := hK.exists_cthickening_subset_open hO h_k_prop
  have hint : K ⊆ interior (cthickening δ K) :=
    (self_subset_thickening hδ K).trans (thickening_subset_interior_cthickening δ K)
  obtain ⟨f, hf1, rational_in_zmultiples_implies_zero, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, lifting_data_valuation_ring_axioms n)
    (n := ⊤) hK.isClosed hint
  have hsupp : tsupport f ⊆ cthickening δ K := by
    refine closure_minimal (fun x hx => ?_) isClosed_cthickening
    by_contra h
    exact hx (rational_in_zmultiples_implies_zero x h)
  refine ⟨f, contMDiff_iff_contDiff.mp f.contMDiff, ?_, hsupp.trans h_open_set_4, ?_⟩
  · exact (hK.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport _) hsupp
  · intro y hy
    exact (eventually_nhdsSet_iff_forall.mp hf1) y hy

theorem derivatives_vanish_at_locally_constant {n : ℕ} {g : lifting_data_valuation_ring_axioms n → ℂ} {y : lifting_data_valuation_ring_axioms n} {c : ℂ} (h : g =ᶠ[𝓝 y] fun _ => c)
    (v : lifting_data_valuation_ring_axioms n) : minimal_poly_product g y v = 0 ∧ complex_holomorphic_derivative g y v = 0 := by
  have hf : fderiv ℝ g y = 0 := by rw [h.fderiv_eq]; exact fderiv_const_apply c
  simp [main_multivariable_approximation.minimal_poly_product, main_multivariable_approximation.complex_holomorphic_derivative, hf]

theorem derived_ops_continuous_compact_support (hF : directional_derivative_properties) {n : ℕ} {g : lifting_data_valuation_ring_axioms n → ℂ} (hg : ContDiff ℝ ∞ g)
    (alg_elem_in_bot_over_alg_closed : HasCompactSupport g) (v : lifting_data_valuation_ring_axioms n) :
    Continuous (fun y => minimal_poly_product g y v) ∧ HasCompactSupport (fun y => minimal_poly_product g y v) ∧
      Continuous (fun y => complex_holomorphic_derivative g y v) ∧ HasCompactSupport (fun y => complex_holomorphic_derivative g y v) := by
  have hs : ∀ y, y ∉ tsupport g → minimal_poly_product g y v = 0 ∧ complex_holomorphic_derivative g y v = 0 := fun y hy =>
    derivatives_vanish_at_locally_constant ((notMem_tsupport_iff_eventuallyEq.mp hy).trans (by rfl)) v
  refine ⟨continuous_iff_continuousAt.2 fun y => (hF.smooth n g y v hg.contDiffAt).1.continuousAt,
    alg_elem_in_bot_over_alg_closed.mono' fun y hy => ?_,
    continuous_iff_continuousAt.2 fun y => (hF.smooth n g y v hg.contDiffAt).2.continuousAt,
    alg_elem_in_bot_over_alg_closed.mono' fun y hy => ?_⟩
  · by_contra h; exact hy (hs y h).1
  · by_contra h; exact hy (hs y h).2

theorem product_lp2_continuous_integrable {n : ℕ} {f g : lifting_data_valuation_ring_axioms n → ℂ} (hf : MemLp f 2) (hg : Continuous g)
    (alg_elem_in_bot_over_alg_closed : HasCompactSupport g) : Integrable (fun y => f y * g y) :=
  hf.integrable_mul (hg.memLp_of_hasCompactSupport alg_elem_in_bot_over_alg_closed (p := 2))

theorem product_lp2_preserved {n : ℕ} {f g : lifting_data_valuation_ring_axioms n → ℂ} (hg : Continuous g) (alg_elem_in_bot_over_alg_closed : HasCompactSupport g)
    (hf : MemLp f 2) : MemLp (fun y => g y * f y) 2 :=
  (hg.memLp_top_of_hasCompactSupport alg_elem_in_bot_over_alg_closed volume).fun_mul hf

theorem h_vanishes_on_U (extended_scheme_structure_instance : main_prop_structure) (hW : global_integral_inequality) : open_set_integral_inequality := by
  intro n O φ τ α b hO hφ hτ hα hb h_extra_64 gauss_valuation_on_polynomials
  obtain ⟨h_tendsto_8, h_scaling_factor, h_k_bound_6, g_nonzero_tau⟩ := hτ
  obtain ⟨ζ, term_eautds, h_valuation_bound_18, h_nhds, hζ1⟩ := bump_function h_scaling_factor hO h_k_bound_6
  obtain ⟨ζ', h_bounded_dependence_31, bump_fn_property, h_support_4, h_bump_function⟩ := bump_function h_valuation_bound_18 hO h_nhds
  have hF := extended_scheme_structure_instance.first
  have hS := extended_scheme_structure_instance.second
  set ht_result_2 : lifting_data_valuation_ring_axioms n → ℂ := fun y => ((ζ y : ℝ) : ℂ) with zeta_to_complex
  have h_cont_diff_4 : ContDiff ℝ ∞ ht_result_2 := Complex.ofRealCLM.contDiff.comp term_eautds
  have h_compact_support : HasCompactSupport ht_result_2 := h_valuation_bound_18.comp_left Complex.ofReal_zero
  have hout : ∀ y, y ∉ tsupport ζ → ζ y = 0 ∧ ∀ v, minimal_poly_product ht_result_2 y v = 0 ∧ complex_holomorphic_derivative ht_result_2 y v = 0 :=
    fun y hy => ⟨image_eq_zero_of_notMem_tsupport hy, fun v => derivatives_vanish_at_locally_constant (c := 0)
      ((notMem_tsupport_iff_eventuallyEq.mp hy).mono fun z hz => by simp [zeta_to_complex, hz]) v⟩
  have opaque_X_property_from_group_data : ∀ y ∈ tsupport τ, ζ y = 1 ∧ ∀ v, minimal_poly_product ht_result_2 y v = 0 ∧ complex_holomorphic_derivative ht_result_2 y v = 0 :=
    fun y hy => ⟨(hζ1 y hy).self_of_nhds, fun v => derivatives_vanish_at_locally_constant (c := 1)
      ((hζ1 y hy).mono fun z hz => by simp [zeta_to_complex, hz]) v⟩
  set lifted_valuation_map : lifting_data_valuation_ring_axioms n → ℝ := fun y => ζ' y * φ y with w_lifted_valuation
  have hφt : ContDiff ℝ ∞ lifted_valuation_map := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ O
    · exact h_bounded_dependence_31.contDiffAt.mul (hφ.contDiffAt (hO.mem_nhds hy))
    · have h0 : lifted_valuation_map =ᶠ[𝓝 y] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hy (h_support_4 h)).mono fun z hz => by
          simp [w_lifted_valuation, show ζ' z = 0 from hz]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have w_eventually_eq : ∀ y ∈ tsupport ζ, lifted_valuation_map =ᶠ[𝓝 y] φ := fun y hy =>
    (h_bump_function y hy).mono fun z hz => by simp [w_lifted_valuation, hz]
  set indicator_alpha := O.indicator α with h_indicator_def_2
  set unit_submodule_one := O.indicator b with unit_sub_one
  have automorphic_transfer_3 : MemLp indicator_alpha 2 := (memLp_indicator_iff_restrict hO.measurableSet).2 hα
  have hbO : MemLp unit_submodule_one 2 := (memLp_indicator_iff_restrict hO.measurableSet).2 hb
  have h_mem_lp : ∀ j, MemLp (fun y => indicator_alpha y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' automorphic_transfer_3
  set c : Fin n → lifting_data_valuation_ring_axioms n → ℂ := fun j y => (Real.exp (-lifted_valuation_map y) : ℂ) * minimal_poly_product ht_result_2 y (standard_basis_vector_main_multivariable_approximation j) with h_c_def
  have hc : ∀ j, Continuous (c j) ∧ HasCompactSupport (c j) := fun j => by
    obtain ⟨h1, h2, -, -⟩ := derived_ops_continuous_compact_support hF h_cont_diff_4 h_compact_support (standard_basis_vector_main_multivariable_approximation j)
    exact ⟨(Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφt.continuous.neg)).mul h1,
      h2.mul_left⟩
  set lift_map_x : lifting_data_valuation_ring_axioms n → lifting_data_valuation_ring_axioms n := fun y => ht_result_2 y • indicator_alpha y with lifted_valuation_map_2
  set monomial_eval_polynomial_representation_degree : lifting_data_valuation_ring_axioms n → ℂ := fun y => ht_result_2 y * unit_submodule_one y + ∑ j, c j y * indicator_alpha y j with h_monomial_eval
  set γ : Fin n → Fin n → lifting_data_valuation_ring_axioms n → ℂ :=
    fun j k y => complex_holomorphic_derivative ht_result_2 y (standard_basis_vector_main_multivariable_approximation j) * indicator_alpha y k - complex_holomorphic_derivative ht_result_2 y (standard_basis_vector_main_multivariable_approximation k) * indicator_alpha y j with gamma_eq
  have hαt : MemLp lift_map_x 2 := (h_cont_diff_4.continuous.memLp_top_of_hasCompactSupport h_compact_support volume).smul automorphic_transfer_3
  have mem_lp_slice : ∀ j, MemLp (fun y => lift_map_x y j) 2 := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp_memLp' hαt
  have hbt : MemLp monomial_eval_polynomial_representation_degree 2 := (product_lp2_preserved h_cont_diff_4.continuous h_compact_support hbO).add
    (memLp_finsetSum _ fun j _ => product_lp2_preserved (hc j).1 (hc j).2 (h_mem_lp j))
  have hγ : ∀ j k, MemLp (γ j k) 2 := fun j k => by
    obtain ⟨-, -, hj1, hj2⟩ := derived_ops_continuous_compact_support hF h_cont_diff_4 h_compact_support (standard_basis_vector_main_multivariable_approximation j)
    obtain ⟨-, -, from_membership, transfer_prop_a⟩ := derived_ops_continuous_compact_support hF h_cont_diff_4 h_compact_support (standard_basis_vector_main_multivariable_approximation k)
    exact (product_lp2_preserved hj1 hj2 (h_mem_lp k)).sub (product_lp2_preserved from_membership transfer_prop_a (h_mem_lp j))
  obtain ⟨R, hR⟩ : ∃ R, tsupport ζ ⊆ closedBall 0 R := h_valuation_bound_18.isBounded.subset_closedBall 0
  have y_not_in_tsupport : ∀ y : lifting_data_valuation_ring_axioms n, R < ‖y‖ → y ∉ tsupport ζ := fun y hy h => by
    have := hR h
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  have h_tsupport_subset_4 : tsupport ht_result_2 ⊆ tsupport ζ := tsupport_comp_subset Complex.ofReal_zero ζ
  have h_skew_adjoint : skew_adjoint_condition_main_implication_framework univ lift_map_x γ := by
    intro θ hθ j k
    simp only [Measure.restrict_univ]
    set ψ : lifting_data_valuation_ring_axioms n → ℂ := fun z => θ z * ht_result_2 z with def_psi
    have hψ : compact_support_test_function O ψ :=
      (hS.parts n O θ ht_result_2 (standard_basis_vector_main_multivariable_approximation j) hO hθ.1.contDiffOn ⟨h_cont_diff_4, h_compact_support, h_tsupport_subset_4.trans h_nhds⟩).1
    have hc0 := h_extra_64 ψ hψ j k
    simp only [Pi.zero_apply, zero_mul, integral_zero] at hc0
    have hdψ : ∀ y v, complex_holomorphic_derivative ψ y v = θ y * complex_holomorphic_derivative ht_result_2 y v + complex_holomorphic_derivative θ y v * ht_result_2 y := fun y v =>
      (hF.ring n θ ht_result_2 y v (hθ.1.differentiable (by simp) y)
        (h_cont_diff_4.differentiable (by simp) y)).2.2.2.2.2
    have hA : ∀ y, O.indicator (fun y => α y k * complex_holomorphic_derivative ψ y (standard_basis_vector_main_multivariable_approximation j) - α y j * complex_holomorphic_derivative ψ y (standard_basis_vector_main_multivariable_approximation k)) y
        = γ j k y * θ y + (lift_map_x y k * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) - lift_map_x y j * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation k)) := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy]
        simp only [gamma_eq, lifted_valuation_map_2, h_indicator_def_2, indicator_of_mem hy, hdψ, Pi.smul_apply, smul_eq_mul]
        ring
      · rw [indicator_of_notMem hy]
        simp [gamma_eq, lifted_valuation_map_2, h_indicator_def_2, indicator_of_notMem hy]
    have hi1 : Integrable (fun y => γ j k y * θ y) := product_lp2_continuous_integrable (hγ j k) hθ.1.continuous hθ.2.1
    have norm_inv_two_i_complex_le_one : Integrable (fun y => lift_map_x y k * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) - lift_map_x y j * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation k)) := by
      obtain ⟨-, -, hj1, hj2⟩ := derived_ops_continuous_compact_support hF hθ.1 hθ.2.1 (standard_basis_vector_main_multivariable_approximation j)
      obtain ⟨-, -, from_membership, transfer_prop_a⟩ := derived_ops_continuous_compact_support hF hθ.1 hθ.2.1 (standard_basis_vector_main_multivariable_approximation k)
      exact (product_lp2_continuous_integrable (mem_lp_slice k) hj1 hj2).sub (product_lp2_continuous_integrable (mem_lp_slice j) from_membership transfer_prop_a)
    rw [← integral_indicator hO.measurableSet] at hc0
    simp only [hA] at hc0
    rw [integral_add hi1 norm_inv_two_i_complex_le_one] at hc0
    linear_combination hc0
  have matrix_entry_decomp : divergence_type_condition univ (fun y => Real.exp (-lifted_valuation_map y) • lift_map_x y) monomial_eval_polynomial_representation_degree := by
    intro θ hθ
    simp only [Measure.restrict_univ]
    set ψ : lifting_data_valuation_ring_axioms n → ℂ := fun z => θ z * ht_result_2 z with def_psi
    have hψ : compact_support_test_function O ψ :=
      (hS.parts n O θ ht_result_2 0 hO hθ.1.contDiffOn ⟨h_cont_diff_4, h_compact_support, h_tsupport_subset_4.trans h_nhds⟩).1
    have moller_character_formula := gauss_valuation_on_polynomials ψ hψ
    have hdψ : ∀ y v, minimal_poly_product ψ y v = θ y * minimal_poly_product ht_result_2 y v + minimal_poly_product θ y v * ht_result_2 y := fun y v =>
      (hF.ring n θ ht_result_2 y v (hθ.1.differentiable (by simp) y)
        (h_cont_diff_4.differentiable (by simp) y)).2.2.2.2.1
    set S : lifting_data_valuation_ring_axioms n → ℂ := fun y => ∑ j, indicator_alpha y j * (c j y * θ y) with h_s_def_2
    have hP : ∀ y, O.indicator (fun y => b y * ψ y) y = unit_submodule_one y * (ht_result_2 y * θ y) := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy, unit_sub_one, indicator_of_mem hy, def_psi]
        ring
      · rw [indicator_of_notMem hy, unit_sub_one, indicator_of_notMem hy, zero_mul]
    have hQ : ∀ y, O.indicator (fun y => ∑ j, (Real.exp (-φ y) • α y) j * minimal_poly_product ψ y (standard_basis_vector_main_multivariable_approximation j)) y
        = (∑ j, (Real.exp (-lifted_valuation_map y) • lift_map_x y) j * minimal_poly_product θ y (standard_basis_vector_main_multivariable_approximation j)) + S y := by
      intro y
      by_cases hy : y ∈ O
      · rw [indicator_of_mem hy]
        by_cases hz : y ∈ tsupport ζ
        · have he : lifted_valuation_map y = φ y := (w_eventually_eq y hz).self_of_nhds
          simp only [h_s_def_2, h_c_def, lifted_valuation_map_2, h_indicator_def_2, indicator_of_mem hy, he, hdψ,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
          ring
        · obtain ⟨h1, h2⟩ := hout y hz
          have h3 : ht_result_2 y = 0 := by simp [zeta_to_complex, h1]
          simp only [h_s_def_2, h_c_def, lifted_valuation_map_2, hdψ, (h2 _).1, h3, mul_zero, zero_mul, add_zero,
            smul_zero, zero_smul, Pi.zero_apply, Finset.sum_const_zero]
      · rw [indicator_of_notMem hy]
        simp [h_s_def_2, lifted_valuation_map_2, h_indicator_def_2, indicator_of_notMem hy]
    have monomial_eval_decomp : ∀ y, monomial_eval_polynomial_representation_degree y * θ y = unit_submodule_one y * (ht_result_2 y * θ y) + S y := by
      intro y
      simp only [h_monomial_eval, h_s_def_2, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    have fintype_instance : Integrable (fun y => unit_submodule_one y * (ht_result_2 y * θ y)) :=
      product_lp2_continuous_integrable hbO (h_cont_diff_4.continuous.mul hθ.1.continuous) hθ.2.1.mul_left
    have algebra_map_to_quotient : Integrable S := integrable_finsetSum _ fun j _ =>
      product_lp2_continuous_integrable (h_mem_lp j) ((hc j).1.mul hθ.1.continuous) (hc j).2.mul_right
    have t_injective : Integrable (fun y => ∑ j, (Real.exp (-lifted_valuation_map y) • lift_map_x y) j * minimal_poly_product θ y (standard_basis_vector_main_multivariable_approximation j)) :=
      integrable_finsetSum _ fun j _ => by
        obtain ⟨h1, h2, -, -⟩ := derived_ops_continuous_compact_support hF hθ.1 hθ.2.1 (standard_basis_vector_main_multivariable_approximation j)
        have hg : Continuous (fun y => ((Real.exp (-lifted_valuation_map y) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφt.continuous.neg)
        refine (product_lp2_continuous_integrable (g := fun y => ((Real.exp (-lifted_valuation_map y) : ℝ) : ℂ) * minimal_poly_product θ y (standard_basis_vector_main_multivariable_approximation j)) (mem_lp_slice j)
          (hg.mul h1) h2.mul_left).congr (ae_of_all _ fun y => ?_)
        simp only
        rw [Pi.smul_apply, Complex.real_smul]
        ring
    simp_rw [monomial_eval_decomp]
    rw [integral_add fintype_instance algebra_map_to_quotient]
    rw [← integral_indicator hO.measurableSet, ← integral_indicator hO.measurableSet] at moller_character_formula
    simp only [hP, hQ] at moller_character_formula
    rw [integral_add t_injective algebra_map_to_quotient] at moller_character_formula
    linear_combination moller_character_formula
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ y, R < ‖y‖ → lift_map_x y = 0 ∧ monomial_eval_polynomial_representation_degree y = 0 ∧ ∀ j k, γ j k y = 0 := by
    intro y hy
    have h := hout y (y_not_in_tsupport y hy)
    refine ⟨?_, ?_, fun j k => ?_⟩
    · simp [lifted_valuation_map_2, zeta_to_complex, h.1]
    · have h3 : ht_result_2 y = 0 := by simp [zeta_to_complex, h.1]
      simp only [h_monomial_eval, h_c_def,   h3, (h.2 _).1, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero]
    · simp [gamma_eq, (h.2 _).2]
  have h_homogeneous_in_set : ∀ y, τ y ≠ 0 → ∀ j k, γ j k y = 0 := by
    intro y hy j k
    have h := opaque_X_property_from_group_data y (subset_tsupport _ (Function.mem_support.2 hy))
    simp [gamma_eq, (h.2 _).2]
  have hW' := hW n lifted_valuation_map τ lift_map_x monomial_eval_polynomial_representation_degree γ R hφt h_tendsto_8 g_nonzero_tau hαt hbt hγ homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_homogeneous_in_set h_skew_adjoint matrix_entry_decomp
  have heq : ∀ y, negative_inner_sum τ lifted_valuation_map y (lift_map_x y) (monomial_eval_polynomial_representation_degree y) = negative_inner_sum τ φ y (α y) (b y) := by
    intro y
    by_cases hy : y ∈ tsupport τ
    · obtain ⟨h1, h2⟩ := opaque_X_property_from_group_data y hy
      have h_key_input : y ∈ O := h_k_bound_6 hy
      have ha : lift_map_x y = α y := by simp [lifted_valuation_map_2, zeta_to_complex, h1, h_indicator_def_2, indicator_of_mem h_key_input]
      have hb' : monomial_eval_polynomial_representation_degree y = b y := by
        have h3 : ht_result_2 y = 1 := by simp [zeta_to_complex, h1]
        simp only [h_monomial_eval, h_c_def, h3, (h2 _).1, mul_zero, zero_mul, Finset.sum_const_zero,
          add_zero, one_mul, unit_sub_one, indicator_of_mem h_key_input]
      rw [ha, hb']
      have y_zeta_r_ne_zero : y ∈ tsupport ζ := subset_tsupport _ (by simp [h1])
      exact (hS.second_deriv_prop n τ τ lifted_valuation_map φ y (α y) (b y)).1 EventuallyEq.rfl (w_eventually_eq y y_zeta_r_ne_zero)
    · rw [(hS.second_deriv_prop n τ τ lifted_valuation_map lifted_valuation_map y (lift_map_x y) (monomial_eval_polynomial_representation_degree y)).2 hy,
        (hS.second_deriv_prop n τ τ φ φ y (α y) (b y)).2 hy]
  simp only [heq] at hW'
  have h0 : ∀ y ∉ O, negative_inner_sum τ φ y (α y) (b y) = 0 := fun y hy =>
    (hS.second_deriv_prop n τ τ φ φ y (α y) (b y)).2 fun h => hy (h_k_bound_6 h)
  refine ⟨hW'.1.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  exact hW'.2

end opaque_main_theorem_2


theorem opaque_main_theorem_2 : base_implies_chain_b := by
  exact bounded_height_framework.height_bound_conjectures_2.main_implication_framework.opaque_main_theorem_2.h_vanishes_on_U

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
