import Proofs.graded_subalgebra_growth
import Proofs.automorphic_form_structure_2
import Proofs.analytic_coordinate_subalgebra

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.Sc
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.analytic_path_structure automorphic_transfer_framework.analytic_coordinate_subalgebra Set Filter Topology augmented_filter_structure
open theta_series_lie_algebra (co)
open theta_series_lie_algebra.good_uniformization_hypotheses (nonvanishing_product_set dx_ratio_eq_co_ratio)
theorem product_nonzero_invariance {A κ : Type} {θ : A → κ → ℂ} (c₀ : κ) (𝒰 : Finset κ) {T T' : A} (h : matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (θ T) (θ T')) :
    (∏ k ∈ 𝒰, θ T k ≠ 0 → ∏ k ∈ 𝒰, θ T' k ≠ 0) ∧ dx_ratio_eq_co_ratio θ c₀ 𝒰 T' = dx_ratio_eq_co_ratio θ c₀ 𝒰 T := by
  obtain ⟨s, s0, e⟩ := h
  have p : ∏ k ∈ 𝒰, θ T' k = s ^ 𝒰.card * ∏ k ∈ 𝒰, θ T k := by simp [e, Finset.prod_mul_distrib]
  refine ⟨fun u => p ▸ mul_ne_zero (pow_ne_zero _ s0) u, funext (Option.rec ?_ fun k => ?_)⟩
  · show θ T' c₀ ^ _ / _ = θ T c₀ ^ _ / _
    rw [p, e, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
  · show θ T' k / θ T' c₀ = θ T k / θ T c₀
    rw [e]; exact mul_div_mul_left _ _ s0
variable {n g r : ℕ} {B : augmented_filter_structure g} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {𝔲 : theta_series_lie_algebra.Sub r} {A : Set (vec_2 n ℂ)}
theorem property_weakening {Γ k χ} {f : period_domain_seminorm_axiom_bundle D μ₀ → ℂ} (h : modular_form_structure D.bot_2 μ₀ Γ k χ f) : modular_form_structure D μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem cast_to_complex (property_N : structural_axioms) (fx : matrix_factorization_prop) (h₀ : μ₀ ∈ special_mu_set D) (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) : bound_predicate D μ₀ :=
  ⟨(property_N n D μ₀ h₀).1, fun μ m => ((property_N n D μ₀ h₀).2.1 μ m).1, fun μ m => (fx n D μ₀ h₀ g r B 𝔲 e μ m).2.elim fun _ u => ⟨_, u.1⟩,
    fun μ F F' u => (fx n D μ₀ h₀ g r B 𝔲 e μ u.1).1 F F' u⟩
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (map_to_V : combined_structural_conditions_analytic_coordinate_subalgebra) (d : submodule_correspondence_property) (t : local_contractibility) (lc : compact_intersection_finiteness) (weighted_matrix_sum : rank_comparison_and_fiber_condition) (al : property_dimension_bound) (property_N : structural_axioms) (gp : ring_structure_axiom)
  (bounded_of_succ : nullstellensatz_closure) (fx : matrix_factorization_prop) (im : decomposition_bound_prop)
include a y map_to_V d t lc weighted_matrix_sum al property_N gp bounded_of_succ fx im
theorem conditional_select (h₀ : μ₀ ∈ special_mu_set D) (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) {l x} (fiber_norm_scaling : compatible_tau_lie l x) (s : A ⊆ affine_set D μ₀) (eA : shifted_set l x = e.σ '' A) :
    ∃ (Γ : _) (G : group_action_analytic_solution.main_structure_unitary_approximation_setup) (ν : group_action_analytic_solution.upper_triangle_function G → _), good_data D μ₀ Γ A (is_real_vector D μ₀) ν := by
  obtain ⟨M₀, M0, h⟩ := theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (a.b.base_data_prop g) (gp n D μ₀ h₀ g r B 𝔲 e))
    (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (weighted_matrix_sum g) (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (a.b.sym_sub_nonempty g) (brumerkraemer_bound a d weighted_matrix_sum al g)))
  obtain ⟨M, M0, block_matrix_type, valuation_integral_closure_convergence⟩ : ∃ M, 0 < M ∧ 3 ∣ M ∧ M₀ ∣ M := ⟨3 * M₀, by omega, dvd_mul_right _ _, dvd_mul_left _ _⟩
  obtain ⟨⟨⟨c, h_main_conditions, h_mu_property⟩, Γ, gp⟩, weighted_matrix_sum, mu, a0⟩ := h M M0 valuation_integral_closure_convergence
  obtain ⟨𝒟⟩ := mu r 𝔲 e.witt_trunc_lift.1
  obtain ⟨κ, θ, b_element, b⟩ := y.base B.D M M0 block_matrix_type
  have graded_alg_hom_iterated := a.b.ps_val_galois g r M c h_main_conditions h_mu_property
  obtain ⟨⟨𝒯, product_height⟩, -⟩ := weighted_matrix_sum r 𝔲 𝒟 block_matrix_type B _ θ b_element b
  obtain ⟨G, Φ, π, gl_int_to_matrix_R⟩ := to_transfer_data a y d t lc map_to_V.delta_eq_difference M0 block_matrix_type fiber_norm_scaling
  have e2_matrix_product := (a0 r 𝔲 𝒟 block_matrix_type B _ θ b_element b _ _ fiber_norm_scaling).1
  rw [eA] at gl_int_to_matrix_R e2_matrix_product
  obtain ⟨ι, i⟩ : ∃ ι : B.P r → vec_2 n ℂ, ∀ μ ∈ affine_set D μ₀, ι (e.σ μ) = μ :=
    let ⟨l, _, i⟩ := im n D μ₀ h₀ g r B 𝔲 e; ⟨fun z => l (theta_series_lie_algebra.to_onnf_abbrev z.1, unit_conjugate z.2), fun μ m => (i μ m).1.symm⟩
  have X : ∀ μ ∈ affine_set D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  have n1 : ∀ v ∈ G.X, ι (Φ v) ∈ A ∧ e.σ (ι (Φ v)) = Φ v := fun v m => by
    obtain ⟨μ, u, w⟩ := gl_int_to_matrix_R.im.1.le ⟨v, m, rfl⟩
    rw [← w, i μ (s u)]; exact ⟨u, rfl⟩
  have one_le_I_one := fun μ m μ' m' => (gp.2.2 μ m μ' m').1.trans equiv_iff_group_action_lie_algebra_and_group_action
  have c1 : ∀ M k, (fun μ => co M (e.σ μ).1 k) ∈ is_real_vector D μ₀ := fun M k =>
    let ⟨_, f, u, v⟩ := theta_operator_algebra.exists_analytic_for_coefficient property_N h₀ e a y M k; ⟨f, graded_component_mem u, v⟩
  have c2 : ∀ φ ∈ B.D.tempered_analytic_functions, (fun μ => φ (e.σ μ).2) ∈ is_real_vector D μ₀ := fun φ h =>
    let ⟨f, u, v⟩ := theta_operator_algebra.exists_analytic_for_theta property_N h₀ e a y h; ⟨f, graded_component_mem u, v⟩
  have abs_le_one_cases : ∀ k, (fun μ => slice_by_index (co M) θ (e.σ μ) k) ∈ is_real_vector D μ₀ := fun k => mul_mem (c1 M k.1) (c2 _ (b.jet_implies k.2))
  refine ⟨Γ, G, fun v => ι (Φ v), gp.1, ⟨gl_int_to_matrix_R.cocycle_image_convex, Subset.antisymm (image_subset_iff.2 fun v m => (n1 v m).1) fun p u =>
    let ⟨v, m, w⟩ := gl_int_to_matrix_R.im.1.ge ⟨p, u, rfl⟩; ⟨v, m, (congrArg ι w).trans (i p (s u))⟩, s⟩, fun F u v m => ?_, fun q m u => ?_, fun p u => ?_⟩
  · obtain ⟨L, f1, f2⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ (s (n1 v m).1)).2
    have analytic : AnalyticAt ℂ (fun w i j => MvPolynomial.eval (to_lex_ordering (Φ w)) (L i j)) v := analyticAt_pi_iff.2 fun _ =>
      analyticAt_pi_iff.2 fun _ => theta_series_lie_algebra.good_uniformization_hypotheses.P.analyticAt_eval_mvPolynomial (gl_int_to_matrix_R.analytic v m).1 _
    rw [(n1 v m).2] at f1
    refine analytic_composition u analytic (((G.op.eventually_mem m).and (rank_locally_constant analytic.continuousAt f1.2.2)).mono fun w z => ⟨s (n1 w z.1).1, ?_, z.2⟩)
    have := f2 _ (s (n1 w z.1).1)
    rw [(n1 w z.1).2] at this
    exact this
  · obtain ⟨_, ⟨k, P, -, -, rfl⟩, f2, l_fixes_vector_c⟩ := (automorphic_forms.complex_factorization.separation_iff_pointwise.1 e2_matrix_product.1).2 _ (X q m) fun ⟨β, u1, δ, double_submodule_via_product, _, ⟨p, w, rfl⟩, z⟩ =>
      let ⟨γ, v, z⟩ := (one_le_I_one p (s w) q m).1 ⟨β, u1, δ, double_submodule_via_product, _, rfl, z⟩; u ⟨γ, v, p, w, z⟩
    exact ⟨_, eval_pair_in abs_le_one_cases P, f2, fun p' ⟨γ, v, p, w, z⟩ => l_fixes_vector_c _ (orbit_map_monotone (singleton_subset_iff.2 (mem_image_of_mem _ w))
      ((one_le_I_one p (s w) p' (z ▸ scalar_mul_preserves_module_quotient_subalgebra_separation gp.1 v (s w))).2 ⟨γ, v, z⟩))⟩
  obtain ⟨c₀, 𝒰, c0, proj_omega_action, un⟩ := equiv_extension_preserves_injectivity a y map_to_V M0 h_mu_property b product_height (X p (s u))
  obtain ⟨U, o⟩ := un _ G Φ π gl_int_to_matrix_R e2_matrix_product
  have main_result_step_three : (fun μ => ∏ k ∈ 𝒰, slice_by_index (co M) θ (e.σ μ) k) ∈ is_real_vector D μ₀ := by
    have := prod_mem (S := is_real_vector D μ₀) fun k (_ : k ∈ 𝒰) => abs_le_one_cases k
    rwa [Finset.prod_fn] at this
  obtain ⟨O, e_maps_into_O⟩ : ∃ O, O = {μ ∈ affine_set D μ₀ | ∏ k ∈ 𝒰, slice_by_index (co M) θ (e.σ μ) k ≠ 0} := ⟨_, rfl⟩
  have linear_bound_coefficient : ∀ μ ∈ O, slice_by_index (co M) θ (e.σ μ) c₀ ≠ 0 := fun μ m => Finset.prod_ne_zero_iff.1 (e_maps_into_O.le m).2 _ c0
  have shift_two := fun v (m : v ∈ U.Ω) => n1 v (o.om.le m).1
  refine ⟨_, _, U, O, fun μ => dx_ratio_eq_co_ratio (slice_by_index (co M) θ) c₀ 𝒰 (e.σ μ), e_maps_into_O.ge ⟨s u, proj_omega_action.2⟩, ⟨_, main_result_step_three, e_maps_into_O⟩, ⟨o.zero_set_periodic_point_existence, o.conn, o.om.trans
    (Set.ext fun v => and_congr_right fun m => ?_)⟩, ⟨fun v m => by rw [o.x, (shift_two v m).2], Option.rec (eq_mem_quotient (mul_mem (mem_quotient_of_mem (pow_mem (abs_le_one_cases c₀) 𝒰.card))
      (inv_mem_quotient main_result_step_three fun μ m => (e_maps_into_O.le m).2)) fun _ _ => div_eq_mul_inv _ _) fun k => eq_mem_quotient (mul_mem (mem_quotient_of_mem (abs_le_one_cases k)) (inv_mem_quotient (abs_le_one_cases c₀) linear_bound_coefficient))
        fun _ _ => div_eq_mul_inv _ _⟩, fun γ v μ m => ?_, fun v m v' m' z => (one_le_I_one _ (s (shift_two v m).1) _ (s (shift_two v' m').1)).1 ?_,
          fun Λ le F ⟨k, S, f, f1, f2⟩ => ?_⟩
  · rw [e_maps_into_O, mem_preimage, mem_preimage, mem_sep_iff, (n1 v m).2]
    exact and_congr_left' (iff_of_true ((n1 v m).2 ▸ X _ (s (n1 v m).1)) (s (n1 v m).1))
  · have m' := scalar_mul_preserves_module_quotient_subalgebra_separation gp.1 v (e_maps_into_O.le m).1
    have := product_nonzero_invariance c₀ 𝒰 (coordinate_map_equivalence y graded_alg_hom_iterated b (X μ (e_maps_into_O.le m).1) ((one_le_I_one μ (e_maps_into_O.le m).1 _ m').2 ⟨γ, v, rfl⟩)).1
    exact ⟨e_maps_into_O.ge ⟨m', this.1 (e_maps_into_O.le m).2⟩, this.2⟩
  · rw [(shift_two v m).2, (shift_two v' m').2]; exact o.sep v m v' m' z
  have cast_to_complex := cast_to_complex property_N fx h₀ e
  have l_fixes_vector_c := fun χ m => property_weakening (D := D) (f1 χ m).1
  obtain ⟨φ, g1, ⟨q, N, i, j, σ, d1, d2⟩, g2, eta2_over_eta3_cubed⟩ := jac_times_prod a property_N bounded_of_succ fx im h₀ e gp le y.lv graded_alg_hom_iterated b l_fixes_vector_c c₀
  obtain ⟨ψ, p1, p2⟩ := min_gap_nnreal cast_to_complex (σ := σ) (q := q) d1 (fun μ F z => (d2 μ F z).1) l_fixes_vector_c
  refine ⟨fun μ => φ (e.σ μ), eq_mem_quotient (mul_mem (pow_mem (mem_quotient_of_mem p1) N) (mul_mem
    (pow_mem (inv_mem_quotient (c1 M c₀.1) fun μ m => left_ne_zero_of_mul (linear_bound_coefficient μ m)) i)
    (pow_mem (inv_mem_quotient (c2 _ (b.jet_implies c₀.2)) fun μ m => right_ne_zero_of_mul (linear_bound_coefficient μ m)) j))) fun μ m => ?_, fun μ m => ?_, g2, fun β xl => ?_⟩
  · obtain ⟨F, z⟩ := cast_to_complex.ex μ (e_maps_into_O.le m).1
    exact (d2 μ F z).2.trans (congrArg₂ (· * ·) (congrArg (· ^ N) (p2 μ F z).symm) rfl)
  · obtain ⟨F, z⟩ := cast_to_complex.ex μ (e_maps_into_O.le m).1
    exact (g1 μ F z (linear_bound_coefficient μ m)).trans (f2 μ F z).symm
  · obtain ⟨C, h⟩ := (eta2_over_eta3_cubed _ G Φ π 𝒰 U (image_mono s) gl_int_to_matrix_R c0 o).2 β xl
    exact ⟨C, fun u u1 double_submodule_via_product => (congrArg (fun z => ‖φ z‖) (shift_two _ (xl.2.1 (show 0 < u.im from one_pos.trans_le double_submodule_via_product))).2).trans_le (h u u1 double_submodule_via_product)⟩
theorem equivalence_property_under_conditions (embed_to_r_vector : separation_and_eigenvalue_conditions) (h₀ : μ₀ ∈ special_mu_set D) (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲) {l x} (fiber_norm_scaling : compatible_tau_lie l x) (s : A ⊆ affine_set D μ₀) (eA : shifted_set l x = e.σ '' A)
    (ne : A.Nonempty) (us : ad_invariant_set D A) {Γ} (ar : galois_scheme_definitions D μ₀ Γ) : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) (theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) A) :=
  let ⟨_, _, _, k⟩ := conditional_select a y map_to_V d t lc weighted_matrix_sum al property_N gp bounded_of_succ fx im h₀ e fiber_norm_scaling s eA
  let ⟨q, σ, q0, d1, d2⟩ := bounded_of_succ n D μ₀ h₀ g r B 𝔲 e
  gen (cast_to_complex property_N fx h₀ e) (group_action_analytic_solution.P.property_from_element a.G.f.analytic_dense) embed_to_r_vector h₀ k property_N (σ := σ) (q := q) q0 d1 (fun μ F z => (d2 μ F z).1) ne us ar
theorem valuation_subring_scalar_mul_implies_gamma_eigenspace (embed_to_r_vector : separation_and_eigenvalue_conditions) (em : embedding_existence_automorphic_transfer_framework) (good_dim : weight_inclusion) : gamma_space_is_eigenspace := by
  rintro n D μ₀ h₀ Γ _ ar ⟨U, u1, double_submodule_via_product, ⟨μ, m⟩, rfl⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨ad, -, embed_torsion⟩ := (good_dim n D μ₀ h₀ g r B 𝔲 e).2.2.1 U u1 μ m
  exact equivalence_property_under_conditions a y map_to_V d t lc weighted_matrix_sum al property_N gp bounded_of_succ fx im embed_to_r_vector h₀ e ⟨ad.1.top_divides_y0 a.l, strong_implies_weak_condition ad.2⟩ (fun _ u => u.1) embed_torsion ⟨μ, m⟩
    (fun s u p v => ⟨((property_N n D μ₀ h₀).2.1 p v.1).1 s (u_in u), by
      rw [adjoint_action_adds_element v.1 (u_in u)]; exact add_mem v.2 (Submodule.span_mono (image_mono double_submodule_via_product) u)⟩) ar
end automorphic_transfer_framework.Sc
