import Proofs.brumerkraemer_algebraic_closure
import Proofs.analytic_coordinate_subalgebra

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace automorphic_transfer_framework.analytic_coordinate_subalgebra
open Matrix Complex almost_complex_lattice_automorphic Filter Topology augmented_filter_structure automorphic_transfer_framework.L
open matrix_quadratic_form_bounds (triplet_structure valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open theta_series_lie_algebra (co real_cast_bound_at_level at_5 extended_siegel_domain)
open theta_series_lie_algebra.good_uniformization_hypotheses (nonvanishing_product_set dx_ratio_eq_co_ratio)
variable {n g r M : ℕ} {B : augmented_filter_structure g} {κ : Type} [Fintype κ] {θ : vec_2 B.D.n ℝ → κ → ℂ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {𝔲 : theta_series_lie_algebra.Sub r}
theorem _root_.diophantine_height_bound.measurable_set_inclusion_from_group_hypotheses {infinite_place_coefficient_data : ℕ} (lb : diophantine_height_bound.good_structure_bundle infinite_place_coefficient_data) (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (map_to_V : combined_structural_conditions_analytic_coordinate_subalgebra) (d : submodule_correspondence_property) (t : local_contractibility) (lc : compact_intersection_finiteness) (monomial_to_poly : diophantine_height_bound.property_existence_and_separation infinite_place_coefficient_data) (weighted_matrix_sum : diophantine_height_bound.rank_comparison_and_fiber_condition infinite_place_coefficient_data) (al : diophantine_height_bound.property_dimension_bound infinite_place_coefficient_data) (good_dim : weight_inclusion) (property_N : structural_axioms)
    (embed_to_r_vector : separation_and_eigenvalue_conditions) (bounded_of_succ : nullstellensatz_closure) (fx : matrix_factorization_prop) (im : decomposition_bound_prop) : diophantine_height_bound.gamma_function_space_inclusion infinite_place_coefficient_data := fun g => good_triples_height.holds_for_all_matrices.mono (good_triples_height.holds_for_all_matrices.tower_le_prod (good_triples_height.holds_for_all_matrices.tower_le_prod (lb.good g) (monomial_to_poly g))
      (good_triples_height.holds_for_all_matrices.tower_le_prod (weighted_matrix_sum g) (good_triples_height.holds_for_all_matrices.tower_le_prod (al g) (diophantine_height_bound.brumerkraemer_bound lb a d weighted_matrix_sum al g)))) fun M M0 ⟨⟨⟨c, h_main_conditions, h_mu_property⟩, monomial_to_poly⟩, weighted_matrix_sum, al, a0⟩ r 𝔲 𝒟 block_matrix_type B κ _ θ b_element b
        n D μ₀ e Γ h₀ gp W cl => by
  have graded_alg_hom_iterated := a.b.ps_val_galois g r M c h_main_conditions h_mu_property
  obtain ⟨-, monomial_to_poly⟩ := monomial_to_poly r 𝔲 𝒟 block_matrix_type B κ θ b_element b
  obtain ⟨⟨𝒯, product_height⟩, weighted_matrix_sum, -⟩ := weighted_matrix_sum r 𝔲 𝒟 block_matrix_type B κ θ b_element b
  have top : h_omega_set D μ₀ ⊤ = affine_set D μ₀ := Set.ext fun μ => and_iff_left (almost_complex_lattice_automorphic.L.span_rational_characterization.2 fun _ => trivial)
  obtain ⟨ad, un, embed_torsion⟩ := (good_dim n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have fiber_norm_scaling : compatible_tau_lie (e.lie_subalgebra_from_embedding ⊤) (e.σ μ₀) := ⟨ad.1.top_divides_y0 a.l, almost_complex_lattice_automorphic.L.strong_implies_weak_condition ad.2⟩
  obtain ⟨G, Φ, π, gl_int_to_matrix_R⟩ := to_transfer_data a y d t lc map_to_V.delta_eq_difference M0 block_matrix_type fiber_norm_scaling
  obtain ⟨⟨T₁, s₁, z₁⟩, -⟩ := (al r 𝔲 𝒟 block_matrix_type B κ θ b_element b _ _ fiber_norm_scaling (un le_top)).1
  have e2_matrix_product := (a0 r 𝔲 𝒟 block_matrix_type B κ θ b_element b _ _ fiber_norm_scaling).1
  rw [embed_torsion, top] at gl_int_to_matrix_R z₁ e2_matrix_product
  have X := fun μ m => gl_int_to_matrix_R.im.2 ⟨μ, m, rfl⟩
  have st := (((embed_to_r_vector n D μ₀ h₀ Γ gp.1).1 W).1 cl).2
  obtain ⟨T, s, w⟩ := cl
  have wd : W ⊆ affine_set D μ₀ := fun μ m => (w.le m).1
  have p1 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, z ∈ jet_universe_contains_special_set M {x} → valid_params_probabilistic_independence_bounds (slice_by_index 𝒟.θ θ x) (slice_by_index 𝒟.θ θ z) := fun x m z m' i => (monomial_to_poly x m z m').2
    (orbit_map_monotone (W' := shifted_set _ x) (Set.singleton_subset_iff.2 ⟨theta_series_lie_algebra.y_in _ m.1, maps_into_E_X m, by simp⟩) i)
  have p2 : ∀ μ ∈ W, ∀ μ' ∈ affine_set D μ₀, valid_params_probabilistic_independence_bounds (slice_by_index 𝒟.θ θ (e.σ μ)) (slice_by_index 𝒟.θ θ (e.σ μ')) → μ' ∈ W := fun μ m μ' m' i =>
    st.le ⟨μ, m, (gp.2.2 μ (wd m) μ' m').2.1 ((monomial_to_poly _ (X μ (wd m)) _ (X μ' m')).1 i)⟩
  let V := {z ∈ B.X r | ∃ μ ∈ W, valid_params_probabilistic_independence_bounds (slice_by_index 𝒟.θ θ (e.σ μ)) (slice_by_index 𝒟.θ θ z)}
  have two_pow_le_ack_three : ∀ z ∈ V, ∃ μ ∈ W, z ∈ jet_universe_contains_special_set M {e.σ μ} := fun z ⟨m, μ, i, j⟩ => by
    obtain ⟨γ, u, δ, v, _, ⟨μ', m', rfl⟩, k⟩ := z₁.ge ⟨m, fun f k => (theta_series_lie_algebra.relation_at_zero (s₁ k) j).2 ((z₁.le (element_in_closure ⟨μ, wd i, rfl⟩)).2 f k)⟩
    exact ⟨μ', p2 μ i μ' m' (relation_transitive_analytic_coordinate_subalgebra j (relation_symmetric_analytic_coordinate_subalgebra (p1 _ (X μ' m') z m ⟨γ, u, δ, v, _, rfl, k⟩))), γ, u, δ, v, _, rfl, k⟩
  suffices h : ∀ z ∈ B.X r, (∀ f ∈ {f ∈ theta_specialization (slice_by_index (co M) θ) | ∀ z ∈ V, f z = 0}, f z = 0) → z ∈ V by
    obtain ⟨T', s', w'⟩ := ((weighted_matrix_sum ⊤).1 V).2 ⟨⟨_, fun _ m => m.1, Set.ext fun z => ⟨fun m => ⟨m.1, fun f i => i.2 z m⟩, fun m => h z m.1 m.2⟩⟩,
      fun x ⟨m, μ, i, j⟩ z k => ⟨element_of_set_in_domain k, μ, i, relation_transitive_analytic_coordinate_subalgebra j ((monomial_to_poly x m z (element_of_set_in_domain k)).2 (element_in_closure k))⟩⟩
    refine ⟨(· ∘ e.σ) '' T', Set.image_subset_iff.2 fun f m => ?_, Set.ext fun μ => ⟨fun m => ⟨wd m, Set.forall_mem_image.2
      (w'.le ⟨X μ (wd m), μ, m, 1, one_ne_zero, (one_smul _ _).symm⟩).2⟩, fun m => ?_⟩⟩
    · obtain ⟨k, P, i, -, rfl⟩ := s' m
      exact ⟨k, P, i, fun _ => trivial, rfl⟩
    · obtain ⟨-, μ', i, j⟩ := w'.ge ⟨X μ m.1, Set.forall_mem_image.1 m.2⟩
      exact p2 μ' i μ m.1 j
  intro z m h
  obtain ⟨T₀, s₀, z₀⟩ := e2_matrix_product.1
  obtain ⟨γ, u, δ, v, _, ⟨p, m', rfl⟩, k⟩ := z₀.ge ⟨m, fun f i => h f ⟨s₀ i, fun z j => let ⟨μ, k, l⟩ := two_pow_le_ack_three z j
    (z₀.le (orbit_map_monotone (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (wd k))) l)).2 f i⟩⟩
  replace k : z ∈ jet_universe_contains_special_set M {e.σ p} := ⟨γ, u, δ, v, _, rfl, k⟩
  refine ⟨m, p, w.ge ⟨m', fun F residue_field_alg_inst => ?_⟩, p1 _ (X p m') z m k⟩
  obtain ⟨j, S', f, f1, f2⟩ := s residue_field_alg_inst
  obtain ⟨c₀, 𝒰, c0, proj_omega_action, un⟩ := equiv_extension_preserves_injectivity a y map_to_V M0 h_mu_property b product_height (X p m')
  obtain ⟨U, o⟩ := un _ G Φ π gl_int_to_matrix_R e2_matrix_product
  obtain ⟨φ, g1, -, g2, eta2_over_eta3_cubed⟩ := jac_times_prod a property_N bounded_of_succ fx im h₀ e gp le_rfl y.lv graded_alg_hom_iterated b (fun χ m => (f1 χ m).1) c₀
  replace g1 : ∀ μ ∈ affine_set D μ₀, e.σ μ ∈ nonvanishing_product_set (B.X r) (slice_by_index (co M) θ) 𝒰 → (φ (e.σ μ) = 0 ↔ F μ = 0) ∧ ∃ v ∈ U.Ω, Φ v = e.σ μ := fun μ m i =>
    let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
    let ⟨v, l', l''⟩ := gl_int_to_matrix_R.im.1.ge ⟨μ, m, rfl⟩
    ⟨(g1 μ _ l (Finset.prod_ne_zero_iff.1 i.2 _ c0)).trans (f2 μ _ l).symm, v, o.om.ge ⟨l', l''.symm.subst (motive := (· ∈ _)) i⟩, l''⟩
  replace g2 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ (Φ v') = φ (Φ v) := fun v m v' m' i => by
    obtain ⟨μ, l, e1⟩ := gl_int_to_matrix_R.im.1.le ⟨v, (o.om.le m).1, rfl⟩
    obtain ⟨μ', l', e2⟩ := gl_int_to_matrix_R.im.1.le ⟨v', (o.om.le m').1, rfl⟩
    obtain ⟨γ, u, s, s0, rfl⟩ := (gp.2.2 μ l μ' l').1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : s = 0 := S.vec_eq_of_map_linear_eq_zero fun φ => (Submodule.mem_bot ℚ).1 (almost_complex_lattice_automorphic.L.span_rational_characterization.1 s0 φ)
    rw [← e1, ← e2, almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie, add_zero, mul_one, g2 γ u μ l]
  obtain ⟨h1, v, m₁, e1⟩ := g1 p m' proj_omega_action
  obtain ⟨P, zc⟩ := o.zero_set_periodic_point_existence ⟨v, m₁⟩
  obtain ⟨eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := eta2_over_eta3_cubed _ G Φ π 𝒰 U subset_rfl gl_int_to_matrix_R c0 o
  obtain ⟨U', -, u1, double_submodule_via_product, P', -, triple_product_of_t_minus_one_is_zero⟩ := group_action_analytic_solution.P.property_from_element a.G.f.analytic_dense G _ U P U.Γ _ zc o.conn le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance)
    eta2_over_eta3_cubed (fun γ u v m => g2 v m _ (U.u_range_countable γ u v m).1 (U.u_range_countable γ u v m).2.symm) analytic_zeta_polynomial_dependence_result
  rw [u1, double_submodule_via_product] at triple_product_of_t_minus_one_is_zero
  obtain ⟨v', m₂, e2⟩ := (Set.ext_iff.1 triple_product_of_t_minus_one_is_zero fun o => Option.elim o 0 (U.x v)).1 <| MvPolynomial.mem_zeroLocus_iff.2 fun R i => by_contra fun c => by
    have ev : ∀ x, MvPolynomial.eval x (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R) =
        MvPolynomial.eval (fun o => Option.elim o 0 x) R := fun x => (theta_series_lie_algebra.eval_bind_eval _ _ _).trans (congrArg (MvPolynomial.eval · R)
          (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
    obtain ⟨f, l, l'⟩ := (theta_series_lie_algebra.good_uniformization_hypotheses.prime_ideal_zero_locus_existence_assertion _ _ (B.X r) (slice_by_index (co M) θ) 𝒰 c₀ c0).1
      (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R)
    simp only [ev] at l'
    refine (l' _ (X p m')).2 ⟨proj_omega_action, by rw [← e1, ← show U.x v = dx_ratio_eq_co_ratio _ _ _ (Φ v) from congrFun o.x v]; exact c⟩
      ((theta_series_lie_algebra.relation_at_zero l (coordinate_map_equivalence y graded_alg_hom_iterated b (X p m') k).1).1 (h f ⟨l, fun z j => ?_⟩))
    obtain ⟨μ, j, j'⟩ := two_pow_le_ack_three z j
    refine (theta_series_lie_algebra.relation_at_zero l (coordinate_map_equivalence y graded_alg_hom_iterated b (X μ (wd j)) j').1).2 (by_contra fun c => ?_)
    obtain ⟨c, c'⟩ := (l' _ (X μ (wd j))).1 c
    obtain ⟨h2, v', m₂, e2⟩ := g1 μ (wd j) c
    exact c' (MvPolynomial.mem_zeroLocus_iff.1 ((Set.ext_iff.1 triple_product_of_t_minus_one_is_zero _).2 ⟨v', m₂, congrArg₂ (fun a b o => Option.elim o a b)
      ((congrArg φ e2).trans (h2.2 ((w.le j).2 F residue_field_alg_inst))) ((congrFun o.x v').trans (congrArg _ e2))⟩) R i)
  exact h1.1 (((congrArg φ e1).symm.trans (g2 v' m₂ v m₁ (funext fun j => congrFun e2 (some j)))).trans (congrFun e2 none))
end automorphic_transfer_framework.analytic_coordinate_subalgebra
end
