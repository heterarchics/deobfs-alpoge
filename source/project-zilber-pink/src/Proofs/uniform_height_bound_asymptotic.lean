import Proofs.lie_height_bound
import Proofs.finite_covering_property
import Proofs.spectral_property_finiteness
import Proofs.bounded_integer_lifts

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
theorem _root_.diophantine_height_bound.root_system_extension_property {infinite_place_coefficient_data : ℕ} (r : branch_cover_hypotheses_bundle) (e : Ext) (go : existence_of_cover infinite_place_coefficient_data) : finite_covering_existence_property infinite_place_coefficient_data :=
  have prime_ideal_locus : prime_ideal_zero_locus_existence := r.prime_ideal_locus
  have subalgebra_from_hypotheses_2 : reduced_equiv_property := r.subalgebra_from_hypotheses_2 e.modular_estimates_2 e.sl2_module
  have nonzero_set_preconnected_2 : nonzero_set_preconnected := r.nonzero_set_preconnected_2
  have conjunction_of_hyp : injective_fderiv_and_chart_existence := r.conjunction_of_hyp e.hL2 e.symplectic_embedding_axioms_2 e.orbit_decomposition_axioms_2 e.complex_conjugation_axioms_2 e.orbit_stabilizer_axioms_2 e.cocycle_x e.ps_val_galois e.orbit_separation nonzero_set_preconnected_2 prime_ideal_locus subalgebra_from_hypotheses_2
  have lift_decomp_prop : lift_decomposition_property := r.lift_decomp_prop
  have branch_cover_hyp : finite_basis_property := r.branch_cover_hyp e.cocycle_x e.analytic_lift
  have main_implication_denominator : cross_domain_galois_bound := r.main_implication_denominator e.nonvanishing_set_connected
  have main_implication_invariance_2 : invariant_function_dependence := r.main_implication_invariance_2 e.cocycle_x e.nonvanishing_set_connected branch_cover_hyp main_implication_denominator
  have subalg_membership_hyp : analytic_function_subalgebra_membership := r.subalg_membership_hyp e.alg_indep_sym_matrix e.symmetric_matrix_foundation_4 e.analytic_inverse_symmetric e.spectrum_map_comp_2 e.spectrum_map_composition e.zmod_two_2 e.ext_3 lift_decomp_prop main_implication_invariance_2
  have analytic_ext_prop : analytic_extension_property_good_uniformization_hypotheses := r.analytic_ext_prop
  have periodic_point_hyp : preconnected_periodic_point := r.periodic_point_hyp e.zariski_dense_ext e.analytic_inverse_symmetric e.zmod_two_2
  have growth_bound : norm_polynomial_growth_bound := r.growth_bound e.diff_order_3 e.hJ2 e.cocycle_x
  have matrix_bound : matrix_entry_growth_bound := r.matrix_bound e.hJ1 e.hJ2 e.modular_estimates_2 e.analytic_image_bound_2
  have exponential_bound : exponential_growth_bound_good_uniformization_hypotheses := r.exponential_bound e.orbit_decomposition_axioms_2 matrix_bound
  have inverse_subalgebra : inverse_coefficient_subalgebra := r.inverse_subalgebra e.sl2_module nonzero_set_preconnected_2 subalgebra_from_hypotheses_2 growth_bound exponential_bound subalg_membership_hyp
  have det_property : derivation_action_on_special_element := r.det_property e.relation_degree_field e.analyticity_derivative e.commutator_relation e.commutator_relation_2
  have main_hypothesis_2 : equivariant_determinant_ratio_property := r.main_hypothesis_2 e.hL2 e.symplectic_embedding_axioms_2 e.orbit_decomposition_axioms_2 e.cocycle_x e.fderiv_denom_id_2 e.sl2_module e.ps_val_galois subalgebra_from_hypotheses_2 det_property
  have h_invariant_exists : invariant_function_existence := invariant_existence_hypotheses_instance e.cocycle_x e.fderiv_denom_id_2 e.valuation_bound_submodule_2
  have chart_reduction : local_chart_reduction := r.chart_reduction e.valuation_bound_submodule_2 analytic_ext_prop
  main_hypotheses_imply_finite_covering go e.sl2_module e.ps_val_galois e.rational_point_growth subalgebra_from_hypotheses_2 conjunction_of_hyp inverse_subalgebra det_property main_hypothesis_2 h_invariant_exists chart_reduction periodic_point_hyp
end theta_series_lie_algebra.good_uniformization_hypotheses
namespace diophantine_height_bound
open MvPolynomial good_triples_height Filter
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties)
variable {k : ℕ}
theorem uniform_bound_from_pointwise_diophantine_height_bound (l : theta_series_lie_algebra.symplectic_orbit_axioms_bundle) (h : ∀ g, holds_for_all_matrices k g (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.bounded_degree_property_height_bounds_and_theta_series_approximation g)) : lie_algebra_height_bound k := fun g => holds_for_all_matrices.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p =>
  (h T k y p).elim fun N u => ⟨_, N, (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.projection_decomposition_bound l theta_series_lie_algebra.height_bounds_and_theta_series_approximation.bottom_is_subalgebra p.1).1, le_rfl, u⟩
theorem threshold_property_for_large_k (h : main_bessel_function_bound) (hk : 8 ≤ k) : trivial_condition_all_g k := fun g M l r => by
  obtain ⟨c, -, h⟩ := h g M (l.mono hk le_rfl) r (approximation_growth_bounds.E 95 M + (g + r)) ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  refine ⟨c, fun A a => ⟨_, fun 𝔲 T T' k _ y y' s p p' => by
    simpa only [and_true, true_and] using h A a (_ + ⌈A⌉₊) (Nat.le_add_right _ _)
      ((Nat.le_ceil A).trans (Nat.cast_le.2 (Nat.le_add_left _ _))) 𝔲 T T' k y y' s p p'⟩⟩
theorem mv_polynomial_eventual_bound {σ : Type} (f : MvPolynomial σ ℤ) : ∀ᶠ b in atTop, integer_matrix_properties f b (2 ^ b) := by
  have up : ∀ {P : ℕ → Prop}, (∀ᶠ b in atTop, P (b + 1)) → ∀ᶠ b in atTop, P b := fun h => by
    rwa [← map_add_atTop_eq_nat 1, eventually_map]
  induction f using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_ge_atTop a.natAbs] with b hb t ρ h _
    have : |(a : ℝ)| ≤ 2 ^ b := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hb.trans Nat.lt_two_pow_self.le
    simpa using this.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))
  | add p q hp hq =>
    refine up ?_
    filter_upwards [hp, hq] with b hp hq t ρ h u
    have : 0 ≤ (2 : ℝ) ^ b * ρ ^ b := by positivity
    rw [map_add, pow_succ, pow_succ]
    nlinarith [norm_add_le (aeval t p) (aeval t q), hp t ρ h u, hq t ρ h u]
  | mul_X p i hp =>
    refine up ?_
    filter_upwards [hp] with b hp t ρ h u
    have : 0 ≤ (2 : ℝ) ^ b * ρ ^ b := by positivity
    rw [map_mul, aeval_X, norm_mul, pow_succ, pow_succ]
    nlinarith [mul_le_mul (hp t ρ h u) (u i) (norm_nonneg _) this]
theorem asymptotic_diophantine_property {g r M : ℕ} {𝔲 : theta_series_lie_algebra.Sub r} (D : theta_series_lie_algebra.cell_lifting_data g r M 𝔲) : ∀ᶠ R in atTop, parameter_size_constraints_complexity_degree_bounds D R := by
  obtain ⟨N, h⟩ := theta_series_lie_algebra.pade_approximation_main.every_rational_submodule_satisfies 𝔲
  filter_upwards [eventually_ge_atTop (approximation_growth_bounds.E 95 M), eventually_ge_atTop (g + r), eventually_ge_atTop D.n,
    eventually_all.2 fun i => eventually_ge_atTop (D.α i).degree, eventually_ge_atTop N] with R a b c d e
  exact ⟨⟨a, b⟩, c, d, h.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 e), c⟩)⟩
theorem uniform_height_bound_for_large_k (h : bounded_approximation_lie_algebra) (hk : 7 ≤ k) : height_bound_for_varieties k := fun g M l r 𝔲 D μ _ 𝒢 hG => by
  let e := Fintype.equivFin μ
  obtain ⟨R, amf_construction, le, embed_to_r_vector⟩ := ((asymptotic_diophantine_property D).and ((eventually_ge_atTop (Fintype.card μ)).and
    ((eventually_all_finset 𝒢).2 fun F _ => mv_polynomial_eventual_bound (rename (Sum.map e id) F)))).exists
  refine ⟨approximation_growth_bounds.E 30 R, fun k k₁ _ _ a V hV T hT y t a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six => ?_⟩
  have eval_at_point_derivation_wronskian_galois_invariance : V = approximation_structure_probabilistic_independence_bounds (theta_series_lie_algebra.extended_siegel_domain g r) D.θ (rename (Sum.map e id) '' 𝒢) fun i => (a (e.symm i) : ℂ) := by
    refine hV.trans (Set.ext fun p => and_congr_right fun _ => ?_)
    have : Sum.elim (fun i => (a (e.symm i) : ℂ)) (D.θ p) ∘ Sum.map e id = Sum.elim (fun i => (a i : ℂ)) (D.θ p) :=
      funext fun i => by cases i <;> simp
    exact (Set.forall_mem_image.trans (forall₂_congr fun F _ => by rw [aeval_rename, this])).symm
  have paired_weight_bracket_h_e_o : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ht (a ∘ e.symm) = theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ht a := congrArg (· / _) (e.symm.sum_comp fun i => Height.logHeight₁ (a i))
  refine paired_weight_bracket_h_e_o ▸ h g M (l.mono hk le_rfl) r 𝔲 D R amf_construction _ le _ ?_ k k₁ (a ∘ e.symm) T (eval_at_point_derivation_wronskian_galois_invariance ▸ hT) y t a1 a2 a3 a_le_t_minus_invR_times_J_with_Q (eval_at_point_derivation_wronskian_galois_invariance ▸ ackermann_bound_by_A) iterate_ack_four_le_ack_six
  rintro _ ⟨F, u, rfl⟩
  refine ⟨embed_to_r_vector F u, (hG F u).imp fun n w d hd => ?_⟩
  obtain ⟨v, rfl, boolean_component_weight⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← w boolean_component_weight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  exact Finsupp.sum_congr fun i _ => by cases i <;> rfl
end diophantine_height_bound
