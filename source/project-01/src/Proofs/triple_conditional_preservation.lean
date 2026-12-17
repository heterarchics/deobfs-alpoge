module
public import Proofs.integral_closure_existence
public import Proofs.subalgebra_spanning_integral

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.bounded_integral_presentation
open MvPolynomial bounded_height_framework_2.V.primcodable_structure height_bounds_and_integral_closure

attribute [local instance] cone_data_transcendence_cone_existence.alg_gen_w cone_data_transcendence_cone_existence.alg_fraction_ring_gen_w

theorem triple_preserves_conditional_holds : triple_preserves_conditional := by
  intro m_le_g hCS G G' left_kernel_of_one_minus_eps hS h_one_le_max h_formally_smooth_7 E g ι _ w hw
  have hG : good_basis_data G := left_kernel_of_one_minus_eps.1
  have hA : size_bound_class.inverse_and_integer_relation_preservation G := hS.1.1
  have hR : size_bound_class.number_field_p_adic_transfer G := hS.1.2.1
  have hQ : size_bound_class.Quot G := hS.1.2.2.2.2.1
  obtain ⟨M⟩ := h_one_le_max E g ι w hw
  have h1 : G g ≤ G^[1] g := le_rfl
  have h_finrank_bound_6 : 1000 ≤ G^[2] g := hG.thousand_le_double_iterate g
  have h2 : 2 * G g + 1 ≤ G^[3] g := by
    have := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h1 h1) (le_trans (by norm_num) h_finrank_bound_6 : 1 ≤ G^[2] g)
    rw [two_mul]; exact this
  have z_sub_x_ne_zero : 8 * G g ^ 2 ≤ G^[3] g := by
    have hsq : G g ^ 2 ≤ G^[2] g := by rw [sq]; exact hG.valuation_mul_mono h1 h1
    exact hG.valuation_mul_mono (le_trans (by norm_num) h_finrank_bound_6 : 8 ≤ G^[2] g) hsq
  have hdim : M.dim ≤ G^[6] g := M.size.1.trans (hG.up h1 (by norm_num))
  have total_coeff_degree : M.minimal.natDegree ≤ G^[6] g := M.size.2.2.2.2.2.1.1.trans (hG.up h1 (by norm_num))
  have hsize : G (2 * G g + 1) ≤ G^[6] g := hG.up (hG.iterate_bound_apply_g h2) (by norm_num)
  have hdisc : ∀ k, bounded_height_number_field_conditions (G^[k] (G^[6] g)) M.field_sum_sq_bound := fun k =>
    monotone_in_degree_ball_containment_algebraic_dependence ((hG.up z_sub_x_ne_zero (by norm_num)).trans (hG.iterate_G_ge_b k _)) M.resultant_height_bound_resultant_integral_basis
  have h_bound_27 : map (algebraMap ℤ ℚ) M.field_sum_sq_bound ≠ 0 := fun h =>
    M.resultant_nonzero_resultant_integral_basis (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero]))
  have reduce_polynomial_identity_to_S : ∀ k (O O' : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w)), M.subalgebra_has_spanning_set (G^[k] (G^[6] g)) O →
      M.order ≤ O → (O' : Set (gen w)) = annihilator_set (divisor_set O (map (algebraMap ℤ ℚ) M.field_sum_sq_bound)) →
      M.subalgebra_has_spanning_set (G^[k + 1] (G^[6] g)) O' := fun k O O' hP h_exists_16 h_comap_bound => by
    rw [Function.iterate_succ_apply']; exact M.subalgebra_generator_transfer G h_formally_smooth_7 (hdisc k) hP h_exists_16 h_comap_bound
  have hchain : ∃ j ≤ M.power_basis.dim * (map (algebraMap ℤ ℚ) M.field_sum_sq_bound).totalDegree,
      ∃ O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w), M.subalgebra_has_spanning_set (G^[j] (G^[6] g)) O ∧ M.order ≤ O ∧
        (Subalgebra.toSubmodule O).FG ∧ ∀ x : gen w, IsIntegral (MvPolynomial (Fin M.dim) ℚ) x → x ∈ O :=
    integral_closure_existence m_le_g hCS G M.subalgebra_has_spanning_set (G^[6] g) M.power_basis.dim M.power_basis.basis
      (map (algebraMap ℤ ℚ) M.field_sum_sq_bound) M.order M.algebraMap_gen_injective M.basis_linear_independent_resultant_integral_basis M.order_to_submodule_eq_span_basis h_bound_27
      (fun _ hx => M.integral_element_times_resultant_in_order hx) M.order_is_finitely_generated (M.order_has_spanning_set G hR hdim total_coeff_degree hsize) reduce_polynomial_identity_to_S
  obtain ⟨j, hj, O, ⟨z, hz, weighted_monomial_function⟩, -, hfg, cubic_diophantine_bound_for_helper_fn⟩ := hchain
  have h_degree_bound_5 : j + 8 ≤ G^[99] g := by
    have h_total_degree_bound_5 : (map (algebraMap ℤ ℚ) M.field_sum_sq_bound).totalDegree ≤ 8 * G g ^ 2 := M.total_degree_bound_resultant_integral_basis
    have hpd : M.power_basis.dim ≤ G g := by rw [M.power_basis_dim_eq_minimal_degree]; exact M.size.2.2.2.2.2.1.1
    have hj' : j ≤ G g * (8 * G g ^ 2) := hj.trans (Nat.mul_le_mul hpd h_total_degree_bound_5)
    have H_product_rule : G g * (8 * G g ^ 2) ≤ G^[4] g := hG.valuation_mul_mono (hG.up h1 (by norm_num)) z_sub_x_ne_zero
    have h_m_bound_3 : 8 ≤ G^[4] g := hG.up (le_trans (by norm_num) h_finrank_bound_6 : 8 ≤ G^[2] g) (by norm_num)
    exact (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hj'.trans H_product_rule) h_m_bound_3).trans (hG.lift_iterate_monotone (by norm_num) le_rfl)
  have h_aux_9 : G^[j + 8] g ≤ G' g := by
    have := left_kernel_of_one_minus_eps.2 g
    rw [Function.iterate_one] at this
    exact (hG.lift_iterate_monotone h_degree_bound_5 le_rfl).trans this
  have h_m_le_j : G^[j] (G^[6] g) = G^[j + 6] g := (Function.iterate_add_apply G j 6 g).symm
  have h_iso : G (G (G^[j] (G^[6] g))) = G^[j + 8] g := by
    rw [h_m_le_j, ← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G]
  have iterate_bound_6 : G^[j] (G^[6] g) ≤ G' g := by
    rw [h_m_le_j]; exact (hG.lift_iterate_monotone (by omega) le_rfl).trans h_aux_9
  have floor_log_pos : 0 < G^[j] (G^[6] g) :=
    lt_of_lt_of_le (Nat.zero_lt_of_lt (hG.B_lt_C g)) ((hG.up h1 (by norm_num)).trans (hG.iterate_G_ge_b j _))
  have h_valuation_bound_2 : g ≤ G^[j] (G^[6] g) := (hG.iterate_G_ge_b 6 g).trans (hG.iterate_G_ge_b j _)
  let generator_map_basis_enumeration_generator_decomposition : Fin (G' g) → E.K := fun i => (z ⟨i % G^[j] (G^[6] g), Nat.mod_lt _ floor_log_pos⟩ : E.K)
  have hmem : ∀ k, z k ∈ O := fun k => by
    have : z k ∈ Subalgebra.toSubmodule O := hz ▸ Submodule.subset_span ⟨k, rfl⟩
    exact this
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ k, bounded_dependence_with_constant (G' g) E.y (z k : E.K) := fun k => by
    have h_nested_poly_bounded : M.indep_data.smooth_nonvanishing_theta_structure (G^[j] (G^[6] g)) w := ⟨weighted_monomial_function.1, hw.2.1.trans h_valuation_bound_2, fun l => height_monotone_height_bounds_and_integral_closure
      ((hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 3 h2).trans ((hG.up le_rfl (by norm_num)).trans (hG.iterate_G_ge_b j _)))
      (M.filtration_triple_composition_membership G hA hG l)⟩
    have hq := hQ M.indep_data _ ι w (z k : E.K) h_nested_poly_bounded (weighted_monomial_function.2.2 k) (z k).2
    have hr := (hR E (G (G^[j] (G^[6] g))) ι).1 w (z k : E.K)
      (fun l => height_monotone_height_bounds_and_integral_closure (h_valuation_bound_2.trans (hG.B_lt_C _).le) (hw.2.2 l)) hq
    rw [h_iso] at hr
    exact height_monotone_height_bounds_and_integral_closure h_aux_9 hr
  refine ⟨generator_map_basis_enumeration_generator_decomposition, ⟨hw.1.trans (h_valuation_bound_2.trans iterate_bound_6), (Fintype.card_fin _).le, fun i => log_height_upper_bound_height_bounds_and_monotonicity _⟩, fun i => ⟨(z _).2, ?_⟩, ?_⟩
  · exact M.integral_over_subfield_implies_ambient (M.isIntegral_coe_2 (IsIntegral.of_mem_of_fg O hfg _ (hmem _)))
  · intro x hxw hx
    let xl : gen w := ⟨x, hxw⟩
    have h_x_ne_zero : xl ∈ Subalgebra.toSubmodule O := cubic_diophantine_bound_for_helper_fn xl (M.isIntegral_of_coe (M.integral_over_ambient_implies_subfield hx))
    rw [hz] at h_x_ne_zero
    have x_in_span : x ∈ (Submodule.span (adjoin_range_bounded_integral_presentation M.eval_basis) (Set.range fun k => (z k : E.K)) : Set E.K) := by
      rw [M.span_range_eq_image_of_span z]; exact ⟨xl, h_x_ne_zero, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp x_in_span
    rw [← hc]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hk : (k : ℕ) < G' g := lt_of_lt_of_le k.2 iterate_bound_6
    have hzf : generator_map_basis_enumeration_generator_decomposition ⟨k, hk⟩ = (z k : E.K) := by simp only [generator_map_basis_enumeration_generator_decomposition, Nat.mod_eq_of_lt k.2]
    have aeval_scaling_homogeneous_norm_and_integral_dependence : c k • (z k : E.K) = (Subalgebra.inclusion M.degree_subfield_le (c k)) • generator_map_basis_enumeration_generator_decomposition ⟨k, hk⟩ := by
      rw [hzf]; rfl
    rw [aeval_scaling_homogeneous_norm_and_integral_dependence]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end bounded_height_framework_2.bounded_integral_presentation
