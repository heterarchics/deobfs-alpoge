import Proofs.dim_interpolation_bound
import Proofs.linear_combination_height_finiteness
import Proofs.algebraic_independence_elimination
import Proofs.lie_algebra_dimension_bound

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_ideal_dimension_bounds
open matrix_quadratic_form_bounds Matrix MvPolynomial good_triples_height
open approximation_growth_bounds (growth_param_conditions E definable_set_via_polynomials complex_structure_matrix Le approximate_function le_one_of_le_enum E_geq_R_monotone_lower_bound E_mono_left E_add_cancel)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] theta_series_lie_algebra.co approximation_growth_bounds.E
theorem main_result_homogeneous_polynomial_nonvanishing (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (h_mu_property : ideal_extension_sum) (p1 : linear_recurrence_and_polynomial_bounds.poly_q) (fx : approximation_growth_bounds.symplectic_structure) (bl' : prop_forall_lambda_zero) (up : ultrafilter_limit_structure_probabilistic_independence_bounds_3) (al : valuation_subadditivity_lie_ideal_dimension_bounds)
    (low : lub_bound_property) : degree_growth_transfer := by
  intro g r j M M' e R ω V L omega_matrix_def L' h_proximity dvd_map h_block_diag_support hj a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six eq a7 sV formal_derivative_lift frobenius_lift_degree_bound_result
  classical
  have hM := L'.good.compatible_structure_canonical_family.1
  obtain ⟨⟨𝒯, monomial_to_poly⟩, -⟩ := b.exists_reduction_family_2 g r M _ _ L.good
  obtain ⟨⟨good_pair, h_good_pair⟩, -⟩ := b.exists_reduction_family_2 (g * j) (r * j) M' _ _ (h_proximity j le_rfl).good
  have graded_alg_hom_iterated := b.ps_val_galois g r M' _ _ L'.good
  obtain ⟨π, hπ⟩ := (bl' g r j M').1
  obtain ⟨ι, hι⟩ := (bl' g r j M).2 M' hM dvd_map
  obtain ⟨inv_fun_decode, c₀, I, ind, hf⟩ := ext_galois_basis G monomial_to_poly sV formal_derivative_lift
  choose f f1 f2 l_fixes_vector_c using hf
  choose y₀ f2 using f2
  obtain ⟨h1, h2⟩ := product_preserves_degree_and_nonvanishing (d := e) Finset.univ (f := fun c y => f c fun o => o.elim (y₀ c none) y) fun c _ => ⟨by
    convert (f1 c).sub_2 fun o => o.elim (Sum.inl (y₀ c none)) Sum.inr using 3
    ext o; cases o <;> rfl, fun i => y₀ c (some i), by convert f2 c using 2; ext o; cases o <;> rfl⟩
  obtain ⟨T₀, t₀⟩ := sV.2.1
  have sub := theta_series_lie_algebra.siegel_parabolic_covering.v_subset_x sV.1
  have ex : ∃ n, ∃ 𝔩 τ, compatible_tau_lie 𝔩 τ ∧ V ⊆ jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (shifted_set 𝔩 τ) ∧ product_height 𝔩 τ = n := by
    obtain ⟨𝔭, -, hp⟩ := (l.orbit_stabilizer_axioms_2 g r).2.1
    exact ⟨_, 𝔭, T₀, (hp _ (sub t₀)).1.top_divides_y0 l, fun y hy => element_in_closure _ ((hp _ (sub t₀)).2.1.ge (sub hy)), rfl⟩
  obtain ⟨𝔩, τ₀, n1, shift_two, degree_triple⟩ := Nat.find_spec ex
  obtain ⟨s, hs⟩ := ((G.f.valuation_bounds_3 _ _ _ _).1 V sV.1).1
  obtain ⟨_, _, K, -, matrix_left_inverse, unit_shift_lemma, -, -, bounded_isotropic_set_cardinality⟩ := alg_closed_countable_extension s
  obtain ⟨A1, A2, coeff_map_ideal_image, prime_coprime_property, etale_subring_valuation⟩ := bound_chain_for h_block_diag_support (μ := filter_mul_step (Fintype.card (coefficient_sum_type g r M)) e) (by omega) a1 (inv_fun_decode.trans a_le_t_minus_invR_times_J_with_Q) ackermann_bound_by_A a2 a3
  obtain ⟨nat_matrix_to_int, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := frobenius_lift_degree_bound_result (filter_mul_step (Fintype.card (coefficient_sum_type g r M)) e + j * good_dim M V) (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans A2)
  have h_theta_bound_3 := h_block_diag_support.mono a7
  have u : ∀ {x} (i : ℕ), x ≤ R → x ≤ E i ω := fun i h => (h.trans a7).trans (E_geq_R_monotone_lower_bound i ω)
  have germ_valuation_axioms := exponential_growth_bounds_4 (h_theta_bound_3.E 1) (u 1 a_le_t_minus_invR_times_J_with_Q)
  have etale_lifting := exponential_growth_bounds_4 (h_theta_bound_3.E 1) (u 1 iterate_ack_four_le_ack_six)
  obtain ⟨C1, main_rank_bound, ring_hom_commutes⟩ := indexed_case ((h_theta_bound_3.E 1).E 1) ((u 1 a1).trans (E_geq_R_monotone_lower_bound 1 _)) ((u 1 (inv_fun_decode.trans a_le_t_minus_invR_times_J_with_Q)).trans (E_geq_R_monotone_lower_bound 1 _))
    ((u 1 ackermann_bound_by_A).trans (E_geq_R_monotone_lower_bound 1 _))
  have psi_alpha : E 1 R ≤ E 1 (E 1 (E 1 ω)) := approximation_growth_bounds.E_monotone 1 ((u 1 le_rfl).trans (E_geq_R_monotone_lower_bound 1 _))
  have base_exp_two_b_pow_b := good_triples_height.A.monotonicity_of_fiber_count_bounds (good_triples_height.A.from_degree_bound fx monomial_to_poly sV (ω := ω + 2) (by omega) (good_triples_height.A.parametric_algebraic_dependence.mono formal_derivative_lift (by omega)))
    (exponential_growth_bounds_4 h_theta_bound_3 (a_le_t_minus_invR_times_J_with_Q.trans a7)).1
  choose! Φ eval_alg_hom alg_hom_def using fun W (h : W ∈ integer_matrix_one.toFinset.filter fun W => relation_monotone_zero_level M' W + good_dim M' W < (j * product_height 𝔩 τ₀ : ℕ)) =>
    have o := integer_matrix_one.mem_toFinset.1 (Finset.mem_filter.1 h).1
    elim h_mu_property G.f.nullstellensatz_field p1 (((h_theta_bound_3.E 1).E 1).E 1) hM graded_alg_hom_iterated (eq.mono ((E_geq_R_monotone_lower_bound 1 R).trans psi_alpha)) (A1.trans psi_alpha) hπ hι (c₀ := c₀) (I := I) base_exp_two_b_pow_b
      (good_triples_height.A.monotonicity_of_fiber_count_bounds (good_triples_height.A.from_degree_bound fx h_good_pair o.1 (ω := ω + 2) (by omega) (good_triples_height.A.parametric_algebraic_dependence.mono (power_p_minus_one_in_closure W o) (by omega)))
        (exponential_growth_bounds_4 h_theta_bound_3 (iterate_ack_four_le_ack_six.trans a7)).1) germ_valuation_axioms.2.1 germ_valuation_axioms.2.2 etale_lifting.2.2 C1 main_rank_bound ring_hom_commutes K fun p hp hW hi => by
      have x1 := low g r j M M' V K c₀ I _ p L omega_matrix_def L' h_proximity dvd_map sV unit_shift_lemma matrix_left_inverse (uniform_eqicontinuity_widen_family (Subfield.closure_le.2 bounded_isotropic_set_cardinality) hs)
        (fun coset_elem τ x y => degree_triple.le.trans (Nat.find_min' ex ⟨coset_elem, τ, x, y, rfl⟩)) hp hi
      have c0_prime_bound := sd_bounded_by_dim G l (h_proximity j le_rfl) (theta_series_lie_algebra.siegel_parabolic_covering.v_subset_x o.1.1) hW
      have n0_times_c0_cubed_bound := (Finset.mem_filter.1 h).2
      omega
  obtain ⟨combined_map_normalized_theta_component, psi_natAdd_succ_eq⟩ := product_preserves_degree_and_nonvanishing _ eval_alg_hom
  have D1 := bound_on_exponential_expression ((((h_theta_bound_3.E 1).E 1).E 1).E 2) (E_geq_R_monotone_lower_bound 2 _) (c := (integer_matrix_one.toFinset.filter
      fun W => relation_monotone_zero_level M' W + good_dim M' W < (j * product_height 𝔩 τ₀ : ℕ)).card) (by
      rw [E_add_cancel, E_add_cancel, E_add_cancel]
      exact (((Finset.card_filter_le _ _).trans (Set.ncard_eq_toFinset_card _ integer_matrix_one).ge).trans total_scale).trans (E_geq_R_monotone_lower_bound _ _))
    (n := Fintype.card (coefficient_sum_type g r M)) (by rw [E_add_cancel, E_add_cancel, E_add_cancel]; exact u _ a_le_t_minus_invR_times_J_with_Q) (e := e) (by rw [E_add_cancel, E_add_cancel, E_add_cancel]; exact u _ a2)
  rw [show E 1 (E 2 (E 1 (E 1 (E 1 ω)))) = E 6 ω by rw [E_add_cancel, E_add_cancel, E_add_cancel, E_add_cancel]] at D1
  generalize Finset.card _ * (_ * E 2 _) = D at combined_map_normalized_theta_component D1
  by_contra hn
  obtain ⟨p, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := error_bound_for_injective_evaluation G l k b bl' al L L' h_proximity hι n1 shift_two K (y := fun T i => F.proportional_entries_from (co M) c₀ T (I i))
    (ok := fun T => co M T c₀ ≠ 0 ∧ ∏ c, f c (fun o => o.elim (y₀ c none) fun i => F.proportional_entries_from (co M) c₀ T (I i)) ≠ 0)
    (fun φ one_le_y_x y2 => by
      obtain ⟨h_zero_set_cover, def_delta_weighted_term⟩ := product_preserves_degree_and_nonvanishing (d := Fintype.card (coefficient_sum_type g r M) * e + D) Finset.univ
        (f := fun c : Bool => cond c (fun y => ∏ c, f c fun o => o.elim (y₀ c none) y) φ) fun c _ => by
          cases c
          exacts [⟨one_le_y_x.mono (Nat.le_add_left _ _), y2⟩, ⟨h1.mono (Nat.le_add_right _ _), h2⟩]
      simp only [Fintype.prod_bool, cond_true, cond_false, Finset.card_univ, Fintype.card_bool] at h_zero_set_cover def_delta_weighted_term
      obtain ⟨Θ, t1, t2⟩ := (h_zero_set_cover.sub_2 fun i => Sum.inr (I i)).hom c₀
      obtain ⟨T, h_self_of_nhds_2, h_pred, h_growth_bound_9⟩ := ind _ _ h_zero_set_cover def_delta_weighted_term
      by_contra hc
      refine hn ⟨Θ, ⟨⟨_, D1, t1⟩, fun _ => trivial⟩, ⟨T, h_self_of_nhds_2, fun z => h_growth_bound_9 ((t2 _).1 z h_pred)⟩, fun W w_of_EE_identity w_of_WEx_identity W_cubed_zero T' W_Ex_zero_if_EE_eigen =>
        by_contra fun z => hc ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, Θ, _, t1, ⟨T', W_Ex_zero_if_EE_eigen, z⟩, fun T z => ?_⟩⟩
      obtain ⟨q_bracket_bound, pm_identity⟩ := Classical.not_imp.1 ((t2 _).not.1 z)
      exact ⟨⟨q_bracket_bound, left_ne_zero_of_mul pm_identity⟩, right_ne_zero_of_mul pm_identity⟩) j le_rfl _ combined_map_normalized_theta_component psi_natAdd_succ_eq
  have lifting_with_ring_hom := theta_proportionality h_mu_property G.f.nullstellensatz_field p1 (h_block_diag_support.E 1) hM graded_alg_hom_iterated (eq.mono (E_geq_R_monotone_lower_bound 1 R)) A1 hπ hι (al.1 g r M M' L L' dvd_map) f1 (fun c => y₀ c none)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ inv_fun_decode))) _) A2 coeff_map_ideal_image prime_coprime_property etale_subring_valuation
    fun i => ⟨sub (x1 i).1, (x1 i).2.2.1, fun c => ⟨l_fixes_vector_c c _ (x1 i).1 (x1 i).2.2.1,
      Finset.prod_ne_zero_iff.1 (x1 i).2.2.2 c (Finset.mem_univ c)⟩⟩
  rw [E_add_cancel] at lifting_with_ring_hom
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := gen_set_at_j G k b (h_proximity j le_rfl) K nat_matrix_to_int lifting_with_ring_hom
  have W_Ex_zero_if_EE_eigen := up g r j 𝔩 τ₀ p n1 fun i => (x1 i).2.1
  have h_val_eq_max : W ∈ integer_matrix_one.toFinset.filter fun W => relation_monotone_zero_level M' W + good_dim M' W < (j * product_height 𝔩 τ₀ : ℕ) :=
    Finset.mem_filter.2 ⟨integer_matrix_one.mem_toFinset.2 w_of_EE_identity, by
      rw [Nat.mul_succ] at n0_times_c0_cubed_bound
      generalize j * good_dim M V = a at *
      generalize j * product_height 𝔩 τ₀ = c at *
      omega⟩
  exact c0_prime_bound (Finset.prod_eq_zero h_val_eq_max (alg_hom_def W h_val_eq_max p (fun i => ⟨(x1 i).1, (x1 i).2.2.1⟩) w_of_WEx_identity))
end theta_series_lie_algebra.lie_ideal_dimension_bounds
