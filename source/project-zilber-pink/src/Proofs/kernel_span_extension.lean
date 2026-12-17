import Proofs.growth_function_iteration
import Proofs.polarization_bracket_embedding

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.kernel_span_extension
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.LT.A Matrix fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
variable {F G : Sc} {R : ℕ} {σ τ ι : Type} [Fintype σ] {M : ι → Matrix τ σ ℂ} {x : σ → ℂ}
theorem equiv_extension_pointwise_iff (lin : bounded_coefficient_growth F) (b : growth_param_conditions R) (c : Fintype.card σ ≤ R) (m : ∀ a, theta_function_properties_trace_identities_and_valuation_bounds R (M a)) (e : ∀ a, M a *ᵥ x = 0) :
    x ∈ Submodule.span ℂ {y | (∀ a, M a *ᵥ y = 0) ∧ vector_weight_support (F R) y} := by
  refine Submodule.span_mono ?_ (((lin R σ (ι × τ) (of fun p => M p.1 p.2) 0 ⊤ b c
    (fun p => m p.1 p.2) fun _ => zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound b)).1 fun _ => ⟨trivial, fun _ => trivial⟩).1 x (funext fun p => congrFun (e p.1) p.2))
  exact fun _ h => ⟨fun a => funext fun i => congrFun h.1 (a, i), h.2.1⟩
theorem relation_B_unique (lin : bounded_coefficient_growth F) (b : growth_param_conditions R) (c : Fintype.card σ ≤ R) (m : ∀ a, theta_function_properties_trace_identities_and_valuation_bounds R (M a)) (v : ∀ a, vector_weight_support R (M a *ᵥ x))
    (u : ∀ y, (∀ a, M a *ᵥ y = 0) → y = 0) : vector_weight_support (F R) x := by
  obtain ⟨y, e, s, -⟩ := ((lin R σ (ι × τ) (of fun p => M p.1 p.2) (fun p => (M p.1 *ᵥ x) p.2) ⊤ b c
    (fun p => m p.1 p.2) fun p => v p.1 p.2).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 x rfl
  rwa [sub_eq_zero.1 (u (x - y) fun a => (mulVec_sub _ _ _).trans (sub_eq_zero.2 (funext fun i => (congrFun e (a, i)).symm)))]
theorem ext (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (h : separable_property F G) (lin : bounded_coefficient_growth F) (bas : frame_rank_factorization F) (normal_basis_exists : sc_algebraic_structure_property F) : algebra_extension_step G := fun D E' r A P R s _ sp E cm le sf => by
  obtain ⟨s, witt_trunc_lift⟩ := property_iff.1 s
  have g := h.1
  have b := iterate_preserves_bound g s.1
  have u : ∀ k, R ≤ F^[k] R := fun k => up g R 0 k
  have c : ∀ k, Fintype.card (Fin D.n) ≤ F^[k] R := fun k => (Fintype.card_fin _).trans_le (s.2.1.trans (u k))
  have t : principal_element_conditions D.L E A P.e P.f P.c := { three_way_shifted_sum P with spectral_sum_mul_e := fun i k => le ((three_way_shifted_sum P).spectral_sum_mul_e i k), auxiliary_complex_matrix_G_result := fun i k => le ((three_way_shifted_sum P).auxiliary_complex_matrix_G_result i k) }
  obtain ⟨π, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := existence_of_commuting_projection D.mem P t cm
  obtain ⟨θ, h_lift_indep, ⟨Q, q0, q_bracket_bound, q⟩, theta_nonvanishing_teichmuller_lift_congruence, lift_component, h_alg_indep_2, T, -, T1, iterated_tower_bounds⟩ := ((normal_basis_exists R E s.1 sf).2.2.2.2 cm).2.2
  obtain ⟨a, a'⟩ := projection_existence D.mem p1 p2 two_pow_le_ack_three
  have eval_shifted : ∀ i, vector_weight_support R (Sum.elim P.e P.f i) ∧ π (Sum.elim P.e P.f i) = Sum.elim P.e P.f i :=
    Sum.forall.2 ⟨fun i => ⟨(sp.2 i).1, p2 _ (e_i_in_minimal_lie_sub i)⟩, fun i => ⟨(sp.2 i).2, p2 _ (f_i_in_minimal_lie_sub i)⟩⟩
  have log_house_bound_11 : ∀ x, vector_weight_support R x → vector_weight_support (F^[5] R) (π x) := fun x v =>
    relation_B_unique (F := F) (M := fun v : {v // vector_weight_support (F^[2] R) v ∧ vector_weight_support (F^[2] R) (π v)} => ad D.L ℂ v.1) lin (b 4) (c 4)
      (fun w => (adjoint_mult_preserves_integrality g (s.mono (u 2)) w.2.1).mono (up g R 3 4))
      (fun w => (congrArg (vector_weight_support _) (a w.1 x)).mpr (adjoint_vec_mult_double_integrality (F := F) g (s.mono (u 2)) w.2.2 (v.mono (u 2)))) fun y k => bilinear_form_injectivity D.mem fun z => by
        have y0_in_domain_X : π y = 0 := (a' y).1 fun i => k ⟨_, (eval_shifted i).1.mono (u 2), (eval_shifted i).2.symm ▸ (eval_shifted i).1.mono (u 2)⟩
        have w_of_EE_identity : z - π z ∈ Submodule.span ℂ {y | (∀ i, ad D.L ℂ (Sum.elim P.e P.f i) *ᵥ y = 0) ∧ vector_weight_support (F^[2] R) y} :=
          equiv_extension_pointwise_iff (F := F) lin (b 1) (c 1) (fun i => adjoint_mult_preserves_integrality (F := F) g s (eval_shifted i).1) ((a' _).2 (by rw [map_sub, p2 _ (p1 z), sub_self]))
        have w_of_WEx_identity : B D.L y (z - π z) = 0 := (Submodule.span_le (p := LinearMap.ker (B D.L y))).2 (fun w m => (b_antisymmetric _ _).trans (neg_eq_zero.2
          (k ⟨w, m.2, by rw [(a' w).1 m.1]; exact fun _ => zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound (b 2))⟩))) w_of_EE_identity
        rwa [map_sub, a, y0_in_domain_X, map_zero, LinearMap.zero_apply, sub_zero] at w_of_WEx_identity
  obtain ⟨n, h_cubic_analytic_bound, β, sβ⟩ := bas _ _ (LT.A.TransferData π θ (F R)) (b 7) (c 7) (by
    rintro _ ⟨k, l, j, rfl⟩ i
    refine height_mul_basis_existence_decomposition (F := F) g (b 6) ?_ (denominator_monotone (log_house_bound_11 _ (sup_norm_single_one s.1 j) i) (up g R 5 6))
    have := height_finset_prod_basis_existence_decomposition (s := Finset.range k) (f := fun _ => θ) g (b 1) ((Finset.card_range k).trans_le l) fun _ _ => ⟨Q, q0, q_bracket_bound, q⟩
    rw [Finset.prod_const, Finset.card_range] at this
    exact denominator_monotone this (up g R 2 6))
  obtain ⟨L, φ, Θ, ι, ⟨e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, bounded_height_and_index_main_implication⟩, em, pt, snoc_extend, P', f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := descent_of_polarization_via_galois a2 D.mem P cm t p1 p2 two_pow_le_ack_three pow_four_le_two_pow ad_H_is_diagonalizable h_lift_indep theta_nonvanishing_teichmuller_lift_congruence lift_component h_alg_indep_2 T1 iterated_tower_bounds
    ((Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd theta_nonvanishing_teichmuller_lift_congruence q.2) q0).trans q_bracket_bound) β
  have h_cost_structure : theta_function_properties_trace_identities_and_valuation_bounds (F^[8] R) Θ := fun i j => e1 i j ▸ sβ j i
  have submatrix_2 : ∀ v, (∀ ρ, vector_weight_support (F^[10] R) (Θ *ᵥ S ρ v)) → vector_weight_support (F^[11] R) v := fun v k =>
    relation_B_unique (F := F) (M := fun ρ : fixed_weight_structure => Θ.map ρ.symm) lin (b 10) ((Fintype.card_fin _).trans_le (h_cubic_analytic_bound.trans (up g R 8 10)))
      (fun ρ => (h_cost_structure.map ρ.symm.toRingHom).mono (up g R 8 10))
      (fun ρ i => by rw [← s_symm_inverse_right ρ v, ← s_matrix_compat]; exact algebraic_element_preserved_forward ρ.symm.toRingHom (k ρ i))
      fun y k => e2 y fun ρ => by_contra fun d => s_nonzero_preservation (σ := ρ.symm) d (by rw [s_matrix_compat, s_symm_inverse_right, k])
  have s1 : ∀ {k} (ρ : fixed_weight_structure) (j : Fin k), S ρ (Pi.single j 1) = Pi.single j 1 := fun ρ j => fixes_standard_basis_polarization_weight_structure_2 j ▸ sigma_fixes_embedded_integer_vector ρ _
  have gamma_in_level3_implies := (Int.castRingHom ℂ).injective_int
  have h_cont_diff_eventually : theta_function_properties_trace_identities_and_valuation_bounds (F^[11] R) φ := fun i j => height_of_map_injective (Int.castRingHom ℂ) gamma_in_level3_implies (by
    have := submatrix_2 (complex_exponential_at_rational φ *ᵥ Pi.single j 1) (fun ρ => by rw [eventually_property_c_at_top, s1]; exact (log_house_bound_11 _ (sup_norm_single_one s.1 j)).mono (up g R 5 10)) i
    rwa [mulVec_single_one] at this)
  have sι : ∀ x, vector_weight_support R x → vector_weight_support (G R) (ι x) := fun x v => (submatrix_2 _ fun ρ => by
    rw [bounded_height_and_index_main_implication]
    split_ifs
    exacts [(log_house_bound_11 _ fun i => algebraic_element_preserved_forward ρ.toRingHom (v i)).mono (up g R 5 10), fun _ => zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound (b 10))]).mono (h.iterate_le_g_r R 11)
  have sc : ∀ i k j, vanishing_ideal_cone_geometry (F^[11] R) (L.c i k j : ℂ) := fun i k j => by
    have := submatrix_2 (B L (Pi.single i 1) (Pi.single j 1)) (fun ρ => by
      rw [g_inverse_lipschitz, s1, s1, mulVec_single_one, mulVec_single_one]
      exact adjoint_vec_mult_double_integrality (F := F) g (s.mono (u 8)) (h_cost_structure · i) (h_cost_structure · j)) k
    simpa [b_eq_ad_mul_vec, ad, Pi.single_apply] using this
  refine ⟨⟨n, L, _, pt⟩, φ, property_iff.2 ⟨bounded_by_s_class.mono (h.iterate_le_g_r R 11) ⟨b 11, h_cubic_analytic_bound.trans (up g R 8 11), fun i k j => height_int_abs_bound (height_of_map_injective (Int.castRingHom ℂ) gamma_in_level3_implies (sc i k j))⟩,
    (matrix_vec_mult_preserves_integer_entries g (b 11) (c 11) (h_cont_diff_eventually.map (Int.castRingHom ℝ)) (witt_trunc_lift.mono (u 11))).mono (h.iterate_le_g_r R 12)⟩, h_cont_diff_eventually.mono (h.iterate_le_g_r R 11), em, rfl,
    snoc_extend.trans (Submodule.span_mono ?_), P', f1, f2, sf.mono (h.iterate_le_g_r R 0), fun i => ?_⟩
  · exact fun _ ⟨ω, x, p, q⟩ => ⟨ω, p, x, q⟩
  rw [l_fixes_vector_c, bracket_mul_vec_commute_phi]
  exact (sp.2 i).imp (sι _) (sι _)
end fast_growing_bounds_algebraic.basis_existence_decomposition.kernel_span_extension
