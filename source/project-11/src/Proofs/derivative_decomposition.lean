import Proofs.witt_vector_monomial_evaluation

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial witt_vector_height_assembly.graded_valuation_witt_vectors
  witt_vector_height_assembly.graded_valuation_witt_vectors.witt_vector_truncation witt_vector_height_assembly.graded_valuation_witt_vectors.weight_filtration
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open witt_vector_monomial_evaluation

private theorem sum_squared_bound {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  obtain ⟨⟨hmono, h_growth_axioms⟩, is_match_at⟩ := h
  have hsq : ∀ y, y * y ≤ G y := fun y => by
    have h1 : y * y ≤ (a + y + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (a + y + 2) ^ 2 ≤ (a + y + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num : 2 ≤ 10 ^ 2)
          (Nat.pow_le_pow_left (by omega) 2))
    exact h1.trans (h2.trans (h_growth_axioms y))
  have fiber_product_construction : id ≤ G := fun y => (Nat.le_mul_self y).trans (hsq y)
  have h1 : n * t ≤ G (g + n + t) :=
    (Nat.mul_le_mul (by omega : n ≤ g + n + t) (by omega : t ≤ g + n + t)).trans (hsq _)
  have h2 : N ≤ G (g + n + t) := hN.trans (hmono (by omega))
  have h4 : G (G (g + n + t)) ≤ G^[9] (g + n + t) := by
    rw [show G^[9] (g + n + t) = G^[7] (G^[2] (g + n + t)) by rw [← Function.iterate_add_apply]]
    exact Function.id_le_iterate_of_id_le fiber_product_construction 7 (G^[2] (g + n + t))
  calc n * N * t = (n * t) * N := by ring
    _ ≤ G (g + n + t) * G (g + n + t) := Nat.mul_le_mul h1 h2
    _ ≤ G (G (g + n + t)) := hsq _
    _ ≤ G^[9] (g + n + t) := h4
    _ ≤ G' (g + n + t) := is_match_at _

section Shift
variable {p : ℕ} [Fact p.Prime] {s n t : ℕ} {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]

private theorem eval_sum_quotient_identity (T : witt_vector_family p (Fin s) S) (N : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n) :
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _
        ((fun i => graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t (T i)) + graded_valuation_witt_vectors.witt_vector_truncation.truncated_witt_vector p S
            s n t) N =
      Ideal.Quotient.mk _ (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_family.map C T + teichm_ller_lift p _ S) N) := by
  have e : (fun i => graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t (T i)) + graded_valuation_witt_vectors.witt_vector_truncation.truncated_witt_vector p
      S s n t =
      witt_vector_family.map (Ideal.Quotient.mkₐ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (graded_valuation_witt_vectors.witt_vector_truncation.truncation_ideal_witt_vector_truncation_3 p S s n t) :
        (computable_with_exp_bound S fun _ : Fin s => n) →+* graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t)
            (witt_vector_family.map C T + teichm_ller_lift p _ S) := by
    rw [witt_vector_family.witt_map_add]
    congr 1
  rw [e, ← ev_map_commute, Ideal.Quotient.mkₐ_eq_mk]

private theorem eval_coeff_divided_power_identity (T : witt_vector_family p (Fin s) S) (N : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n)
    (J : grid_index_type fun _ : Fin s => n) :
    (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_family.map C T + teichm_ller_lift p _ S) N).coeff J = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ T (D p _ J N) := by
  classical
  rw [truncated_binomial_matrix (witt_vector_family.map C T) (teichm_ller_lift p _ S) N (s := insert J (frobenius_composition p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
  · rw [graded_valuation_witt_vectors.witt_vector_truncation.eval_of_map_eq_algebra_map, map_monomial, map_one, graded_valuation_witt_vectors.witt_vector_truncation.ev_map_C_commute,
      coeff_C_mul, coeff_monomial]
    simp
  · intro I _ hI
    rw [graded_valuation_witt_vectors.witt_vector_truncation.eval_of_map_eq_algebra_map, map_monomial, map_one, graded_valuation_witt_vectors.witt_vector_truncation.ev_map_C_commute,
        coeff_C_mul, coeff_monomial]
    simp [hI]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
end Shift

theorem derivative_decomposition_main_theorem : main_theorem_statement_witt_vector_approximation_2 := by
  intro clear a G G' reduce_polynomial_identity_to_S witt_lift_plus_teichmuller γ Φ _ _ s 𝓜 I n t g hvalid hn
  obtain ⟨germ_weighted_count, hcomp, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := hvalid
  obtain ⟨N, three_n_le_gn, hN⟩ := witt_lift_plus_teichmuller γ Φ Unit s 𝓜 I g germ_weighted_count hcomp homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  refine ⟨n * N * t, sum_squared_bound reduce_polynomial_identity_to_S three_n_le_gn, fun p _ c hc => ?_⟩
  obtain ⟨ρ, hρ, h_ih_result⟩ := hN p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (t + 1) c hn hc
  have h_one_le_rho : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((N : ℝ) * field_extension_degree p 1 J) :=
    fun f j hj J => (hρ f j hj).2 J
  have h_witt_vector_prop_2 : ∀ (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (T : witt_vector_family p (Fin s) S)
      (Θ : WittVector p S)
      (v : witt_vector_family p Φ S), jacobi_tree_truncation 𝓜 p c T Θ v → ∃ (tiling_type : WittVector p (graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S
          s n t))
        (v' : witt_vector_family p Φ (graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t)),
        jacobi_tree_truncation 𝓜 p c
            ((fun i => graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t (T i)) + graded_valuation_witt_vectors.witt_vector_truncation.truncated_witt_vector
                p S s n t) tiling_type v' ∧
        ∀ g, number_field_height_closure.witt_vector_prefix_eq n (v' g) (graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g) *
          graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_exponential_map ρ
              (fun g => graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t (v g))
                  (graded_valuation_witt_vectors.witt_vector_truncation.truncated_witt_vector p S s n t) g) := by
    intro S _ _ T Θ v existence_special_eigenvector
    have hc' : ∀ g, graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c
        g)) =
        WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t)) (c g) :=
            fun g => by
      ext j
      simp only [graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt, WittVector.map_coeff]
      exact (IsScalarTower.algebraMap_apply (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S (graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t)
          _).symm
    have frame_height_bound := graded_valuation_witt_vectors.witt_vector_truncation.ring_hom_preserves_solution 𝓜 (graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t) existence_special_eigenvector
    simp only [hc'] at frame_height_bound
    have pullback_submodule_prop : ∀ J' : grid_index_type fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ field_extension_degree p 1 J' →
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (graded_valuation_witt_vectors.witt_vector_truncation.truncated_witt_vector p S s n t) (monomial J' 1) = 0 :=
            fun J' hJ' => by
      rw [graded_valuation_witt_vectors.witt_vector_truncation.eval_of_eq_quotient_mk, map_monomial, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
    exact h_ih_result (graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t)
        (fun i => graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t (T i))
      (graded_valuation_witt_vectors.witt_vector_truncation.truncated_witt_vector p S s n t) (graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t Θ)
          (fun f => graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t (v f)) frame_height_bound pullback_submodule_prop
  refine ⟨fun J P => witt_coefficient_extraction_witt_vector_monomial_evaluation p s n ρ J P, fun J left_kernel_of_one_minus_eps => ⟨fun k P hP => ?_, ?_, ?_⟩⟩
  · have h := coefficient_degree_norm_bound hn h_one_le_rho J left_kernel_of_one_minus_eps hP
    refine mem_closed_sublevel_iff.2 fun b hb => ((mem_closed_sublevel_iff.1 h) b hb).trans ?_
    have hle : N * t ≤ n * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hn
    push_cast
    have hle' : ((N * t : ℕ) : ℝ) ≤ ((n * N * t : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · intro η ψ ζ _ _ 𝒞 b E k P hP f
    obtain ⟨R, hR, h_mem_span⟩ := hP f
    have hY := witt_composed_evaluation_bound (s := s) hn h_one_le_rho 𝒞 𝓜.inv b E f hR
    have hH : ∀ a, ((witt_composed_evaluation p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((N * t : ℕ) : ℝ) ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) <
                                                              graded_valuation_witt_vectors.weight_filtration.weight_of_element p a →
          ((witt_composed_evaluation p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a = 0) :=
      fun a => ⟨mem_closed_sublevel_iff.2 fun b hb => ((mem_closed_sublevel_iff.1 (hY J a).1) b hb).trans (by
        push_cast
        exact mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (Nat.cast_nonneg N)), (hY J a).2⟩
    obtain ⟨R', h_witt_eval, h_lift_2⟩ := witt_vector_polynomial_evaluation_identity clear hn 𝒞 𝓜.inv f (N * t) k _ hH
    refine ⟨R', by rwa [← Nat.mul_assoc] at h_witt_eval, ?_⟩
    intro S _ _ T Θ v u existence_special_eigenvector
    obtain ⟨tiling_type, v', h_witt_cond, hv'⟩ := h_witt_vector_prop_2 S T Θ v existence_special_eigenvector
    have group_convolution_form := h_mem_span (graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t) _ tiling_type v'
      (fun j => Units.map (graded_valuation_witt_vectors.witt_vector_truncation.witt_vector_algebra_map_kappa_filtration_witt p S s n t :
          WittVector p S →* WittVector p (graded_valuation_witt_vectors.witt_vector_truncation.truncated_mv_polynomial_ring p S s n t)) (u j)) h_witt_cond
    rw [witt_evaluation_compatibility v hv', witt_main_composition_identity hn 𝒞 𝓜.inv b E v u hv' f R, witt_quotient_hom_map_eq,
      witt_quotient_hom_map_eq, ← graded_valuation_witt_vectors.witt_vector_truncation.quotient_mk_C_eq_algebra_map_witt_vector_truncation_2, ← map_mul] at group_convolution_form
    have hcoeff := graded_valuation_witt_vectors.witt_vector_truncation.coeff_agreement_under_quotient group_convolution_form left_kernel_of_one_minus_eps
    rw [coeff_map, coeff_C_mul, coeff_map, RingHom.coe_coe, RingHom.coe_coe,
        witt_hom_self_eval_eq] at hcoeff
    have hh := (germ_weighted_count (WittVector p S) _ T Θ v (graded_valuation_witt_vectors.witt_vector_truncation.ring_hom_preserves_ideal_vanishing _ hc) existence_special_eigenvector.1 existence_special_eigenvector.2.1
        existence_special_eigenvector.2.2).2.1 f.2
    have hinv : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
    have house_pow_le_pow_house : (v f.2 ^ (n * N * t)).coeff 0 = (v f.2).coeff 0 ^ (n * N * t) := by
      simp only [← WittVector.constantCoeff_apply, map_pow]
    have hab : ((v f.2).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
        ((v (𝓜.inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
      rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow,
          hinv, one_pow]
    change ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v (aeval_two_to_one p Φ n _) = _
    rw [hcoeff, scaled_left_sum, h_lift_2 S v u, c_degree_add_rule, WittVector.mul_coeff_zero, house_pow_le_pow_house]
    linear_combination (-((𝒞.eval_powered_monomial_monomial_evaluation_computations b E v u f).coeff 0 ^ p ^ (n - 1) *
      witt_alg_hom_lift n v (𝒞.extended_monomial_eval 𝓜.inv v u f)
          ((witt_composed_evaluation p s n 𝒞 𝓜.inv b E ρ f R).coeff J))) * hab
  · intro ceiling_of_N P P' H_product_rule S _ _ T Θ v existence_special_eigenvector
    obtain ⟨tiling_type, v', h_witt_cond, hv'⟩ := h_witt_vector_prop_2 S T Θ v existence_special_eigenvector
    have h := H_product_rule _ _ tiling_type v' h_witt_cond
    rw [witt_evaluation_compatibility v hv', witt_evaluation_compatibility v hv', ← map_mul, eval_sum_quotient_identity, witt_quotient_hom_map_eq] at h
    have hcoeff := graded_valuation_witt_vectors.witt_vector_truncation.coeff_agreement_under_quotient h left_kernel_of_one_minus_eps
    rw [eval_coeff_divided_power_identity, coeff_map, coeff_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHom.coe_coe, witt_hom_self_eval_eq, witt_hom_self_eval_eq]
    rfl

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
