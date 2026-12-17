import Proofs.polynomial_growth_bound_2
import Proofs.poly_evaluation_bound
import Proofs.schur_covering_lemma
import Proofs.weighted_homogeneous_evaluation
import Proofs.principal_span_submodule
import Proofs.homogeneous_poly_dehomogenization
import Proofs.derivations_transcendence

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.W
theorem eval_at_nat_bound (e : ℕ) : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : polynomial_norm_bound_patching_and_fixed_points => h e) (e * log12_plus_one) := fun p S C => multivariate_polynomial_bound_patching_and_fixed_points e p S C p.totalDegree le_rfl
theorem exists_small_coefficient_bound {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {e : ℕ} (_ : e ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c : ℝ, |c| ≤ fast_growing_bounds_algebraic.A 1 normalized_valuation_ratio_diophantine_approximation_and_valuation ∧ fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : polynomial_norm_bound_patching_and_fixed_points => h e) c := ⟨_, by
  have : 0 ≤ log12_plus_one ∧ log12_plus_one ≤ (12 : ℕ) := by
    rw [log12_plus_one]; exact ⟨by positivity, by push_cast; linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num)]⟩
  rw [abs_of_nonneg (mul_nonneg e.cast_nonneg this.1)]
  exact (mul_le_mul_of_nonneg_left this.2 e.cast_nonneg).trans (by rw [← Nat.cast_mul]; exact Nat.cast_le.2 (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)), eval_at_nat_bound e⟩
end almost_complex_lattice_automorphic.W
namespace almost_complex_lattice_automorphic.W
open Metric Complex
theorem base_case_bound_1280_witness : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : derivative_ratio_bound_patching_and_fixed_points_3 => h) 1280 := by
  intro g r n hr hg kernel_nonzero last_component_5
  obtain ⟨h, hh, hgh⟩ := nonvanishing_log_derivative_exists g r hg kernel_nonzero
  have h_val_nonneg : ∀ z ∈ ball (0:ℂ) r, HasDerivAt h (deriv h z) z :=
    fun z hz => (hh z hz).differentiableAt.hasDerivAt
  have hd : DifferentiableOn ℂ h (ball 0 r) :=
    fun z hz => (hh z hz).differentiableAt.differentiableWithinAt
  have h0 : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  rw [← (hh 0 h0).deriv]
  by_cases hz : deriv h 0 = 0
  · rw [hz, norm_zero, mul_zero]; positivity
  obtain ⟨z₁, t, ht, hsub, hA, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := deriv_nonvanishing_local_bound h r hr hd hz
  have hpos : 0 < r / 2 * ‖deriv h 0‖ := mul_pos (by linarith) (norm_pos_iff.mpr hz)
  have h_num_ne_zero : 0 < ‖deriv h z₁‖ := by
    by_contra hc; push_neg at hc
    have : 2 * t * ‖deriv h z₁‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  have coordinate_satisfies_H : z₁ ∈ ball z₁ t := mem_ball_self ht
  have opaque_X_property_from_group_data : ∀ u ∈ ball (0:ℂ) t, z₁ + u ∈ ball z₁ t := fun u hu => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hu
  have h_diff_on_ball_4 : ∀ u ∈ ball (0:ℂ) t, HasDerivAt (fun u => h (z₁ + u) - h z₁) (deriv h (z₁ + u)) u :=
    fun u hu => ((h_val_nonneg _ (hsub (opaque_X_property_from_group_data u hu))).comp_const_add z₁ u).sub_const _
  have hdisc := schur_covering_lemma (fun u => h (z₁ + u) - h z₁) t ‖deriv h z₁‖ ht h_num_ne_zero
    (fun u hu => (h_diff_on_ball_4 u hu).differentiableAt.differentiableWithinAt) (by simp)
    (by rw [(h_diff_on_ball_4 0 (mem_ball_self ht)).deriv, add_zero])
    (fun u hu => by
      have alg_hom_result := (convex_ball z₁ t).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => hd.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) homogeneous_poly_eval_bound_galois_valuation_analytic_structure coordinate_satisfies_H (opaque_X_property_from_group_data u hu)
      rw [add_sub_cancel_left] at alg_hom_result
      calc ‖h (z₁ + u) - h z₁‖ ≤ 2 * ‖deriv h z₁‖ * ‖u‖ := alg_hom_result
        _ ≤ 2 * ‖deriv h z₁‖ * t :=
          mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hu).le (by linarith))
  have h_zero_locus_prop : ball (h z₁) (‖deriv h z₁‖ * t / 40) ⊆ h '' ball 0 r := by
    intro w hw
    obtain ⟨u, hu, hwu⟩ := hdisc (show w - h z₁ ∈ ball (0:ℂ) (‖deriv h z₁‖ * t / 40) by
      rw [mem_ball_zero_iff]; rwa [mem_ball, dist_eq_norm] at hw)
    have h_u_prime_prop : h (z₁ + u) - h z₁ = w - h z₁ := hwu
    exact ⟨z₁ + u, hsub (opaque_X_property_from_group_data u hu), by linear_combination h_u_prime_prop⟩
  have hc := fiber_card_bound_image_radius g h r _ n (h z₁) hgh last_component_5 h_zero_locus_prop
  have hpi := Real.pi_le_four
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith
end almost_complex_lattice_automorphic.W
namespace almost_complex_lattice_automorphic.W.weighted_homogeneous_constructions
open MvPolynomial Matrix
theorem inductive_step_bound_weighted_homogeneous_constructions (e : ℕ) : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : definable_lattice_transfer => h e) (((e + 1) ^ (e + 1) + 3) * (2 * e + 10)) := by
  rintro A κ _ Y a b k Δ B hB h ⟨I, hI⟩ hi
  obtain ⟨M, n, H, m1, n1, n0, h1, h2, h3, h4⟩ := tower_one_lower_bound h I hI hi
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  generalize hδ : (e + 1) * (Δ * (e + 1) ^ e) = δ at m1
  have d0 : n ≤ δ := n1.trans (hδ ▸ Nat.le_mul_of_pos_left _ (by omega))
  have d1 : δ + 1 ≤ (Δ + k + 2) ^ (E + 1) := by
    have : E < (Δ + k + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : (δ + 1) * (k + 2) ≤ (Δ + k + 2) ^ (E + 3) :=
    (Nat.mul_le_mul d1 (by omega : k + 2 ≤ Δ + k + 2)).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have d3 : n * k + n + 1 ≤ (δ + 1) * (k + 2) := by nlinarith [Nat.mul_le_mul_right k d0]
  obtain ⟨d, D4_vec_mul_injective, complex_sum_bounded_by, derivation_six_is_zero, -⟩ := small h hB M n H (Fintype.card κ * (2 * (δ + 1))) (by positivity) (fun j => by
    rw [Real.exp_nat_mul]
    refine le_trans (by exact_mod_cast m1 j) (pow_le_pow_left₀ (a := 2 * ((δ : ℝ) + 1)) (by positivity) ?_ _)
    linarith [Real.add_one_le_exp (2 * ((δ : ℝ) + 1))])
    (le_trans (by omega) (d2.trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))))) n0 h1 h2 h3 h4 _ le_rfl
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have kappa_injective : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have zero_pos_def : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  rw [pow_mul]
  have w_of_EE_identity : (Δ + k + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) :=
    le_self_pow₀ (by linarith) (by omega)
  have w_of_WEx_identity : ∀ x : ℕ, x ≤ (δ + 1) * (k + 2) → (x : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) := fun x hx =>
    le_trans (by exact_mod_cast hx.trans d2) (pow_le_pow_left₀ (a := (Δ + k + 2 : ℝ)) (by positivity) (by linarith) _)
  generalize (Δ + k + Fintype.card κ + B + 2 : ℝ) ^ (E + 3) = W at w_of_EE_identity w_of_WEx_identity ⊢
  obtain ⟨r1, r2⟩ := rational_num_bound W ((n * k + n + 1) ^ (e + 2) : ℕ) (n * k + n : ℕ) n k B (Fintype.card κ * (2 * (δ + 1))) e (by linarith)
    (by positivity) hB (by positivity) (by positivity) (by exact_mod_cast n0) kappa_injective
    (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (w_of_WEx_identity _ d3) _) (w_of_WEx_identity _ (by omega)) (w_of_WEx_identity _ (by omega))
    (by linarith) (by linarith) (by
      rw [sq]
      exact mul_le_mul (by linarith) (by exact_mod_cast w_of_WEx_identity (2 * (δ + 1)) (by nlinarith)) (by positivity) (by linarith))
  exact ⟨d, D4_vec_mul_injective, matrix_determinant_and_nullspace.mono complex_sum_bounded_by r1, dim_monotone_in_subspace derivation_six_is_zero r2⟩
theorem vanishing_transfer_bounded_degree_intermediate {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {e : ℕ} (_ : e ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 5 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : definable_lattice_transfer => h e) c := ⟨_, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, inductive_step_bound_weighted_homogeneous_constructions e⟩
end almost_complex_lattice_automorphic.W.weighted_homogeneous_constructions
namespace almost_complex_lattice_automorphic.W.submodule_span_and_algebraicity
open MvPolynomial Matrix Pointwise
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)
theorem linear_bound_3e_plus_4 (e : ℕ) : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : algebraic_degree_composition_patching_and_fixed_points => h e) (3 * e + 4) := by
  classical
  intro κ t x Q f hx hf
  obtain ⟨l, s, a0, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := cone_module_from_family x (fun i => (theta3_eq_iff_orbit t Q _).1 (hx i)) Finset.univ
  obtain ⟨l', s', index_three, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := approximate_function ((theta3_eq_iff_orbit x Q f).1 hf)
  rw [Finset.card_univ, Fintype.card_fin] at a1 a2 a_le_t_minus_invR_times_J_with_Q
  have h1 : closure_transfer_across_spans l * V x * Submodule.span algebraic_closure_Q_in_C (s : Set ℂ) ≤ (V t ^ Q) ^ e * Submodule.span algebraic_closure_Q_in_C (s : Set ℂ) := by
    rw [← Submodule.le_div_iff_mul_le, closure_transfer_across_spans, V, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, rfl, u, rfl | ⟨i, rfl⟩, rfl⟩ <;> refine span_le_of_mem.1 (Submodule.le_div_iff_mul_le.2 ?_)
    · exact mul_le_mul' (span_le_of_mem.2 (by simpa using a1)) le_rfl
    · exact a_le_t_minus_invR_times_J_with_Q i (Finset.mem_univ _)
  have h2 : ∀ z, closure_transfer_across_spans z * Submodule.span algebraic_closure_Q_in_C (s' : Set ℂ) ≤ V x ^ Q * Submodule.span algebraic_closure_Q_in_C (s' : Set ℂ) →
      closure_transfer_across_spans (l ^ Q * z) * Submodule.span algebraic_closure_Q_in_C ((s * s' : Finset ℂ) : Set ℂ) ≤
        ((V t ^ Q) ^ e) ^ Q * Submodule.span algebraic_closure_Q_in_C ((s * s' : Finset ℂ) : Set ℂ) := fun z hz => by
    rw [Finset.coe_mul, ← Submodule.span_mul_span, principal_span_mul, principal_span_pow, mul_mul_mul_comm, ← mul_assoc (_ ^ Q)]
    refine (mul_le_mul' le_rfl hz).trans ?_
    rw [← mul_assoc, mul_right_comm (closure_transfer_across_spans l ^ Q), ← mul_pow]
    exact mul_le_mul' (ultrafilter_prod h1 Q) le_rfl
  have one_le_I_one : (1 : ℂ) ∈ ((V t ^ Q) ^ e) ^ Q := by
    rw [← pow_mul, ← pow_mul]; simpa using Submodule.pow_mem_pow _ (one_mem_V t) (Q * (e * Q))
  obtain ⟨G, g_at_base, g1, g2, eta2_over_eta3_cubed⟩ := fin one_le_I_one (l ^ Q * l') f (s * s') (mul_ne_zero (pow_ne_zero _ a0) index_three)
    (by simpa using Finset.mul_mem_mul a3 card_le_two_pow_T) (h2 _ (mul_le_mul' (span_le_of_mem.2 bound_iterated) le_rfl)) (by rw [mul_assoc]; exact h2 _ block_matrix_assembly)
  have n1 : (s * s').card ≤ (Q + 2) ^ (e + 1) := Finset.card_mul_le.trans (by
    rw [pow_succ]; exact Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_left (by omega) _)) (by omega))
  have shift_two : e ≤ (Q + 2) ^ e := (Nat.lt_pow_self (by omega)).le
  refine (theta3_eq_iff_orbit t _ f).2 ⟨G, g_at_base, g1.trans (n1.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun m => ?_, eta2_over_eta3_cubed⟩
  have analytic_zeta_polynomial_dependence_result := g2 m
  rw [← pow_mul, ← pow_mul, ← pow_mul] at analytic_zeta_polynomial_dependence_result
  refine nat_poly_bound_growth_bound_predicates (one_mem_V t) ?_ analytic_zeta_polynomial_dependence_result
  calc _ ≤ (Q + 2) * ((Q + 2) ^ e * ((Q + 2) * ((Q + 2) ^ (e + 1) * (Q + 2) ^ (e + 1)))) := by gcongr <;> omega
    _ = _ := by ring
theorem existence_bound_A3 {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {e : ℕ} (_ : e ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 3 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : algebraic_degree_composition_patching_and_fixed_points => h e) c := ⟨_, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, linear_bound_3e_plus_4 e⟩
end almost_complex_lattice_automorphic.W.submodule_span_and_algebraicity
namespace almost_complex_lattice_automorphic.W.homogeneous_polynomial_dehomogenization
open MvPolynomial MeasureTheory countability_and_automorphisms
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)
theorem absolute_value_preservation (aut : matrix_quadratic_form_bounds.F.structural_axioms) (tb : zero_set_measure_bound) (e : ℕ) {c : ℝ} (hc : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : polynomial_norm_bound_patching_and_fixed_points => h e) c) : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : matrix_determinant_diophantine_approximation.schanuel_type_statement => h e) |c| := by
  intro t k B a ht hi hO hM
  have ht' : AlgebraicIndependent algebraic_closure_Q_in_C t := ht.algebraicClosure
  obtain ⟨n, P, hP⟩ := exists_monic_homogeneous_family_for_integrality aut t ht' k a hi
  have := box_theta_transform
  have := countable_mv_polynomial (Fin e) algebraic_closure_Q_in_C
  obtain ⟨m1, -, double_poly_map, -, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := hP 1
  have ev : ∀ (σ : ℂ →+* ℂ) x τ, ((P 1).map (map algebraic_closure_Q_in_C.subtype)).eval₂ (eval₂Hom σ x) τ =
      (P 1).eval₂ (eval₂Hom (σ.comp algebraic_closure_Q_in_C.subtype) x) τ := fun σ x τ => by
    rw [Polynomial.eval₂_map]
    exact congrArg (fun f => (P 1).eval₂ f τ) (RingHom.ext fun p => eval₂_map _ _ _ p)
  refine ⟨(P 1).map (map algebraic_closure_Q_in_C.subtype), m1.map _, fun m => ?_, fun _ _ => (ev (RingHom.id ℂ) _ _).trans (by simpa using ad_J_is_idempotent_cubed),
    fun σ x τ hτ => ?_⟩
  · rw [Polynomial.coeff_map, m1.natDegree_map]
    refine ⟨by simpa using (double_poly_map m).map algebraic_closure_Q_in_C.subtype, fun μ => ?_⟩
    rw [coeff_map]
    by_cases hμ : μ ∈ ((P 1).coeff m).support
    swap
    · rw [notMem_support_iff.1 hμ, map_zero]; exact isIntegral_zero
    refine main_theorem_direct t ht' _ fun O hG => ?_
    have h1 := (IsAlgClosed.splits ((P 1).map (eval₂Hom algebraic_closure_Q_in_C.subtype (Fin.cons 1 t)))).mem_lift_of_roots_mem_range (m1.map _)
      O.subtype fun z hz => by
        obtain ⟨ψ, p1, p2, two_pow_le_ack_three⟩ := galois_division_valuation z ((Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots hz))
        exact ⟨⟨ψ a, hO _ (valuation_subring_comap_invariant hG ψ p1 p2)⟩, (pow_one _).symm.trans two_pow_le_ack_three⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 h1 m
    rw [Polynomial.coeff_map, ← eval2_drop_first_commutes] at hy
    have h2 := (hG (map algebraic_closure_Q_in_C.subtype (eval_option_to_var ((P 1).coeff m))) (fun ν => by rw [coeff_map]; exact (_ : algebraic_closure_Q_in_C).2) 1).1
      (by rw [one_mul, eval_map]; exact (show _ = eval₂ _ _ _ from hy) ▸ y.2) μ.tail
    rwa [one_mul, coeff_map, eval_option_coeff (double_poly_map m) hμ] at h2
  obtain ⟨S, s1, s2⟩ := hM σ
  rw [ev] at hτ
  set σ' := σ.toRingHom.comp algebraic_closure_Q_in_C.subtype with hσ
  have cancellation_mod_three : 2 * volume (S ∪ {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧ ¬Function.Injective (eval₂Hom σ' x)}) ≤ 1 :=
    le_trans (mul_le_mul' le_rfl ((measure_union_le _ _).trans (by rw [null tb σ', add_zero]))) (by simpa using s1)
  refine ultralimit (K := (n + 1) * n) (by positivity) fun N => ?_
  obtain ⟨n1, shift_two, degree_triple, square_cubic_bound, -, triple_product_cubic_bound⟩ := hP N
  have h1 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ square_cubic_bound hτ
  rw [← Polynomial.eval_map, Polynomial.map_expand, Polynomial.expand_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Finset.sum_range_succ, n1.coeff_natDegree, map_one, one_mul, add_comm] at h1
  have product_bound_cubic_analytic_iteration_bounds : ((P N).natDegree : ℝ) ≤ n := by exact_mod_cast shift_two
  rw [← norm_pow, mul_assoc]
  refine (scaled_power_adjoin_integral.factorization_exponent_stability_result _ id _ _ (n * (Real.exp (B + |c| * k) * ‖x‖ ^ k) ^ N) _ (by positivity) (fun m hm => Finset.mem_range.1 hm)
    (fun m hm => ?_) h1).trans (by rw [Finset.card_range]; gcongr)
  have h2 := hc (map σ' (eval_option_to_var ((P N).coeff m))) _ ((Real.exp B ^ N) ^ ((P N).natDegree - m) * (P N).natDegree.choose m) cancellation_mod_three
    fun y one_le_y_x y2 => by
      obtain ⟨φ, hφ⟩ := pad_index_with_zeros aut (eval₂Hom algebraic_closure_Q_in_C.subtype t) (eval₂Hom σ' y) ht' (by_contra fun h => y2 (Or.inr ⟨one_le_y_x, h⟩))
      rw [eval_map, ← coe_eval₂Hom, eval2_drop_first_commutes, ← Polynomial.coeff_map]
      refine Polynomial.coeff_le_of_roots_le m n1 (IsAlgClosed.splits _) fun z hz => ?_
      obtain ⟨z, rfl⟩ := φ.surjective z
      obtain ⟨ψ, p1, p2, two_pow_le_ack_three⟩ := triple_product_cubic_bound z (φ.injective (by
        rw [map_zero, ← (Polynomial.isRoot_of_mem_roots hz).eq_zero, Polynomial.eval_map]
        refine (Polynomial.hom_eval₂ _ _ φ.toRingHom _).trans (congrArg (fun f => (P N).eval₂ f _) (RingHom.ext fun p => ?_))
        rw [RingHom.comp_apply, ← eval2_drop_first_commutes, ← eval2_drop_first_commutes]
        exact hφ _))
      have pow_four_le_two_pow : (ψ.trans φ) ∘ t = y := funext fun i => by simpa [p2] using hφ (X i)
      rw [← two_pow_le_ack_three, map_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (s2 (ψ.trans φ) (fun c hc => by simpa [p1 c hc, hσ] using hφ (C ⟨c, hc⟩))
        (pow_four_le_two_pow ▸ one_le_y_x) (pow_four_le_two_pow ▸ fun h => y2 (Or.inl h))) N
  have h3 := imaginary_axis_bound ((degree_triple m).map σ') (fun y hy => by
    have := h2 y hy
    rwa [eval_map, ← coe_eval₂Hom, eval2_drop_first_commutes, coe_eval₂Hom, ← eval_map] at this) x
  rw [eval_map] at h3
  refine h3.trans ?_
  have h4 : ((map σ' (eval_option_to_var ((P N).coeff m))).totalDegree : ℝ) ≤ (((P N).natDegree - m) * (k * N) : ℕ) :=
    Nat.cast_le.2 ((Finset.sup_mono (support_map_subset _ _)).trans (drop_first_total_degree_bound (degree_triple m)))
  have h5 : (((P N).natDegree.choose m : ℕ) : ℝ) ≤ n ^ ((P N).natDegree - m) := by
    rw [← Nat.choose_symm (Finset.mem_range.1 hm).le]
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left shift_two _)
  have reduction_coordinate_height_dichotomy := Real.exp_le_exp.2 (mul_le_mul (le_abs_self c) h4 (Nat.cast_nonneg _) (abs_nonneg c))
  rw [id]
  generalize (P N).natDegree - m = d at h5 reduction_coordinate_height_dichotomy ⊢
  rw [mul_comm |c| (_ : ℕ), Real.exp_nat_mul] at reduction_coordinate_height_dichotomy
  calc _ ≤ Real.exp |c| ^ (d * (k * N)) * ((Real.exp B ^ N) ^ d * n ^ d) * ‖x‖ ^ (d * (k * N)) := by gcongr
    _ = _ := by rw [Real.exp_add, mul_comm |c|, Real.exp_nat_mul]; ring
theorem existence_bound_A1_real {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (aut : matrix_quadratic_form_bounds.F.structural_axioms) (tb : zero_set_measure_bound) {e : ℕ} (l : e ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c : ℝ, |c| ≤ fast_growing_bounds_algebraic.A 1 normalized_valuation_ratio_diophantine_approximation_and_valuation ∧ fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : matrix_determinant_diophantine_approximation.schanuel_type_statement => h e) c :=
  let ⟨c, a, b⟩ := exists_small_coefficient_bound f_preserves_bound l; ⟨_, (abs_abs c).trans_le a, absolute_value_preservation aut tb e b⟩
end almost_complex_lattice_automorphic.W.homogeneous_polynomial_dehomogenization
namespace almost_complex_lattice_automorphic.W.derivations_and_chain_rules
open MvPolynomial MeasureTheory
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)
theorem ceiling_bound_explicit (tb : zero_set_measure_bound) {c : ℝ} (hc : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : derivative_ratio_bound_patching_and_fixed_points_3 => h) c) (e : ℕ) : fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : bounded_orbit_from_algebraic => h e) (⌈|c|⌉₊ + 2 + (2 * e + 8)) := by
  classical
  intro t δ Q L f j hd hf σ
  by_cases f_i_nonzero : f = 0
  · exact ⟨∅, by simp, fun φ _ _ _ => by rw [f_i_nonzero, div_zero, map_zero, norm_zero]; positivity⟩
  obtain ⟨F, D, f1, e0, e1, f2, l_fixes_vector_c⟩ := integrality_transfer_through_injective_map (lift_equiv hd) hf f_i_nonzero
  have tr := fun φ h => transpose_2 φ σ h f t
  generalize σ.toRingHom.comp algebraic_closure_Q_in_C.subtype = σ' at tr
  have q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have p_adic_prime_nonzero : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  generalize one_point_weighted_sum_probabilistic_independence_bounds : (Q + L + 2 : ℝ) = Z
  have total_scale : 2 ≤ Z := by linarith
  have map_int_to_rat : Q ≤ Z := by linarith
  have e2 : (map σ' D).totalDegree ≤ 12 * Q * Q := (Finset.sup_mono (support_map_subset _ _)).trans e1
  have g_inverse_lipschitz : (map σ' F).totalDegree ≤ 2 * Q := (Finset.sup_mono (support_map_subset _ _)).trans f1
  refine ⟨_, le_trans (mul_le_mul' le_rfl (tb e (map σ' D) j (Z ^ (2 * e + 8))⁻¹
    ((map_ne_zero_iff _ (map_injective _ σ'.injective)).2 e0))) ?_, fun φ p1 p2 two_pow_le_ack_three => ?_⟩
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul p_adic_prime_nonzero, ENNReal.ofReal_le_one]
    exact sum_bound_by_fourth_power _ _ _ _ e total_scale q0 (Nat.cast_nonneg _) map_int_to_rat (by linarith) (by exact_mod_cast e2)
  have h1 := congrArg φ (D1_lt_d (δ j) (fun o : Option (Fin e) => o.elim f t) (some j) none (δ j f) (fun o => by
    cases o with
    | none => simp
    | some i =>
      rw [Option.elim_some, hd j i]
      by_cases e : i = j
      · simp [e]
      · rw [if_neg (Ne.symm e), pderiv_X_of_ne (by simpa using e)]; simp) F)
  rw [f2, map_zero, map_zero, map_add, map_mul, tr φ p1, tr φ p1, ← pderiv_map, ← pderiv_map] at h1
  have h0 := (tr φ p1 F).symm
  rw [f2, map_zero] at h0
  generalize φ ∘ t = x at p2 two_pow_le_ack_three h0 h1
  have hG := fun (s v : ℂ) => opt σ' (x + Pi.single j s) v F
  generalize optionEquivLeft algebraic_closure_Q_in_C (Fin e) F = q at hG l_fixes_vector_c
  have hc' : ∀ m, Differentiable ℂ fun s : ℂ => (q.map (eval₂Hom σ' (x + Pi.single j s))).coeff m := fun m => by
    simp only [Polynomial.coeff_map]
    exact eval2_differentiable_in_perturbation σ' x j (q.coeff m)
  have h3 : ∀ s ∈ Metric.ball (0 : ℂ) (Z ^ (2 * e + 8))⁻¹, eval₂Hom σ' (x + Pi.single j s) D ≠ 0 := fun s hs h =>
    two_pow_le_ack_three ⟨p2, s, (mem_ball_zero_iff.1 hs).le, (eval_map σ' _ D).trans h⟩
  have h4 : ∀ χ : MvPolynomial (Fin e) algebraic_closure_Q_in_C →+* ℂ, χ D ≠ 0 → ((q.map χ).natDegree ≤ q.natDegree ∧ (q.map χ).coeff q.natDegree ≠ 0) ∧
      ∀ v, (q.map χ).eval v = 0 → v ≠ 0 ∧ (q.map χ).derivative.eval v ≠ 0 := fun χ h =>
    ⟨⟨Polynomial.natDegree_map_le, by rw [Polynomial.coeff_map]; exact (l_fixes_vector_c χ h).1⟩, (l_fixes_vector_c χ h).2⟩
  have h2 := analytic_at_coefficient hc (map σ' F) j x (Z ^ (2 * e + 8))⁻¹ (inv_pos.2 (pow_pos (two_pos.trans_le total_scale) _)) (φ f) (φ (δ j f))
    _ q.natDegree hG hc' (fun s hs => h4 _ (h3 s hs)) h0 h1.symm
  rw [map_div₀]
  exact main_inequality_bound_quadratic_form_packing_bounds _ _ _ _ _ _ total_scale (Nat.cast_nonneg _) map_int_to_rat (by exact_mod_cast g_inverse_lipschitz) h2
theorem existence_bound_A3_second {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (tb : zero_set_measure_bound) {e : ℕ} (_ : e ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c ≤ fast_growing_bounds_algebraic.A 3 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : bounded_orbit_from_algebraic => h e) c :=
  ⟨_, by rw [show ⌈|(1280 : ℝ)|⌉₊ = 1280 by norm_num]; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, ceiling_bound_explicit tb base_case_bound_1280_witness e⟩
end almost_complex_lattice_automorphic.W.derivations_and_chain_rules
