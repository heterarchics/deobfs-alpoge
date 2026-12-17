import Proofs.valuation_eval_auxiliary
import Proofs.weierstrass_norm_poly
import Proofs.separable_integrality_transfer
import Proofs.linear_independence_integrality

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
open MvPolynomial
theorem C_double_plus_five (e : ℕ) : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.apply_hypothesis_n_left e (2 * e + 5) := by
  intro R _ _ V x δ 𝔇 d hR m φ κ Y C₀ hφ h_coeff_degree_3 hY
  obtain ⟨-, -, -, homogeneous_poly_deriv_at_zero, hh, -, -⟩ := hR
  have hxi : ∀ i, δ i (x i) = aeval x 𝔇 := fun i => (homogeneous_poly_deriv_at_zero i).2.1
  have hxl : ∀ i l, l ≠ i → δ i (x l) = 0 := fun i l h => (homogeneous_poly_deriv_at_zero i).2.2 l h
  have hG : ∀ i a, ∃ P : Fin m → MvPolynomial (Fin (e + 1)) ℂ, δ i (φ a) = linear_combo_eval x φ P ∧
      (∀ b, homogeneous_shifted_degree (P b) (κ b) (κ a + d)) ∧ ∀ b, coeffs_in_subring_analytic_functions_and_graded_rings bounded_degree_at_power (P b) :=
    fun i a => poly_approximation_existence x φ κ bounded_degree_at_power (κ a + d) _ ((hφ a).2 i)
  choose Q hQ log_height_bound_5 hQs using hG
  have hQi : ∀ i a b μ, IsIntegral ℚ ((Q i a b).coeff μ) := fun i a b μ => hQs i a b μ
  choose M omega1_relation hM using fun i a b => integral_coefficient_polynomial_bounded (Q i a b) (hQi i a b)
  let L : ℝ := ∑ i, ∑ a, ∑ b, M i a b
  have l_pos : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => omega1_relation i a b
  have hL : ∀ τ i a, ∑ b, twisted_coefficient_norm_sum τ (Q i a b) ≤ L := fun τ i a =>
    (Finset.sum_le_sum fun b _ => hM i a b τ).trans
      ((Finset.single_le_sum (f := fun a' => ∑ b, M i a' b)
        (fun a' _ => Finset.sum_nonneg fun b _ => omega1_relation i a' b) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun i' => ∑ a', ∑ b, M i' a' b)
          (fun i' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b _ => omega1_relation i' a' b) (Finset.mem_univ i)))
  have h_homogeneous_shifted : homogeneous_shifted_degree 𝔇 0 (d + 1) := homogeneous_prop_w 𝔇 (d + 1) hh
  have h_nonneg_34 : (0 : ℝ) ≤ (𝔇.support.card : ℝ) := Nat.cast_nonneg _
  have hA : ∀ τ : ℂ ≃+* ℂ, twisted_coefficient_norm_sum τ 𝔇 ≤ (𝔇.support.card : ℝ) * Real.exp Y := fun τ => by
    unfold twisted_coefficient_norm_sum
    calc ∑ μ ∈ 𝔇.support, ‖τ (𝔇.coeff μ)‖ ≤ ∑ μ ∈ 𝔇.support, Real.exp Y :=
          Finset.sum_le_sum fun μ _ => (h_coeff_degree_3 μ).2 τ
      _ = (𝔇.support.card : ℝ) * Real.exp Y := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_chart_def : (𝔇.support.card : ℝ) ≤ (d + 2 : ℝ) ^ (e + 1) := by
    have h1 := support_card_bound_analytic_functions_and_graded_rings 𝔇 (d + 1) h_homogeneous_shifted
    rw [Fintype.card_fin] at h1
    have h2 : (𝔇.support.card : ℝ) ≤ ((d + 1 + 1) ^ (e + 1) : ℕ) := by exact_mod_cast h1
    refine h2.trans (le_of_eq ?_); push_cast; ring
  let Sf : Finset ℂ := 𝔇.support.image (fun μ => 𝔇.coeff μ) ∪ Finset.univ.biUnion
    (fun t : Fin (e + 1) × Fin m × Fin m => (Q t.1 t.2.1 t.2.2).support.image (fun μ => (Q t.1 t.2.1 t.2.2).coeff μ))
  have h_finite_4 : ∀ z ∈ Sf, IsIntegral ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact (h_coeff_degree_3 μ).1.tower_top
    · obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact hQi _ _ _ μ
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Sf : Set ℂ)
  have hfin : FiniteDimensional ℚ K := by
    have : Finite (Sf : Set ℂ) := Sf.finite_toSet.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z hz => h_finite_4 z hz
  let quaternion_lie_algebra_lift : Subring ℂ := K.toSubalgebra.toSubring
  have h_coeffs_in_subring : coeffs_in_subring_analytic_functions_and_graded_rings quaternion_lie_algebra_lift 𝔇 := fun μ => by
    by_cases hμ : μ ∈ 𝔇.support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hμ))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem quaternion_lie_algebra_lift
  have h_spectral_bound : ∀ i a b, coeffs_in_subring_analytic_functions_and_graded_rings quaternion_lie_algebra_lift (Q i a b) := fun i a b μ => by
    by_cases hμ : μ ∈ (Q i a b).support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(i, a, b), Finset.mem_univ _, Finset.mem_image_of_mem (fun μ => (Q i a b).coeff μ) hμ⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem quaternion_lie_algebra_lift
  refine ⟨C₀ + L, K, hfin, ?_⟩
  intro k g hg l
  obtain ⟨a, μ, hμ, rfl⟩ := hg
  let P₀ : Fin m → MvPolynomial (Fin (e + 1)) ℂ := Pi.single a (monomial μ 1)
  have f_eval_zero : linear_combo_eval x φ P₀ = aeval x (monomial μ (1 : ℂ)) * φ a := by
    unfold linear_combo_eval
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp [P₀]
  have h0 : ∀ b, homogeneous_shifted_degree (P₀ b) (κ b) k := by
    intro b
    by_cases hb : b = a
    · subst hb
      intro ν hν
      simp only [P₀, Pi.single_eq_same] at hν
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
      exact hμ
    · simp only [P₀, Pi.single_eq_of_ne hb]; exact homogeneous_shifted_degree_zero _ _
  have zero_in_s : ∀ b, coeffs_in_subring_analytic_functions_and_graded_rings quaternion_lie_algebra_lift (P₀ b) := by
    intro b ν
    by_cases hb : b = a
    · subst hb
      simp only [P₀, Pi.single_eq_same, coeff_monomial]
      split_ifs
      · exact one_mem quaternion_lie_algebra_lift
      · exact zero_mem quaternion_lie_algebra_lift
    · simp only [P₀, Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem quaternion_lie_algebra_lift
  have h_beta_nat_multiple := iterated_derivation_commutes_analytic_functions_and_graded_rings x δ 𝔇 φ Q hxi hxl hQ P₀ l
  rw [f_eval_zero] at h_beta_nat_multiple
  have monic_proof := iterated_derivation_degree_bound_analytic_functions_and_graded_rings 𝔇 Q κ d h_homogeneous_shifted log_height_bound_5 k P₀ h0 l
  refine ⟨?_, ?_⟩
  · rw [← h_beta_nat_multiple]
    exact poly_approximation_witness x φ κ quaternion_lie_algebra_lift K (fun c hc => hc) _ _ monic_proof (iterate_poly_coefficients_in_subring quaternion_lie_algebra_lift 𝔇 Q h_coeffs_in_subring h_spectral_bound P₀ zero_in_s l)
  · intro τ χ hχ
    have hr0 : measure_sum τ P₀ ≤ 1 := by
      unfold measure_sum
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb, weierstrass_norm_zero])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp only [P₀, Pi.single_eq_same]
      exact (weierstrass_norm_monomial_le τ μ 1).trans (by simp)
    have is_match_at := iterated_height_bound_analytic_functions_and_graded_rings τ 𝔇 Q κ d ((𝔇.support.card : ℝ) * Real.exp Y) L h_homogeneous_shifted log_height_bound_5 (hA τ) (hL τ) l_pos k P₀ h0 l
    have hb := norm_bound_poly_approximation x φ κ τ χ hχ C₀ (fun b => (hφ b).1 τ χ hχ) _ _ monic_proof
    have beta_ne_zero : (0 : ℝ) ≤ (2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1 :=
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg h_nonneg_34 (Real.exp_pos _).le)) zero_le_one
    have hF : 0 < and_for_large_k l := Finset.prod_pos fun i _ => Nat.factorial_pos _
    have h_log_factorial_bound : (l.length.factorial : ℝ) ≤ (e + 1 : ℝ) ^ l.length * (and_for_large_k l : ℕ) := by
      have := list_factorial_bound l
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hT : (1 : ℝ) ≤ Y ^ (2 * e + 5) :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    have hq := exp_growth_bound_analytic_functions_and_graded_rings e d Y _ hY h_nonneg_34 h_chart_def
    have hasFDeriv_re_of_hasDerivAt := factorial_exp_inequality_analytic_functions_and_graded_rings l.length k (and_for_large_k l) e _ L (Y ^ (2 * e + 5)) hF h_log_factorial_bound beta_ne_zero l_pos hT hq
    have hc : ‖τ (((1 : ℕ) : ℂ) ^ (2 * l.length) / (and_for_large_k l : ℂ))‖ = 1 / (and_for_large_k l : ℝ) := by
      rw [map_div₀, map_pow, map_natCast, map_natCast]; simp
    unfold graph_is_open
    rw [Algebra.smul_def, map_mul, hχ, ← h_beta_nat_multiple, norm_mul, hc]
    have hB0 : 0 ≤ ‖χ ∘ x‖ ^ (k + l.length * d) := by positivity
    calc 1 / (and_for_large_k l : ℝ) * ‖χ (linear_combo_eval x φ (iterated_derivation_polynomial_analytic_functions_and_graded_rings 𝔇 Q P₀ l))‖
        ≤ 1 / (and_for_large_k l : ℝ) * (Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length * 1) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (is_match_at.trans ?_) (Real.exp_pos _).le) hB0
          exact mul_le_mul_of_nonneg_left hr0 (by positivity)
      _ = Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length / and_for_large_k l) * ‖χ ∘ x‖ ^ (k + l.length * d) := by ring
      _ ≤ Real.exp C₀ * Real.exp (L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hasFDeriv_re_of_hasDerivAt (Real.exp_pos _).le) hB0
      _ = Real.exp (C₀ + L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) := by
          rw [← Real.exp_add]; congr 2; ring
end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings.A
open Polynomial IntermediateField Module
attribute [local instance] MvPolynomial.algebraMvPolynomial
set_option maxSynthPendingDepth 3
theorem C_from_plus_three (fin : exists_torsion_bound) (is_integral_adjoin : bounded_degree_of_iterated_derivations) {e c : ℕ} (perturbed_matrix : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.apply_hypothesis_n_left e c) : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.apply_hypothesis_n_right e (c + 3) := by
  obtain ⟨⟨_, fin⟩, _, is_integral_adjoin⟩ := And.intro (fin e) (is_integral_adjoin e)
  intro R _ _ V x δ 𝔇 d h Δ ν Y cl hz le
  obtain ⟨f1, m, φ, κ, f2, l_fixes_vector_c⟩ := fin R V x δ 𝔇 d h ν cl.1
  choose C₀ hC using fun a => existence_of_coefficient_for_predicate h (f2 a).1 (subring_monotonicity le_galois_dependence_and_integrality_transfer (f2 a).2)
  have p_adic_prime_nonzero := Real.log_natCast_nonneg ν
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have delta_ne_zero : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  obtain ⟨C₁, b⟩ := (Set.finite_range C₀).bddAbove
  obtain ⟨C, K, matrix_right_inverse, matrix_left_inverse⟩ := perturbed_matrix R V x δ 𝔇 d h m φ κ Y C₁ (fun a => ⟨fun τ χ t => (hC a τ χ t).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (b ⟨a, rfl⟩)) (by positivity)), fun i => l_fixes_vector_c _ _ ((h.shift_deriv i).1 _ _ (f2 a).1)
      (f1 i _ (subring_monotonicity le_galois_dependence_and_integrality_transfer (f2 a).2))⟩) hz (by linarith)
  obtain ⟨n, n0, n1, shift_two⟩ := is_integral_adjoin R V x δ 𝔇 d h Δ ν m φ κ cl f2
  refine ⟨m, φ, κ, n, C, K, ⟨n0, matrix_right_inverse, fun a => (f2 a).2⟩, fun k => ⟨fun r a i => AddSubmonoid.closure_mono
    (by exact fun _ ⟨c, _, u⟩ => ⟨c, trivial, u⟩) (l_fixes_vector_c k r a i), fun g hg => ⟨⟨element_membership_in_V h (fun a => (f2 a).1) hg, fun l =>
      ⟨shift_two k g hg l, fun τ χ t => ?_⟩⟩, fun l => (matrix_left_inverse k g hg l).1⟩⟩⟩
  have y2 : 2 ≤ Y := by linarith
  have one_le_y_x : 1 ≤ Y ^ c := one_le_pow₀ (by linarith)
  have ln : Real.log n ≤ Y ^ 2 / 4 := (Real.log_le_log (Nat.cast_pos.2 n0) (Nat.cast_le.2 n1)).trans (by
    rw [Nat.cast_pow, Real.log_pow]; nlinarith [sq_nonneg (Δ - Real.log ν)])
  have h_zero_set_cover : Y ^ c + Y ^ 2 / 2 ≤ Y ^ (c + 3) := by
    rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left (show 1 + Y ^ 2 / 2 ≤ Y ^ 3 by nlinarith) (zero_le_one.trans one_le_y_x), sq_nonneg Y]
  rw [show graph_is_open x δ 𝔇 n l g = (n : R) ^ (2 * l.length) * graph_is_open x δ 𝔇 1 l g by
    rw [graph_is_open, graph_is_open, ← map_natCast (algebraMap ℂ R), ← map_pow, ← Algebra.smul_def, smul_smul, Nat.cast_one, one_pow, mul_one_div],
    map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, ← Real.exp_log (Nat.cast_pos.2 n0), ← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left ((matrix_left_inverse k g hg l).2 τ χ t) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left ln l.length.cast_nonneg, mul_le_mul_of_nonneg_left h_zero_set_cover l.length.cast_nonneg,
    mul_le_mul_of_nonneg_left h_zero_set_cover k.cast_nonneg, mul_nonneg k.cast_nonneg (sq_nonneg Y)]
end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings.A
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings.A
open MvPolynomial Module
set_option maxSynthPendingDepth 3
theorem exists_c_leq_bound_satisfying {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {S : zeta_measure_structure} (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (h_algebraic_props : algebraic_properties) (commutator_span : existence_claim S) {n : ℕ} (_ : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) :
    ∃ c ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.galois_descent_iterated_bounds.C.eval_at_n_from_valuation_extension_auxiliary_evaluations_2 S n c := by
  obtain ⟨c, quarter_min, hc⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.aeval_exponent_bound (.X * 3 ^ n ^ 2 * .X ^ n * (n + 2) ^ (n + 1))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, Polynomial.aeval_X] at hc
  refine ⟨c, quarter_min.trans (by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X, Nat.cast_id]; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun D Γ M w Ξ Y s 𝔇 β h x _ bounded_of_succ ch dl _ => ?_⟩
  obtain ⟨lv, iterated_schwartz_lemma_alg_closed⟩ := ch.tag_of
  have m_divisible_by_three := lv.2.2.1.trans lv.2.2.2
  have fin_n_vector : ∀ Γ, lie_adjugation_intertwining.filtration_pair D Γ M → ∃ δ, auxiliary_structure_analytic_functions_and_graded_rings (upper_triangle_function M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) := fun Γ l => by
    obtain ⟨x', δ, a, b⟩ := commutator_span D Γ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.growth_rate_existence, l, iterated_schwartz_lemma_alg_closed⟩
    exact ⟨δ, (funext fun i => Subtype.ext ((a i).1.trans (dl i).1.symm) : x' = x) ▸ b⟩
  obtain ⟨⟨δ, submodule_bound⟩, _, minimum_exponential_sum_implies_zero_derivative⟩ := And.intro (fin_n_vector _ ⟨lv.1, lv.2.1, le_rfl, m_divisible_by_three⟩) (fin_n_vector _ ⟨lv.1, lv.2.1, m_divisible_by_three, le_rfl⟩)
  have ext : ∀ {a b : PerfectoidData D M w}, (∀ y t, evaluation_equivariance y t a = evaluation_equivariance y t b) → a = b := fun e => Subtype.ext (funext fun p => e p.1 p.2)
  obtain ⟨w_is_grade_zero, w_of_EE_identity, -⟩ := weight_function_sieve_bilinear_intersection_axioms ch
  obtain ⟨_, Δ, z, h_smooth_obj, em, -⟩ := ch.emb
  have good_dim : ∀ N, 0 < N → D.tag_of N ≤ D.tag_of 3 → ∀ k n (f : Fin n → PerfectoidData D M w), (∀ i, f i ∈ upper_triangle_function M w (D.tag_of N) k) →
      LinearIndependent ℂ f → n ≤ Δ * N ^ D.n ^ 2 * (w * k + 1) ^ W.derivation_as_end D := fun N triangular_action_conditions l k n f m i =>
    em.dim N _ n (fun i => of_Over_pair (f i)) triangular_action_conditions (fun i => (((h_algebraic_props D M w).2.2.2.2 _ l k _).1 (m i)).1) (Fintype.linearIndependent_iff.2
      fun a e => Fintype.linearIndependent_iff.1 i a (ext fun y t => by
        rw [hom h_algebraic_props _ l k _ (sum_mem fun i _ => Submodule.smul_mem _ _ (m i)), map_zero]
        exact mul_eq_zero_of_right _ (by simpa [evaluation_eq_specialization y.2] using congrFun e y)))
  obtain ⟨I, _, ε, -, ⟨i₀, e₀⟩, term_soudpy⟩ := unit_sum_mod_p (w := w) cn matrix_entry_bound_conjTranspose h_algebraic_props ⟨lv.1, lv.2.1, m_divisible_by_three, le_rfl⟩
  have en := (le_dim D).trans bounded_of_succ
  have y2 := iterated_schwartz_lemma_alg_closed.2.1
  refine ⟨Δ * 3 ^ D.n ^ 2 * w ^ W.derivation_as_end D * (W.derivation_as_end D + 2) ^ (W.derivation_as_end D + 1), le_trans ?_ (hc Y y2), fun f _ => kernel_rank_uniqueness_from_axioms submodule_bound w_is_grade_zero ?_
    (good_dim M lv.1 m_divisible_by_three) f fun _ => (h_algebraic_props D M w).2.2.1.ge trivial, (⨆ k, upper_triangle_function M w (D.tag_of 3) k).toSubalgebra
      (Submodule.mem_iSup_of_mem 0 minimum_exponential_sum_implies_zero_derivative.to_onnf_abbrev.1) fun a b u v => ?_, fun i => Submodule.mem_iSup_of_mem 1 (minimum_exponential_sum_implies_zero_derivative.to_onnf_abbrev.2.1 i),
    kernel_rank_uniqueness_from_axioms minimum_exponential_sum_implies_zero_derivative w_is_grade_zero le_rfl (good_dim 3 three_pos le_rfl), fun k r m => ?_⟩
  · push_cast
    exact mul_le_mul (mul_le_mul (by gcongr; norm_num) ((pow_le_pow_left₀ w.cast_nonneg w_of_EE_identity _).trans
      (pow_le_pow_right₀ (by linarith) en)) (by positivity) (by positivity)) (by exact_mod_cast pow_le_pow (by omega) (by omega) (by omega))
      (by positivity) (by positivity)
  · calc _ = Δ * 1 * w ^ W.derivation_as_end D * (W.derivation_as_end D + 2) ^ (W.derivation_as_end D + 1) * M ^ D.n ^ 2 := by ring
      _ ≤ _ := by gcongr; exact Nat.one_le_pow _ _ three_pos
  · exact ((Submodule.iSup_mul _ _).trans_le (iSup_le fun i => (Submodule.mul_iSup _ _).trans_le (iSup_le fun j =>
      Submodule.mul_le.2 fun a u b v => Submodule.mem_iSup_of_mem _ (minimum_exponential_sum_implies_zero_derivative.to_onnf_abbrev.2.2 i j a u b v)))) (Submodule.mul_mem_mul u v)
  replace m : r ∈ upper_triangle_function M w (D.tag_of M) k := Submodule.span_mono (by exact fun _ ⟨f, a, b⟩ => ⟨f, lie_adjugation_intertwining.etale_subring_valuation.subset_reverses_with_subgroup_order lv.2.2.1 a, b⟩) m
  choose v boolean_component_weight using (term_soudpy k r m).2
  refine ⟨_, Multiset.mem_map.2 ⟨i₀, Finset.mem_univ_val _, ext fun y t => (boolean_component_weight i₀ y t).trans (e₀ k r m y t)⟩,
    hensel_unique_root _ v fun j => ?_⟩
  obtain ⟨u, u1, double_submodule_via_product⟩ := (term_soudpy _ _ (power_in_scaled_valuation submodule_bound m j)).1
  exact (ext fun y t => by simp only [double_submodule_via_product, map_sum, map_pow, boolean_component_weight] : u = ∑ i, v i ^ j) ▸ Submodule.mem_iSup_of_mem _ u1
end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings.A
