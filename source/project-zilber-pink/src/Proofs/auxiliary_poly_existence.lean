import Proofs.matrix_entry_uniform_bounds
import Proofs.parametric_poly_construction

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication
open Matrix almost_complex_lattice_automorphic.L Filter Topology
open MvPolynomial hiding funext
open frobenius_lift_framework (is_clearable_by_scaling)
open W (integrality_conditions_main bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar)
open galois_descent_framework.galois_eigenvalue_adjoint_action (iff_bijective_x)
theorem main_parametric_subspace_theorem {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (hz : W.null_space_span_bound_patching_and_fixed_points) (e r w w' : ℕ) (drop_prefix_x : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.polynomial_vanishing_bound_witness_extraction e (e.factorial + 3 * e + 4)) (_ : r ≤ fast_growing_bounds_algebraic.A 1 normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (_ : w ≤ fast_growing_bounds_algebraic.A 1 normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : w' ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ c : ℕ, (e ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation → c ≤ fast_growing_bounds_algebraic.A 30 normalized_valuation_ratio_diophantine_approximation_and_valuation) ∧ ∀ (A κ : Type) [Fintype κ] (𝓕 : ℕ → Set (A → ℂ)) (Z Ξ : Set A)
    (π : A → Fin (e + 1) → ℂ) (s : A → ℂ) (z u : A → κ → ℂ) (q : Fin (e + 1) → MvPolynomial κ ℤ) (T b : ℕ), Fintype.card κ = r → fast_growing_structure 𝓕 →
    integral_domain_on_Z 𝓕 Z → cyclic_vector_property_cartan_subalgebra_spectral 𝓕 Z e T → 0 < w' → (∀ i, (π · i) ∈ 𝓕 w') → s ∈ 𝓕 w → (∀ i, (z · i) ∈ 𝓕 w) → (∀ y, s y ≠ 0 → ∀ i, z y i = s y * u y i) →
    (∀ i, (q i).totalDegree ≤ T ∧ ∀ m, |(q i).coeff m| ≤ T) → algebraically_independent_homogeneous Z π → Ξ ⊆ Z → (∀ j ≤ (T + 2) ^ c, ∀ Φ : MvPolynomial _ ℂ,
      Φ.IsHomogeneous j → (∀ y ∈ Ξ, eval (π y) Φ = 0) → Φ = 0) →
    (∀ y ∈ Ξ, s y ≠ 0 → ∃ t : ℂ, t ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions b t ∧ ∀ i, bounded_integral_element_conjecture_hypothesis_coercions b (t * u y i)) → ∃ P : MvPolynomial (Fin (e + 1)) ℂ, P ≠ 0 ∧
      P.totalDegree ≤ (T + 2) ^ c ∧ (∀ m, bounded_integral_element_conjecture_hypothesis_coercions ((T + b + 2) ^ c : ℕ) (P.coeff m)) ∧ ∀ y ∈ Z, s y ≠ 0 → eval (fun i => aeval (u y) (q i)) P = 0 := by
  obtain ⟨c1, l1, drop_prefix_x⟩ : ∃ c, (e ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation → c ≤ fast_growing_bounds_algebraic.A 3 normalized_valuation_ratio_diophantine_approximation_and_valuation) ∧ fast_growing_bounds_algebraic.galois_descent_iterated_bounds.polynomial_vanishing_bound_witness_extraction e c := ⟨_, fun _ => by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, drop_prefix_x⟩
  obtain ⟨K, hK, element_p_is_regular⟩ : ∃ K : ℕ → ℕ, (∀ T, K T = T * (w + (e + 1) * (w * T) + 1) ^ e) ∧ polynomial_growth_bound_matrix_dominated_growth K := ⟨_, fun _ => rfl, by
    repeat' first | exact .identity_is_polynomial_growth | exact .ring_hom_agreement_on_vanishing_elements _ | apply polynomial_growth_bound_matrix_dominated_growth.add | apply polynomial_growth_bound_matrix_dominated_growth.mul | apply polynomial_growth_bound_matrix_dominated_growth.pow⟩
  obtain ⟨c, cl, hc⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.growth_bound_from_sequence_condition (f := fun T => (w' + (w + (e + 1) * (w * T * K T)) + T + 2) ^ c1 + (e + 1) * K T +
    (K T + 1) ^ (e + 1) * ((e + 1) * (K T * ((T + 1) ^ r * T + T * T)) + (K T + 1) ^ (e + 1)))
    (by repeat' first | exact element_p_is_regular | exact .identity_is_polynomial_growth | exact .ring_hom_agreement_on_vanishing_elements _ | apply polynomial_growth_bound_matrix_dominated_growth.add | apply polynomial_growth_bound_matrix_dominated_growth.mul | apply polynomial_growth_bound_matrix_dominated_growth.pow)
  replace hc := fun T : ℕ => Nat.cast_le.1 ((hc T T T.cast_nonneg (le_add_of_nonneg_right zero_le_one)).trans_eq
    (by norm_cast : _ = (((T + 2) ^ c : ℕ) : ℝ)))
  refine ⟨c, fun l => cl.trans (by
    have := l1 l
    have : K 2 ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation := by rw [hK]; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
    beta_reduce; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun A κ _ 𝓕 Z Ξ π s z u q T b cr G ir dg spec_condition_a p1 p2 two_pow_le_ack_three pow_four_le_two_pow ad_H_is_diagonalizable ind sub multivariate_eval submatrix_2 => ?_⟩
  clear cl l1
  subst cr
  have hk := hK T
  have km : K T ≤ K (T + b) := by rw [hK, hK]; have := Nat.le_add_right T b; gcongr
  have h1 := hc T
  have h2 := le_add_self.trans (hc (T + b))
  generalize K T = k at hk km h1
  let R := fun (μ : Fin (e + 1) → Fin (k + 1)) (s : ℂ) (z : κ → ℂ) => ∏ i, eval2_scaling_by_power T (q i) s z ^ (μ i : ℕ) * (s ^ T) ^ (k - μ i)
  have r1 : ∀ (v : _ → ℂ) s (z u : κ → ℂ), s ≠ 0 → (∀ i, z i = s * u i) →
      (∑ μ, v μ * R μ s z = 0 ↔ ∑ μ, v μ * ∏ i, aeval u (q i) ^ (μ i : ℕ) = 0) := fun v s z u s0 a => by
    have : ∀ μ, R μ s z = (∏ _ : Fin (e + 1), (s ^ T) ^ k) * ∏ i, aeval u (q i) ^ (μ i : ℕ) := fun μ => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [scaled_eval_factors_as_power (ad_H_is_diagonalizable i).1 s a, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (μ i).is_le]
    simp only [this, mul_left_comm (v _), ← Finset.mul_sum]
    exact mul_eq_zero_iff_left (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (pow_ne_zero _ s0))
  have r2 : ∀ μ, (fun y => s y * R μ (s y) (z y)) ∈ 𝓕 (w + (e + 1) * (w * T * k)) := fun μ =>
    etale_subring_valuation.mul G p2 (etale_subring_valuation.height_prod_le G Finset.univ (w := fun _ => w * T * k) fun i _ => etale_subring_valuation.mul G (etale_subring_valuation.nat_poly_bound_growth_bound_predicates G (scaled_eval_family_membership (ad_H_is_diagonalizable i).1 G p2 two_pow_le_ack_three) _)
      (etale_subring_valuation.nat_poly_bound_growth_bound_predicates G (etale_subring_valuation.nat_poly_bound_growth_bound_predicates G p2 T) _) (by rw [← mul_add, Nat.add_sub_cancel' (μ i).is_le])) (by simp)
  have minimum_exponential_sum_implies_zero_derivative : ∀ (v : _ → ℂ) y, ∑ μ, v μ * (s y * R μ (s y) (z y)) = 0 ↔ (s y ≠ 0 → ∑ μ, v μ * ∏ i, aeval (u y) (q i) ^ (μ i : ℕ) = 0) :=
    fun v y => by
      simp only [mul_left_comm (v _), ← Finset.mul_sum, mul_eq_zero, or_iff_not_imp_left]
      exact forall_congr' fun n => r1 v _ _ _ n (pow_four_le_two_pow y n)
  obtain ⟨a, a0, a1⟩ := etale_subring_valuation.nonzero_nullvector_exists (dg _) (fun (_ : Unit) μ => _) (fun _ => r2) (by
    rw [Fintype.card_unit, one_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ']
    refine ((Nat.mul_le_mul_left T (Nat.pow_le_pow_left (m := (w + (e + 1) * (w * T) + 1) * (k + 1)) (by
      nlinarith [Nat.zero_le (w * k), Nat.zero_le ((e + 1) * (w * T))]) e)).trans_eq (by rw [mul_pow, ← mul_assoc, ← hk])).trans_lt
        (Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)))
  choose t t0 t1 t2 using fun y : {y ∈ Ξ | s y ≠ 0} => submatrix_2 y y.2.1 y.2.2
  obtain ⟨μ, n⟩ := Function.ne_iff.1 a0
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := W.matrix_determinant_and_nullspace.one_point_case_split_teichmuller_lift_aggregation (hz _ _ (fun y μ => R μ (t y) fun i => t y * u y i) ((e + 1) * (k * ((T + 1) ^ Fintype.card κ *
    T + T * b)) : ℕ) ((k + 1) ^ (e + 1)) (Nat.cast_nonneg _) (fun y μ => W.matrix_determinant_and_nullspace.mono (W.matrix_determinant_and_nullspace.height_prod_le _ _ _ fun i _ => W.matrix_determinant_and_nullspace.mul
      (W.matrix_determinant_and_nullspace.pow (scaled_eval_coefficient_bound (ad_H_is_diagonalizable i).1 (ad_H_is_diagonalizable i).2 (t1 y) (t2 y)) _) (W.matrix_determinant_and_nullspace.pow (W.matrix_determinant_and_nullspace.mono (W.matrix_determinant_and_nullspace.pow (t1 y) T) (le_add_of_nonneg_left
        (Nat.cast_nonneg ((T + 1) ^ Fintype.card κ * T)))) _)) (by
      simp only [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' (μ _).is_le]
      simp)) ((Submodule.finrank_le _).trans_eq (by simp)) a fun y => (dotProduct_comm _ _).trans
        ((r1 a _ _ _ (t0 y) fun _ => rfl).2 ((minimum_exponential_sum_implies_zero_derivative a y).1 (a1 () y (sub y.2.1)) y.2.2))) n
  obtain ⟨P, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := mk (Function.ne_iff.2 ⟨μ, v0⟩)
  refine ⟨P, bound_iterated, k_leq_R_bound.trans (le_trans (by omega) h1), fun m => (card_le_two_pow_T m).elim (fun e => e ▸ W.matrix_determinant_and_nullspace.integrable_zero_2) fun ⟨ν, e⟩ => e ▸ W.matrix_determinant_and_nullspace.mono (v2 ν)
    (by
      refine le_trans ?_ (Nat.cast_le.2 h2)
      have := Nat.le_add_right T b
      have := Nat.le_add_left b T
      norm_cast
      gcongr), fun y m => (block_matrix_assembly _).symm ▸ (minimum_exponential_sum_implies_zero_derivative v y).1 (by_contra fun n => ?_)⟩
  obtain ⟨j, Φ, c1, c2, abs_le_one_cases, main_result_step_three⟩ := drop_prefix_x A 𝓕 Z π _ w' _ T G ir dg spec_condition_a p1 ind (etale_subring_valuation.multiset_product_of_family G Finset.univ v fun μ _ => r2 μ) ⟨y, m, n⟩
  exact c2 (multivariate_eval j (c1.trans (le_trans (by omega) h1)) Φ abs_le_one_cases fun x o => main_result_step_three x (sub o) ((minimum_exponential_sum_implies_zero_derivative v x).2 fun n =>
    (r1 v _ _ _ (t0 ⟨x, o, n⟩) fun _ => rfl).1 ((dotProduct_comm _ _).trans (v1 ⟨x, o, n⟩))))
theorem core_element_bound_group_action_estimates_3 (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (hz : W.null_space_span_bound_patching_and_fixed_points) (theta_specialization : modular_forms_axiom) (S : zeta_measure_structure) : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.main_claim_60_from S := by
  rintro fr D normalized_valuation_ratio_diophantine_approximation_and_valuation f_preserves_bound coordinate_cell ⟨_, w, wl, wt⟩ ⟨c2, _, twisted_coeval_term⟩ ⟨abs_le_one_cases, _, hk⟩
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨G, -, l_fixes_vector_c⟩ := theta_specialization D
  have w_is_grade_zero : 0 < w := wt.1
  have h_fintype : ∀ i, ((S.C D).θ 3 · i) ∈ F_S_inverse D (D.tag_of 3) w := fun i => by
    have := (wt.2 1 ((S.C D).θ 3 · i)).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
    rwa [mul_one] at this
  choose cc cl hc using fun e => main_parametric_subspace_theorem f_preserves_bound hz e (Fintype.card (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3))) (w + w) w (fr e).1
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound) (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound) wl
  obtain ⟨C, _, hC⟩ := fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.height_sup_le_bounded_arithmetic_instances_3 fun e l => cl e (le_trans l coordinate_cell)
  obtain ⟨c, p_adic_prime_nonzero, he⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.growth_bound_from_sequence_condition (f := fun T => (T + 2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ abs_le_one_cases + 2) ^ C)
    (by repeat' first | exact .identity_is_polynomial_growth | exact .ring_hom_agreement_on_vanishing_elements _ | apply polynomial_growth_bound_matrix_dominated_growth.add | apply polynomial_growth_bound_matrix_dominated_growth.mul | apply polynomial_growth_bound_matrix_dominated_growth.pow)
  refine ⟨c, p_adic_prime_nonzero.trans (by beta_reduce; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun y k η V δ B B' N d i₀ i₁ q integrable_fderiv_smul ho o de hm bounded_of_succ dl le hq => ?_⟩
  obtain ⟨I, twisted_coeval_term⟩ := twisted_coeval_term y k η V B' integrable_fderiv_smul ho o de
  replace hk := fun α N => hk y o.1 η α N ho.1 ⟨b.model.ne y o.1, ho.2.imp fun s a => ⟨a.1, fun i => (a.2 i).2⟩⟩
  have eta_pos := ho.1
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth⟩ := lift_compat_map_eq (Module.finrank ℚ k) B eta_pos
  replace he := he T _ (by positivity) t2
  replace hC := hC _ (dimension_monotone_in_submodule (U := V) (x := y))
  have iso := homomorphism_yields_map hm bounded_of_succ
  have submonoid_element_is_nonsingular := iff_bijective_x.1 iso
  have g1 : ∀ i, ((S.C D).θ 3 · i) ∈ F_S_inverse D (D.tag_of (3 * N ^ 2)) w := fun i =>
    ⟨(h_fintype i).1, fun γ a => (h_fintype i).2 γ (lo (dvd_mul_right _ _) a)⟩
  have g2 := fun i => l_fixes_vector_c δ _ _ w _ iso (lo (one_dvd _)) (lo (one_dvd _)) (fun γ => galois_image_membership cn lv iso bounded_of_succ) (h_fintype i)
  generalize (S.C D).θ 3 = θ at twisted_coeval_term hk g1 g2 ⊢
  obtain ⟨P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := hc _ _ _ (F_S_inverse D (D.tag_of (3 * N ^ 2))) (D.shifted_set V y) {x ∈ D.shifted_set V y | ∃ α N', D.Hom D α ∧ is_clearable_by_scaling N' α ∧
      Real.log N' ≤ ((T + (T + 2) ^ C + 2) ^ c2 : ℕ) ∧ x = integrality_conditions_main α y} (fun x => θ x ∘ I) _
    (fun x => Sum.elim (fun i => θ x i * (θ (integrality_conditions_main δ x) i₁ / D.twisted_determinant (matrix_determinant_diophantine_approximation.map_ofReal_formula δ) x ^ w)) fun i => θ x i₀ * (θ (integrality_conditions_main δ x) i / D.twisted_determinant (matrix_determinant_diophantine_approximation.map_ofReal_formula δ) x ^ w))
    (fun x => Sum.elim (matrix_quadratic_form_bounds.F.proportional_entries_from θ i₀ x) (matrix_quadratic_form_bounds.F.proportional_entries_from θ i₁ (integrality_conditions_main δ x))) q T (2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ abs_le_one_cases) rfl (G _)
    ⟨⟨y, o.1, (sub_self y).symm ▸ zero_mem _⟩, fun _ _ f a g a' => (le_H_plus_one_times_pi D V y o).2.2.2.2.2.2.2.1 f g a.1.1 a'.1.1⟩
    (divisibility_transfer_parametric_polynomial_construction_3 dl dvd_rfl (by omega)) w_is_grade_zero (fun i => g1 _) (etale_subring_valuation.mul (G _) (g1 i₀) (g2 i₁) rfl)
    (Sum.forall.2 ⟨fun i => etale_subring_valuation.mul (G _) (g1 i) (g2 i₁) rfl, fun i => etale_subring_valuation.mul (G _) (g1 i₀) (g2 i) rfl⟩) (fun x n => by
      have n1 := left_ne_zero_of_mul n
      have shift_two := (div_ne_zero_iff.1 (right_ne_zero_of_mul n)).1
      rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, matrix_quadratic_form_bounds.F.proportional_entries_from] <;> field_simp)
    (fun i => ⟨(hq i).1.trans (by omega), fun m => ((hq i).2 m).trans (by omega)⟩)
    (fun j Φ a z => twisted_coeval_term j Φ a fun α _ _ _ _ m => z _ m) (Set.sep_subset _ _) (fun j l Φ a z => twisted_coeval_term j Φ a fun α N' u v s m =>
      z _ ⟨m, α, N', u, v, s.trans (by
        have : (B' : ℝ) ≤ B := Nat.cast_le.2 (by omega)
        have : (j : ℝ) ≤ _ := Nat.cast_le.2 (l.trans (hC T))
        rw [Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _), rfl⟩) (by
      rintro _ ⟨m, α, N', u, v, s, rfl⟩ n
      have n1 := left_ne_zero_of_mul n
      have shift_two := (div_ne_zero_iff.1 (right_ne_zero_of_mul n)).1
      obtain ⟨-, s1, a0, a1⟩ := hk α N' u v
      obtain ⟨-, s2, index_three, bound_iterated⟩ := hk (δ * α) (N * N') (iff_bijective_x.2 (rat_det_mul δ α ▸ matrix_entrywise_analytic_complex_structure_analytic_matrices.G.uniformly_expressible_family.mul submonoid_element_is_nonsingular (iff_bijective_x.1 (homomorphism_yields_map u v)))).2.2 (by
        obtain ⟨x0, x1, A, B, a, b⟩ := bounded_of_succ
        obtain ⟨y0_in_domain_X, one_le_y_x, A', B', a', b'⟩ := v
        have z : ∀ A B : sq_matrix D.n ℤ, frobenius_lift_framework.map_int_to_rat (A * B) = frobenius_lift_framework.map_int_to_rat A * frobenius_lift_framework.map_int_to_rat B := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
        exact ⟨Nat.mul_pos x0 y0_in_domain_X, det_mul δ α ▸ mul_ne_zero x1 one_le_y_x, A * A', B' * B,
          by rw [z, a, a', smul_mul_smul_comm, Nat.cast_mul],
          by rw [z, b, b', smul_mul_smul_comm, Matrix.mul_inv_rev, Nat.cast_mul, mul_comm]⟩)
      rw [show integrality_conditions_main (δ * α) y = integrality_conditions_main δ (integrality_conditions_main α y) from (congrArg (· *ᵥ y) (rat_det_mul δ α)).trans (mulVec_mulVec _ _ _).symm, Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.2 bounded_of_succ.1.ne') (Nat.cast_ne_zero.2 v.1.ne')] at bound_iterated
      have k := fun i j => W.matrix_determinant_and_nullspace.mono (B' := (2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ abs_le_one_cases : ℕ)) (W.matrix_determinant_and_nullspace.mul (a1 i) (bound_iterated j)) (by
        have := Real.log_natCast_nonneg N
        have := Real.log_natCast_nonneg N'
        have := (Real.log_le_self N.cast_nonneg).trans (Nat.cast_le.2 (by omega : N ≤ T))
        have : η ≤ T := le_trans (by linarith [(Module.finrank ℚ k).cast_nonneg (α := ℝ), B.cast_nonneg (α := ℝ)]) t1
        generalize (T + (T + 2) ^ C + 2) ^ c2 = Λ at s
        push_cast
        rw [two_mul]
        exact add_le_add (pow_le_pow_left₀ (by positivity) (by linarith) _) (pow_le_pow_left₀ (by positivity) (by linarith) _))
      refine ⟨_, mul_ne_zero (mul_ne_zero a0 n1) (mul_ne_zero index_three shift_two), k i₀ i₁, Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩⟩
      · convert k i i₁ using 1
        simp only [Sum.elim_inl, matrix_quadratic_form_bounds.F.proportional_entries_from]; field_simp
      · convert k i₀ i using 1
        simp only [Sum.elim_inr, matrix_quadratic_form_bounds.F.proportional_entries_from]; field_simp)
  exact ⟨P, p1, (Nat.cast_le.2 (p2.trans ((hC T).trans (Nat.pow_le_pow_left (by omega) C)))).trans he,
    fun m => W.matrix_determinant_and_nullspace.mono (two_pow_le_ack_three m) ((Nat.cast_le.2 (hC _)).trans he), fun x m n n' => pow_four_le_two_pow x m (mul_ne_zero n (div_ne_zero n'
      (pow_ne_zero _ (map_complex_of_real_commutes δ ▸ (galois_descent_framework.K.cocycle_property cn submonoid_element_is_nonsingular m.1).1))))⟩
theorem bounded_nondegenerate_growth {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (action_preserves_subspace_and_rank : F.axiom_equivariance) {D : data_bundle_almost_complex_lattice_automorphic} (mk_derivative_from_leibniz : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.h_structure D normalized_valuation_ratio_diophantine_approximation_and_valuation) : ∃ f, polynomial_growth_bound_matrix_dominated_growth f ∧ f 2 ≤ fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation ∧
    ∀ U y (B T : ℕ), D.compatible_tau_lie U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B → B ≤ T → ∃ N ≤ f T, D.valuation_divisibility_property_bounded_integer_matrix_constructions (D.exists_commute U) N := by
  have f_preserves_bound := mk_derivative_from_leibniz.tower_one_lower_bound
  have : normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := le_rfl
  obtain ⟨c, PP, re, -, monomial_inverse_map, -⟩ := fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.truncated_composition_in_kernel mk_derivative_from_leibniz.red
  obtain ⟨a, _, ha⟩ := mk_derivative_from_leibniz.submatrix_2
  refine ⟨fun T => ((normalized_valuation_ratio_diophantine_approximation_and_valuation * T ^ 2 + 2) ^ a + 2) ^ a, by
    repeat' first | exact .identity_is_polynomial_growth | exact .ring_hom_agreement_on_vanishing_elements _ | apply polynomial_growth_bound_matrix_dominated_growth.add | apply polynomial_growth_bound_matrix_dominated_growth.mul | apply polynomial_growth_bound_matrix_dominated_growth.pow, by beta_reduce; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun U y B T o de le => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := group_action_analytic_solution.polynomial_data_structure.membership_implies_condition hγ
  have o' := (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g o).1
  refine ((ha (D.exists_commute _) _ ((ha _ _ (transfer_structure_congruence.integral_lift_result.mono (monomial_inverse_map P hP _ _ B hr o' (bounded_lattice_approximation.map_preserves_dependence g de)).1 (Nat.mul_le_mul le_rfl
    (Nat.pow_le_pow_left le 2)))).2 ⊥ (show (⊥ : nat_le_mul_class D.n) ≤ _ from bot_le)).2).1 _ (le_H_plus_one_times_pi D _ _ o').2.2.2.1).imp fun N h => ⟨h.1, ?_⟩
  have := bounded_lattice_approximation.map_preserves_dependence (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (inv_mem hγ)) h.2
  rwa [← map_mulVecLin_commutes g, ← Submodule.map_comp, ← mulVecLin_mul, show int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 from (gl_int_to_matrix_R_inv γ).2, mulVecLin_one,
    Submodule.map_id] at this
theorem real_field_extension_bound_from_symplectic_action (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (action_preserves_subspace_and_rank : F.axiom_equivariance) (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (etale_and_subring : hensel_lifting_etale) (S : zeta_measure_structure) : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.real_field_extension_bound S := by
  classical
  rintro fr D normalized_valuation_ratio_diophantine_approximation_and_valuation mk_derivative_from_leibniz ⟨_, -⟩ ⟨c1, _, dg⟩ ⟨main_result_step_three, _, sl⟩ ⟨main_result_final, _, height_of_evaluation⟩
  have f_preserves_bound := mk_derivative_from_leibniz.tower_one_lower_bound
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨f, pf, _, col_dot_symm⟩ := bounded_nondegenerate_growth lv le_H_plus_one_times_pi action_preserves_subspace_and_rank mk_derivative_from_leibniz
  obtain ⟨c2, _, el⟩ := mk_derivative_from_leibniz.adjoin_computation_bound_from_galois
  obtain ⟨cc, cl, lo⟩ : ∃ cc : ℕ → ℕ, (∀ e ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, cc e ≤ fast_growing_bounds_algebraic.A 1 normalized_valuation_ratio_diophantine_approximation_and_valuation) ∧ ∀ e, fast_growing_bounds_algebraic.galois_descent_iterated_bounds.limit_polynomial_integral_coefficient_witness_extraction e (cc e) :=
    ⟨fun e => e + 4, fun e _ => by beta_reduce; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, fun e => (fr e).2.2.1⟩
  obtain ⟨linear_bound_coefficient, _, hC⟩ := fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.height_sup_le_bounded_arithmetic_instances_3 fun e l => cl e (le_trans l mk_derivative_from_leibniz.sz.1)
  obtain ⟨main_classification_result, _, hs⟩ : ∃ c ≤ fast_growing_bounds_algebraic.A 1 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.galois_descent_iterated_bounds.common_denominator_bound_witness_extraction ((S.C D).r 3) c := ⟨_, by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, (fr _).2.2.2.1⟩
  obtain ⟨β, hβ, pβ⟩ : ∃ β : ℕ → ℕ, (∀ T, β T = f T + (T + 2) ^ c2 + (T + 3 * ((T + 2) ^ c2) ^ 2 + 2) ^ c1 + 2) ∧ polynomial_growth_bound_matrix_dominated_growth β :=
    ⟨_, fun _ => rfl, by repeat' first | exact pf | exact .identity_is_polynomial_growth | exact .ring_hom_agreement_on_vanishing_elements _ | apply polynomial_growth_bound_matrix_dominated_growth.add | apply polynomial_growth_bound_matrix_dominated_growth.mul | apply polynomial_growth_bound_matrix_dominated_growth.pow⟩
  have : β 2 ≤ fast_growing_bounds_algebraic.A 15 normalized_valuation_ratio_diophantine_approximation_and_valuation := by rw [hβ]; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  obtain ⟨c, p_adic_prime_nonzero, he⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.growth_bound_from_sequence_condition (f := fun T => (T + 2) ^ main_result_final + 2 * ((T + 2) ^ main_result_final + ((T + β T + 2) ^ main_result_step_three + ((T + β T + 2) ^ main_result_step_three + 2) ^ linear_bound_coefficient) + 2) ^ main_classification_result)
    (by repeat' first | exact pβ | exact .identity_is_polynomial_growth | exact .ring_hom_agreement_on_vanishing_elements _ | apply polynomial_growth_bound_matrix_dominated_growth.add | apply polynomial_growth_bound_matrix_dominated_growth.mul | apply polynomial_growth_bound_matrix_dominated_growth.pow)
  refine ⟨c, p_adic_prime_nonzero.trans (by beta_reduce; exact by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun y k η U t x B integrable_fderiv_smul hh sc_inv_lam_pow_c de over_morphism_component_properties m p hB => ?_⟩
  have eta_pos := hh.1
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth⟩ := lift_compat_map_eq (Module.finrank ℚ k) B eta_pos
  replace he := he T _ (by positivity) t2
  have monomial_eval_polynomial_representation_degree : B ≤ T := by omega
  obtain ⟨k', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := height_of_evaluation y k U t x B integrable_fderiv_smul sc_inv_lam_pow_c de m p hB
  replace matrix_left_inverse := matrix_left_inverse.trans (Nat.pow_le_pow_left (Nat.add_le_add_right sum_bounded_by_next_growth 2) main_result_final)
  obtain ⟨B', bound_iterated, k_leq_R_bound⟩ := col_dot_symm U y B T sc_inv_lam_pow_c.1 de monomial_eval_polynomial_representation_degree
  obtain ⟨δ, N, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := (el x m.1 t B (transfer_structure_congruence.bounded_approximation_properties.computable_snd_snd_triple p)).2 hB
  replace n1 := n1.trans (Nat.pow_le_pow_left (Nat.add_le_add_right monomial_eval_polynomial_representation_degree 2) c2)
  have gamma_bound_to_self_bound := (le_H_plus_one_times_pi D U y sc_inv_lam_pow_c.1).2.2.2.1
  obtain ⟨j_invariant_formula, e⟩ := (galois_gl_finite_fiber_3 D _ y gamma_bound_to_self_bound).1 x m
  have iso := homomorphism_yields_map shift_two degree_triple
  have fx := fixed_point_under_eigenvalue_condition (fun b => (triple_product_cubic_bound b).2) (transfer_structure_congruence.bounded_approximation_properties.computable_snd_snd_triple p)
  obtain ⟨i₀, n : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (b.model.ne x m.1)
  have := etale_and_subring D 3 _ _ _ three_pos dvd_rfl b _ x δ i₀ j_invariant_formula iso fx (Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 (by
      refine Algebra.adjoin_induction (p := fun a _ => ∀ v ∈ D.exists_commute U, a *ᵥ v ∈ D.exists_commute U) (by rintro _ rfl; exact gamma_bound_to_self_bound.2.1 _ p.1)
        (fun r v a => ?_) (fun _ _ _ _ a a' v s => by rw [add_mulVec]; exact add_mem (a v s) (a' v s))
        (fun _ _ _ _ a a' v s => by rw [← mulVec_mulVec]; exact a _ (a' v s)) square_cubic_bound
      rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
      exact Submodule.smul_mem _ _ a)) (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2
        ((isUnit_iff_isUnit_det _).2 degree_triple.2.1.isUnit)) _).finrank_eq.le)
    (fun a s z => p.2 a s (by rw [ad_antisymmetric_simultaneous_diagonalization_lie, (triple_product_cubic_bound a).1 z, neg_zero])) n
  rw [e, equivalence_of_members m] at this
  obtain ⟨I, hI⟩ := this
  have matrix_entry_bound_conjTranspose : ∀ i, Tendsto ((S.C D).θ 3 · i) (𝓝[D.X] x) _ := fun i => ((ho D).2.1 _ (b.jet_implies i).1).1 x m.1
  have le : 𝓝[D.shifted_set (D.exists_commute U) y] x ≤ 𝓝[D.X] x := nhdsWithin_mono _ (Set.sep_subset _ _)
  have h_tendsto_precomp : Tendsto (integrality_conditions_main δ) (𝓝[D.X] x) (𝓝[D.X] (integrality_conditions_main δ x)) :=
    (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin shift_two.2
  rw [fx] at h_tendsto_precomp
  have x1 : ∀ i μ, |(X i : MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ).coeff μ| ≤ 1 := fun i μ => by
    rw [X, coeff_monomial]; split_ifs <;> simp
  have beta_plus_one_le_iter : 2 ≤ β T := hβ T ▸ le_add_self
  obtain ⟨s, s0, s1, s2⟩ := hs k' (matrix_quadratic_form_bounds.F.proportional_entries_from ((S.C D).θ 3) i₀ x) ((T + β T + 2) ^ main_result_step_three + ((T + β T + 2) ^ main_result_step_three + 2) ^ linear_bound_coefficient : ℕ) unit_shift_lemma.2.1
    (Nat.cast_nonneg _) fun j => ⟨unit_shift_lemma.2.2.2 j i₀, by
      obtain ⟨P, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := sl y k η _ δ (β T) B' N _ i₀ i₀ (fun i => (_root_.finSuccEquiv _ i).elim (X (.inl j)) fun l =>
        X (.inl (I l)) - X (.inr (I l))) integrable_fderiv_smul hh gamma_bound_to_self_bound k_leq_R_bound shift_two degree_triple (dg y U B _ sc_inv_lam_pow_c.1 de over_morphism_component_properties (by have := degree_triple.1; positivity) (dvd_mul_right _ _))
        (by rw [hβ]; refine le_add_right ?_; gcongr) fun i => by
          cases _root_.finSuccEquiv _ i with
          | none => exact ⟨(totalDegree_X _).trans_le (by omega), fun μ => (x1 _ μ).trans (by omega)⟩
          | some l => exact ⟨(totalDegree_sub _ _).trans (by simp only [totalDegree_X]; omega), fun μ => by
              rw [Option.elim, coeff_sub]; exact (abs_sub _ _).trans ((add_le_add (x1 _ μ) (x1 _ μ)).trans (by omega))⟩
      have ξ : (Module.finrank ℚ k + η + β T + 2) ^ main_result_step_three ≤ ((T + β T + 2) ^ main_result_step_three : ℕ) := by
        push_cast
        exact pow_le_pow_left₀ (by positivity) (by linarith [B.cast_nonneg (α := ℝ)]) _
      refine (lo _ _ _ (fun z => matrix_quadratic_form_bounds.F.proportional_entries_from ((S.C D).θ 3) i₀ z j) _ _ _ _ (rename (_root_.finSuccEquiv _) P) (((matrix_entry_bound_conjTranspose j).div (matrix_entry_bound_conjTranspose i₀) n).mono_left le)
        hI ((map_ne_zero_iff _ (rename_injective _ (_root_.finSuccEquiv _).injective)).2 p1) ((totalDegree_rename_le _ _).trans
          (Nat.cast_le.1 (p2.trans ξ))) (Nat.cast_nonneg _) (fun μ => ?_) ?_).imp fun d a => ⟨a.1, fun v u => W.matrix_determinant_and_nullspace.mono (a.2 v u) (by
            exact_mod_cast Nat.add_le_add_left (hC _ dimension_monotone_in_submodule _) _)⟩
      · obtain ⟨μ, rfl⟩ := Finsupp.mapDomain_surjective (_root_.finSuccEquiv _).surjective μ
        exact (coeff_rename_mapDomain _ (_root_.finSuccEquiv _).injective P μ).symm ▸ W.matrix_determinant_and_nullspace.mono (two_pow_le_ack_three μ) ξ
      · filter_upwards [self_mem_nhdsWithin, le ((matrix_entry_bound_conjTranspose i₀).eventually_ne n), le (((matrix_entry_bound_conjTranspose i₀).comp h_tendsto_precomp).eventually_ne n)] with z u v w
        rw [eval_rename, ← pow_four_le_two_pow z u v w]
        exact congrArg (eval · P) (funext fun i => by rw [Function.comp_apply]; cases _root_.finSuccEquiv _ i <;> simp)⟩
  refine ⟨k', matrix_right_inverse, (Nat.cast_le.2 (matrix_left_inverse.trans le_self_add)).trans he, unit_shift_lemma, ⟨by positivity, s / (S.C D).θ 3 x i₀,
    div_ne_zero (Nat.cast_ne_zero.2 s0.ne') n, fun i => ?_⟩, pair_four_eq_neg_2⟩
  rw [div_mul_comm, mul_comm]
  refine ⟨mul_mem (natCast_mem _ s) (unit_shift_lemma.2.2.2 i i₀), (s2 i).1, fun σ => ?_⟩
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul ((Real.log_le_iff_le_exp (Nat.cast_pos.2 s0)).1 s1) ((s2 i).2 σ) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← two_mul]
  refine Real.exp_le_exp.2 (le_trans ?_ ((Nat.cast_le.2 le_add_self).trans he))
  norm_cast
  gcongr
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication
