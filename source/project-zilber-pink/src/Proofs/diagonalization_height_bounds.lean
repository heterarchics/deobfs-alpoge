import Proofs.homogeneous_poly_relations

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open Matrix Complex MvPolynomial automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.N.bounded_integrality matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open almost_complex_lattice_automorphic.transfer_structure_congruence (taylor_determinant SL determinant_cross_symmetry nonvanishing_jacobian_condition)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (eval_pair_in)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.group_action_analytic_solution.bordered_matrix_and_killing_form (fromBlocks_2 det_border_extension)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C proportional_entries_from)
open fast_growing_bounds_algebraic.gl_scaling_invariance (base_three_property_automorphism_valuation_transfer up tower_one_lower_bound ring_hom_agreement_on_vanishing_elements A_composition_law_bounded_growth_height_transcendence A_monotone_lie_algebra_determinant_bounds monotone_nat_index)
open fast_growing_bounds_algebraic.transcendence_flatness_framework (coefficient_zero_on_inr property_N p_is_unit abs_bound mem_A_j_div_mem_A_j cauchy_approximation ratio_of_values_A1 mulVec_single_diag approx_of_leq_R main_hypothesis_bundle_cyclotomic_field_height_bounds cyclotomic_field_class enhanced_hypothesis_with_factorial_unit polynomial_growth_bound_approximation_growth_bounds)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {c : chart_data_structure D} {k : ℕ} {α : sq_matrix D.n ℚ} {y : vec_2 D.n ℝ} {ζ z : ℂ} {A : Type} [CommRing A] [Algebra ℂ A]
  {R : derivation_eval_structure A c.N} {τ : symplectic_family_condition D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : root_system_parameters c y R τ e B G ν)
  (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (cn : image_density_property) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) (combined_symplectic_specialization_result : almost_complex_lattice_automorphic.F.product_ideal_membership_ideal_membership_bounds)
  (wo : group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution) (wz : nonvanishing_jacobian_condition) (disjoint_complement_and_subgroup : determinant_cross_symmetry) (sl : SL) (pc : transfer_structure_congruence.expressible_by_small_circuit) (hk : transfer_structure_congruence.tensor_extension_with_matrix_compatibility) (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) k) (g : diophantine_approximation_condition_form_preservation_diophantine C c k ζ z) (h : D.matrix_entrywise_bounded_analytic y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : coefficient_true_branch C i₀ y ≠ 0) (hI : taylor_determinant c (witt_vector_twist C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * coefficient_true_branch C i₀ y)⁻¹ • e ^ k)
include X a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w g h h0 hI he
variable {t : Fin (C.r 3) → symplectic_family_condition D} (ht : ∀ i, (t i).1 = coefficient_true_branch C i) (a : D.matroid_isomorphism D α) (b : map_submodule_by_linear D α y = y) (ch : almost_complex_lattice_automorphic.N.arc_relation_property) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property)
  (good_dim : F.bounded_linear_independence_cardinality_center_axioms_and_special_points) (pd : fast_growing_bounds_algebraic.transcendence_flatness_framework.degree_reduction_with_derivation) {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (J₀ : main_hypothesis_bundle_cyclotomic_field_height_bounds C c k normalized_valuation_ratio_diophantine_approximation_and_valuation ζ z y α)
include ht a b ch h_algebra_closure_prop good_dim pd J₀
theorem existence_of_scaling_map_and_polynomial_factorization : ∃ ψ, R.Sub ψ (G * le_pow_base_bound α * B) ∧ ∃ l, l = (G * le_pow_base_bound α * B).det ^ k ∧ (∀ i (f : symplectic_family_condition D), f.1 = e_is_idempotent α k (coefficient_true_branch C i) →
    e' * τ f = l • ψ (e' * τ (t i))) ∧ fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation) l ∧ l ≠ 0 ∧ ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u u' : Fin (C.r 3) → ι)
    (P : MvPolynomial ι ℂ) (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (Fintype.card ι ≤ fast_growing_bounds_algebraic.A 2 normalized_valuation_ratio_diophantine_approximation_and_valuation ∧ fast_growing_bounds_algebraic.analytic_path_structure (fast_growing_bounds_algebraic.A 70 normalized_valuation_ratio_diophantine_approximation_and_valuation) P ∧
      ∀ t r, fast_growing_bounds_algebraic.analytic_path_structure (fast_growing_bounds_algebraic.A 70 normalized_valuation_ratio_diophantine_approximation_and_valuation) (Q t r)) ∧
    (∀ t, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation) (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ i, Γ (u i) = e' * τ (t i) ∧ Γ (u' i) = l • ψ (e' * τ (t i))) ∧
    (∀ a t, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (I r)))) ∧
    ∃ J, (∀ r s, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (fast_growing_bounds_algebraic.A 72 normalized_valuation_ratio_diophantine_approximation_and_valuation) (J r s)) ∧ (of fun r s => R.ev (aeval Γ (Q (u' (I r)) s))) = l • J ∧
      J * embed_single_slice R ((fun i => e' * τ (t i)) ∘ I) = embed_single_slice R ((fun i => e' * τ (t i)) ∘ I) * fromBlocks_2 1 0 (G * le_pow_base_bound α * B) := by
  obtain ⟨ψ, s1, s2⟩ := X.sub α a b
  obtain ⟨M, -, -, f₁, -⟩ := existence_of_divisibility_bound c lv wo sl w a
  obtain ⟨ι, _, Γ, u, P, Q, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := existence_bounded_index_polynomial_relations X a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w g h h0 hI he ht a b ch h_algebra_closure_prop good_dim pd J₀
  generalize G * le_pow_base_bound α * B = T at s1 s2 ⊢
  have e1 : ∀ i (f : symplectic_family_condition D), f.1 = e_is_idempotent α k (coefficient_true_branch C i) → e' * τ f = T.det ^ k • ψ (e' * τ (t i)) := fun i f q => by
    rw [he, smul_mul_assoc, smul_mul_assoc, s2 k (t i) f (by rw [q, ht]), map_smul, smul_comm]
  have e2 := fun i => pow_four_le_two_pow (.inl i) _ (ht i)
  have g_inverse_lipschitz := fun i => pow_four_le_two_pow (.inr i) ⟨_, (f₁ i).1⟩ rfl
  have eventually_property_c_at_top := fun i => (g_inverse_lipschitz i).trans (e1 i _ rfl)
  have bounded_height_and_index_main_implication : R.ev e' * coefficient_true_branch C i₀ y = 1 := by
    rw [he, map_smul, map_pow, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ X.ne.1) h0)]
  have nonzero_weight_existence_main_implication_chains_2 : R.ev (Γ (u (.inr i₀))) = T.det ^ k := by rw [eventually_property_c_at_top, map_smul, (s1 _).1, map_mul, (X.ev _).1, ht, bounded_height_and_index_main_implication, smul_eq_mul, mul_one]
  have p_adic_prime_nonzero : T.det ^ k ≠ 0 := by
    rw [← nonzero_weight_existence_main_implication_chains_2, g_inverse_lipschitz, map_mul, (X.ev _).1]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one bounded_height_and_index_main_implication) (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (eval_nonvanishing cn a h.1)))
  refine ⟨ψ, s1, _, rfl, e1, nonzero_weight_existence_main_implication_chains_2 ▸ p2 _, p_adic_prime_nonzero, ι, inferInstance, Γ, u ∘ .inl, u ∘ .inr, P, Q, p1, p2, two_pow_le_ack_three, fun i => ⟨e2 i, eventually_property_c_at_top i⟩,
    fun a t => (ad_H_is_diagonalizable t).2 a, _, fun r s => ?_, (smul_inv_smul₀ p_adic_prime_nonzero _).symm, ?_⟩
  · exact abs_bound J₀.sd.1.1 (property_N (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.property_preserved_under_inverse (nonzero_weight_existence_main_implication_chains_2 ▸ p2 _ : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation) _))) (by
      rw [of_apply, aeval_map_subtype_eq_aeval]; exact mulVec_single_diag J₀.sd.1.1 (up p1.1) (p1.2.2 _ _) fun t => property_N (p2 t))
  rw [smul_mul_assoc, inv_smul_eq_iff₀ p_adic_prime_nonzero, ← sub_composition s1]
  ext r j
  refine Fin.cases ?_ (fun j => ?_) j
  · have := congrArg R.ev (ad_H_is_diagonalizable (u (.inr (I r)))).1
    simp only [map_mul R.ev (aeval _ _), two_pow_le_ack_three, one_mul, map_sum, e2, eventually_property_c_at_top, map_smul] at this
    exact this.symm
  · have := congrArg R.ev ((ad_H_is_diagonalizable (u (.inr (I r)))).2 j)
    simp only [map_mul R.ev (aeval _ _), two_pow_le_ack_three, one_mul, map_sum, e2, eventually_property_c_at_top, Derivation.map_smul, map_smul] at this
    exact this.symm
variable {O : ValuationSubring ℂ} {γ : O.ValueGroup} (h_gamma_lt : 1 < γ)
  (hγ : ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → le_pow_base_bound α *ᵥ v = μ • v → O.valuation μ = γ)
include h_gamma_lt hγ
theorem diagonalization_of_conjugated_operator (block_index_injection : fast_growing_bounds_algebraic.transcendence_flatness_framework.nonsingular_matrix_diagonalization) (sp : ⨆ μ, Module.End.eigenspace (le_pow_base_bound α).mulVecLin μ = ⊤) : ∃ (P : sq_matrix c.N ℂ) (Λ : Fin c.N → ℂ), P.det ≠ 0 ∧
    P⁻¹ * G * le_pow_base_bound α * (B * P) = diagonal Λ ∧ (∀ a, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (fast_growing_bounds_algebraic.A 30 (fast_growing_bounds_algebraic.A 72 normalized_valuation_ratio_diophantine_approximation_and_valuation)) (Λ a)) ∧
      ∀ i j, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (fast_growing_bounds_algebraic.A 30 (fast_growing_bounds_algebraic.A 72 normalized_valuation_ratio_diophantine_approximation_and_valuation)) (embed_single_slice (quarter_min R P) ((fun i => e' * τ (t i)) ∘ I) i j) := by
  obtain ⟨ψ, -, l, -, -, -, -, ι, _, Γ, u, u', P, Q, -, p2, -, pow_four_le_two_pow, -, J, delta_x_expansion_sum, -, delta_eq_difference⟩ :=
    existence_of_scaling_map_and_polynomial_factorization X a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w g h h0 hI he ht a b ch h_algebra_closure_prop good_dim pd J₀
  obtain ⟨P, Λ, p, q_bracket_bound, pm_identity, ev_negation_identity⟩ := block_index_injection _ _ J _ _ (tower_one_lower_bound J₀.sd.1.1) (base_three_property_automorphism_valuation_transfer (by have := J₀.sd.2.2.2; have := w.1; omega)) delta_x_expansion_sum
    (fun i => by have := property_N (k := 72) (p2 (u (I i))); rwa [(pow_four_le_two_pow _).1] at this) (determinant_nonzero_diagonalization_polynomial_relations X wo w h0 hI he ht) delta_eq_difference
    (eq_top_iff.2 fun ξ _ => by
      rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec]
      refine (sp.ge.trans (iSup_le fun μ v q => ?_ : _ ≤ Submodule.comap G.mulVecLin
        (⨆ μ, Module.End.eigenspace (G * le_pow_base_bound α * B).mulVecLin μ))) (Submodule.mem_top (x := B *ᵥ ξ))
      refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.2 ?_)
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (X.iterated_power_tower_bounded_height_finiteness a b).2.2, ← mulVec_mulVec,
        show le_pow_base_bound α *ᵥ v = μ • v from Module.End.mem_eigenspace_iff.1 q, mulVec_smul]) fun q => by
      obtain ⟨ξ, n, q⟩ := exists_mulVec_eq_zero_iff.2 q
      rw [sub_mulVec, sub_eq_zero, one_mulVec] at q
      exact h_gamma_lt.ne ((map_one _).symm.trans (eigenvalue_valuation_equals_gamma X a b hγ n (q.trans (one_smul _ _).symm)))
  exact ⟨P, Λ, p, by rw [← nonsing_inv_mul_cancel_left _ (diagonal Λ) p.isUnit, ← q_bracket_bound]; simp only [Matrix.mul_assoc], pm_identity,
    (scaled_factorization R P _).symm ▸ ev_negation_identity⟩
theorem height_bound_for_diagonalized_system (li : fast_growing_bounds_algebraic.transcendence_flatness_framework.derivative_evaluation_bound) (kf : fast_growing_bounds_algebraic.transcendence_flatness_framework.cyclotomic_field_properties) {Λ : Fin c.N → ℂ} (d : G * le_pow_base_bound α * B = diagonal Λ) (pm_identity : ∀ a, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (fast_growing_bounds_algebraic.A 102 normalized_valuation_ratio_diophantine_approximation_and_valuation) (Λ a))
    (ev_negation_identity : ∀ i j, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (fast_growing_bounds_algebraic.A 102 normalized_valuation_ratio_diophantine_approximation_and_valuation) (embed_single_slice R ((fun i => e' * τ (t i)) ∘ I) i j)) :
    ∃ c ≤ fast_growing_bounds_algebraic.A 160 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ M, N.spectral_gap_data (cyclotomic_field_class (fast_growing_bounds_algebraic.A 110 normalized_valuation_ratio_diophantine_approximation_and_valuation)) (R.derivation_orbit_set (fun i => e' * τ (t i)) M) (2 ^ (M + 2) ^ c) := by
  obtain ⟨ψ, s, l, -, -, l1, p_adic_prime_nonzero, ι, _, Γ, u, u', P, Q, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable, J, -, delta_x_expansion_sum, delta_eq_difference⟩ :=
    existence_of_scaling_map_and_polynomial_factorization X a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w g h h0 hI he ht a b ch h_algebra_closure_prop good_dim pd J₀
  have v : ∀ i, O.valuation (Λ i) = γ := fun i => eigenvalue_valuation_equals_gamma X a b hγ (ξ := Pi.single i 1) (by simp) (by
    rw [d, diagonal_mulVec_single, ← Pi.single_smul]; rfl)
  rw [d] at s delta_eq_difference
  have f_preserves_bound := J₀.sd.1.1
  obtain ⟨matrix_right_inverse, -, matrix_left_inverse, -⟩ := kf _ (tower_one_lower_bound f_preserves_bound (j := 110))
  have integer_matrix_one := p1.1
  have total_scale : c.N ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := by have := J₀.sd.2.2.2; omega
  obtain ⟨m, f, H⟩ := li A _ R ι _ Γ (u ∘ I) (u' ∘ I) P Q l Λ _ (fast_growing_bounds_algebraic.A 120 normalized_valuation_ratio_diophantine_approximation_and_valuation) _ (tower_one_lower_bound f_preserves_bound) (matrix_right_inverse.up (A_composition_law_bounded_growth_height_transcendence.trans_le (A_monotone_lie_algebra_determinant_bounds (by decide))))
    (by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)
    (Nat.factorial_pos _) (fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound (A_monotone_lie_algebra_determinant_bounds (by decide)) (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)))) ⟨up p1.2.1.1, fun t r => up (p1.2.2 t r).1⟩
    (fun ν => ⟨matrix_left_inverse _ (property_N (p1.2.1.2 ν)), fun t r => matrix_left_inverse _ (property_N ((p1.2.2 t r).2 ν))⟩) (matrix_left_inverse _ (property_N l1)) (fun i => ⟨matrix_left_inverse _ (property_N (pm_identity i)), fun r => by
    rw [Function.comp_apply, (pow_four_le_two_pow _).1]; exact matrix_left_inverse _ (property_N (ev_negation_identity r i.succ))⟩) (fun t => matrix_left_inverse _ (property_N (p2 t))) two_pow_le_ack_three ad_H_is_diagonalizable (fun w r => by
      rw [Function.comp_apply, Function.comp_apply, (pow_four_le_two_pow _).1, (pow_four_le_two_pow _).2, smul_linearity_diagonalization_polynomial_relations, diagonal_sub_formula s, mul_assoc]) fun w' n => by
    have valuation_power_set_bound : O.valuation (w'.map Λ).prod = γ ^ w'.length := by
      clear n
      induction w' with
      | nil => simp
      | cons i w ih => rw [List.map_cons, List.prod_cons, map_mul, ih, v, List.length_cons, pow_succ']
    refine left_ne_zero_of_mul (b := (embed_single_slice R ((fun i => e' * τ (t i)) ∘ I)).det) ?_
    rw [← det_mul, show (of fun r s => R.ev (aeval Γ (Q ((u' ∘ I) r) s))) = l • J from delta_x_expansion_sum, mul_smul, ← smul_sub, smul_mul_assoc,
      sub_mul, delta_eq_difference, smul_mul_assoc, one_mul, ← mul_one (_ • embed_single_slice R _), smul_mul_assoc, ← mul_smul_comm, ← mul_sub, diagonal_cons_identity,
      smul_one_eq_diagonal, diagonal_sub, det_smul, det_mul, det_diagonal]
    refine mul_ne_zero (pow_ne_zero _ p_adic_prime_nonzero) (mul_ne_zero (determinant_nonzero_diagonalization_polynomial_relations X wo w h0 hI he ht) (Finset.prod_ne_zero_iff.2 fun i _ q => ?_))
    have q := valuation_power_set_bound.symm.trans (congrArg O.valuation (sub_eq_zero.1 q))
    have := pow_lt_pow_right₀ h_gamma_lt (show 1 < w'.length from n)
    rw [pow_one, q] at this
    revert this
    exact Fin.cases (fun q => h_gamma_lt.not_gt (q.trans_eq (map_one _))) (fun i q => q.ne (v i).symm) i
  exact ⟨m, f.trans_eq A_composition_law_bounded_growth_height_transcendence, fun M => (H M).imp fun _ q => ⟨q.1, q.2.1, fun x ⟨i, w, n, e⟩ => q.2.2 x ⟨u i, w, n, (pow_four_le_two_pow i).1.symm ▸ e⟩⟩⟩
omit X w g h h0 hI he ht a b J₀ h_gamma_lt hγ in
theorem main_result_assembly_diagonalization_polynomial_relations (ex : integral_extension_existence) (block_index_injection : fast_growing_bounds_algebraic.transcendence_flatness_framework.nonsingular_matrix_diagonalization) (li : fast_growing_bounds_algebraic.transcendence_flatness_framework.derivative_evaluation_bound) (sz : fast_growing_bounds_algebraic.transcendence_flatness_framework.self_referential_le_bound_2) (kf : fast_growing_bounds_algebraic.transcendence_flatness_framework.cyclotomic_field_properties) : fast_growing_bounds_algebraic.transcendence_flatness_framework.integral_domain_embedding_with_height_bound :=
    fun D C c k w normalized_valuation_ratio_diophantine_approximation_and_valuation ζ z y g₀ J₀ => by
  classical
  have g := J₀.eqv_scaling.1
  have h := J₀.sd.2.1.1
  have f_preserves_bound := J₀.sd.1.1
  obtain ⟨integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ : c.N ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation ∧ k ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation ∧ C.r 3 ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := by have := J₀.sd.2.2.2; omega
  obtain ⟨A, _, _, R₀, τ, e, B₀, G₀, x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T, n_is_positive_choice_cardinality_bounds, n_le_T_choice_cardinality_bounds_3, bound_256C_h_le_C0_v0_2T, bound_512C_sq_le_C0⟩ := ex D c y h.1
  have X₀ : root_system_parameters c y R₀ τ e B₀ G₀ 1 :=
    ⟨x1, c0_prime_bound, ⟨n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T⟩, ⟨n_is_positive_choice_cardinality_bounds, one_ne_zero⟩, n_le_T_choice_cardinality_bounds_3, fun k f w q => (one_smul _ _).trans (bound_256C_h_le_C0_v0_2T k f w q), bound_512C_sq_le_C0⟩
  have index_three := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₀, h0⟩ : ∃ i, coefficient_true_branch C i y ≠ 0 := Function.ne_iff.1 (index_three.model.ne y h.1)
  obtain ⟨I, hI⟩ : ∃ I, taylor_determinant c (witt_vector_twist C 3 ∘ I) y ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl index_three c y h.1).2
  obtain ⟨t, ht⟩ : ∃ t : _ → symplectic_family_condition D, ∀ i, (t i).1 = coefficient_true_branch C i := ⟨fun i => ⟨coefficient_true_branch C i, index_three.jet_implies i⟩, fun _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e', e' = (R₀.ev e ^ k * coefficient_true_branch C i₀ y)⁻¹ • e ^ k := ⟨_, rfl⟩
  obtain ⟨a₀, b₀, sp, O, γ, h_gamma_lt, hγ⟩ := J₀.fiber_norm_scaling
  obtain ⟨P, Λ, p, q_bracket_bound, pm_identity, ev_negation_identity⟩ := diagonalization_of_conjugated_operator X₀ a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w g h h0 hI he ht a₀ b₀ ch h_algebra_closure_prop good_dim pd J₀ h_gamma_lt hγ block_index_injection sp
  rw [A_composition_law_bounded_growth_height_transcendence] at pm_identity ev_negation_identity
  have X := X₀.quarter_min p
  replace he : e' = ((quarter_min R₀ P).ev e ^ k * coefficient_true_branch C i₀ y)⁻¹ • e ^ k := he
  generalize quarter_min R₀ P = R, B₀ * P = B, P⁻¹ * G₀ = G, P.det * 1 = ν at X he q_bracket_bound ev_negation_identity
  obtain ⟨c₁, f₁, H₁⟩ := height_bound_for_diagonalized_system X a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w g h h0 hI he ht a₀ b₀ ch h_algebra_closure_prop good_dim pd J₀ h_gamma_lt hγ li kf q_bracket_bound pm_identity ev_negation_identity
  have vanishing_propagation := determinant_nonzero_diagonalization_polynomial_relations X wo w h0 hI he ht
  have e0 := X.ne.1
  have weight_bound_mul := X.ne.2
  have PD : ∀ α, D.matroid_isomorphism D α → map_submodule_by_linear D α y = y → ∃ ψ, R.Sub ψ (G * le_pow_base_bound α * B) ∧ ∀ i (f : symplectic_family_condition D), f.1 = e_is_idempotent α k (coefficient_true_branch C i) →
      e' * τ f = (G * le_pow_base_bound α * B).det ^ k • ψ (e' * τ (t i)) := fun α a b => by
    obtain ⟨ψ, s, l, rfl, q, -⟩ := posdef_inverse_sum_quadratic_bound X a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w g h h0 hI he ht a b
    exact ⟨ψ, s, q⟩
  choose ψ s1 s2 using PD
  obtain ⟨n, hn⟩ : ∃ n, n = (R.ev e ^ k * coefficient_true_branch C i₀ y)⁻¹ := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ inv_ne_zero (mul_ne_zero (pow_ne_zero _ e0) h0)
  obtain ⟨z', hz⟩ : ∃ z', z' = z * n ^ ((c.N + 1) * k + 1) / (n ^ (c.N + 1) * ν) ^ k := ⟨_, rfl⟩
  have az : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (fast_growing_bounds_algebraic.A 110 normalized_valuation_ratio_diophantine_approximation_and_valuation) z' := by
    obtain ⟨Q, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩ := J₀.eqv_scaling.2.2 I
    obtain ⟨M, k', -, -, -, -, -, -, -, h_m_prop, -⟩ := J₀.one_point_to_pair_snd
    have a1 : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation) (z * taylor_determinant c (coefficient_true_branch C ∘ I) y ^ k / coefficient_true_branch C i₀ y ^ ((c.N + 1) * k + 1)) := by
      rw [positive_definite_preserved_by y h.1, div_eq_inv_mul, ← inv_pow, ← solution_constraints.hom_preserves_smul one_le_I_one]
      exact mulVec_single_diag f_preserves_bound ((Fintype.card_fin _).trans_le (base_three_property_automorphism_valuation_transfer power_p_minus_one_in_closure)) ⟨one_le_I_one.totalDegree_le.trans (by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun ν => coefficient_zero_on_inr (one_le_two_pow_nat ν)⟩
        fun i => property_N (j := 1) (by have := ratio_of_values_A1 f_preserves_bound h_m_prop i i₀; rw [div_eq_inv_mul] at this; exact this)
    have := abs_bound f_preserves_bound (property_N (k := 109) a1) (property_N (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.property_preserved_under_inverse (cauchy_approximation f_preserves_bound (approx_of_leq_R f_preserves_bound ((Fintype.card_fin _).trans_le (by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)) ev_negation_identity) (base_three_property_automorphism_valuation_transfer total_scale))))
    rw [determinant_explicit_formula X wo w he ht, ← hn] at this
    convert this using 1
    replace hI : taylor_determinant c (coefficient_true_branch C ∘ I) y ≠ 0 := hI
    change _ = _ * ((_ * (_ * taylor_determinant c (coefficient_true_branch C ∘ I) y)) ^ k)⁻¹
    have mu_is_nonzero := mul_ne_zero (pow_ne_zero (c.N + 1) n0) weight_bound_mul
    generalize n ^ (c.N + 1) * ν = μ, (c.N + 1) * k + 1 = j at hz mu_is_nonzero ⊢
    rw [hz, hn, inv_pow]
    simp only [mul_pow, ← pow_mul, mul_comm j k]
    field_simp
  rw [← hn] at he
  obtain ⟨matrix_right_inverse, -, matrix_left_inverse, -⟩ := kf _ (tower_one_lower_bound f_preserves_bound (j := 110))
  have unit_shift_lemma : cyclotomic_field_class normalized_valuation_ratio_diophantine_approximation_and_valuation ≤ cyclotomic_field_class (fast_growing_bounds_algebraic.A 110 normalized_valuation_ratio_diophantine_approximation_and_valuation) := fast_growing_bounds_algebraic.transcendence_flatness_framework.monotone_cyclotomic_field_height_bounds (base_three_property_automorphism_valuation_transfer le_rfl)
  replace matrix_left_inverse := matrix_left_inverse _ az
  have m0 := Nat.factorial_pos (fast_growing_bounds_algebraic.A 110 normalized_valuation_ratio_diophantine_approximation_and_valuation + 1)
  have m1 : (fast_growing_bounds_algebraic.A 110 normalized_valuation_ratio_diophantine_approximation_and_valuation + 1).factorial ≤ fast_growing_bounds_algebraic.A 112 normalized_valuation_ratio_diophantine_approximation_and_valuation := fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound (fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound le_rfl (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)))
  replace matrix_right_inverse : enhanced_hypothesis_with_factorial_unit _ (fast_growing_bounds_algebraic.A 250 normalized_valuation_ratio_diophantine_approximation_and_valuation) := matrix_right_inverse.up (A_composition_law_bounded_growth_height_transcendence.trans_le (A_monotone_lie_algebra_determinant_bounds (by decide)))
  generalize (fast_growing_bounds_algebraic.A 110 normalized_valuation_ratio_diophantine_approximation_and_valuation + 1).factorial = m, cyclotomic_field_class (fast_growing_bounds_algebraic.A 110 normalized_valuation_ratio_diophantine_approximation_and_valuation) = K at matrix_right_inverse matrix_left_inverse unit_shift_lemma m0 m1 H₁
  obtain ⟨c₂, f₂, H₂⟩ := sz normalized_valuation_ratio_diophantine_approximation_and_valuation K c.N k f_preserves_bound (by have := J₀.sd.2.2.2; omega)
  obtain ⟨c₀, f₀, H₀⟩ : ∃ c₀ ≤ fast_growing_bounds_algebraic.A 250 normalized_valuation_ratio_diophantine_approximation_and_valuation, polynomial_growth_bound_approximation_growth_bounds c₀ fun W => (W + (2 * W ^ c₁ + m)) ^ c₂ :=
    ⟨(1 + (2 + 1 * c₁ + m + 1) + 1) * c₂, by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound, (polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.add (((polynomial_growth_bound_approximation_growth_bounds.const 2).mul (polynomial_growth_bound_approximation_growth_bounds.identity_is_polynomial_growth.pow c₁)).add (.const m))).pow c₂⟩
  refine ⟨A, inferInstance, inferInstance, R, τ, e', K, c₀, t, X.dom, X.loc, fun q => ?_, ⟨matrix_right_inverse, f₀⟩, fun f => (X.ev f).2, ht,
    ⟨I, (ev_of_matrix_det_eq_det R _).trans_ne vanishing_propagation⟩, fun q M p => ?_⟩
  · have := congrArg R.ev (he.symm.trans q)
    rw [map_smul, map_pow, map_zero] at this
    exact mul_ne_zero n0 (pow_ne_zero _ e0) this
  obtain ⟨d₁, p₁, b₁, j₁⟩ := integrality_bound_existence (H₁ (M + 1))
  have pp : 0 < d₁ * (q * m) := by positivity
  obtain ⟨d, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := H₂ A R _ {α // character_span_and_polynomial_separation D q α ∧ map_submodule_by_linear D α y = y ∧ fast_growing_bounds_algebraic.transcendence_flatness_framework.cyclic_vector_property_cartan_subalgebra_spectral (cyclotomic_field_class normalized_valuation_ratio_diophantine_approximation_and_valuation) q g₀ α} (fun i => e' * τ (t i)) (fun α => ψ α α.2.1.1 α.2.2.1)
    (fun α => G * le_pow_base_bound α.1 * B) z' M (2 * (M + q + 2) ^ c₁ + (q + m)) (fun α => s1 _ _ _) (integral_set_from_bound pp (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (b₁.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
        (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)) (by
      rintro x (o | rfl | ⟨α, r, s, rfl⟩)
      · exact (j₁ x o).up (dvd_mul_right _ _) pp
      · exact bounded_integral_element_bounded_integrality.up matrix_left_inverse ⟨d₁ * q, by ring⟩ pp
      obtain ⟨l, l1, choice_q_H_pi_bound⟩ := α.2.2.2.up unit_shift_lemma (B *ᵥ Pi.single s 1) (Λ s) (by
        rw [mulVec_mulVec, (X.iterated_power_tower_bounded_height_finiteness a₀ b₀).2.1, q_bracket_bound, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul]; rfl)
      have : (G * le_pow_base_bound α.1 * B) *ᵥ Pi.single s 1 = l • Pi.single s 1 := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, choice_q_H_pi_bound, mulVec_smul, mulVec_mulVec, X.gb.1, one_mulVec]
      rw [show (G * le_pow_base_bound α.1 * B) r s = l * (Pi.single s 1 : _ → ℂ) r from (congrFun (mulVec_single_one _ s) r).symm.trans (congrFun this r),
        Pi.single_apply]
      split_ifs
      · exact (mul_one l).symm ▸ bounded_integral_element_bounded_integrality.up l1 ⟨d₁ * m, by ring⟩ pp
      · exact (mul_zero l).symm ▸ zero_bounded_integral))
  have le : (2 : ℝ) ^ (M + (2 * (M + q + 2) ^ c₁ + (q + m)) + 2) ^ c₂ ≤ 2 ^ (M + q + 2) ^ c₀ :=
    pow_le_pow_right₀ one_le_two (le_of_eq_of_le (congrArg (· ^ c₂) (by ring)) (H₀ _ (by omega)))
  refine ⟨d, u1, double_submodule_via_product.trans le, fun x o => (triple_product_of_t_minus_one_is_zero x (o.imp_right ?_)).imp_right (And.imp_right fun q τ => (q τ).trans le)⟩
  rintro ⟨⟨f, α, a, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩, w', n', rfl⟩
  refine ⟨(⟨α, one_le_I_one, one_le_two_pow_nat⟩, a), w', n', congrArg _ ?_⟩
  obtain ⟨M', -, d', f₂, -⟩ := existence_of_divisibility_bound c lv wo sl w one_le_I_one.1
  have f₀ : ∀ i, D.symplectic_change_of_basis M' k ((coefficient_true_branch C ∘ a.1) i) := fun i => divisibility_preserves_modular_property lv d' (componentwise_preserves_property w (a.1 i))
  have tt : Subtype.val ∘ t = coefficient_true_branch C := funext ht
  let w₁ : symplectic_family_condition D := ⟨_, (iterated_product_property c wo (product_update_split _ f₀ (f₂ a.2.2) a.2.1)).1⟩
  let w₂ : symplectic_family_condition D := ⟨_, (iterated_product_property c wo f₀).1⟩
  have e1 := X.log_ratio_expr he (Function.update (t ∘ a.1) a.2.1 ⟨_, (f₂ a.2.2).1⟩) w₁ (congrArg (taylor_determinant c)
    ((Function.comp_update Subtype.val _ _ _).trans (by rw [← Function.comp_assoc, tt])).symm)
  have e2 := X.log_ratio_expr he (t ∘ a.1) w₂ (congrArg (taylor_determinant c) (congrArg (· ∘ a.1) tt).symm)
  obtain rfl : f = z • (w₁ * w₂ ^ (k - 1)) := Subtype.ext positive_definite_preserved_by
  refine Eq.trans ?_ (congrArg₂ (fun u v => z' • (u * v ^ (k - 1))) ((congrArg (fun F => (R.ideal_map_preservation F).det)
    ((congrArg (Function.update _ _) (s2 α one_le_I_one.1 one_le_two_pow_nat.1 a.2.2 ⟨_, (f₂ a.2.2).1⟩ rfl).symm).trans
      (Function.comp_update (fun f => e' * τ f) (t ∘ a.1) _ _).symm)).trans e1) e2).symm
  change e' ^ ((c.N + 1) * k + 1) * τ (z • (w₁ * w₂ ^ (k - 1))) = _
  generalize (c.N + 1) * k + 1 = j at hz ⊢
  rw [he, smul_pow, ← pow_mul, mul_decompose_succ w.1, smul_pow, smul_mul_smul_comm, ← pow_succ', Nat.sub_add_cancel w.1, smul_smul, hz,
    div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) weight_bound_mul)), map_smul, smul_mul_smul_comm, mul_comm z, map_mul, map_pow]
  exact congrArg _ (by ring)
end almost_complex_lattice_automorphic.transcendence_flatness_framework.P
