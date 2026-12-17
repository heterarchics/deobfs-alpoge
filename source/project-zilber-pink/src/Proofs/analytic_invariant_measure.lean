import Proofs.jacobian_inverse_subalgebra
import Proofs.analytic_branch_covering
set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.A
open Matrix Complex Filter Topology Metric almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (matrix_analytic_on algebraic_dependence_symmetric_matrix_foundation matrix_meromorphic_entries)
open almost_complex_lattice_automorphic.group_action_analytic_solution hiding proper_analytic_action_data analytic_connection_data
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
variable {D : data_bundle_almost_complex_lattice_automorphic} {c : chart_data_structure D} {M : ℕ} {a : D.tag_of M → (Fin c.N → ℂ) → Fin c.N → ℂ}

theorem existence_of_analytic_functions_G_h (intertwining_smul : matrix_entrywise_analytic_complex_structure_analytic_matrices.equivariance_of_matrix_family) (product_height : m_property) (growth_rate_existence : jacobian_determinant_bound_group_action_analytic_solution) {ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation} (pair_relation_preserves_integrality : compatible_polynomial_data c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation)
    (h₁ : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ AnalyticAt ℂ (a γ) v) {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {𝒯} (hM : 0 < M)
    (h3 : 3 ∣ M) (hB : D.Base M θ 𝒯) (c₀ : κ) (f : Fin c.N → κ) {v1} (hv1 : v1 ∈ c.Ω) :
    ∃ (G : (Fin c.N → ℂ) → sq_matrix D.n ℂ) (h : (Fin c.N → ℂ) → ℂ), matrix_analytic_on ℂ G {v ∈ c.Ω | θ (c.pt v) c₀ ≠ 0} ∧ AnalyticOnNhd ℂ h c.Ω ∧
      (∀ v ∈ c.Ω, (1 - D.filter_add_step (c.pt v)) * G v * D.filter_add_step D.y₀ = 0 ∧ ∀ γ, G (a γ v) = integer_cast_bound_at_level D γ.1 * G v) ∧
      (θ (c.pt v1) c₀ ≠ 0 → IsUnit (twisted_discriminant (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v1).det → h v1 ≠ 0) ∧
      (∀ v ∈ c.Ω, h v ≠ 0 → IsUnit (twisted_discriminant (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
        IsUnit (G v).det) ∧ ∀ k i l, ∃ Q Q' : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, h v ≠ 0 →
        AnalyticAt ℂ (fun y => inverse_jacobian_column (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) G k y i l) v ∧
        MvPolynomial.eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt v)) Q' ≠ 0 ∧
        inverse_jacobian_column (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) G k v i l =
          MvPolynomial.eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt v)) Q * (MvPolynomial.eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt v)) Q')⁻¹ := by
  obtain ⟨𝓗, hH, shift_deriv, -, jet_implies⟩ := product_height D c
  have pi_type_subset := fun v boolean_component_weight => (c.bij.1 v boolean_component_weight).1
  have analytic : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((jet_implies _).1 ((hH F).1 h).1).congr c.op.1 fun v boolean_component_weight => congrArg F (c.bij.1 v boolean_component_weight).2
  have up : ∀ φ ∈ D.tempered_analytic_functions, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (membership_preserved_on_X h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have f1 : ∀ {w φ}, D.symplectic_change_of_basis M w φ → equivariant_function_weight a 𝓗 w fun v => φ (c.pt v) := fun {_ φ} h => ⟨up _ h.1, fun γ v boolean_component_weight =>
    (congrArg φ (pair_relation_preserves_integrality.scaled_y0 γ boolean_component_weight)).trans (h.2 _ γ.2 _ (pi_type_subset v boolean_component_weight))⟩
  obtain ⟨k₀, kappa_injective, full⟩ := hB.full
  have f2 : ∀ {w F}, equivariant_function_weight a 𝓗 (k₀ * w) F → ∃ Q : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      F v = θ (c.pt v) c₀ ^ w * MvPolynomial.eval (matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt v)) Q := fun {w F} x => by
    obtain ⟨Q, q_bracket_bound, pm_identity⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x.1, fun γ hγ y hy => by
      have := x.2 ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      rwa [(pair_relation_preserves_integrality.1 _ _).1, (c.bij.2 y hy).2.1] at this⟩
    refine ⟨Q, fun v boolean_component_weight n => ?_⟩
    rw [← theta_series_lie_algebra.good_uniformization_hypotheses.hom_preserves_smul q_bracket_bound, ← congrArg F (c.bij.1 v boolean_component_weight).2, pm_identity _ (pi_type_subset v boolean_component_weight)]
    exact congrArg (MvPolynomial.eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)
  have h_fintype : ∀ k, D.symplectic_change_of_basis M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have term_frggho : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.twisted_determinant (integer_cast_bound_at_level D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => (f1 (h_fintype k)).2
  have h_aeval := fun k => (f1 (h_fintype k)).1
  have ring_int_embedding : ∀ γ : D.tag_of M, ∀ v ∈ c.Ω, D.twisted_determinant (integer_cast_bound_at_level D γ.1) (c.pt v) ≠ 0 := fun γ v boolean_component_weight z => hB.model.ne _ (pi_type_subset _ (h₁ γ v boolean_component_weight).1)
    (funext fun k => (term_frggho k γ v boolean_component_weight).trans (by rw [z, zero_pow kappa_injective.ne', zero_mul]; rfl))
  obtain ⟨j, tower_fixed_subgroup, g1, g2, eta2_over_eta3_cubed⟩ := ((tendsto_id.const_mul_atTop' kappa_injective).eventually (intertwining_smul D M hM h3 _ (pi_type_subset _ hv1))).exists
  have analytic_zeta_polynomial_dependence_result : ∀ γ, ∀ v ∈ c.Ω, tower_fixed_subgroup (c.pt (a γ v)) = D.twisted_determinant (integer_cast_bound_at_level D γ.1) (c.pt v) ^ (k₀ * j) • (integer_cast_bound_at_level D γ.1 * tower_fixed_subgroup (c.pt v)) :=
    fun γ v boolean_component_weight => (congrArg tower_fixed_subgroup (pair_relation_preserves_integrality.scaled_y0 γ boolean_component_weight)).trans ((eta2_over_eta3_cubed _ (pi_type_subset v boolean_component_weight)).2 _ γ.2)
  have mG : matrix_meromorphic_entries 𝓗 fun v => tower_fixed_subgroup (c.pt v) := fun i l => up _ (g1 i l)
  obtain ⟨special_element_condition_special_element_closure_congruence, twist_map, embed_torsion⟩ : ∃ special_element_condition_special_element_closure_congruence, equivariant_function_weight a 𝓗 ((c.N + 1) * k₀ + 1) special_element_condition_special_element_closure_congruence ∧ ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      special_element_condition_special_element_closure_congruence v = θ (c.pt v) c₀ ^ (c.N + 1) * (twisted_discriminant (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det :=
    ⟨_, f1 (growth_rate_existence D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => h_fintype _), fun v boolean_component_weight n => by
      rw [(c.bij.1 v boolean_component_weight).2]
      exact jacobian_determinant_formula_approximation_data_main (analytic _ (h_aeval c₀) v boolean_component_weight) (fun k => analytic _ (h_aeval (f k)) v boolean_component_weight) n rfl fun _ => rfl⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero kappa_injective.ne'
  obtain ⟨h, w, paired_weight_bracket_h_e_op_o, paired_weight_bracket_h_e_o⟩ : ∃ h w, equivariant_function_weight a 𝓗 ((k' + 1) * w) h ∧
      ∀ v, h v = (tower_fixed_subgroup (c.pt v)).det ^ 2 * θ (c.pt v) c₀ * special_element_condition_special_element_closure_congruence v ^ (k' + 1) :=
    ⟨_, j * (D.n * 2) + 1 + ((c.N + 1) * (k' + 1) + 1), _root_.cast (congrArg (equivariant_function_weight a 𝓗 · _) (by ring))
      (((equivariant_function_weight.det mG analytic_zeta_polynomial_dependence_result).mul (f1 (h_fintype c₀))).mul (twist_map.pow (k' + 1))), fun _ => rfl⟩
  clear f1 h_fintype full hH jet_implies up intertwining_smul product_height growth_rate_existence
  obtain ⟨𝓠, le, q_bracket_bound, pm_identity⟩ := uniform_ratio_holds c.op.1 analytic shift_deriv paired_weight_bracket_h_e_op_o.1
  obtain ⟨m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := subalgebra_membership_main (j := j) (G := fun v => tower_fixed_subgroup (c.pt v)) (fun φ x => (q_bracket_bound φ x).2.1) pm_identity (le (h_aeval c₀))
    (fun k => le (h_aeval (f k))) (fun i l => le (mG i l)) (le twist_map.1) paired_weight_bracket_h_e_o embed_torsion
  have n1 : ∀ v, h v ≠ 0 → θ (c.pt v) c₀ ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (paired_weight_bracket_h_e_o v ▸ n))
  have shift_two : ∀ v ∈ c.Ω, h v ≠ 0 → (θ (c.pt v) c₀ ^ j ≠ 0 ∧ (tower_fixed_subgroup (c.pt v)).det ≠ 0) ∧
      IsUnit (twisted_discriminant (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
      IsUnit ((θ (c.pt v) c₀ ^ j)⁻¹ • tower_fixed_subgroup (c.pt v)).det := fun v boolean_component_weight n => by
    have x := pow_ne_zero j (n1 v n)
    have y := n1 v n
    rw [paired_weight_bracket_h_e_o, embed_torsion v boolean_component_weight y] at n
    have z := (pow_ne_zero_iff two_ne_zero).1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
    exact ⟨⟨x, z⟩, (right_ne_zero_of_mul ((pow_ne_zero_iff k'.succ_ne_zero).1 (right_ne_zero_of_mul n))).isUnit,
      ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero x)) z)).isUnit⟩
  have integer_null_vector_existence_result : ∀ γ, ∀ y ∈ c.Ω, (θ (c.pt (a γ y)) c₀ ^ j)⁻¹ • tower_fixed_subgroup (c.pt (a γ y)) = integer_cast_bound_at_level D γ.1 * (θ (c.pt y) c₀ ^ j)⁻¹ • tower_fixed_subgroup (c.pt y) :=
    fun γ y hy => by
      rw [analytic_zeta_polynomial_dependence_result γ y hy, term_frggho c₀ γ y hy, mul_pow, ← pow_mul, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ (pow_ne_zero ((k' + 1) * j) (ring_int_embedding γ y hy))]
  refine ⟨fun v => (θ (c.pt v) c₀ ^ j)⁻¹ • tower_fixed_subgroup (c.pt v), h, fun i l v boolean_component_weight =>
    ((analytic _ (pow_mem (h_aeval c₀) j) v boolean_component_weight.1).inv (pow_ne_zero j boolean_component_weight.2)).mul (analytic _ (mG i l) v boolean_component_weight.1), analytic _ paired_weight_bracket_h_e_op_o.1,
    fun v boolean_component_weight => ⟨by rw [mul_smul_comm, smul_mul_assoc, (eta2_over_eta3_cubed _ (pi_type_subset v boolean_component_weight)).1, smul_zero], (integer_null_vector_existence_result · v boolean_component_weight)⟩, fun x y => ?_,
    fun v boolean_component_weight n => (shift_two v boolean_component_weight n).2, fun k i l => ?_⟩
  · rw [paired_weight_bracket_h_e_o, embed_torsion v1 hv1 x]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) x) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ x) y.ne_zero))
  obtain ⟨a1, -, e, F, mF, lift_upper_half_plane⟩ := q_bracket_bound _ (ad_J_is_idempotent_cubed k i l)
  obtain ⟨Q', p2⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ paired_weight_bracket_h_e_op_o.pow (e + 1))
  obtain ⟨Q, p1⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ paired_weight_bracket_h_e_op_o.rational_num_bound mF lift_upper_half_plane fun γ v boolean_component_weight n => by
    have n' : h (a γ v) ≠ 0 := (paired_weight_bracket_h_e_op_o.2 γ v boolean_component_weight).trans_ne (mul_ne_zero (pow_ne_zero _ (ring_int_embedding γ v boolean_component_weight)) n)
    have k := fun u hu z => And.intro (shift_two u hu z).2.1 (And.intro (shift_two u hu z).2.2
      (And.intro (fun k => (q_bracket_bound _ (m1 k)).1 u hu z) fun i l => (q_bracket_bound _ (double_poly_map i l)).1 u hu z))
    refine ⟨(h₁ γ v boolean_component_weight).1, n', congrFun (congrFun (inverse_jacobian_column_invariance (z := integer_cast_bound_at_level D γ.1) (h₁ γ v boolean_component_weight).2.differentiableAt
      (by rintro _ (rfl | rfl); exacts [k _ boolean_component_weight n, k _ (h₁ γ v boolean_component_weight).1 n'])
      (mem_of_superset (c.op.1.mem_nhds boolean_component_weight) fun y hy => ⟨integer_null_vector_existence_result γ y hy, fun k => ?_⟩) _) i) l⟩
    beta_reduce
    rw [term_frggho _ γ y hy, term_frggho _ γ y hy, mul_div_mul_left _ _ (pow_ne_zero _ (ring_int_embedding γ y hy))])
  refine ⟨Q, Q', fun v boolean_component_weight n => ?_⟩
  have nz := right_ne_zero_of_mul ((p2 v boolean_component_weight (n1 v n)).symm.trans_ne (pow_ne_zero (e + 1) n))
  refine ⟨a1 v boolean_component_weight n, nz, (eq_mul_inv_iff_mul_eq₀ nz).2 (mul_left_cancel₀ (pow_ne_zero (w * (e + 1)) (n1 v n)) ?_)⟩
  rw [← p1 v boolean_component_weight (n1 v n), mul_left_comm, ← p2 v boolean_component_weight (n1 v n), Pi.mul_apply, Pi.pow_apply, ← lift_upper_half_plane v boolean_component_weight n, pow_succ, mul_assoc]

theorem existence_of_invariant_measure_C (ch : N.arc_relation_property) (aut : N.structural_axioms) (intertwining_smul : matrix_entrywise_analytic_complex_structure_analytic_matrices.equivariance_of_matrix_family) (product_height : m_property) (growth_rate_existence : jacobian_determinant_bound_group_action_analytic_solution) : minimal_model_quantifier fun D M g pt _ _ =>
    ∀ (κ : Type) [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) 𝒯 (U : group_action_analytic_solution.proper_analytic_action_data g (Option κ)) P c₀ (f : group_action_analytic_solution.finset_inr_univ g → κ), 0 < M → 3 ∣ M → D.Base M θ 𝒯 →
    group_action_analytic_solution.ideal_is_prime_zero_locus U P → (∀ v ∈ U.Ω, θ (pt v) c₀ ≠ 0 ∧ ∀ k, U.x v (some k) = matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (pt v) k) → ∀ v1 ∈ U.Ω,
      Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v1) → ∃ C : group_action_analytic_solution.analytic_connection_data U v1, (C.f = fun p => some (f p)) ∧
        C.μ = 1 ∧ ∀ γ, ∀ v ∈ U.Ω, C.tower_fixed_subgroup (group_action_analytic_solution.extend_action γ v) = group_action_analytic_solution.coord_is_special ℂ γ * C.tower_fixed_subgroup v := by
  intro D c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ pair_relation_preserves_integrality κ _ θ 𝒯 U P c₀ f hM h3 hB hP hU v1 hv1 inj
  have sub : ∀ v ∈ U.Ω, v ∈ c.Ω := U.unit_sum_preservation_hypothesis_r3 1 (one_mem _)
  obtain ⟨G, h, a1, a3, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := existence_of_analytic_functions_G_h intertwining_smul product_height growth_rate_existence pair_relation_preserves_integrality
    (fun γ v boolean_component_weight => ⟨((h₁ v boolean_component_weight).2 γ).1, ((h₁ v boolean_component_weight).2 γ).2.1⟩) hM h3 hB c₀ f (sub _ hv1)
  have coordinate_condition_implies_unit_variable : ∀ v ∈ U.Ω, ∀ k w, fderiv ℂ (fun y => U.x y (some (f k))) v w =
      (twisted_discriminant (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v *ᵥ w) k := fun v boolean_component_weight k w =>
    (DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (mem_of_superset (U.isOpen.mem_nhds boolean_component_weight)
      fun y hy => (hU y hy).2 (f k))) w).trans (fderiv_x_eq_matrix_vec_mul (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v w k)
  have decomposition_preserved_under_polynomial_op : ∀ v ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v) ↔
      IsUnit (twisted_discriminant (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det := fun v boolean_component_weight => by
    rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (U.analytic v boolean_component_weight) _).differentiableAt, ← isUnit_iff_isUnit_det,
      ← mulVec_injective_iff_isUnit]
    exact iff_of_eq (congrArg _ (funext fun w => funext fun k => coordinate_condition_implies_unit_variable v boolean_component_weight k w))
  have al : ∀ l, algebraic_dependence_symmetric_matrix_foundation {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => U.x v l := fun l =>
    (etale_nonvanishing_coefficient finite_algebraic_independence_extraction_theorem common_multiple_existence_proof lifting_property_holds_group_action_analytic_solution prime_ideal_projection_property_holds_group_action_analytic_solution analytic_section_property_holds_group_action_analytic_solution _ _ U P (fun p => some (f p)) hP l).imp fun _ z => ⟨z.1, fun v boolean_component_weight => z.2 v boolean_component_weight.1⟩
  have eq : ∀ γ, ∀ v ∈ U.Ω, G (group_action_analytic_solution.extend_action γ v) = group_action_analytic_solution.coord_is_special ℂ γ * G v := fun γ v boolean_component_weight => by
    rw [extend_action_on_domain γ (sub v boolean_component_weight)]
    exact ((bound_iterated v (sub v boolean_component_weight)).2 γ).trans (congrArg (fun z : sq_matrix D.n ℤ => z.map (Int.cast : ℤ → ℂ) * G v) (pair_relation_preserves_integrality.1 γ v).2.symm)
  refine ⟨⟨G, 1, fun p => some (f p), {v ∈ U.Ω | h v ≠ 0}, _, fun i l v boolean_component_weight => a1 i l v ⟨sub v boolean_component_weight, (hU v boolean_component_weight).1⟩,
    fun γ _ v boolean_component_weight => ⟨1, one_ne_zero, (eq γ v boolean_component_weight).trans (one_smul _ _).symm⟩,
    fun v boolean_component_weight => ?_, isOpen_iff_mem_nhds.2 fun v boolean_component_weight => Filter.Eventually.and (U.isOpen.mem_nhds boolean_component_weight.1)
      ((a3 v (sub v boolean_component_weight.1)).continuousAt.eventually_ne boolean_component_weight.2), ⟨hv1, k_leq_R_bound (hU _ hv1).1 ((decomposition_preserved_under_polynomial_op _ hv1).1 inj)⟩, fun _ boolean_component_weight => boolean_component_weight.1,
    fun v boolean_component_weight => (decomposition_preserved_under_polynomial_op v boolean_component_weight.1).2 (card_le_two_pow_T v (sub v boolean_component_weight.1) boolean_component_weight.2).1, analyticOnNhd_const,
    fun v boolean_component_weight => ⟨one_ne_zero, (card_le_two_pow_T v (sub v boolean_component_weight.1) boolean_component_weight.2).2.ne_zero⟩, fun k i l v boolean_component_weight => (block_matrix_assembly k i l).elim fun _ x => x.elim fun _ y =>
      (y v (sub v boolean_component_weight.1) boolean_component_weight.2).1, fun v boolean_component_weight z => ?_, al, fun k i l => ?_⟩, rfl, rfl, eq⟩
  · have e := (bound_iterated v (sub v boolean_component_weight)).1
    have boolean_component_weight := sub v boolean_component_weight
    change (1 - D.filter_add_step D.y₀) * bounded_degree_condition_witness_weighted_valuation.map (MvPolynomial.eval v) * G v * D.filter_add_step D.y₀ = 0
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    rw [(pair_relation_preserves_integrality.2 v).2, ← c.co boolean_component_weight, mul_assoc, e, ← mul_assoc, chordal_function_identity ch aut (c.bij.1 v boolean_component_weight).1, zero_mul]
  · simp only [Pi.one_apply, _root_.inv_one, one_smul]
    exact (inverse_matrix_decomposition (card_le_two_pow_T v (sub v boolean_component_weight.1) boolean_component_weight.2).1 (card_le_two_pow_T v (sub v boolean_component_weight.1) boolean_component_weight.2).2 z).trans
      (congrArg _ (Finset.sum_congr rfl fun k _ => congrArg (· • _) (coordinate_condition_implies_unit_variable v boolean_component_weight.1 k z).symm))
  · obtain ⟨Q, Q', p⟩ := block_matrix_assembly k i l
    obtain ⟨r1, -, r2, minimum_exponential_sum_implies_zero_derivative, -⟩ := test_function_index_definition _ _ {v ∈ U.Ω | h v ≠ 0} fun v p => U.x v (some (f p))
    have ar : ∀ k, algebraic_dependence_symmetric_matrix_foundation {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => matrix_quadratic_form_bounds.F.proportional_entries_from θ c₀ (c.pt v) k := fun k =>
      (al (some k)).imp fun _ z => ⟨z.1, fun v boolean_component_weight => (congrArg _ ((hU v boolean_component_weight.1).2 k).symm).trans (z.2 v boolean_component_weight)⟩
    exact (r2 _ _ (r1 _ _ Q ar) (minimum_exponential_sum_implies_zero_derivative _ (r1 _ _ Q' ar) fun v boolean_component_weight => (p v (sub v boolean_component_weight.1) boolean_component_weight.2).2.1)).2.imp fun R z =>
      ⟨z.1, fun v boolean_component_weight => (congrArg _ (p v (sub v boolean_component_weight.1) boolean_component_weight.2).2.2).trans (z.2 v boolean_component_weight)⟩
end automorphic_transfer_framework.A
