import Proofs.coprime_approximation_p_adic
import Proofs.bounded_field_degree_2
import Proofs.tower_positive_condition_4
import Proofs.lifting_approximation_properties
import Proofs.topological_ring_prop
import Proofs.frobenius_lift_compatibility
import Proofs.tower_positive_condition
import Proofs.p_adic_matrix_integrality
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.is_pull_family
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound Over renaming_disjoint_prop map_int_to_rat)
variable {p d N M M' : ℕ} [Fact p.Prime] {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {α α' β β' : sq_matrix D.n ℚ} {e : p_adic_data_structure D 𝒞 p} {E E' Z Z' : symplectic_change_of_basis e}
  {y : vec_2 D.n ℝ} {b : partition_data e (3 * M)} {b' : partition_data e (3 * M')} {n n' : arithmetic_galois_representation_data e} {x : ℂ}
section
variable (h3 : 3 < p) (up : matrix_degree_bounded.ultrafilter_limit_structure_probabilistic_independence_bounds_3 e.𝒜)
include h3 up
end
def transfer_condition_matrix_integrality_p_adic : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 11)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {D _ p _} e _ => (∀ N α y β β' α', hypothesis_structure_nonzero_weights e N α y → matroid_structure_entropy_decomposition_determinant_4 D p β → matroid_structure_entropy_decomposition_determinant_4 D p β' → α' * β = β' * α →
    multiplier_structure D D (p ^ (2 * N)) α' → matrix_degree_bounded.Eqv p 3 α' 1 → hypothesis_structure_nonzero_weights e N α' (transpose_2 β y)) ∧
  ∀ N α β y, hypothesis_structure_nonzero_weights e N α (transpose_2 β y) → matroid_structure_entropy_decomposition_determinant_4 D p β → ∃ β' α₀, matroid_structure_entropy_decomposition_determinant_4 D p β' ∧ β' * α₀ = α * β ∧ hypothesis_structure_nonzero_weights e N α₀ y
theorem weight_four_implies_result (existence_of_torsion_free_subalgebra : step10_commutation_factorization) (gp : unit_group_and_sato_tate_property_p_adic_valuation_galois_2) : transfer_condition_matrix_integrality_p_adic := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up ( inductive_step_combine_two existence_of_torsion_free_subalgebra <| inductive_step_combine_two gp <| base_case_30_times_one fun D C p _ e _ h3 _ gp _ existence_of_torsion_free_subalgebra => by
  refine (fun h k => ⟨h, k h⟩ : _ → (_ → _) → _) (fun N α y β β' α' g k k' q h v => ?_) fun t N α β y g k => ?_
  · have c := Nat.coprime_one_left p
    have i := e.extract_witness_from_existential_bounded_field_degree_framework _ _ _ k.choose_spec.2 (main_construction_properties_matrix_integrality_p_adic g).2.1
    obtain ⟨a, m, ξ, E, o⟩ := e.full_system_cond.cover 1 _ c i
    obtain ⟨a', m', index_map_2, E', o'⟩ := e.full_system_cond.cover 1 _ c (e.extract_witness_from_existential_bounded_field_degree_framework _ _ _ h i)
    obtain ⟨U, x, x', Γ, f, z, s, rfl, rfl, t⟩ := existence_of_torsion_free_subalgebra N α y β β' α' g k k' q h 1 c a m a' m' ξ index_map_2 E E' o o'
    exact ⟨v, 1, c, a, m, a', m', U, x, x', Γ, f, z, s, t⟩
  have h := (main_construction_properties_matrix_integrality_p_adic g).1
  have b := k.choose_spec.2
  obtain ⟨-, d, β', c, b', u⟩ := gp.2.2.1 _ (alpha_construction_in_target_set (mul_integral_extension_automorphism_3 h b))
  have k' : matroid_structure_entropy_decomposition_determinant_4 D p β' := ⟨d, c, b'⟩
  rw [det_inv_eq_inv_det b', ← map_preserves_multiplication_p_adic_valuation_galois_2] at u
  have := t N α _ _ _ (β'⁻¹ * (α * β)) g (inverse_preserves_p_adic_condition k) (inverse_preserves_p_adic_condition k') (by rw [mul_assoc, mul_assoc, right_inv_2 b, mul_one])
    (p_power_coprime_condition e.w (mul_integral_extension_automorphism_3 (inv_integral_extension_automorphism b') (mul_integral_extension_automorphism_3 h b)) u (by
      rw [mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, ← mul_smul_comm, ← smul_mul_assoc]
      exact (p_adic_condition_implies_v_membership _ (inverse_preserves_p_adic_condition k')).mul ((scaled_alpha_in_v _ h).mul (p_adic_condition_implies_v_membership _ k))) (by
      rw [inv_eq_right_inv (algebraic_group_decomposition.differential_order.product_of_inverses (left_inv_2 b') (algebraic_group_decomposition.differential_order.product_of_inverses (right_inv_2 h) (right_inv_2 b))), mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, ← smul_mul_assoc, ← mul_smul_comm]
      exact ((p_adic_condition_implies_v_membership _ (inverse_preserves_p_adic_condition k)).mul (scaled_alpha_in_v _ (inv_integral_extension_automorphism h))).mul (p_adic_condition_implies_v_membership _ k'))) (equiv_from_data three_pos (by rw [map_preserves_one_p_adic_valuation_galois_2]; exact u.2.1))
  rw [← hom_composition_action, left_inv_2 b, hom_identity_action] at this
  exact ⟨β', _, k', by rw [← mul_assoc, right_inv_2 b', one_mul], this⟩)
def approximation_condition_matrix_integrality_p_adic : Prop := tower_positive_condition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 25)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun {D _ p _} e _ => ∀ N E₀, triangular_group_structure e E₀ → ∀ n ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N,
  ∃ α, hypothesis_structure_nonzero_weights e N α D.y₀ ∧ main_hypothesis_bundle_derivations_valuations_frobenius α (matrix_to_complex e n * E₀) (p ^ (2 * N))
theorem approximation_condition_from_global_hypotheses (w : loc_global_hypotheses) (twisted_eval_hom : p_henselian_ring_conditions) (matrix_map_K_to_C : lift_consistency_property) (cn : existence_and_uniqueness_of_lifts) (nb : proposition_param_7) (pair_relation_preserves_integrality : step21_universal_property) (ge : step24_n_th_element_existence) (theta_specialization : step9_adic_completeness_transfer) (tr : transfer_condition_matrix_integrality_p_adic) : approximation_condition_matrix_integrality_p_adic := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up (
  inductive_step_combine_two matrix_map_K_to_C <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 cn)) <| inductive_step_combine_two nb <| inductive_step_combine_two pair_relation_preserves_integrality <| inductive_step_combine_two ge <| inductive_step_combine_two theta_specialization <| inductive_step_combine_two tr <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 main_prop_holds_for_std_structure)) <|
    base_case_30_times_one fun D C p _ e _ h3 _ K _ tr _ theta_specialization _ ge _ pair_relation_preserves_integrality _ nb _ cn _ matrix_map_K_to_C N E₀ scaling_factor_existence n hn => by
  have c := Nat.coprime_one_left p
  have W := option_degree_weight w e.toLoc
  obtain ⟨-, nat_poly_bound_growth_bound_predicates, -, card_le_g, -⟩ := w.2 p e.toLoc
  obtain ⟨-, -, -, ⟨i, ch, -⟩, -⟩ := e.M_of.gamma_component_divisibility.2
  obtain ⟨a₀, m₀, poly_family, F, orthogonal_pair_l⟩ := e.full_system_cond.cover 1 _ c ⟨i, ch⟩
  obtain ⟨φ₀, l₀⟩ := (matrix_map_K_to_C _ a₀ m₀).1
  have t := (hom_identity_action D.y₀).symm
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨F', o⟩, -, l, fl⟩ := e.full_system_cond.can _ a₀ m₀ φ₀ poly_family _ F l₀ orthogonal_pair_l (e.full_system_cond.hs _ a₀ m₀ φ₀ 1 1 poly_family F l₀ c positive_d (t ▸ orthogonal_pair_l))
  have ok := ((matrix_map_K_to_C _ a m).2 φ l).1
  obtain ⟨x₀, -, rfl, -⟩ := scaling_factor_existence.2 1 c a m 1 ξ F' base_case_property_pade_approximation_main (t ▸ o)
  obtain ⟨-, ⟨U, x, n1, shift_two⟩, degree_triple⟩ := nb 1 c a m
  obtain ⟨y, -⟩ := shift_two e.W (.id _) x₀ nat_poly_bound_growth_bound_predicates.2 ⟨_, _, _, o, fun c _ => ⟨_, rfl, rfl⟩⟩
  obtain ⟨J, I, π, ⟨h1, h2, -, h4⟩, -, -⟩ := (degree_triple U x n1).2.2 φ (4 * N + 1) l (map_commutes_with_special_element x ▸ (unit_under_regular_and_weight_conditions (dot_product_bounded_by_one e.toapprox_condition_A) a.list_to_fin_function ok.wn fun i j h =>
    fl i j (by
      have := e.hH.2.2 i
      have := e.hH.2.2 j
      rw [Fin.lt_def]
      omega)).map x)
  have pt : ∀ {V : p_ring e} {𝒪}, V.is_clearable_by_scaling 𝒪 → ¬ (p : V.S) ∣ 1 → ∃ z, z ∈ 𝒪 := fun h k => by_contra fun q => k (h 1 fun z _ o => (q ⟨z, o⟩).elim)
  have p_is_nonunit : ∀ {A : Type} [CommRing A], (project_onto_lie_g p A).IsPrime → ¬ (p : A) ∣ 1 := fun h k =>
    h.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 k))
  obtain ⟨z₀, -⟩ := pt (twisted_eval_hom p _ _ J W).2.2.2.1 fun k => p_is_nonunit W.2.2.1.isPrime (map_one y ▸ map_dvd_2 y (h4 1 (by rwa [map_one])))
  obtain ⟨V₀, π₀, -, g1, g2, -⟩ := swap_sum_components W twisted_eval_hom nat_poly_bound_growth_bound_predicates.2 W.2.2.1.isPrime z₀
  have pl := fun U I => ((cn _ _ _ ok e.W rfl e.sigma_on_W U W card_le_g).2 (4 * N + 1) I).1
  obtain ⟨I₀, -, i_two_ge_one, -⟩ := pl J I V₀ π₀ g1
  obtain ⟨a', κ, V, π', x', g, ⟨m', h_m_prime_bound, s1, s2, fa⟩, good_dim⟩ := ge N 1 c a m V₀ φ I₀ l (by rw [i_two_ge_one, h2]; exact (n1.pull h1).pull g1) g2 n hn
  obtain ⟨I₁, -, delta_x_expansion_sum, delta_eq_difference, -⟩ := pl V₀ I₀ V π' s1
  rw [← delta_x_expansion_sum, ← delta_eq_difference] at fa
  obtain ⟨z, s, β, E, ε, bilinear_subadditivity, v, rfl, cp⟩ := pt (pair_relation_preserves_integrality _ E₀ scaling_factor_existence 1 c a m V φ I₁ l fa.nb.1 1 ⟨one_mem _, map_one e.sigma_on_W.mapMatrix⟩) (p_is_nonunit good_dim)
  obtain ⟨α, y, -, t⟩ := (theta_specialization 1 c a m a' m' N κ V _ x' _ fa).2.2.2.2.1 _ (inclusion_comp_simplification s)
  obtain ⟨γ, -, t⟩ := existence_of_scaling_element_pade_approximation_main (fun _ => modular_set_implies_condition h_m_prime_bound) t v
  obtain ⟨-, t2, E₁, E', v₁, v₂, q⟩ := id t
  obtain ⟨β', α₀, k', r, h_mu_property⟩ := tr.2 N _ β _
    ⟨equivalence_mod_three dvd_rfl h_m_prime_bound t, 1, c, a, m, a', m', V, _, x', _, fa.congr_pred (relation_M_symmetric t2), z, s, relation_invariant_under_field_extension (relation_M_symmetric t2) t⟩ bilinear_subadditivity
  refine ⟨α₀, h_mu_property, β', k', 1, c, a', m', _, E', by rwa [r, hom_composition_action], ?_⟩
  obtain ⟨n', -, a1⟩ := invertibility_power_p (K _ e.W (wronskian_growth_bound e.w e.K.subtype)).1 hn
  obtain ⟨k, u, a2⟩ := unit_factorization_of_n_times_epsilon nat_poly_bound_growth_bound_predicates a1 (I₁.fr.1.1.1.map z.mapMatrix) cp
  rw [one_mul] at a2
  change _ = matrix_to_complex e (Matrix.map _ z) * E₁ at q
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, s, unique_idempotent_eigenvalue_bounds h3 dvd_rfl v₁ v, mul_assoc, transform_mul_action, Matrix.mul_assoc] at q
  rw [r, mul_integral_extension_automorphism_4 _ β, ← Matrix.mul_assoc E', ← Matrix.smul_mul, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc (matrix_to_complex e n), ← transform_mul_action, a2, transform_mul_action k,
    Matrix.mul_assoc (matrix_to_complex e k)]
  exact ((unit_scaling_preserves_V u).symm.trans (unit_scaling_preserves_V (s2.1.map z.mapMatrix))).mul _)
theorem uniqueness_up_to_scalar_from_transfer_and_approximation (w : loc_global_hypotheses) (shifted_finsupp_construction : finite_generation_property_pade_approximation_main) (scaling_factor_existence : step7_existence_of_E0) (to_onnf_abbrev : step11_p_adic_conjugation_property) (up : topological_ring_prop) (tr : transfer_condition_matrix_integrality_p_adic) (trace_zero_sl2_subalgebra : approximation_condition_matrix_integrality_p_adic) : step26_uniqueness_up_to_scalar := almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.tower_positive_condition.up (
  inductive_step_combine_two (strengthen_to_pade_approximation_main_2 shifted_finsupp_construction) <| inductive_step_combine_two scaling_factor_existence <| inductive_step_combine_two to_onnf_abbrev <| inductive_step_combine_two up <| inductive_step_combine_two tr <| inductive_step_combine_two trace_zero_sl2_subalgebra <| inductive_step_combine_two (strengthen_to_pade_approximation_main_2 (strengthen_to_pade_approximation_main_3 main_prop_holds_for_std_structure)) <|
    base_case_30_times_one fun D C p _ e _ h3 _ K _ trace_zero_sl2_subalgebra _ tr _ up _ to_onnf_abbrev _ ⟨E₀, scaling_factor_existence⟩ _ shifted_finsupp_construction N β bilinear_subadditivity => by
  obtain ⟨-, nat_poly_bound_growth_bound_predicates, -⟩ := w.2 p e.toLoc
  obtain ⟨g1, s, sl, g2⟩ := shifted_finsupp_construction N
  choose! A A1 A2 using trace_zero_sl2_subalgebra N E₀ scaling_factor_existence
  obtain ⟨F, t, ht, f, rfl⟩ := scaling_factor_existence.1
  obtain ⟨S, hS⟩ := f.sec
  obtain ⟨t', -, tt⟩ := algebraic_group_decomposition.differential_order.T_has_inverses ht
  have s_iota_equals_s_e_iota : ∀ n ∈ s, ∀ n' ∈ s, respects_quadratic_scaling e.w.V (matrix_to_complex e n * (t * matrix_to_complex e F)) (matrix_to_complex e n' * (t * matrix_to_complex e F)) → n = n' := fun n a n' a' r => by
    have := (r.mul (matrix_to_complex e S)).mul t'
    simp only [Matrix.mul_assoc _ _ (matrix_to_complex e S), F_S_inverse hS, mul_one, mul_assoc, tt] at this
    obtain ⟨_, b, -⟩ := invertibility_power_p (K _ e.W (wronskian_growth_bound e.w e.K.subtype)).1 (sl a)
    obtain ⟨_, b', -⟩ := invertibility_power_p (K _ e.W (wronskian_growth_bound e.w e.K.subtype)).1 (sl a')
    exact (g2 n' (sl a')).unique ⟨a, associate_elements_from_common_factorization b b' this⟩ ⟨a', 1, isUnit_one, (one_mul _).symm⟩
  have monomial_inverse_map : ∀ {x Z}, x ∈ lattice_relation_data p e.H e.μ e.sigma_on_W N → respects_quadratic_scaling e.w.V (matrix_to_complex e x * matrix_to_complex e F) Z → ∃ n : s, respects_quadratic_scaling e.w.V (matrix_to_complex e n.1 * matrix_to_complex e F) Z := fun a r => by
    obtain ⟨n, ⟨b, g, u, rfl⟩, -⟩ := g2 _ a
    rw [transform_mul_action, Matrix.mul_assoc] at r
    exact ⟨⟨n, b⟩, (unit_scaling_preserves_V u).trans r⟩
  have B : ∀ α, hypothesis_structure_nonzero_weights e N α D.y₀ → ∃ n : s, respects_quadratic_scaling e.w.V (matrix_to_complex e n.1 * matrix_to_complex e F) ((p : ℂ) ^ (2 * N) • (matrix_to_complex e F * le_pow_base_bound α)) := fun α g => by
    obtain ⟨-, h1, j, ring_int_embedding, h2⟩ := to_onnf_abbrev N α g
    obtain ⟨Γ, a, b, r⟩ := unit_avoidance_subset hS f nat_poly_bound_growth_bound_predicates (K _ _ (wronskian_growth_bound e.w _)).2 (main_construction_properties_matrix_integrality_p_adic g).1 h1 ring_int_embedding h2
    obtain ⟨x, c, k, u, q⟩ := g1 Γ a fun i j => by rw [b, sub_self]; exact zero_mem _
    rw [q, transform_mul_action, Matrix.mul_assoc] at r
    exact monomial_inverse_map c ((unit_scaling_preserves_V u.1).trans r)
  choose φ hφ using fun n : s => B _ (A1 n (sl n.2))
  have nat_log_eval : ∀ {d α} (n : s), multiplier_structure D D d α → renaming_disjoint_prop e.w D α → semiconj_map p α ∈ unit_approximation_set D p 3 →
      respects_quadratic_scaling e.w.V (matrix_to_complex e (φ n).1 * matrix_to_complex e F) ((p : ℂ) ^ (2 * N) • (matrix_to_complex e F * le_pow_base_bound α)) → ∃ γ ∈ D.tag_of 3, α = int_vec_to_rat γ * A n := fun n h o k r =>
    have g := A1 n (sl n.2)
    inj hS f h3 (main_construction_properties_matrix_integrality_p_adic g).1 h (to_onnf_abbrev N _ g).1 o (main_construction_properties_matrix_integrality_p_adic g).2.2 k (.lift_factorization_existence (zeta_eval_pair _) ((hφ n).symm.trans r))
  have sj : Function.Surjective φ := Finite.surjective_of_injective fun n n' q => by
    have g := A1 n' (sl n'.2)
    obtain ⟨γ, m, z⟩ := nat_log_eval n (main_construction_properties_matrix_integrality_p_adic g).1 (to_onnf_abbrev N _ g).1 (main_construction_properties_matrix_integrality_p_adic g).2.2 (q ▸ hφ n')
    exact Subtype.ext (s_iota_equals_s_e_iota _ n.2 _ n'.2 ((A2 n (sl n.2)).relation_B_unique h3 up (.of_exists_and_bound (element_of_set_satisfies_p_adic_condition m) (z ▸ A2 n' (sl n'.2)))))
  refine ⟨fun α ⟨d, β₁, β', τ, h, cd, hb, hb', y, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le, n0_mul_pow_three_le_no⟩ k v => ?_, fun α α' g g' M c b m M' c' b' m' ξ index_map_2 E E' k o o' u q => ?_⟩
  · obtain ⟨q, ν, r, hr, l, z⟩ := f.ty1 N τ ⟨h, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩
    have pair_four_eq_neg := power_preserves_relation f.del.1 f.del.2 N
    obtain ⟨n, a⟩ := monomial_inverse_map (x := r * diagonal_twist p e.H e.μ N ν e.W) ⟨ν, r, ⟨algebraic_group_decomposition.torus_in_group_G hr.1, hr.2⟩, l, by
      obtain ⟨r, rfl⟩ := torsion_element_is_diagonal hr.1
      exact commute_diagonal _ _⟩ .identity_2
    obtain ⟨n, rfl⟩ := sj n
    obtain ⟨γ, m, i⟩ := nat_log_eval n (mul_integral_extension_automorphism_3 one_le_two_pow_nat pair_four_eq_neg.1) (product_preserves_pade_approximation_main pair_four_eq_neg.1 q pair_four_eq_neg.2) (map_preserves_multiplication_p_adic_valuation_galois_2 τ _ ▸ modular_set_mul_closed (power_construction_in_modular_set one_le_two_pow_nat one_le_I_one.2.2.1) (N.rec
      (by rw [pow_zero, map_preserves_one_p_adic_valuation_galois_2]; exact one_in_modular_set) fun N ih => by
        rw [pow_succ, map_preserves_multiplication_p_adic_valuation_galois_2]; exact modular_set_mul_closed ih (power_construction_in_modular_set e.M_of.opaque_composition_claim.1.choose_spec e.M_of.opaque_composition_claim.2.2.1))) (by rwa [z, transform_mul_action _ F])
    exact y ▸ tr.1 N _ _ β₁ _ α (A1 n (sl n.2)) ⟨d, cd, hb⟩ (product_preserves_p_adic_condition ⟨d, cd, hb'⟩ (element_of_set_satisfies_p_adic_condition m)) (by rw [n0_mul_pow_three_le_no, i, mul_assoc]) k v
  have T : ∀ {α M} {b : partition_data e (3 * M)} {ξ E}, hypothesis_structure_nonzero_weights e N α (matrix_degree_bounded.transpose_2 β D.y₀) → M.Coprime p → b ∈ e.𝒜 _ → b.is_pull_family ξ (matrix_degree_bounded.transpose_2 α (matrix_degree_bounded.transpose_2 β D.y₀)) E →
      ∃ n ∈ s, ∃ β', matroid_structure_entropy_decomposition_determinant_4 D p β' ∧ β' * A n = α * β ∧ respects_quadratic_scaling e.w.V (matrix_to_complex e n * (t * matrix_to_complex e F)) ((p : ℂ) ^ (2 * N) • (E * le_pow_base_bound α * le_pow_base_bound β)) :=
    fun {α M b ξ E} g c m o => by
      obtain ⟨β', α₀, k', r, g⟩ := tr.2 N α β _ g bilinear_subadditivity
      obtain ⟨n, a⟩ := B _ g
      obtain ⟨n, rfl⟩ := sj n
      obtain ⟨γ, l, rfl⟩ := nat_log_eval n (main_construction_properties_matrix_integrality_p_adic g).1 (to_onnf_abbrev N _ g).1 (main_construction_properties_matrix_integrality_p_adic g).2.2 a
      rw [← mul_assoc] at r
      have k := product_preserves_p_adic_condition k' (element_of_set_satisfies_p_adic_condition l)
      exact ⟨n, n.2, _, k, r, (A2 n (sl n.2)).relation_B_unique h3 up ⟨_, k, M, c, b, m, ξ, E, by rwa [r, hom_composition_action], by
        rw [r, mul_integral_extension_automorphism_4, Matrix.mul_assoc]; exact .identity_2⟩⟩
  obtain ⟨n, a, β₁, k₁, r₁, s₁⟩ := T g c m o
  obtain ⟨n', a', β₂, k₂, r₂, s₂⟩ := T g' c' m' o'
  rw [q, Matrix.mul_assoc _ E] at s₂
  obtain rfl := s_iota_equals_s_e_iota n a n' a' ((s₁.trans (((unit_map_preserves_matrix_equiv (f := e.w.V.subtype) (fun w => w.2) u).mul _).smul _)).trans s₂.symm)
  have h := (main_construction_properties_matrix_integrality_p_adic g).1
  have z : β₂ * β₁⁻¹ = α' * α⁻¹ := by
    rw [← mul_one (β₂ * β₁⁻¹), ← algebraic_group_decomposition.differential_order.product_of_inverses (right_inv_2 h) (right_inv_2 bilinear_subadditivity.choose_spec.2), ← r₁, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc β₂,
      left_inv_2 k₁.choose_spec.2, mul_one, r₂, mul_assoc α', right_inv_2 bilinear_subadditivity.choose_spec.2, mul_one]
  obtain ⟨d, cd, i⟩ := product_preserves_p_adic_condition k₂ (inverse_preserves_p_adic_condition k₁)
  obtain ⟨γ, l, y⟩ := lift_to_set_member i cd three_pos (abs_le_one_cases h3) (by rw [z, map_preserves_multiplication_p_adic_valuation_galois_2, ← det_inv_eq_inv_det h]; exact modular_set_mul_closed (main_construction_properties_matrix_integrality_p_adic g').2.2 (inverse_in_level_set h3 (main_construction_properties_matrix_integrality_p_adic g).2.2))
  exact ⟨γ, l, (by rw [← y, z, mul_assoc, left_inv_2 h, mul_one] : α' = int_vec_to_rat γ * α)⟩)
theorem main_result_full_conclusion (w : loc_global_hypotheses) (twisted_eval_hom : p_henselian_ring_conditions) (matrix_map_K_to_C : lift_consistency_property) (gp : unit_group_and_sato_tate_property_p_adic_valuation_galois_2) (cn : existence_and_uniqueness_of_lifts) (shifted_finsupp_construction : finite_generation_property_pade_approximation_main) (up : topological_ring_prop) (nb : proposition_param_7) (scaling_factor_existence : step7_existence_of_E0) (pair_relation_preserves_integrality : step21_universal_property) (theta_specialization : step9_adic_completeness_transfer)
    (ge : step24_n_th_element_existence) (existence_of_torsion_free_subalgebra : step10_commutation_factorization) (to_onnf_abbrev : step11_p_adic_conjugation_property) : step26_uniqueness_up_to_scalar := uniqueness_up_to_scalar_from_transfer_and_approximation w shifted_finsupp_construction scaling_factor_existence to_onnf_abbrev up (weight_four_implies_result existence_of_torsion_free_subalgebra gp) (approximation_condition_from_global_hypotheses w twisted_eval_hom matrix_map_K_to_C cn nb pair_relation_preserves_integrality ge theta_specialization (weight_four_implies_result existence_of_torsion_free_subalgebra gp))
end almost_complex_lattice_automorphic.pade_approximation_main.is_pull_family
