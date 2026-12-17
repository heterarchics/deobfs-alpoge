import Proofs.sieve_main_structure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
open Matrix data_bundle_almost_complex_lattice_automorphic K filtration_structure_filtration_weight_decomposition IsLocalRing
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound refined_local_solution_data Over)
open algebraic_group_decomposition.special_vectors_and_weights (group_map_ring_hom_preserves_membership)
variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {L L' M d : ℕ} {a : refined_local_solution_data e.w 𝒞 e.s L}
  {a' : refined_local_solution_data e.w 𝒞 e.s L'} {η : a'.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : sq_matrix D.n ℚ} {P P' Q : triplet_structure e} {b h h' : sq_matrix e.s.N e.K}
  {G G₀ k : sq_matrix e.s.N e.W} {x : a.R →+* e.W}
theorem over_map_preserves (h3 : 3 < p) (l : 3 ∣ L) (u : multiplier_structure D D d α) (o : Over a a' η g α) (w : uniformly_for_all_pairs a P x h k) (y : P'.y = transpose_2 α P.y)
    (z : P'.E * le_pow_base_bound α = P.E) : uniformly_for_all_pairs a' P' (x.comp η) h (k * g⁻¹.1.map x) := by
  obtain ⟨E, w, t⟩ := w
  obtain ⟨E', w', s⟩ := pullback_existence_sieve_and_relation_foundation h3 l o w
  refine ⟨E', y ▸ w', right_cancel_mul_unit u ?_⟩
  rw [z, t, Matrix.mul_assoc _ E', s, ← Matrix.mul_assoc]
  exact congrArg (· * E) ((congrArg e.C (by rw [mul_assoc, ← Matrix.map_mul, mul_assoc, unit_mul_inv_left, mul_one])).trans
    (degree_bound_smul e.toLoc _ ((g.1.map x).map e.W.subtype)))
theorem over_inverse_preserves (h3 : 3 < p) (l : 3 ∣ L) (l' : 3 ∣ L') (o : Over a a' η g 1) {E} (v : a.is_pull_family (e.ι.comp x) P.y E)
    (w : uniformly_for_all_pairs a' P (x.comp η) h k) : uniformly_for_all_pairs a P x h (k * g.1.map x) := by
  obtain ⟨E', w, t⟩ := w
  exact ⟨E, v, by rw [t, uniqueness_sieve_and_relation_foundation h3 l' (over_trivial_alpha h3 l o v) w, Matrix.map_mul, ← mul_assoc, degree_bound_smul _ (_ * _), Matrix.mul_assoc]; rfl⟩
theorem scalar_mul_sigma_identity (z : b * h.map e.σ * G₀.map e.W.subtype = (p : e.K) • h) (c : commutes_with_all_tovs e.sigma_on_W G G₀ k) :
    b * (h * k.map e.W.subtype).map e.σ * G.map e.W.subtype = (p : e.K) • (h * k.map e.W.subtype) := by
  rw [← smul_mul_assoc, ← z, mul_assoc _ _ (k.map _), ← Matrix.map_mul, c, Matrix.map_mul, Matrix.map_mul, map_subtype_map_commutes]
  simp only [mul_assoc]
theorem iterate_R_ge_two {F : Type} [Field F] [CharZero F] : IsUnit (2 : F) := two_ne_zero.isUnit
theorem G_set_map_sigma_closed (u : h ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) : h.map e.σ ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ := group_map_ring_hom_preserves_membership e.σ.toRingHom iterate_R_ge_two (fun _ _ => trivial) u
theorem seq_q_param_toM (u : h ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring) : h ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ := group_map_ring_hom_preserves_membership (.id _) iterate_R_ge_two (fun _ _ => trivial) u
theorem Galois_action_preserves_structure (u : b ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) (w : e.unit_congruence_pair ⊤ b h G) (N : ℕ) : e.unit_congruence_pair ⊤ b (e.iterated_twist b N h) (G.map (e.sigma_on_W ^ N : _ →+* _)) := by
  induction N with
  | zero => exact w
  | succ N i =>
    refine ⟨mul_mem u (G_set_map_sigma_closed i.1), map_preservation_p_adic_approximation_main_3 w.2.1 _, ?_⟩
    rw [← matrix_map_phi_iterate_succ, map_subtype_map_commutes, mul_assoc, ← Matrix.map_mul, Loc.iterated_twist, i.2.2, ← mul_smul_comm]
    congr 1; ext; simp
theorem eq_integer_lift (t : Eq P Q) (f : period_domain_seminorm_axiom_bundle P h b) : period_domain_seminorm_axiom_bundle Q h b := let ⟨k, u, v, w⟩ := f; ⟨k, u, v, same_relation_implies_coprime_ratio t w⟩
theorem exists_eq_with_a_in_set (f : period_domain_seminorm_axiom_bundle P h b) : ∃ Q, Eq P Q ∧ Q.a ∈ unit_approximation_set D p 3 := let ⟨_, _, _, _, _, _, ⟨_, _, Q, u, v, _⟩, _⟩ := f; ⟨Q, u, v⟩
theorem implies_sieve_and_relation_foundation (f : period_domain_seminorm_axiom_bundle P h b) : P.base_change_data := let ⟨_, _, _, _, _, _, t, _⟩ := f; t.2.1
def local_ring_group_membership_condition (e : p_adic_data_structure D 𝒞 p) : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] (_ : e.W →+* A) (g : sq_matrix e.s.N A),
  weight_condition_and_lattice_diff e.H ⊤ g → algebraic_group_decomposition.comparison_condition (maximalIdeal A) g 1 → g ∈ algebraic_group_decomposition.G e.H ⊤ ⊤
theorem of_sieve_and_relation_foundation (w : loc_global_hypotheses) (n : local_ring_membership_condition_p_adic_valuation_galois_2) : set_indicator_representation local_ring_group_membership_condition := (existence_of_smaller_element_for_predicate n).mono fun _ ⟨_, l, u⟩ A _ _ j => u A (factorial_invertible_in_subring_bounded w l j fun _ => trivial)
def def_sieve_and_relation_foundation {X : Prop} {S : prime_property_type} (_ : X = set_indicator_representation S) (e : p_adic_data_structure D 𝒞 p) : Prop := S e
namespace hensel_lift_structure
variable (κ : hensel_lift_structure e)
include κ
theorem auxiliary_scalar_multiplication_condition (u : h ∈ algebraic_group_decomposition.G e.H ⊤ ⊤) (z : b * h.map e.σ * G₀.map e.W.subtype = (p : e.K) • h)
    (z' : b * (h * k.map e.W.subtype).map e.σ * G.map e.W.subtype = (p : e.K) • (h * k.map e.W.subtype)) : commutes_with_all_tovs e.sigma_on_W G G₀ k := by
  have i : IsUnit (b * h.map e.σ) := .of_mul_eq_one (G₀.map e.W.subtype * ((p : e.K)⁻¹ • h⁻¹)) (by
    rw [← mul_assoc, z, smul_mul_smul_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero), (κ.unit_inverse_in_group u).1, one_smul])
  refine Matrix.map_injective (f := e.W.subtype) Subtype.val_injective (i.mul_left_cancel ?_)
  simp only [Matrix.map_mul, ← mul_assoc, map_subtype_map_commutes] at z' ⊢
  rw [z, z', smul_mul_assoc]
theorem existence_of_decomposition_group_congruence_and_maximal_ideal (f : period_domain_seminorm_axiom_bundle P h b) (w : e.unit_congruence_pair ⊤ b h G₀) (u : P.a ∈ unit_approximation_set D p 3) (c : M.Coprime p) {a : refined_local_solution_data e.w 𝒞 e.s (3 * M ^ 2)}
    (ha : a ∈ e.𝒜 _) {x E} (o : a.is_pull_family x P.y E) : ∃ x₀ k, x = e.ι.comp x₀ ∧ uniformly_for_all_pairs a P x₀ h k ∧ lift_approximation_property a e.sigma_on_W G₀ x₀ k := by
  obtain ⟨k, mk, derive_transcendence_axioms_from_chain, -, c₃, x₃, t, φ, G, l, fb, z⟩ := f
  obtain ⟨-, k, rfl, ack_monotone_add⟩ := κ.inverse_and_lift_in_subring mk
  have W₀ : uniformly_for_all_pairs c₃ P x₃ h k := implies_existence_sieve_and_relation_foundation κ.p_gt_three t u
  have F₀ : lift_approximation_property c₃ e.sigma_on_W G₀ x₃ k := ⟨φ, l, ack_monotone_add, fun i j s => Subtype.ext (derive_transcendence_axioms_from_chain i j s), G, fb, κ.auxiliary_scalar_multiplication_condition w.1 w.2.2 z⟩
  have c1 := Nat.coprime_one_left p
  have m_divisible_by_three := dvd_mul_right 3 (M ^ 2)
  obtain ⟨E₀, orthogonal_pair_l, -⟩ := id W₀
  obtain ⟨a₁, h₁, x₁, η₁, g₁, E₁, o₁, s₁, v₁⟩ := image_set_under_morphism (M := 1) (L := 3 * M ^ 2) (b := c₃) t.1 rfl c1 c (norm_one_is_unit (coprime_implies_positive_sieve_and_relation_foundation c)) (relation_implies_domain_membership o)
    ((hom_identity_action P.y).symm ▸ orthogonal_pair_l)
  obtain ⟨a₂, h₂, η, η₂, g, g₂, x₂, v, v₂, rfl, rfl, E₂, o₂⟩ := e.full_system_cond.meet _ a ha a₁ h₁ _ _ _ _ _ o o₁
  obtain ⟨x₁, s⟩ := κ.factor_through h₁ t.1 v₁ s₁
  obtain ⟨x₂, rfl⟩ := κ.factor_through h₂ h₁ v₂ s
  obtain rfl : (x₂.comp η₂).comp η₁ = x₃ := RingHom.ext fun r => local_inclusion_map_is_injective_graded_algebra_evaluation_complex _ (DFunLike.congr_fun s₁ r)
  exact ⟨x₂.comp η, _, rfl, over_map_preserves κ.p_gt_three m_divisible_by_three positive_d v (over_inverse_preserves κ.p_gt_three m_divisible_by_three m_divisible_by_three v₂ o₂ (over_inverse_preserves κ.p_gt_three m_divisible_by_three dvd_rfl v₁ o₁ W₀)) (hom_identity_action _).symm
    (by rw [one_integral_extension_automorphism, Matrix.mul_one]), κ.forward_direction h₂ κ.w_is κ.lift_p_exists ha c1 positive_d v ((κ.equiv_composition_iff h₂ κ.w_is κ.lift_p_exists h₁ c1 positive_d v₂).2
      ((κ.equiv_composition_iff h₁ κ.w_is κ.lift_p_exists t.1 c1 positive_d v₁).2 F₀))⟩
theorem existence_of_G (f : period_domain_seminorm_axiom_bundle P h b) : ∃ G, e.unit_congruence_pair ⊤ b h G := by
  obtain ⟨k, mk, derive_transcendence_axioms_from_chain, mul_height_exp_bound_algebraic_dependence_transfer_3, c, x, t, φ, G, l, fb, z⟩ := f
  obtain ⟨mk', k, rfl, ack_monotone_add⟩ := κ.inverse_and_lift_in_subring mk
  obtain ⟨g, component_x, s⟩ := κ.implies_group_congruence_and_maximal_ideal_3 t.1 κ.w_is κ.lift_p_exists ⟨φ, l, fb⟩
  have i : h * k.map e.W.subtype * k⁻¹.map e.W.subtype = h := by rw [inv_map_ring_hom (bounded_det_F ack_monotone_add), mul_assoc, (κ.unit_inverse_in_group (seq_q_param_toM mk)).1, mul_one]
  have q := (κ.h_mu_property κ.w_is).commute_with_element (p := p) (quotient_ker_map_first (g := k) (fun i j s => Subtype.ext (derive_transcendence_axioms_from_chain i j s)) e.sigma_on_W)
  refine ⟨k.map e.sigma_on_W * G * k⁻¹, i ▸ mul_mem mul_height_exp_bound_algebraic_dependence_transfer_3 (inv_map_ring_hom (bounded_det_F ack_monotone_add) e.W.subtype ▸ seq_q_param_toM mk'),
    ⟨_, bounded_mul_F (bounded_mul_F ((κ.h_mu_property κ.w_is).regular_p_transfer_right_factor κ.w_is.1 (map_weight_support_and_adic_conditions_3 ack_monotone_add _) q) component_x) (action_inverse_id ack_monotone_add), by rw [s, ← mul_assoc, q]; simp only [mul_assoc]⟩,
    i ▸ scalar_mul_sigma_identity z (phi_galois_inverse (nonsing_inv_mul_cancel_right _ _ (bounded_det_F ack_monotone_add)) (bounded_det_F ack_monotone_add))⟩
variable (red : def_sieve_and_relation_foundation (rfl : self_referential_property = set_indicator_representation _) e) (coherence_axiom_holds : def_sieve_and_relation_foundation (rfl : coherence_axiom = set_indicator_representation _) e)
include coherence_axiom_holds
theorem membership_in_G (f : period_domain_seminorm_axiom_bundle P h b) : b ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ := by
  obtain ⟨k, -, -, m⟩ := f
  obtain ⟨k', u, t⟩ := (coherence_axiom_holds.2 P _ b m).2.1
  have := mul_mem (mul_mem m.1 (t ▸ mul_mem (seq_q_param_toM u) (algebraic_group_decomposition.torus_in_group_G (algebraic_group_decomposition.unit_action_in_T _ trivial trivial)))) (κ.unit_inverse_in_group (G_set_map_sigma_closed m.1)).2.2
  rwa [mul_assoc, mul_assoc _ _ _⁻¹, (κ.unit_inverse_in_group (G_set_map_sigma_closed m.1)).1, mul_one, ← mul_assoc, (κ.unit_inverse_in_group m.1).1, one_mul] at this
include red
theorem preservation_under_transformation (f : period_domain_seminorm_axiom_bundle P h b) {θ} (m : θ ∈ e.good_p_adic_elements) : period_domain_seminorm_axiom_bundle (P.mul_preservation θ) h b := by
  obtain ⟨k, mk, derive_transcendence_axioms_from_chain, w⟩ := f
  obtain ⟨_, w', k', mk', rfl⟩ := (coherence_axiom_holds.2 P _ b w).2.2.1 θ m
  obtain ⟨mul_height_exp_bound_algebraic_dependence_transfer_3, c, x, t, -⟩ := w
  obtain ⟨-, c', x', t', -⟩ := id w'
  obtain ⟨k₁, -, f₁, s⟩ := (red.2.2 P c _ _ t).2.2.2.2 θ m c' _ _ t'
  have s : e.C k' * k₁ = 1 := ((IsUnit.of_mul_eq_one _ (κ.unit_inverse_in_group mul_height_exp_bound_algebraic_dependence_transfer_3).1).map e.K.subtype.mapMatrix).mul_left_cancel
    (((mul_assoc _ _ _).symm.trans (congrArg (· * k₁) (degree_bound_smul _ _ _).symm)).trans (s.symm.trans (mul_one _).symm))
  exact ⟨k * k', mul_mem mk mk', relation_mul_limit_integral_valuation derive_transcendence_axioms_from_chain fun i j l => Subtype.ext
    (cancel_2 f₁ (isUnit_det_of_left_inverse s).isRegular (s ▸ modulus_exponent_shifted.one_satisfies_congruence) i j l), mul_assoc h k k' ▸ w'⟩
omit coherence_axiom_holds
theorem existence_of_transformed_point (local_ring_membership_result : local_ring_group_membership_condition e) (m : structure_special_element_closure_congruence P h b) (s : e.equivalence_mod_G h h') (w : e.unit_congruence_pair ⊤ b h' G) : ∃ Q, approx_pair_polynomial_approximation_bounds_2 P Q ∧ period_domain_seminorm_axiom_bundle Q h' b := by
  obtain ⟨mul_height_exp_bound_algebraic_dependence_transfer_3, c, x, t, φ, G₁, l, fb, z⟩ := m
  obtain ⟨k, mk, rfl⟩ := s
  obtain ⟨mk', k, rfl, ack_monotone_add⟩ := κ.inverse_and_lift_in_subring mk
  have cm := phi_galois_inverse (κ.auxiliary_scalar_multiplication_condition mul_height_exp_bound_algebraic_dependence_transfer_3 z w.2.2) (bounded_det_F ack_monotone_add)
  obtain ⟨g, component_x, rfl⟩ := w.2.1
  obtain ⟨g₁, h_group_congruence, s⟩ := κ.implies_group_congruence_and_maximal_ideal_3 t.1 κ.w_is κ.lift_p_exists ⟨φ, l, fb⟩
  have gl_int_to_matrix_R := κ.k.gl_int_to_matrix_R _ _ _ (modulus_exponent_shifted.lift_trivial_congruence e t.1 l) _ _ _ x (κ.prime_span_is_prime κ.w_is)
  obtain ⟨Z, ⟨lo, f⟩, -⟩ := gl_int_to_matrix_R.2 _ (action_inverse_id ack_monotone_add) fun i j q => filtration_structure_filtration_weight_decomposition.truncated_composition_in_kernel κ.lift_p_exists (fun a h => Ideal.mem_span_singleton.1
    ((κ.maximal_ideal_eq_span_p_group_congruence_and_maximal_ideal ▸ maximalIdeal.isMaximal e.W).isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) (by
      have : k⁻¹.map e.sigma_on_W * weight_condition_commute_frobenius p e.H e.μ e.W = weight_condition_commute_frobenius p e.H e.μ e.W * (g * k⁻¹ * g₁⁻¹) := by
        rw [← mul_assoc, ← mul_assoc, cm, s, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (bounded_det_F h_group_congruence)]
      have := congrFun₂ this i j
      obtain ⟨n, hn⟩ : ∃ n, (1 - e.H.wt i ⬝ᵥ e.μ).toNat = (1 - e.H.wt j ⬝ᵥ e.μ).toNat + (1 + n) :=
        ⟨(e.H.wt j ⬝ᵥ e.μ - e.H.wt i ⬝ᵥ e.μ - 1).toNat, by have := abs_le.1 (wt_mu_dot_product_bound e.toapprox_condition_A j); omega⟩
      rw [weight_condition_commute_frobenius, mul_diagonal, diagonal_mul, hn, mul_comm, pow_add, mul_assoc, pow_add, pow_one, mul_assoc] at this
      exact ⟨_, (κ.w_is.1.pow _).left this⟩)
  obtain ⟨x', ⟨m, Y, ty, f'⟩, -⟩ := gl_int_to_matrix_R.1 Z lo
  obtain ⟨coefficient_inl, discriminant_coeff⟩ := κ.implies_conditions t.1 (κ.prime_span_is_prime κ.w_is) m (good_matrix_ideal_congruence ty)
  have ae := (κ.h_mu_property κ.w_is).ex_mul_vec_eq_id (Z := (p : e.W) • Z) fun i q => lo i (right_ne_zero_of_mul q)
  have f := relation_mul_limit_integral_valuation f (product_inverse_in_S f' (bounded_det_F (bounded_mul_F coefficient_inl ae)))
  rw [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det_F ae)] at f
  have def_height_bounds_and_constructions_5 : Y⁻¹.map e.W.subtype ∈ _ := inv_map_ring_hom (bounded_det_F coefficient_inl) e.W.subtype ▸ (κ.inverse_and_lift_in_subring (group_map_ring_hom_preserves_membership e.W.subtype (isUnit_of_mul_isUnit_left (y := 3)
    (by norm_num; exact (κ.h_mu_property κ.w_is).scaled_matrix_entry_expansion)) (fun w _ => w.2) (local_ring_membership_result _ (.id _) Y coefficient_inl (κ.maximal_ideal_eq_span_p_group_congruence_and_maximal_ideal ▸ discriminant_coeff)))).1
  obtain ⟨Q, gamma_existence_2, t'⟩ := (red.2.2 P c _ _ t).2.2.1 (e.ι.comp x') (fun r => (max_bound_bounded_arithmetic_instances_3_2 _ _).1 (relation_respects_ideal_map m _ κ.swap_sum_components.ge r))
    (e.C (h * Y⁻¹.map e.W.subtype))
  obtain ⟨G', φ', l', h_eq_8⟩ := κ.exists_for_ring_hom t.1 κ.w_is κ.lift_p_exists x'
  refine ⟨Q, ⟨gamma_existence_2, c, _, _, _, φ, p, _, ?_, t', ?_, ideal_relation_map ty e.ι (span_natCast_le_comap _)⟩, _, mul_mem mk' def_height_bounds_and_constructions_5, ?_, ?_⟩
  · rwa [← C_map_subtype_commutes, ← degree_bound_smul, mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (bounded_det_F coefficient_inl), Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  · have := κ.p_gt_three
    rw [show e.v.ν (p : e.w.V).1 = _ from e.v.hp.2]
    exact pow_lt_self_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hasDerivAt_product_scaled.one_lt)) (by omega)
  · rw [← inv_map_ring_hom (bounded_det_F ack_monotone_add), ← Matrix.map_mul]; exact quotient_ker_map_first f _
  · rw [mul_assoc, ← mul_assoc (k.map _), (κ.unit_inverse_in_group (seq_q_param_toM mk)).1, one_mul]
    exact ⟨mul_mem mul_height_exp_bound_algebraic_dependence_transfer_3 (seq_q_param_toM def_height_bounds_and_constructions_5), c, x', t', φ', G', l', h_eq_8, scalar_mul_sigma_identity z
      (phi_galois_inverse (κ.uniqueness_mod_p_group_congruence_and_maximal_ideal t.1 κ.w_is κ.lift_p_exists ⟨φ, l, fb⟩ ⟨φ', l', h_eq_8⟩ (good_matrix_ideal_congruence ty)) (bounded_det_F coefficient_inl))⟩
end hensel_lift_structure
theorem ext_galois_basis (k : set_indicator_representation hensel_lift_structure) : frame_rank_factorization := k.mono fun _ κ => ⟨fun _ _ _ ha _ hb _ _ _ _ _ o => κ.factor_through ha hb o,
  fun _ _ _ _ f w u _ c _ ha _ _ => κ.existence_of_decomposition_group_congruence_and_maximal_ideal f w u c ha⟩
theorem field_extension_factorization (k : set_indicator_representation hensel_lift_structure) (local_ring_membership_result : set_indicator_representation local_ring_group_membership_condition) (red : self_referential_property) (coherence_axiom_holds : coherence_axiom) : pair_stability_property := (k.tower_le_prod (local_ring_membership_result.tower_le_prod (set_indicator_representation.tower_le_prod red coherence_axiom_holds))).mono
  fun _ ⟨κ, n, r, s⟩ _ _ _ => ⟨fun f => ⟨κ.existence_of_G f, fun _ t => eq_integer_lift t f, fun _ => κ.preservation_under_transformation r s f,
    fun N _ _ w => Galois_action_preserves_structure (κ.membership_in_G s f) w N⟩, fun _ _ => κ.existence_of_transformed_point r n⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.X
