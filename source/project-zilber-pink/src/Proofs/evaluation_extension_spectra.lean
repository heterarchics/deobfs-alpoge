import Proofs.factorial_invertibility_bound
import Proofs.root_group_frobenius_2
import Proofs.frobenius_root_frame
import Proofs.centralizer_algebraic_group

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open fast_growing_bounds_algebraic.algebraic_group_decomposition (state_type_bounded_approximation_arrays structure_equiv_lift Sc constant_coeff_preserves_vanishing_pair exists_bound_for_factorial_invertibility exists_bound_for_two_properties exists_bound_for_factorial_bound_arithmetic_structure_2 exists_bound_for_factorial_bound_arithmetic_structure_3 factorial_invertibility_preserves_relation bounded_degree_on_weight_filtered_set)
open frobenius_lift_framework (graded_structure)
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.teichm_ller_lift : state_type_bounded_approximation_arrays (structure_equiv_lift · 3) jet_uniqueness_up_to_twist rfl := fun n l H σ R₀ hR sz => ⟨_, fast_growing_bounds_algebraic.algebraic_group_decomposition.determinant_bound_by_T σ sz (fast_growing_bounds_algebraic.algebraic_group_decomposition.R_at_least_99 hR), Nat.succ_pos _, fun Λ R _ A ok ν s nd hs g hg => by
  have γ := σ.h_mu_property le_rfl ok.lift_mul_invariance
  have γ' := σ.h_mu_property le_rfl ok.unit'
  have hS : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
  obtain ⟨g, h0, rfl⟩ := (U_map_subring_top A γ.two _).ge hg
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.mem_open_map_mul hS nd hs ((γ.augmentation_equals_unipotent hS).ge h0)
  have e : A.subtype.mapMatrix (F H s a) = F H s fun i => (a i : R) := by
    rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => map_x_component _ γ.two i _)
  have a2 : ∀ i, i ∉ s → (a i : R) = 0 := fun i b => congrArg Subtype.val (a1 i b)
  exact ⟨_, ⟨fun i => (a i).2, a2, e⟩, fun b hb => (γ'.mem_open_map_mul hS nd hs (γ'.monomial_in_augmentation_invertible hS (fun i => (hs i).1) _).1).unique
    ⟨hb.2.1, e.symm.trans hb.2.2⟩ ⟨a2, rfl⟩⟩⟩
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.rel : state_type_bounded_approximation_arrays (structure_equiv_lift · 3) definable_lattice_transfer rfl := fun n l H σ R₀ hR sz => by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  obtain ⟨c, _, c0, c1, c2⟩ := exists_bound_for_factorial_invertibility σ sz hT.1
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ R _ A ok => ?_⟩
  have γ := c2 c le_rfl _ ok.lift_mul_invariance
  have γ' := c2 c le_rfl _ ok.unit'
  refine ⟨K_equals_G_when_two_is_unit γ'.two, fun g h => ⟨γ'.G_is_in_domain h, G_entries_in_A γ.two h, (γ'.G_has_inverses h).imp fun _ a => ⟨a.1, a.2.1⟩⟩, fun i hi =>
    ⟨γ'.x_function_additive_in_second_arg hi, (σ.weight_inverse_exists i).imp fun _ a => a.1, fun ν u a => group_element_root_vector_commutation ν u i a, fun j hj => ⟨fun e a ha b hb => ?_, fun e => ?_⟩⟩⟩
  · obtain ⟨y, h1, h2⟩ := γ.special_perm_commutes_with_product hi hj e ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨_, (U_map_subring_top A γ.two _).le ⟨y, h1, rfl⟩, ?_⟩
    have := congrArg A.subtype.mapMatrix h2
    simp only [map_mul, map_x_component _ γ.two] at this
    exact this
  · obtain ⟨m, ν, d⟩ := σ.matrix_block_embedding hi e
    exact ⟨m, ν, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 d.ne) (c1 d))), d.two,
      d.one_2 γ'.tohypothesis_structure_nonzero_weights (γ'.matrix_block_embedding d)⟩
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.scaled_matrix : state_type_bounded_approximation_arrays (structure_equiv_lift · 4) linear_recurrence_and_polynomial_bounds rfl := fun n l H σ R₀ hR sz => by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  obtain ⟨c, _, c0, -, c2⟩ := exists_bound_for_factorial_invertibility σ sz hT.1
  obtain ⟨V, v0, hV⟩ := σ.ad_kernel_isotropic_subspace
  have abs_le_one_cases := Nat.le_mul_of_pos_right c (Int.natAbs_pos.2 v0)
  refine ⟨_, fast_growing_bounds_algebraic.algebraic_group_decomposition.det_natAbs_bound_factorial_bound_arithmetic_structure σ sz hT.1 ‹_› hV, c0.trans_le abs_le_one_cases, fun _ R _ A ok => ?_⟩
  have γ := c2 _ abs_le_one_cases _ ok.lift_mul_invariance
  have γ' := c2 _ abs_le_one_cases _ ok.unit'
  refine ⟨fun g hg => induction_on_G (p := fun g => ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ⟨1, one_mem _, 1, one_mem _, by simp⟩
    ?_ ?_ ((K_equals_G_when_two_is_unit γ'.two).le hg), fun t ht => ?_⟩
  · rintro t ht _ - ⟨t', a, e, b, rfl⟩
    exact ⟨_, mul_mem ht a, e, b, (mul_assoc _ _ _).symm⟩
  · rintro i hi - a ha _ - ⟨t, b, e, d, rfl⟩
    obtain ⟨t', t1, t2, sum_bounded_by_next_growth⟩ := T_has_inverses b
    refine ⟨t, b, _, mul_mem (root_elem_in_unipotent (Ψ := Set.univ) hi trivial (mul_mem (G_entries_in_A γ.two (torus_in_group_G (Λ := ⊤) t1) i i) ha)) d, ?_⟩
    rw [← one_mul (x H i a), ← t2, mul_assoc t, torus_commutation_with_root_element t1, mul_assoc, mul_assoc, ← mul_assoc t', sum_bounded_by_next_growth, one_mul]
  obtain ⟨t, h, rfl⟩ := (T_map_subring_top A).ge ht
  refine (U_map_subring_top A γ.two _).le ⟨_, ?_, map_pow _ t _⟩
  clear ht
  induction h using Submonoid.closure_induction with
  | one => rw [one_pow]; exact one_mem _
  | mul a b ha hb h1 h2 =>
    obtain ⟨a, rfl⟩ := torus_element_is_diagonal ha
    obtain ⟨b, rfl⟩ := torus_element_is_diagonal hb
    rw [(commute_diagonal a b).mul_pow]; exact mul_mem h1 h2
  | mem t h =>
    obtain ⟨ν, u, -, -, rfl⟩ := h
    obtain ⟨e, he⟩ : V.det ∣ (V.det.natAbs : ℤ) := Int.dvd_natAbs.2 dvd_rfl
    rw [power_le_exp_ge_two, pow_mul, ← zpow_natCast, he, mul_comm, _root_.zpow_mul, ← map_smul_commute, ← vecMul_one ν, ← vecMul_smul, ← adjugate_mul,
      ← vecMul_vecMul, vecMul_eq_sum]
    generalize (u ^ c) ^ e = z
    refine Finset.sum_induction _ (fun ν => H.nat_poly_bound_growth_bound_predicates ν z ∈ U H ⊤ Set.univ) (fun a b c d => by rw [← add_apply_2]; exact mul_mem c d)
      (by simp [graded_structure.nat_poly_bound_growth_bound_predicates]) fun k _ => ?_
    obtain ⟨i, j, m, -, d⟩ := hV k
    rw [map_smul_commute]; exact γ.h_equiv_in_unit_group (Ψ := Set.univ) d trivial trivial _
end almost_complex_lattice_automorphic.algebraic_group_decomposition
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open fast_growing_bounds_algebraic.algebraic_group_decomposition (state_type_bounded_approximation_arrays structure_equiv_lift Sc constant_coeff_preserves_vanishing_pair exists_bound_for_factorial_invertibility exists_bound_for_two_properties exists_bound_for_factorial_bound_arithmetic_structure_2 exists_bound_for_factorial_bound_arithmetic_structure_3 factorial_invertibility_preserves_relation bounded_degree_on_weight_filtered_set)
open frobenius_lift_framework (graded_structure)
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.tower_one_lower_bound : state_type_bounded_approximation_arrays (structure_equiv_lift · 3) prime_field_extension rfl := fun n l H σ R₀ hR sz => by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  obtain ⟨c, _, c0, c1⟩ := exists_bound_for_two_properties σ sz hT.1
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ R _ ok ν g h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  exact ⟨⟨γ.tower_one_lower_bound h.2 h.1.exists_right_inv.choose_spec (fun _ _ a => (a trivial).elim) fun _ _ a => (a trivial).elim,
    fun ⟨u, a, u', b, m, c, d, e⟩ => d ▸ γ.lead_is_unit_of_unipotent_times_block_diagonal a b c.1 e⟩, fun _ => γ.at_2 δ⟩
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.gamma_in_level3_implies_L_property : state_type_bounded_approximation_arrays (structure_equiv_lift · 7) structural_axioms rfl := fun n l H σ R₀ hR sz => by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  obtain ⟨c1, _, c0, h1⟩ := exists_bound_for_two_properties σ sz hT.1
  obtain ⟨c2, _, h2⟩ := exists_bound_for_factorial_bound_arithmetic_structure_3 σ sz hT.1
  have := σ.weight_symmetry_finite.to_subtype
  choose D D' hD using fun w : {w | diagonalizable_ad H w} => factorial_invertibility_preserves_relation σ sz hT.1 w.2
  obtain ⟨c, e0, e1, e2, g_inverse_lipschitz⟩ : ∃ c, c ≤ structure_equiv_lift R₀ 7 ∧ c1 ≤ c ∧ c2 ≤ c ∧ structure_equiv_lift R₀ 6 ≤ c :=
    ⟨structure_equiv_lift R₀ 6, by omega, by omega, by omega, le_rfl⟩
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨((Set.toFinite {w : {w | diagonalizable_ad H w} | ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧
    ∃ g g' : sq_matrix n k, sub_equiv_inductive H w.1 g g'}).image fun w => D w c g_inverse_lipschitz).toFinset, ?_, fun R _ _ ok g => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset]
    rintro _ ⟨w, a, rfl⟩ i j f
    have z : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast c.factorial_ne_zero
    rw [← w.2.2.2 (H.wt j), not_not.1 (mt ((hD w c g_inverse_lipschitz a ℚ _ (mul_inv_cancel₀ z)).mon i j) (by simpa [scaled_matrix, z] using f))]
  simp only [Set.Finite.mem_toFinset]
  obtain ⟨γ, δ⟩ := h1 c e1 R ok.unit'
  obtain ⟨r, hr⟩ := ok.unit'.exists_right_inv
  have q : ∀ (d : sq_matrix n ℤ) k, (c.factorial : R) • g = d.map (Int.cast : ℤ → R) * k ↔ g = scaled_matrix r d * k := fun d k => by
    rw [scaled_matrix, smul_mul_assoc]
    exact ⟨fun e => by rw [← e, smul_smul, mul_comm, hr, one_smul], fun e => by rw [e, smul_smul, hr, one_smul]⟩
  simp only [q, K_equals_G_when_two_is_unit γ.two]
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨_, ⟨⟨w, a, rfl⟩, k, b, rfl⟩, -⟩
    have s := hD w c g_inverse_lipschitz a R r hr
    exact ⟨(IsUnit.of_mul_eq_one _ s.inv).mul (γ.G_is_in_domain b).1, s.hm.mul (γ.G_is_in_domain b).2⟩
  let φ := IsLocalRing.residue R
  have u : IsUnit (c.factorial : IsLocalRing.ResidueField R) := map_natCast φ _ ▸ ok.unit'.map φ
  obtain ⟨g', e⟩ := h.1.exists_right_inv
  obtain ⟨w, w_of_EE_identity, s, s', s1, s2⟩ := (γ.map φ).unit_action_on_F (δ.map φ) (h2 c e2 _ u) (map_preserves_algebraic_group_decomposition_4 φ h.2) (by rw [← map_mul, e, map_one])
  have t := hD ⟨w, w_of_EE_identity⟩ c g_inverse_lipschitz ⟨_, _, u, _, _, s1⟩ R r hr
  have matrix_right_inverse := γ.lift (Λ := ⊤) δ φ IsLocalRing.residue_surjective ((t.hm.action_preserves_membership t.inv).mul h.2) (differential_order.product_of_inverses (mul_eq_one_comm.1 t.inv) e)
    (fun _ _ a => (a trivial).elim) (fun _ _ a => (a trivial).elim) (by rwa [map_mul, ← (sub_equiv_inductive.is_lift_unique (δ.map φ) w_of_EE_identity.1 s1 (t.map φ)).2])
  refine ⟨_, ⟨⟨⟨w, w_of_EE_identity⟩, ⟨_, _, u, _, _, s1⟩, rfl⟩, _, matrix_right_inverse, by rw [← mul_assoc, t.inv, one_mul]⟩, ?_⟩
  rintro _ ⟨⟨⟨v, v1⟩, a, rfl⟩, k, b, rfl⟩
  obtain ⟨k', bound_iterated, k_leq_R_bound, -⟩ := γ.G_has_inverses b
  have matrix_left_inverse := mul_mem matrix_right_inverse bound_iterated
  rw [mul_assoc, mul_assoc, k_leq_R_bound, mul_one] at matrix_left_inverse
  have unit_shift_lemma := (γ.map φ).valuation_membership_property_algebraic_group_decomposition (δ.map φ) (map_matrix_preserves_group φ γ.two matrix_left_inverse) (map_preserves_algebraic_group_decomposition_5 φ ((t.mon.action_preserves_membership t.inv).mul (hD _ c g_inverse_lipschitz a R r hr).mon))
  obtain rfl : v = w := AddEquiv.ext fun y => w.symm_apply_eq.1 (LinearMap.congr_fun (σ.omega_trivial_if_preserves_predicate (differential_order.all_ones_satisfies_weight_condition σ) unit_shift_lemma fun z p =>
    ⟨(σ.submonoid_element_properties unit_shift_lemma).1 z p.1, trivial, p.2.2.trans_eq ((v1.2.2 z).symm.trans ((congrArg (· ⬝ᵥ 1) (w.apply_symm_apply _)).symm.trans (w_of_EE_identity.2.2 _)))⟩) y)
  rfl
end almost_complex_lattice_automorphic.algebraic_group_decomposition
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
open Matrix almost_complex_lattice_automorphic.L
open fast_growing_bounds_algebraic.algebraic_group_decomposition (state_type_bounded_approximation_arrays structure_equiv_lift Sc constant_coeff_preserves_vanishing_pair exists_bound_for_factorial_invertibility exists_bound_for_two_properties exists_bound_for_factorial_bound_arithmetic_structure_2 exists_bound_for_factorial_bound_arithmetic_structure_3 factorial_invertibility_preserves_relation bounded_degree_on_weight_filtered_set)
open frobenius_lift_framework (graded_structure)
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.double_unipotent_decomposition : state_type_bounded_approximation_arrays (structure_equiv_lift · 4) Weyl_group_bounded_transversal rfl := fun n l H σ R₀ hR sz => by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  classical
  obtain ⟨c, _, hc⟩ := exists_bound_for_factorial_bound_arithmetic_structure_2 σ sz hT.1
  refine ⟨c + n ^ n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ k _ ok => ?_⟩
  have γ := hc _ (by omega) k ok.unit'
  refine ⟨fun g hg => ?_, fun w a w' b u p u' q e => ?_, ?_⟩
  · obtain ⟨u, a, s, b, r⟩ := γ.double_unipotent_decomposition (all_ones_satisfies_weight_condition σ) (all_ones_satisfies_weight_condition σ) hg
    exact ⟨u, a, s, def_root_group_frobenius.N γ.tohypothesis_structure_nonzero_weights b, r⟩
  · obtain ⟨a1, _, a2, -⟩ := γ.normal_subgroup_in_torus a
    obtain ⟨bound_iterated, _, k_leq_R_bound, -⟩ := γ.normal_subgroup_in_torus b
    exact γ.joint_condition_transfer (group_elements_satisfy_homogeneous_degree_bound γ.tohypothesis_structure_nonzero_weights a1) (by simpa only [map_zero] using a2.eval_shift_hom 0) bound_iterated k_leq_R_bound p q e
  · obtain ⟨r, r1, r2⟩ := γ.finite_transversal (Λ := Λ) (hc _ (by omega) _ ok.lift_mul_invariance).two
    refine ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; omega),
      fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hg
      exact def_root_group_frobenius.N γ.tohypothesis_structure_nonzero_weights (r1 f)
    · obtain ⟨f, t⟩ := r2 g (γ.normal_subgroup_in_torus hg)
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ f), t⟩
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.Iwasawa_decomposition : state_type_bounded_approximation_arrays (structure_equiv_lift · 4) valuation_ring_Iwasawa_decomposition rfl := fun n l H σ R₀ hR sz => by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  obtain ⟨c, _, hc⟩ := exists_bound_for_factorial_bound_arithmetic_structure_2 σ sz hT.1
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ok g hg => ?_⟩
  have γ' := hc _ (by omega) _ ok.lift_mul_invariance
  exact ⟨γ'.int hg, γ'.Iwasawa_decomposition (all_ones_satisfies_weight_condition σ) hg⟩
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.slice_u : state_type_bounded_approximation_arrays (structure_equiv_lift · 4) conjugation_integrality rfl := fun n l H σ R₀ hR sz => by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  obtain ⟨c, _, hc⟩ := exists_bound_for_factorial_bound_arithmetic_structure_2 σ sz hT.1
  obtain ⟨c1, _, h1⟩ : ∃ c1 ≤ n, ∀ a, (H.wt a ⬝ᵥ 1).natAbs ≤ c1 := ⟨n, le_rfl, fun a => (fast_growing_bounds_algebraic.algebraic_group_decomposition.weight_entry_bound σ a).1.le⟩
  refine ⟨c + c1 + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ok d hd η hη h g hg k hk f => ?_⟩
  have γ' := hc _ (by omega) _ ok.lift_mul_invariance
  have γ := (γ'.map O.toSubring.subtype).tohypothesis_structure_nonzero_weights
  by_cases d0 : d = 0
  · exact ⟨1, one_mem _, fun i j => by simp [d0]⟩
  obtain ⟨δ, rfl⟩ := isUnit_iff_ne_zero.2 d0
  obtain ⟨u, a1, t, a2, matrix_right_inverse, a3, rfl⟩ := γ'.Iwasawa_decomposition (all_ones_satisfies_weight_condition σ) hg
  obtain ⟨t', bound_iterated, k_leq_R_bound⟩ := T_has_inverses a2
  obtain ⟨u1, card_le_two_pow_T, block_matrix_assembly⟩ := T_conjugates_U bound_iterated a1
  obtain ⟨v, le_two_pow_T, poly_struct_invariance⟩ := U_has_inverses γ card_le_two_pow_T
  obtain ⟨k', p_adic_quotient_comp, h_bound_le_threshold⟩ := G_has_inverses γ a3
  obtain ⟨double_submodule_via_product, c2, abs_le_one_cases⟩ := T_conjugates_U hη card_le_two_pow_T
  have e1 : t' * (u * t * matrix_right_inverse) = u1 * matrix_right_inverse := by rw [← mul_assoc, ← mul_assoc, block_matrix_assembly, mul_assoc u1, mul_eq_one_comm.1 k_leq_R_bound, mul_one]
  have e2 : v * double_submodule_via_product * η = matrix_right_inverse * k * k' := by
    rw [mul_assoc, ← abs_le_one_cases, ← mul_one u1, ← h_bound_le_threshold, ← mul_assoc u1, ← e1, ← mul_assoc η, ← mul_assoc η, T_H_A_commutative hη bound_iterated, mul_assoc t', f,
      ← mul_assoc t', e1, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 poly_struct_invariance, one_mul]
  obtain ⟨z, integer_matrix_one, total_scale⟩ := U_has_inverses γ (γ'.factorization_membership (mul_mem le_two_pow_T c2) hη (e2 ▸ G_entries_in_A γ'.two (mul_mem (mul_mem a3 hk) p_adic_quotient_comp))).1
  obtain ⟨e, -, rfl⟩ := mem_torus_iff_diagonal.1 hη
  have p1 := γ'.conjugation_preserves_graded_membership hd h le_two_pow_T integer_matrix_one (by
    rw [← mul_one (z * v * _), ← poly_struct_invariance, ← mul_assoc, mul_assoc _ _ u1, abs_le_one_cases, ← mul_assoc, mul_assoc z, mul_eq_one_comm.1 total_scale, one_mul])
  obtain ⟨v', p2, two_pow_le_ack_three⟩ := U_has_inverses γ p1
  have pi := mul_inverse_eq_one (H := H) 1 δ
  have g_inverse_lipschitz : H.nat_poly_bound_growth_bound_predicates 1 δ * t' * (u * t * matrix_right_inverse) = v' * H.nat_poly_bound_growth_bound_predicates 1 δ * matrix_right_inverse := by
    rw [mul_assoc, e1, ← mul_assoc, ← one_mul (H.nat_poly_bound_growth_bound_predicates 1 δ * u1), ← mul_eq_one_comm.1 two_pow_le_ack_three, mul_assoc v', mul_assoc _ (H.nat_poly_bound_growth_bound_predicates (-1) δ),
      ← mul_assoc (H.nat_poly_bound_growth_bound_predicates (-1) δ), mul_eq_one_comm.1 pi, one_mul, mul_assoc _ v, mul_eq_one_comm.1 poly_struct_invariance, mul_one]
  have q : ∀ {A B : sq_matrix n K} (ν), (∀ a, (H.wt a ⬝ᵥ ν).natAbs ≤ c1) → A ∈ G H Λ O.toSubring → B ∈ G H Λ O.toSubring → ∀ i j,
      δ.1 ^ (c + c1 + 1) * (A * H.nat_poly_bound_growth_bound_predicates ν δ * B) i j ∈ O := fun ν r a b i j => by
    have := matrix_mul_subring (matrix_mul_subring (G_entries_in_A γ'.two a) (g' := δ.1 ^ (c + c1 + 1) • H.nat_poly_bound_growth_bound_predicates ν δ) fun s t => by
      rw [Matrix.smul_apply, graded_structure.nat_poly_bound_growth_bound_predicates, diagonal_apply, smul_eq_mul]
      split_ifs
      · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add]
        exact uniformizer_power_in_A hd (by have := r s; omega)
      · rw [mul_zero]; exact zero_mem _) (G_entries_in_A γ'.two b) i j
    rwa [mul_smul_comm, smul_mul_assoc] at this
  refine ⟨_, mul_mem (mem_T 1 δ) bound_iterated, fun i j => ?_⟩
  rw [g_inverse_lipschitz, inv_eq_right_inv (product_of_inverses (product_of_inverses (mul_eq_one_comm.1 two_pow_le_ack_three) pi) h_bound_le_threshold), ← mul_assoc k']
  exact ⟨q 1 h1 (mem_G_of_mem_G_prime p2) a3 i j, q (-1) (fun a => by rw [dotProduct_neg, Int.natAbs_neg]; exact h1 a) p_adic_quotient_comp (mem_G_of_mem_G_prime p1) i j⟩
end almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
open Matrix almost_complex_lattice_automorphic.L
open fast_growing_bounds_algebraic.algebraic_group_decomposition (state_type_bounded_approximation_arrays structure_equiv_lift Sc constant_coeff_preserves_vanishing_pair exists_bound_for_factorial_invertibility exists_bound_for_two_properties exists_bound_for_factorial_bound_arithmetic_structure_2 exists_bound_for_factorial_bound_arithmetic_structure_3 factorial_invertibility_preserves_relation bounded_degree_on_weight_filtered_set)
open frobenius_lift_framework (graded_structure)
open IsLocalRing
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.factorial_unit_local_ring_bound {n l : ℕ} {H : graded_structure n l} (σ : Std H) {R₀ : ℕ} (hR : fast_growing_bounds_algebraic.growth_param_conditions R₀) (sz : Sc R₀ H.L) : ∃ c₀ ≤ 2 * structure_equiv_lift R₀ 3, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R] [IsLocalRing R],
    IsUnit (c.factorial : R) → graded_hopf_algebra_structure H R ∧ ∀ Λ, lead_unit_factorization_property H R Λ := by
  obtain ⟨c1, _, h1⟩ := exists_bound_for_factorial_bound_arithmetic_structure_2 σ sz (fast_growing_bounds_algebraic.algebraic_group_decomposition.R_at_least_99 hR)
  obtain ⟨c2, _ : c2 ≤ structure_equiv_lift R₀ 3, -, h2⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.tower_one_lower_bound n l H σ R₀ hR sz
  refine ⟨c1 + c2, by omega, fun c hc R _ _ u => ?_⟩
  have γ := h1 c (by omega) R u
  refine ⟨γ, fun Λ ν g hg => (h2 Λ R (factorial_unit_implies (factorial_le_tower_exp (by omega) u)) ν g ⟨?_, group_elements_satisfy_homogeneous_degree_bound γ.tohypothesis_structure_nonzero_weights hg⟩).2 inferInstance hg⟩
  obtain ⟨g', -, e⟩ := G_has_inverses γ.tohypothesis_structure_nonzero_weights hg
  exact ⟨⟨g, g', e, mul_eq_one_comm.1 e⟩, rfl⟩
open fast_growing_bounds_algebraic.algebraic_group_decomposition (factorial_unit_local_ring_bound)
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.eval_shift_hom : state_type_bounded_approximation_arrays (structure_equiv_lift · 4) all_subsets_satisfy_property rfl := fun n l H σ R₀ hR sz => by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  obtain ⟨c, _, hc⟩ := factorial_unit_local_ring_bound σ hR sz
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ d ok g hg => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.lift_mul_invariance
  have γ := (γ'.map O.toSubring.subtype).tohypothesis_structure_nonzero_weights
  obtain ⟨ν, p, k, q, r⟩ := γ'.exists_weight_diagonal_element (monic_polynomial_eval d) hg
  obtain ⟨k', q', e⟩ := G_has_inverses γ q
  refine ⟨ν, ⟨p, k', q', ?_⟩, fun μ ⟨p', matrix_right_inverse, q_bracket_bound, r1⟩ => γ'.dual_vector_uniqueness (monic_polynomial_eval d) (b Λ) p p' (mul_mem q q_bracket_bound) (r.trans (mul_assoc k matrix_right_inverse _ ▸ right_divisibility.mul r1 k))⟩
  have := (r.symm γ).mul k'
  rwa [← mul_assoc, mul_eq_one_comm.1 e, one_mul] at this
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.countable_submodule_fin_direct_sum : state_type_bounded_approximation_arrays (structure_equiv_lift · 4) p_adic_group_card_bound rfl := fun n l H σ R₀ hR sz => by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  classical
  obtain ⟨c, _, hc⟩ := factorial_unit_local_ring_bound σ hR sz
  refine ⟨c + n ^ n * n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ q d ok q0 hq ν t ht => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.lift_mul_invariance
  have γ := (γ'.map O.toSubring.subtype).tohypothesis_structure_nonzero_weights
  obtain ⟨ρ, τ⟩ := main_result O.toSubring
  obtain ⟨s, nd, -, hs⟩ := list_prod_in_group (H := H) (tower_10_pow_100 Λ ν 0)
  obtain ⟨r, r1, r2⟩ := γ'.finite_transversal (Λ := Λ) (A := ⊤) (γ'.map (Subring.topEquiv (R := O.toSubring)).symm.toRingHom).two
  obtain ⟨e, e1, e2, property_embedding_monotone_in_R⟩ : ∃ e : Fin n → ℕ, (∀ i ∈ s, (e i : ℤ) = H.wt i ⬝ᵥ ν) ∧ (∀ i, i ∉ s → e i = 0) ∧
      ∑ i ∈ t, (H.wt i ⬝ᵥ ν).toNat = ∑ i, e i := by
    refine ⟨fun i => if i ∈ t then (H.wt i ⬝ᵥ ν).toNat else 0, fun i p => ?_, fun i p => ?_, by rw [Finset.sum_ite_mem, Finset.univ_inter]⟩
    · obtain ⟨p, p'⟩ := (hs i).1 p
      simp only [if_pos ((ht i).2 p)]; omega
    · have : H.wt i ∈ Λ → ¬(0 : ℤ) < H.wt i ⬝ᵥ ν := fun a b => p ((hs i).2 ⟨a, b⟩)
      by_cases f : i ∈ t
      · have := this ((ht i).1 f)
        simp only [if_pos f]; omega
      · simp only [if_neg f]
  rw [property_embedding_monotone_in_R]
  have matrix_map_subtype : ∀ {k : ℕ} {z : ℤ}, (k : ℤ) = z → (ϖ ^ z).1 = ϖ.1 ^ k := fun h => by rw [← h, _root_.zpow_natCast, Units.val_pow_eq_pow_val]
  let bounded_strip_region : (Fin n → ℕ) → Type := fun e => ∀ i, lie_algebra_data O ϖ ρ (e i)
  have inverse_jacobian_column : ∀ e, Nat.card (bounded_strip_region e) = q ^ ∑ i, e i := fun e => by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun i _ => by rw [card_fixed_point_vanishing d τ, hq]
  haveI spec_inclusion_to_invertible_subalgebra : ∀ e, Finite (bounded_strip_region e) := fun e => Nat.finite_of_card_ne_zero (by rw [inverse_jacobian_column]; positivity)
  let cs : sq_matrix n K → Set (sq_matrix n K) := fun g => (g * ·) '' G H Λ O.toSubring
  let h_iso_2 : bounded_strip_region e → Set (sq_matrix n K) := fun ξ => cs (H.nat_poly_bound_growth_bound_predicates ν ϖ * F H s fun i => (ξ i).1)
  let ψ : bounded_strip_region e ⊕ (Σ p : (Fin n → Fin n) × {i // i ∈ s}, bounded_strip_region (e - Pi.single p.2.1 1)) → Set (sq_matrix n K) := Sum.elim h_iso_2 fun p =>
    cs (O.toSubring.subtype.mapMatrix (r p.1.1) * (H.nat_poly_bound_growth_bound_predicates ν ϖ * F H s fun i => (p.2 i).1))
  generalize hS : {S : Set (sq_matrix n K) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.nat_poly_bound_growth_bound_predicates ν ϖ * ·) '' G H Λ O.toSubring} = 𝒮
  have sub : 𝒮 ⊆ ψ '' Set.univ := by
    rw [← hS]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨M, p, rfl⟩ := G_over_A_lifts_to_top γ'.two hk
    obtain ⟨μ, u, hu, y, hy, f⟩ := γ'.div_nat_map r1 r2 ν p
    obtain ⟨a, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := γ'.degree_threshold_bound (monic_polynomial_eval d).mem (monic_polynomial_eval d).nonunit_iff_valuation_lt_one (monic_polynomial_eval d).bounded_div_instance (b Λ) τ nd hs hu hy
    have iterate_ack_four_le_ack_six : ∀ i, ϖ.1 ^ e i * a i ∈ O.toSubring := fun i => by
      by_cases z : i ∈ s
      · rw [← matrix_map_subtype (e1 i z)]; exact a3 i
      · rw [a1 i z, mul_zero]; exact zero_mem _
    rcases f with rfl | ⟨f, i, i_two_ge_one, inv_gamma_mul_eq_one, rfl⟩
    · exact ⟨.inl fun i => ⟨a i, a2 i, iterate_ack_four_le_ack_six i⟩, trivial, ((span_equals γ).2 ackermann_bound_by_A).symm⟩
    refine ⟨.inr ⟨(f, ⟨i, (hs i).2 i_two_ge_one⟩), fun j => ⟨a j, a2 j, ?_⟩⟩, trivial, ((span_equals γ).2 ?_).symm⟩
    · show ϖ.1 ^ (e j - (Pi.single i 1 : Fin n → ℕ) j) * a j ∈ _
      by_cases z : j = i
      · rw [z, Pi.single_eq_same, ← matrix_map_subtype (z := -1 + H.wt i ⬝ᵥ ν) (by have := e1 i ((hs i).2 i_two_ge_one); have := i_two_ge_one.2; omega)]
        exact a_le_t_minus_invR_times_J_with_Q i inv_gamma_mul_eq_one
      · rw [Pi.single_eq_of_ne z]; exact iterate_ack_four_le_ack_six j
    · rw [map_mul, mul_assoc]; exact ackermann_bound_by_A.mul _
  have fin := (Set.finite_univ.image ψ).subset sub
  have z0 : ∀ (ξ : bounded_strip_region e) i, i ∉ s → (ξ i).1 = 0 := fun ξ i p => zero_level_trivial τ (e2 i p) _
  refine ⟨𝒮.ncard, fin.cast_ncard_eq.symm, ?_, ?_⟩
  · rw [← inverse_jacobian_column, ← Set.ncard_univ]
    refine Set.ncard_le_ncard_of_injOn h_iso_2 (fun ξ _ => hS ▸ ⟨_, filtration_element_in_submonoid (s := s) (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * (ξ i).1) fun i p =>
      root_elem_in_group_G (filtration_element_nonzero_algebraic_group_decomposition ((hs i).1 p)) ((hs i).1 p).1 (by rw [matrix_map_subtype (e1 i p)]; exact (ξ i).2.2), congrArg cs (unit_twist_commutes_with_F _ _ _ _)⟩) (fun ξ _ index_map_2 _ f => ?_) fin
    have := ((span_equals γ).1 f).mul (H.nat_poly_bound_growth_bound_predicates (-ν) ϖ)
    rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (mul_inverse_eq_one ν ϖ), one_mul, one_mul] at this
    exact funext fun i => Subtype.ext (congrFun (uniqueness_of_invariant_coefficients γ nd hs τ γ'.tohypothesis_structure_nonzero_weights (z0 index_map_2) (z0 ξ) (fun i => (index_map_2 i).2.1) (fun i => (ξ i).2.1) this) i)
  · have h1 := (Set.ncard_le_ncard sub (Set.finite_univ.image ψ)).trans (Set.ncard_image_le Set.finite_univ)
    rw [Set.ncard_univ, Nat.card_sum, Nat.card_sigma, inverse_jacobian_column] at h1
    have h2 : ∀ p : (Fin n → Fin n) × {i // i ∈ s}, q * Nat.card (bounded_strip_region (e - Pi.single p.2.1 1)) = q ^ ∑ i, e i := fun p => by
      rw [inverse_jacobian_column, ← pow_succ']
      congr 1
      rw [show 1 = ∑ j, (Pi.single p.2.1 1 : Fin n → ℕ) j by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := e1 _ p.2.2
      have := ((hs _).1 p.2.2).2
      by_cases z : j = p.2.1
      · simp [z]; omega
      · simp [z]
    have h3 : Fintype.card ((Fin n → Fin n) × {i // i ∈ s}) ≤ n ^ n * n := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
    refine (Nat.mul_le_mul_left q h1).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.finsupp_of_tuple : state_type_bounded_approximation_arrays (structure_equiv_lift · 5) property_with_bound rfl := fun n l H σ R₀ hR sz => by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  obtain ⟨c, _ : c ≤ structure_equiv_lift R₀ 4, -, h⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.countable_submodule_fin_direct_sum n l H σ R₀ hR sz
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ q d ⟨b, bound_iterated, k_leq_R_bound⟩ q0 hq ν t ht => ?_⟩
  obtain ⟨m, p1, p2, two_pow_le_ack_three⟩ := h Λ K O ϖ q d ⟨b * (c + 1 : ℕ), mul_mem bound_iterated (natCast_mem _ _), by
    rw [← k_leq_R_bound, Nat.factorial_succ, Nat.cast_mul, mul_assoc]⟩ q0 hq ν t ht
  refine ⟨m, p1, p2, Nat.le_of_mul_le_mul_left (two_pow_le_ack_three.trans ?_) q0⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)
end almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
open Matrix almost_complex_lattice_automorphic.L
open fast_growing_bounds_algebraic.algebraic_group_decomposition (state_type_bounded_approximation_arrays structure_equiv_lift Sc constant_coeff_preserves_vanishing_pair exists_bound_for_factorial_invertibility exists_bound_for_two_properties exists_bound_for_factorial_bound_arithmetic_structure_2 exists_bound_for_factorial_bound_arithmetic_structure_3 factorial_invertibility_preserves_relation bounded_degree_on_weight_filtered_set)
open frobenius_lift_framework (graded_structure)
open fast_growing_bounds_algebraic.algebraic_group_decomposition (factorial_unit_local_ring_bound)
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.dim4_case6_evaluation_extension_holds : state_type_bounded_approximation_arrays (structure_equiv_lift · 4) bounded_root_element_factorization rfl := fun n l H σ R₀ hR sz => by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  obtain ⟨c, _, hc⟩ := factorial_unit_local_ring_bound σ hR sz
  obtain ⟨N, _, hN⟩ : ∃ N, N = 3 * (n + 1) ^ n ∧ ∀ Λ (A : Type) [CommRing A] (B : Subring A), graded_hopf_algebra_structure H B → ∀ g ∈ def_root_group_frobenius H Λ B,
    boolean_formula H B (Q_nonneg_diagonal H B {i | H.wt i ∈ Λ}) N g := ⟨_, rfl, bounded_degree_on_weight_filtered_set σ⟩
  refine ⟨c + N + 5 * n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ hϖ ok ν k hk h => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.lift_mul_invariance
  have γ := (γ'.map O.toSubring.subtype).tohypothesis_structure_nonzero_weights
  have W : ∀ {Λ g}, g ∈ G H Λ O.toSubring → boolean_formula H O.toSubring (Q_nonneg_diagonal H O.toSubring {i | H.wt i ∈ Λ}) (n + N + (n + 0 + n)) g := fun {Λ g} hg => by
    obtain ⟨u, a1, s, a2, v, a3, t, a_le_t_minus_invR_times_J_with_Q, v', ackermann_bound_by_A, rfl⟩ := γ'.Iwasawa_decomposition_subring (b Λ) (all_ones_satisfies_weight_condition σ) (all_ones_satisfies_weight_condition σ) hg
    have p : ∀ {ν g}, g ∈ p_adic_field_data H Λ O.toSubring ν → boolean_formula H O.toSubring (Q_nonneg_diagonal H O.toSubring {i | H.wt i ∈ Λ}) n g := fun h =>
      .p_adic_field_data γ'.tohypothesis_structure_nonzero_weights h fun i p a q => ⟨filtration_element_nonzero_algebraic_group_decomposition p, p.1, q⟩
    exact ((p a1).mul projection_matrix (hN Λ K _ γ' s a2)).mul projection_matrix (((p a3).mul projection_matrix (.tor a_le_t_minus_invR_times_J_with_Q)).mul projection_matrix (p ackermann_bound_by_A))
  let Q : Fin n → K → Prop := fun i a => H.wt i ≠ 0 ∧ H.wt i ∈ Λ ∧ a ∈ O.toSubring ∧ (ϖ ^ (-(H.wt i ⬝ᵥ ν))).1 * a ∈ O.toSubring
  show boolean_formula H O.toSubring Q _ k
  by_cases z : ϖ⁻¹.1 ∈ O.toSubring
  · exact (W hk).mono (by omega) fun i a q => ⟨q.1, q.2.1, q.2.2,
      mul_mem (zpow_mem (show ϖ ∈ O.toSubring.toSubmonoid.units from ⟨hϖ, z⟩) _).1 q.2.2⟩
  have mod_p_map : ∀ i a, ∀ r ∈ O.toSubring, Q i a → Q i (r * a) := fun i a r p q =>
    ⟨q.1, q.2.1, mul_mem p q.2.2.1, by rw [mul_left_comm]; exact mul_mem p q.2.2.2⟩
  obtain ⟨u, a1, m, a2, u', a3, rfl⟩ := γ'.theta_proportionality (ν := -ν) (b Λ) hk fun s t f r r1 r2 => by
    have := mul_mem (G_entries_in_A γ'.two h s t) r1
    rw [graded_structure.nat_poly_bound_growth_bound_predicates, graded_structure.nat_poly_bound_growth_bound_predicates, mul_diagonal, diagonal_mul, mul_right_comm, mul_assoc _ _ r, r2, mul_one, ← Units.val_mul, ← _root_.zpow_add,
      alt_denominator_iff hϖ z] at this
    rw [sub_dotProduct, dotProduct_neg (H.wt t)] at f
    omega
  have pi := mul_inverse_eq_one (H := H) ν ϖ
  have twist_unit : ∀ v ∈ weight_ker_subgroup Λ (-ν), v ⬝ᵥ ν = 0 := fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (membership_characterization_root_group_frobenius.1 p).2)
  have lo : ∀ {i}, H.wt i ∈ tower_10_pow_100 Λ (-ν) 0 → H.wt i ⬝ᵥ ν ≤ 0 := fun p => by have := p.2; rw [dotProduct_neg] at this; omega
  have h1 : right_divisibility H Λ O.toSubring (m * (u' * H.nat_poly_bound_growth_bound_predicates ν ϖ)) (H.nat_poly_bound_growth_bound_predicates ν ϖ) :=
    ((equiv_torus_element hϖ a3 fun i _ p => ⟨p.1, lo p⟩).mul m).trans ⟨m, G_monotone_in_Lambda inf_le_left a2, commute_orthogonal a2 twist_unit ϖ⟩
  obtain ⟨unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span⟩ := ((h1.symm γ).mul (H.nat_poly_bound_growth_bound_predicates (-ν) ϖ * u)).trans (c := 1) ⟨_, h, by simp only [mul_assoc, one_mul]⟩
  obtain ⟨s, nd, e, hs⟩ := list_prod_in_group (H := H) (tower_10_pow_100 Λ (- -ν) 0)
  obtain ⟨a, p1, p2, rfl⟩ := factorization_via_weight_list γ'.tohypothesis_structure_nonzero_weights nd hs a1
  rw [unit_twist_commutes_with_F, mul_assoc, mul_eq_one_comm.1 pi, mul_one, one_mul] at K_difference_in_span
  have two_pow_le_ack_three := membership_transfer_from_F_entries γ γ'.tohypothesis_structure_nonzero_weights nd hs (fun i q => by rw [p2 i q, mul_zero]) (K_difference_in_span ▸ G_entries_in_A γ'.two pair_four_eq_neg_2)
  refine ((((boolean_formula.F fun i q => ⟨filtration_element_nonzero_algebraic_group_decomposition ((hs i).1 q), ((hs i).1 q).1, p1 i, dotProduct_neg (H.wt i) ν ▸ two_pow_le_ack_three i⟩).mono e fun _ _ => id).mul mod_p_map
    ((W a2).mono le_rfl fun i a q => ⟨q.1, (membership_characterization_root_group_frobenius.1 q.2.1).1, q.2.2, mul_mem (uniformizer_power_in_A hϖ (by rw [twist_unit _ q.2.1]; omega)) q.2.2⟩)).mul mod_p_map
    (.p_adic_field_data γ'.tohypothesis_structure_nonzero_weights a3 fun i p a q => ⟨filtration_element_nonzero_algebraic_group_decomposition p, p.1, q, mul_mem (uniformizer_power_in_A hϖ (neg_nonneg.2 (lo p))) q⟩)).mono (by omega) fun _ _ => id
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.congruence_lift_step : state_type_bounded_approximation_arrays (structure_equiv_lift · 4) realization_and_frame_condition rfl := fun n l H σ R₀ hR sz => by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  obtain ⟨c, _, hc⟩ := factorial_unit_local_ring_bound σ hR sz
  refine ⟨c + 5, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ p hp k S h1 h2 h g hg j => ?_⟩
  obtain ⟨γ, b⟩ := hc c le_rfl ℤ_[p] (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    (hp.out.coprime_iff_not_dvd.2 fun z => by have := hp.out.dvd_factorial.1 z; omega)))
  have : ∀ j, ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, comparison_condition (Ideal.span {(p : ℤ_[p]) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => simpa using h
    | succ j ih => exact fun g hg => γ.congruence_lift_step (b Λ) hp.out (by omega) PadicInt.prime_p.not_unit h1 h2 j ih hg
  obtain ⟨s, a, e⟩ := this j g hg
  exact ⟨s, a, fun r t => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ j.le_succ) (e r t)⟩
end almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open fast_growing_bounds_algebraic.algebraic_group_decomposition (state_type_bounded_approximation_arrays structure_equiv_lift Sc constant_coeff_preserves_vanishing_pair exists_bound_for_factorial_invertibility exists_bound_for_two_properties exists_bound_for_factorial_bound_arithmetic_structure_2 exists_bound_for_factorial_bound_arithmetic_structure_3 factorial_invertibility_preserves_relation bounded_degree_on_weight_filtered_set)
open frobenius_lift_framework (graded_structure)
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open diophantine_valuation_approximation (def_null_condition parameter_conditions)
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.le_factorial : state_type_bounded_approximation_arrays (structure_equiv_lift · 5) diophantine_valuation_approximation.factorization_via_weight_shift rfl := fun n l H σ R₀ hR sz => by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  obtain ⟨c, _, c0, h1⟩ := exists_bound_for_two_properties σ sz hT.1
  obtain ⟨c', _ : c' ≤ structure_equiv_lift R₀ 4, -, h2⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.eval_shift_hom n l H σ R₀ hR sz
  refine ⟨c + c', by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ F _ O ϖ dvd_map ok μ ν b m w_of_EE_identity w_of_WEx_identity => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add _ ok.lift_mul_invariance
  have γ' := γ.map O.toSubring.subtype
  have u : ∀ {ν ν'}, parameter_conditions H Λ O.toSubring ϖ ν (H.nat_poly_bound_growth_bound_predicates ν' ϖ) → compatible_data H Λ ν ν' := fun {ν ν'} h => by
    have k : ∀ {ν g}, parameter_conditions H Λ O.toSubring ϖ ν g → ∃ η, compatible_data H Λ η ν ∧ (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ η) ∧
        parameter_conditions H Λ O.toSubring ϖ η g := by
      rintro ν _ ⟨k, matrix_right_inverse, k', matrix_left_inverse, rfl⟩
      obtain ⟨η, a, d⟩ := σ.affine_set Λ 1 ν
      obtain ⟨s, s1, s2⟩ := γ.subring_equiv_conjugation a
      obtain ⟨s', cancellation_mod_three, existence_bound_nat_param, -⟩ := γ'.G_has_inverses s1
      exact ⟨η, a, fun i p q => (em (H.wt i = 0)).elim (fun z => by simp [z]) fun z => d _ ⟨⟨i, rfl⟩, p, differential_order.nonneg_nonzero_dot_one_positive q z⟩, _, mul_mem matrix_right_inverse s1, _,
        mul_mem cancellation_mod_three matrix_left_inverse, by rw [mul_assoc k s, s2]; simp only [mul_assoc, ← mul_assoc s, existence_bound_nat_param, one_mul]⟩
    obtain ⟨η, a, p⟩ := k h
    obtain ⟨η', a', p'⟩ := k (ν := ν') ⟨1, one_mem _, 1, one_mem _, (by simp : H.nat_poly_bound_growth_bound_predicates ν' ϖ = _)⟩
    obtain rfl := (h2 Λ F O ϖ dvd_map (ok.le le_add_self) _ (torus_in_group_G (differential_order.mem_T ν' ϖ))).unique p p'
    exact a.symm.trans a'
  obtain ⟨-, h, hm⟩ := dvd_map
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have m1 := fun i => (abs_le.1 (m i)).2
  have nb := fun ν g => γ.mul_comm_le_mul_pow_add (Λ := Λ) (g := g) δ h (fun a p => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 (hm.le p)
    exact (Units.inv_mul_cancel_left ϖ z.1).symm ▸ z.2) m1 ν
  obtain ⟨μ', a1, k, a2, y, a3, a_le_t_minus_invR_times_J_with_Q⟩ := nb (-ν) _ w_of_WEx_identity
  have kappa_injective : H.nat_poly_bound_growth_bound_predicates ν ϖ * k * H.nat_poly_bound_growth_bound_predicates (-ν) ϖ ∈ centralizer_submonoid H ν Λ O.toSubring ϖ :=
    centralizer_char_algebraic_group_decomposition.2 ⟨by simpa only [neg_neg] using a2.2, k, a2.1, by rw [mul_assoc, H_inv_mul_self, mul_one]⟩
  obtain ⟨r, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := γ'.invertibility_in_group kappa_injective
  have ackermann_bound_by_A : r * b * H.nat_poly_bound_growth_bound_predicates ν ϖ = H.nat_poly_bound_growth_bound_predicates (ν + μ') ϖ * y := by
    rw [← add_apply_2, ← one_mul (_ * y), ← minimum_exponential_sum_implies_zero_derivative, mul_assoc r, mul_assoc r, mul_assoc (_ * k), ← mul_assoc (H.nat_poly_bound_growth_bound_predicates (-ν) ϖ), ← mul_assoc (H.nat_poly_bound_growth_bound_predicates (-ν) ϖ),
      H_inv_mul_self, one_mul, mul_assoc _ k, ← mul_assoc k, ← a_le_t_minus_invR_times_J_with_Q, ← mul_assoc (H.nat_poly_bound_growth_bound_predicates ν ϖ), ← mul_assoc (H.nat_poly_bound_growth_bound_predicates ν ϖ), differential_order.mul_inverse_eq_one, one_mul]
  obtain ⟨μ'', bound_iterated, t, k_leq_R_bound, z, card_le_two_pow_T, block_matrix_assembly⟩ := nb (ν + μ') (r * b) (by
    obtain ⟨k, matrix_right_inverse, k', matrix_left_inverse, rfl⟩ := w_of_EE_identity
    exact ⟨_, mul_mem r1.1 matrix_right_inverse, k', matrix_left_inverse, by simp only [mul_assoc]⟩)
  have q : ∀ {η t z}, t ∈ centralizer_submonoid H (ν + μ') Λ O.toSubring ϖ → r * b = t * H.nat_poly_bound_growth_bound_predicates η ϖ * z →
      ∃ y ∈ G H Λ O.toSubring, z * H.nat_poly_bound_growth_bound_predicates ν ϖ = H.nat_poly_bound_growth_bound_predicates (ν + μ' - η) ϖ * y := fun {η t z} p e => by
    obtain ⟨t', t1, -, t2⟩ := γ'.invertibility_in_group p
    obtain ⟨-, y', one_le_y_x, y2⟩ := centralizer_char_algebraic_group_decomposition.1 t1
    refine ⟨_, mul_mem one_le_y_x a3, ?_⟩
    rw [sub_eq_neg_add, ← add_apply_2, mul_assoc, ← mul_assoc _ y', ← y2, mul_assoc t', ← ackermann_bound_by_A, e]
    simp only [← mul_assoc t', ← mul_assoc (H.nat_poly_bound_growth_bound_predicates (-η) ϖ), t2, H_inv_mul_self, one_mul]
  obtain ⟨y', one_le_y_x, y2⟩ := q k_leq_R_bound block_matrix_assembly
  obtain ⟨y'', h_zero_set_cover, def_delta_weighted_term, -⟩ := γ'.G_has_inverses one_le_y_x
  obtain ⟨s, s1, s2⟩ := γ.subring_equiv_conjugation (σ.std_inner_product_bound_transfer (Λ := Λ) (ν := ν + μ') (σ.std_inner_product_transfer (p := (· ≤ 1)) a1.symm m1) (σ.std_inner_product_transfer (p := (· ≤ 1)) bound_iterated.symm m1)
    ((add_sub_cancel_right ν μ').symm ▸ u ⟨z, card_le_two_pow_T, y'', h_zero_set_cover, by rw [y2, mul_assoc, def_delta_weighted_term, mul_one]⟩))
  obtain ⟨s', cancellation_mod_three, existence_bound_nat_param, -⟩ := γ'.G_has_inverses (G_monotone_in_Lambda inf_le_left s1)
  have le_two_pow_T : r * b = t * s * H.nat_poly_bound_growth_bound_predicates μ' ϖ * (s' * z) := by rw [block_matrix_assembly, mul_assoc t s, s2]; simp only [mul_assoc, ← mul_assoc s, existence_bound_nat_param, one_mul]
  have poly_struct_invariance := mul_mem k_leq_R_bound (G_le_submonoid s1)
  exact ⟨μ', _, _, _, γ.subring_equiv_conjugation a1, kappa_injective, poly_struct_invariance, centralizer_char_algebraic_group_decomposition.2 ⟨mul_mem cancellation_mod_three card_le_two_pow_T, by simpa only [add_sub_cancel_right] using q poly_struct_invariance le_two_pow_T⟩, by
    rw [mul_assoc _ (t * s), mul_assoc, ← le_two_pow_T, ← mul_assoc, r2, one_mul]⟩
open Polynomial in
theorem _root_.fast_growing_bounds_algebraic.algebraic_group_decomposition.measure_polynomial_expansion : state_type_bounded_approximation_arrays (structure_equiv_lift · 5) diophantine_valuation_approximation.local_matrix_polynomial_property rfl := fun n l H σ R₀ hR sz => by
  have hT := constant_coeff_preserves_vanishing_pair hR sz
  obtain ⟨c, _, c0, h1⟩ := exists_bound_for_two_properties σ sz hT.1
  obtain ⟨c', _ : c' ≤ structure_equiv_lift R₀ 4, -, h2⟩ := fast_growing_bounds_algebraic.algebraic_group_decomposition.dim4_case6_evaluation_extension_holds n l H σ R₀ hR sz
  refine ⟨c + 2 * c', by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ F _ O ϖ h ok ν k kl => ?_⟩
  have γ := (h1 _ le_self_add _ ok.unit').1
  have t2 := (γ.map (C : F →+* F[X])).two
  obtain ⟨s, s1, s2, t, t1, rfl⟩ := h2 Λ F O ϖ h (ok.le (by omega)) ν k kl.1 kl.2
  clear kl
  have cm : ∀ a ∈ O, C a ∈ (mapRingHom O.subtype).range := fun a p => ⟨C ⟨a, p⟩, map_C _⟩
  have witt_index_inl : 1 - X ∈ (mapRingHom O.subtype).range := sub_mem (one_mem _) ⟨X, map_X _⟩
  suffices ∃ B : sq_matrix n F[X], (∀ i j, (B i j).natDegree ≤ 2 * s.length) ∧ (evalRingHom 0).mapMatrix B = (s.map fun p => x H p.1 p.2).prod * t ∧
      (evalRingHom 1).mapMatrix B = t ∧ B ∈ centralizer_submonoid H ν Λ (mapRingHom O.subtype).range (Units.map (C : F →+* F[X]).toMonoidHom ϖ) from
    let ⟨B, a, b, d, e⟩ := this; ⟨B, fun i j => (a i j).trans (by omega), b, (show B.map (eval 1) = t from d).symm ▸ t1, e⟩
  clear s1
  induction s with
  | nil =>
    refine ⟨(C : F →+* F[X]).mapMatrix t, by simp, by ext; simp, by ext; simp, G_le_submonoid (torus_in_group_G ?_)⟩
    exact (t_upper_bound fun ν u a b => Submonoid.mem_comap.2 (phi_map_matrix_commutes C ν u ▸ unit_action_in_T ν (cm _ a) (cm _ b)) : _ ≤ (T H _).comap (C : F →+* F[X]).mapMatrix) t1
  | cons p s ih =>
    obtain ⟨⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩, s2⟩ := List.forall_mem_cons.1 s2
    obtain ⟨B, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := ih s2
    refine ⟨x H p.1 (C p.2 * (1 - X)) * B, fun i j => (congrArg natDegree Matrix.mul_apply).trans_le
      (natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans ?_),
      by rw [map_mul, map_x_component _ t2, k_leq_R_bound]; simp [mul_assoc], by rw [map_mul, map_x_component _ t2, card_le_two_pow_T]; simp [x_at_zero_is_one],
      mul_mem (root_vector_in_submonoid p1 p2 (mul_mem (cm _ two_pow_le_ack_three) witt_index_inl) (by rw [← mul_assoc, ← map_zpow]; exact mul_mem (C_mul (R := F) ▸ cm _ pow_four_le_two_pow) witt_index_inl)) block_matrix_assembly⟩
    have e : x H p.1 (C p.2 * (1 - X)) i a = C ((1 : sq_matrix n F) i a) + C (p.2 * (ad H.L F (Pi.single p.1 1)) i a) * (1 - X) +
        C (Ring.inverse 2 * p.2 ^ 2 * ((ad H.L F (Pi.single p.1 1)) ^ 2) i a) * (1 - X) ^ 2 := by
      have : (Ring.inverse 2 : F[X]) = C (Ring.inverse 2) := t2.mul_left_cancel (by
        rw [Ring.mul_inverse_cancel _ t2, ← map_ofNat C 2, ← map_mul, Ring.mul_inverse_cancel _ γ.two, map_one])
      simp only [x, ad_single_basis_image, pow_two (Matrix.map _ _), Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, map_apply, smul_eq_mul, this, map_mul, map_sum,
        map_intCast, map_pow, one_apply, apply_ite C, map_one, map_zero]
      ring
    have : (x H p.1 (C p.2 * (1 - X)) i a).natDegree ≤ 2 := by rw [e]; compute_degree
    have := bound_iterated a j
    rw [List.length_cons]; omega
end almost_complex_lattice_automorphic.algebraic_group_decomposition
