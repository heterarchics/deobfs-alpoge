import Proofs.q_submodule_formal_series_approximation
import Proofs.coproduct_map_properties

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.L Filter Topology almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4
open frobenius_lift_framework (complex_structure_matrix trace_JAJA OpSubgroupStructure map_int_to_rat)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ}

section
variable {s : approx_condition_A} {E E' : period_domain_seminorm_axiom_bundle s D} {q : sq_matrix s.s.N ℂ} {Z : vec_2 s.s.N ℂ} {y : vec_2 D.n ℝ}
theorem lie_and_weight_conditions_from_membership (a : analytic_path_structure s E 0 y) (b : analytic_path_structure s (q * E) 0 y) : Lie.is_good_transform s.H.L q ∧ strict_weight_vanishing s.H s.μ q := by
  obtain ⟨q', c, d, e⟩ := uniqueness_up_to_Lie a b
  obtain ⟨-, ⟨S, h⟩, -⟩ := frame_at_zero_iff.1 a
  obtain rfl : q = q' := ext_iff_mulVec.2 fun z => by
    rw [← h.twisted_eval_hom z, mulVec_mulVec (S *ᵥ z), mulVec_mulVec (S *ᵥ z)]; exact congrArg (· *ᵥ _) e
  exact ⟨c, d⟩
theorem membership_transfer_under_scaling {d α} (a : analytic_path_structure s E Z y) (k : multiplier_structure D D d α) (e : E' * le_pow_base_bound α = E) : analytic_path_structure s E' Z (transpose_2 α y) :=
  neg_Z_equiv.1 (transfer_q_submodule_and_formal_series (neg_Z_equiv.2 a) k ((Matrix.mul_assoc _ _ _).trans (congrArg _ e)))
theorem membership_scaling_by_lie_element (a : analytic_path_structure s E Z y) (b : Lie.is_good_transform s.H.L q) (f : strict_weight_vanishing s.H s.μ q) : analytic_path_structure s (q * E) (q *ᵥ Z) y := by
  have := Lie_mul_stability (neg_Z_equiv.2 a) b f
  rwa [← Matrix.mul_assoc, show q * ex s.H (-Z) = ex s.H (q *ᵥ -Z) * q by
    simp only [ex, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, b.2, (SemiconjBy.pow_right (b.2 (-Z)) 2).eq, mul_one,
      one_mul], mulVec_neg, Matrix.mul_assoc, neg_Z_equiv] at this
end

theorem vanishing_polynomial_implies_group_orbit_relation (pd : matrix_entries_are_polynomials_of_degree_le) (to_onnf_abbrev : direct_sum_submodule_correspondence) (lp : direct_sum_preserves_structure) (p_lifts_to_ring : all_decomposable) (field_descent_valuation_3 : F.field_descent_valuation) {d M α x x'} (b : multiplier_structure D D d α) (m : 0 < M) (h3 : 3 ∣ M)
    (max_bound_bounded_arithmetic_instances_3_2 : x ∈ D.X) (h_d'_prop : x' ∈ D.X) (h : ∀ j (P : MvPolynomial (Fin (C.r M) × Fin (C.r M)) ℂ), P.IsHomogeneous j →
      (∀ z ∈ D.X, MvPolynomial.eval (fun a => C.θ M z a.1 * C.θ M (transpose_2 α z) a.2) P = 0) →
      MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P = 0) :
    ∃ γ ∈ D.tag_of M, ∃ γ' ∈ D.tag_of M, x' = multiplicative_action_instance γ' (transpose_2 α (multiplicative_action_instance γ x)) := by
  obtain ⟨D₂, ι, h_annihilator_2⟩ := pd D D
  obtain ⟨V, -, v1, v2⟩ := (field_descent_valuation_3 D ⊤ x).1 ⟨max_bound_bounded_arithmetic_instances_3_2, fun _ _ _ _ => trivial, fun _ _ => filtration_structure_module_map_teichmuller_2.mem_real_span_top _⟩
  obtain ⟨G, hG⟩ := (to_onnf_abbrev D D D₂ ι h_annihilator_2).1 V α
  have gl_int_to_matrix_R := ((to_onnf_abbrev D D D₂ ι h_annihilator_2).2.2 V α G hG).2.1
  obtain ⟨T, t1, t2⟩ := (p_lifts_to_ring D D D₂ ι h_annihilator_2 C C M V α G x (map_to_real_x α *ᵥ x) m h3 ⟨v1, b.2.1.2 x max_bound_bounded_arithmetic_instances_3_2, fun a _ => ⟨fun a' _ =>
    (adjugate_mul_vec_compat b.2.1 a a').symm, by rw [← coe_matrix_vecMul_commute]; exact (parabolic_automorphism_structure.commutator_x (hom_equivariance_of_ad b.2.1) _ _).symm⟩⟩ hG).1.1
  have sg : ∀ x x', slice_by_index ι (C.θ M) (C.θ M) (probability_x ι x x') = fun a => C.θ M x a.1 * C.θ M x' a.2 := fun x x' =>
    funext fun a => by simp only [slice_by_index, coprod_map_apply_inl, coprod_map_apply_inr]
  obtain ⟨γ, g1, z, integer_matrix_one, total_scale⟩ := t2.ge (show probability_x ι x x' ∈ _ from ⟨(h_annihilator_2.2.1 x x').2 ⟨max_bound_bounded_arithmetic_instances_3_2, h_d'_prop⟩, fun _ u => by
    obtain ⟨j, P, delta_x_expansion_sum, -, rfl⟩ := t1 u
    simp only [sg]
    refine h j P delta_x_expansion_sum fun z c => ?_
    rw [← sg]
    exact (t2.le ⟨1, one_mem _, _, ⟨(h_annihilator_2.2.1 _ _).2 ⟨c, b.2.1.2 _ c⟩, by
      rw [degree_six_exceptional_bound, gl_int_to_matrix_R]; exact ⟨(v2.ge ⟨c, filtration_structure_module_map_teichmuller_2.mem_real_span_top _⟩).2, (mulVec_sub _ _ _).symm⟩⟩, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one _).symm⟩).2 _ u⟩)
  obtain ⟨γ₁, a1, γ₂, a2, a3⟩ := ((lp D D D₂ ι h_annihilator_2).1 M γ h3).1 g1
  obtain ⟨z₁, z₂, rfl⟩ := coprod_map_surjective (e := ι) z
  rw [multiplicative_action_instance, a3, pair_map_commutes _ Int.cast_zero, block_matrix_mul_vec_equivalence_block_matrix_properties, coprod_map_injective] at total_scale
  have power_p_minus_one_in_closure := integer_matrix_one.2
  rw [degree_six_exceptional_bound, gl_int_to_matrix_R, mulVec_sub, sub_left_inj] at power_p_minus_one_in_closure
  refine ⟨_, inv_mem a1, γ₂, a2, total_scale.2.trans (congrArg (multiplicative_action_instance γ₂) ?_)⟩
  rw [show x = multiplicative_action_instance γ₁ z₁ from total_scale.1, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, inv_mul_cancel, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one]
  exact power_p_minus_one_in_closure.2
theorem main_result_q_submodule_and_formal_series (pd : matrix_entries_are_polynomials_of_degree_le) (to_onnf_abbrev : direct_sum_submodule_correspondence) (lp : direct_sum_preserves_structure) (p_lifts_to_ring : all_decomposable) (field_descent_valuation_3 : F.field_descent_valuation) : theorem_package_C := fun ln fiber_norm_scaling analytic_eval_hom pos li D C g ite_choice => by
  obtain ⟨c₁, h, pos⟩ := pos D C g ite_choice
  obtain ⟨c₂, -, li⟩ := li D C g ite_choice
  refine ⟨c₁ + c₂, by omega, fun p _ e o c M k k' U U' Q Q' h h' y E y' E' d α Z x F x' F' m l l' a a' b e1 e2 s s' t t' r r' => ?_⟩
  obtain ⟨-, -, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M
  have max_bound_bounded_arithmetic_instances_3_2 := ((p2 _ _ (((p2 U h l).2 _ (relation_weakening (j := 1) s)).2 Q t).1).1 M _ _ _ r).1
  have h_d'_prop := ((p2 _ _ (((p2 U' h' l').2 _ (relation_weakening (j := 1) s')).2 Q' t').1).1 M _ _ _ r').1
  obtain ⟨Z, s₀, rfl⟩ := factor_out_power (j := 1) s
  obtain ⟨Z', s', z⟩ := factor_out_power (j := 1) s'
  rw [mulVec_smul] at z t'
  obtain rfl := smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero)) z
  subst e1
  have embed_to_r_vector := (p2 U h l).1 M k y E a
  have g_inverse_lipschitz : h⁻¹ * E' * le_pow_base_bound α = h⁻¹ * E := (Matrix.mul_assoc _ _ _).trans (congrArg _ e2)
  have eventually_property_c_at_top : h'⁻¹ * h * (h⁻¹ * E') = h'⁻¹ * E' := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 l.1)]
  have q := lie_and_weight_conditions_from_membership (q := h'⁻¹ * h) (transfer_q_submodule_and_formal_series embed_to_r_vector b g_inverse_lipschitz) (by rw [eventually_property_c_at_top]; exact (p2 U' h' l').1 M k' _ E' a')
  obtain ⟨w, n⟩ := nilpotent_implies_relation ln embed_to_r_vector s₀.1
  obtain ⟨i, -, hS⟩ := li k U h y E Z w m l a s₀ n
  have n' : structure_factorization_bound e.toapprox_condition_A (h'⁻¹ * E') ((h'⁻¹ * h) *ᵥ Z) fun z => transpose_2 α (w z) := ⟨s'.1, n.2.mono fun z u =>
    (congrArg₂ (analytic_path_structure e.toapprox_condition_A · · (transpose_2 α (w z))) eventually_property_c_at_top (mulVec_smul _ z Z)).mp (membership_scaling_by_lie_element (membership_transfer_under_scaling u b g_inverse_lipschitz) q.1 q.2)⟩
  obtain ⟨i', -, hS'⟩ := li k' U' h' _ E' _ _ m l' a' s' n'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨κ, f, f_i_nonzero, f1⟩ := (fiber_norm_scaling D C p e.v k₀ M wt m.1 m.2.1).2.1 x max_bound_bounded_arithmetic_instances_3_2
  obtain ⟨κ', f', h_f_zero_outside, q_factor⟩ := (fiber_norm_scaling D C p e.v k₀ M wt m.1 m.2.1).2.1 x' h_d'_prop
  choose S s1 s2 using fun a => hS κ _ (f1 a)
  choose S' s1' s2' using fun a => hS' κ' _ (q_factor a)
  obtain ⟨v, boolean_component_weight⟩ := exists_eval_power_of_p analytic_eval_hom e.toLoc 0
  replace s2 := fun a => s2 a v Q x F (by rwa [boolean_component_weight]) r
  replace s2' := fun a => s2' a v Q' x' F' (by rwa [boolean_component_weight]) r'
  refine vanishing_polynomial_implies_group_orbit_relation (C := C) pd to_onnf_abbrev lp p_lifts_to_ring field_descent_valuation_3 b m.1 m.2.1 max_bound_bounded_arithmetic_instances_3_2 h_d'_prop fun j P delta_x_expansion_sum u => ?_
  have sc : ∀ x x', MvPolynomial.eval (fun a : _ × _ => f x * C.θ M x a.1 / C.θ 3 x i ^ κ *
      (f' x' * C.θ M x' a.2 / C.θ 3 x' i' ^ κ')) P = (f x / C.θ 3 x i ^ κ * (f' x' / C.θ 3 x' i' ^ κ')) ^ j *
        MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P := fun x x' => by
    rw [← locally_val_equals_ratio delta_x_expansion_sum]
    exact congrArg (MvPolynomial.eval · P) (funext fun a => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have := rel v (f := fun a z => f (w z) * C.θ M (w z) a.1 / C.θ 3 (w z) i ^ κ * (f' (transpose_2 α (w z)) * C.θ M (transpose_2 α (w z)) a.2 /
    C.θ 3 (transpose_2 α (w z)) i' ^ κ')) (S := fun a => S a.1 * S' a.2) (fun a => by
      rw [map_mul]; exact formal_series_mul (s1 a.1) (s1' a.2)) P (n.2.mono fun z c => by rw [sc, u _ c.1, mul_zero])
  simp only [map_mul, MulMemClass.coe_mul, ← fun a => (s2 a).2, ← fun a => (s2' a).2, sc] at this
  obtain ⟨a, -⟩ := Function.ne_iff.1 ((C.base M m.1 m.2.1).1.model.ne x max_bound_bounded_arithmetic_instances_3_2)
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero (div_ne_zero f_i_nonzero (pow_ne_zero _ (s2 a).1.2.1))
    (div_ne_zero h_f_zero_outside (pow_ne_zero _ (s2' a).1.2.1))))

theorem lift_matrix_invariance (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (c2 : F.main_rank_bound) {U y} (o : D.compatible_tau_lie U y) {γ} (g : γ ∈ D.tag_of 3)
    (e : multiplicative_action_instance γ '' D.shifted_set U y = D.shifted_set U y) : (∀ z ∈ D.exists_commute U, int_vec_to_rat γ *ᵥ z = z) ∧ ∀ a ∈ U, int_vec_to_rat γ *ᵥ a ∈ U := by
  obtain ⟨V, l, t, w⟩ := (field_descent_valuation_3 D U y).1 o
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := c2 D V y γ g t (w.symm ▸ e)
  refine ⟨fun z m => matrix_left_inverse z (mem_iff_ad_zero.2 fun x a => mem_iff_ad_zero.1 m x (l a)), fun z k => ?_⟩
  have q : real_span_lie V ⊓ D.pp y = real_span_lie U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (real_span_mono.2 l)) (by
    rw [finrank_meet_eq_double_dim o, finrank_meet_eq_double_dim t.1]; exact Nat.mul_le_mul_left 2 ((galois_gl_finite_fiber_3 D U y o).2.1 V t.1 w.ge).1)
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := orthogonal_complement_projection V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (nondegenerate_on_span t.1 _ (coe_mem_real_span a) (rational_orthogonality_lifts_to_real k)) j)) z
  have c := sub_mem k (l bound_iterated)
  rw [← add_sub_cancel b z, mulVec_add]
  generalize z - b = u at k_leq_R_bound c
  have n : ∀ x, (∀ r ∈ real_span_lie V, ad D.L ℝ x *ᵥ r ∈ real_span_lie V) → ad D.L ℝ x *ᵥ int_to_rat_coe u ∈ real_span_lie U ⊓ D.pp y → ad D.L ℝ x *ᵥ int_to_rat_coe u = 0 :=
    fun x a m => nondegenerate_on_span t.1 _ (q.ge m).1 fun r d => by rw [ad_skew_orthogonality, rational_orthogonality_lifts_to_real k_leq_R_bound _ (a r d), neg_zero]
  have h := n y (ad_real_span_closure t.1.2.2) ⟨o.2.2 _ c, _, rfl⟩
  rw [matrix_left_inverse u (mem_iff_ad_zero.2 fun x a => (ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (neg_eq_zero.2 (t.2 ((⊥ : nat_le_mul_class D.n).comap (ad D.L ℚ u).mulVecLin)
    (fun a (m : _ = 0) b (m' : _ = 0) => (twisted_discriminant u a b).trans (by
      rw [show ad D.L ℚ u *ᵥ a = 0 from m, show ad D.L ℚ u *ᵥ b = 0 from m', ad_zero_simultaneous_diagonalization_lie]; simp)) (fun x ⟨a, v, e⟩ =>
        span_rational_comap_iff.2 (by
          rw [← ad_real_commutes_with_coe, ad_antisymmetric_simultaneous_diagonalization_lie, n x (sub_implies_lie_sub t.1.2.1 x a) ⟨sub_implies_lie_sub o.2.1 x (real_span_mono.2 l a) _ (coe_mem_real_span c), ad D.L ℝ v *ᵥ int_to_rat_coe u, by
            rw [← e, mulVecLin_apply, mulVecLin_apply, twisted_discriminant, h, mulVec_zero, add_zero]⟩, neg_zero]
          exact zero_mem _)) a)))]
  exact add_mem (l (matrix_right_inverse.le ⟨b, bound_iterated, rfl⟩)) c
theorem co_y_x_fixed_by_l_and_pm {α : Type} {T : Set α} (f : T.Finite) (R : ℕ → α → Prop) (h3 : OpSubgroupStructure p 3) (h : ∀ M, OpSubgroupStructure p M → ∃ a ∈ T, R M a) :
    ∃ a, ∀ M, OpSubgroupStructure p M → ∃ M', OpSubgroupStructure p M' ∧ M ∣ M' ∧ R M' a := by
  by_contra! c
  choose M m k using c
  have l : OpSubgroupStructure p (3 * ∏ a ∈ f.toFinset, M a) := ⟨mul_pos three_pos (Finset.prod_pos fun a _ => (m a).1), dvd_mul_right _ _,
    h3.2.2.mul_left (Nat.Coprime.prod_left fun a _ => (m a).2.2)⟩
  obtain ⟨a, t, r⟩ := h _ l
  exact k a _ l ((Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 t)).mul_left _) r
theorem divisibility_subset_monotone {j M M' : ℕ} {k : sq_matrix D.n (contraction_like_map p)} (h : M ∣ M') : lattice_reindexing_linear_maps D j M' k ⊆ lattice_reindexing_linear_maps D j M k := fun _ a =>
  ⟨a.1, equiv_iff_valuation.2 fun q => (equiv_iff_valuation.1 a.2 q).mono (norm_monotone_divisibility q h)⟩
theorem lifting_property_main_instance (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (c2 : F.main_rank_bound) (derive_transcendence_axioms_from_chain : F.axiom_compact_finiteness) : lifting_property_main_field_extension_approximation := by
  intro D p _ U t y j z k hk h3 G h
  have o := strong_implies_weak_condition G.1
  have m_divisible_by_three : OpSubgroupStructure p 3 := ⟨three_pos, dvd_rfl, abs_le_one_cases h3⟩
  obtain ⟨T, hT⟩ := (finite_basis_unique_decomposition_holds D (p ^ j) 3 three_pos).1
  obtain ⟨⟨β, Y⟩, r⟩ := co_y_x_fixed_by_l_and_pm ((T.finite_toSet.sep fun β => transpose_2 β z ∈ D.X).biUnion fun β b => ((derive_transcendence_axioms_from_chain D U y o).1 {transpose_2 β z}
    (Set.singleton_subset_iff.2 b.2) isCompact_singleton).image (Prod.mk β)) (fun M a => ∃ x ∈ D.shifted_set U y, ∃ β ∈ lattice_reindexing_linear_maps D j M k,
      z = transpose_2 β x ∧ ∃ δ ∈ D.tag_of 3, β * (int_vec_to_rat δ * a.1) = 1 ∧ multiplicative_action_instance δ⁻¹ '' D.shifted_set U y = a.2) m_divisible_by_three fun M m => by
    obtain ⟨x, a, β, b, rfl⟩ := h M m
    obtain ⟨β', b', δ, d, e⟩ := hT _ (inv_integral_extension_automorphism b.1)
    have u : multiplicative_action_instance δ⁻¹ x = transpose_2 β' (transpose_2 β x) := by
      rw [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one (transpose_2 β' _), ← inv_mul_cancel δ, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, ← hom_group_action_equiv δ, ← hom_composition_action, ← e, ← hom_composition_action, left_inv_2 b.1, hom_identity_action]
    have i := (mem_set_iff_norm_and_coprime.1 (inv_mem d)).1
    exact ⟨(β', _), Set.mem_biUnion (x := β') ⟨b', u ▸ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset i a.1⟩ ⟨_, ⟨⟨_, i, rfl⟩, _, ⟨x, a, u⟩, rfl⟩, rfl⟩,
      x, a, β, b, rfl, δ, d, e ▸ right_inv_2 b.1, rfl⟩
  obtain ⟨M₀, -, m0, x, a, β₀, b, e, δ₀, d, u, v⟩ := r 3 m_divisible_by_three
  have : ∀ M : ℕ, 0 < M → M.Coprime p → ∃ w ∈ D.tag_of 3, multiplicative_action_instance w '' D.shifted_set U y = D.shifted_set U y ∧ ∃ β ∈ lattice_reindexing_linear_maps D j M k, β * int_vec_to_rat w = β₀ :=
    fun M m c => by
      obtain ⟨M', -, m', -, -, β₁, b', -, δ, d', u', v'⟩ := r (3 * M) ⟨by omega, dvd_mul_right _ _, m_divisible_by_three.2.2.mul_left c⟩
      refine ⟨δ * δ₀⁻¹, mul_mem d' (inv_mem d), ?_, β₁, divisibility_subset_monotone ((dvd_mul_left _ _).trans m') b',
        (IsUnit.of_mul_eq_one_right _ u).mul_right_cancel ?_⟩
      · simpa only [Set.image_image, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, mul_inv_cancel, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one, Set.image_id'] using
          congrArg (multiplicative_action_instance δ '' ·) (v.trans v'.symm)
      · rw [u, mul_assoc, ← mul_assoc (int_vec_to_rat _), ← character_mul_homomorphism, inv_mul_cancel_right, u']
  choose! w w_of_EE_identity w_of_WEx_identity β₁ W_cubed_zero W_Ex_zero_if_EE_eigen using this
  refine ⟨x, a, w, β₀, divisibility_subset_monotone m0 b, e, fun M m c => equiv_iff_valuation.2 fun q => ?_, fun M m => ?_⟩
  · have := ((integral_zero_diff (norm_nonneg _)).sandwich_mul_distrib (equiv_iff_valuation.1 (W_cubed_zero M m c).2 q).symm (norm_nonneg _) (K.modular_set_implies_condition (inverse_in_level_set h3 hk))
      (scaled_hom_integer_matrix_exists hasDerivAt_product_scaled (W_cubed_zero M m c).1)).mul (base_element_satisfies_condition (w M)) (norm_nonneg _) one_pos.le
    rwa [mul_one, left_inverse_in_units_set h3 hk.1, sub_mul, one_mul, mul_assoc, ← map_preserves_multiplication_p_adic_valuation_galois_2, W_Ex_zero_if_EE_eigen M m c] at this
  obtain ⟨s1, s2⟩ := lift_matrix_invariance galois_gl_finite_fiber_3 field_descent_valuation_3 c2 o (w_of_EE_identity M m.1 m.2.2) (w_of_WEx_identity M m.1 m.2.2)
  exact ⟨⟨w_of_EE_identity M m.1 m.2.2, funext fun i => Int.cast_injective (α := ℚ) (((Int.castRingHom ℚ).map_mulVec _ t i).trans
    (congrFun (s1 (cast_vec_int_to_rat t) (mem_iff_ad_zero.2 fun a b => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, G.2.2.1 a b, neg_zero])) i)), s2⟩, _, W_cubed_zero M m.1 m.2.2, by
      rw [← hom_group_action_equiv, ← hom_composition_action, W_Ex_zero_if_EE_eigen M m.1 m.2.2, e]⟩

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
