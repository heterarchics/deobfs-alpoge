import Proofs.eigenvalue_commute_span
import Proofs.fixing_subgroup_galois

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.lie_adjugation_intertwining almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Top.U Module almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
open matrix_determinant_diophantine_approximation (map_ofReal_formula)
open NormedSpace (exp)
variable {S : zeta_measure_structure} {D : data_bundle_almost_complex_lattice_automorphic} {k : vector_field_and_frame_conditions} {y : vec_2 D.n ℝ} {U V W : nat_le_mul_class D.n} {e : sq_matrix D.n ℂ}
theorem e7_base_result (c2 : F.main_rank_bound) (m0 : galois_analytic_division_framework) (opaque_implication_3 : diophantine_approximation_and_covering) : invariant_element_integral_closure := fun D C k y M h p => by
  obtain ⟨k₂, f, q⟩ := R.cocycle_ray_open field_property_instance c2 m0 opaque_implication_3 h (Nat.mul_pos three_pos p) (dvd_mul_right 3 M)
  have := h.2.1
  exact ⟨k ⊔ k₂, le_sup_left, E7.condition_k_monotone_in_k h le_sup_left inferInstance, fun u ⟨σ, a, b⟩ => relation_M_transitive ((C.wf _ _ _ _ b).2.2.2.1 _ _
    (Nat.mul_pos three_pos p) (dvd_mul_left M 3)) (approx_cong_of_dvd (dvd_mul_left M 3) (q σ (fixing_subgroup_membership.2 fun z w => a z (le_sup_right (a := k) w)) u b))⟩
theorem pull {K : Type} [Field K] (f : ℂ →+* K) (N : is_symplectic_form D.n K) : ∃ M : is_symplectic_form D.n ℂ, ∀ v, v ∈ M ↔ f ∘ v ∈ N :=
  ⟨N.comap (⟨⟨(f ∘ ·), fun _ _ => funext fun _ => map_add f _ _⟩, fun _ _ => funext fun _ => map_mul f _ _⟩ : vec_2 D.n ℂ →ₛₗ[f] vec_2 D.n K),
    fun _ => .rfl⟩
theorem commutator_of_antisymmetric (h : ∀ a ∈ V, ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ W) : ∀ a ∈ cons_bit (closure_transfer_across_spans D V), ∀ b ∈ cons_bit (closure_transfer_across_spans D U), commutator_x D.L a b ∈ cons_bit (closure_transfer_across_spans D W) :=
  bracket_span_closure fun a u b v => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie]
    exact neg_mem (extend_scalar_action_membership (fun a u => by rw [ad_antisymmetric_simultaneous_diagonalization_lie]; exact neg_mem (extend_scalar_action_membership (fun b v => U_subset_extended_module (h a u b v)) b v)) a u)
theorem centralizer_action_preserves_span {X : sq_matrix D.n ℂ} (c : X ∈ compose_single D.L ℂ) : ∀ a ∈ cons_bit (closure_transfer_across_spans D U), X *ᵥ a ∈ cons_bit (closure_transfer_across_spans D U) := invariant_subspace_from_rational_scalars (fun _ w => extended_closed_under_scalar w) c
theorem meet_ladder (ty : eigenspace_decomposition_condition) (bounded_search_existence : refinement_existence) (ex : valuation_det_bounds D U y) (s : bounded_sum_inductive D.L (cons_bit (closure_transfer_across_spans D U))) (h : idempotent_projection_properties D.L (cons_bit (closure_transfer_across_spans D U)) e) {M : is_symplectic_form D.n ℂ}
    (n : ∀ a ∈ M, ∀ b ∈ cons_bit (closure_transfer_across_spans D U), commutator_x D.L a b ∈ cons_bit (closure_transfer_across_spans D U)) (o : ∀ b, e *ᵥ b ∈ M.map e.mulVecLin)
    (c : ∀ X ∈ compose_single D.L ℂ, ∀ a ∈ M, X *ᵥ a ∈ M) (t : ∀ σ : ℂ ≃+* ℂ, ∃ g ∈ Algebra.adjoin ℂ (ad D.L ℂ '' (cons_bit (D.minimal_sub_object y) : Set _)),
      Lie.is_good_transform D.L g ∧ ∀ a ∈ M, commutator_x D.L (σ ∘ (g *ᵥ (-I • unit_conjugate y))) a ∈ M) : ∃ x ∈ M, e *ᵥ x = x ∧ x ≠ 0 := by
  obtain ⟨over_morphism_component_properties, ty⟩ := ty D U y ex
  obtain ⟨V, x, 𝔱, v1, v2, v3, bound_g_by_beta_J, height_one_spectrum_at_five, v6⟩ := bounded_search_existence D _ y (preserved_by_extension_simple_lie_algebra_realization_2 ex.1.1) over_morphism_component_properties
  obtain ⟨-, ε, σ, _, ν, i, -, h_mul_le_17, -, rfl, -, -, -, -, d, -⟩ := ty e V x 𝔱 (eigenvalue_equiv_extended_module.2 h) v1 v2 v3 bound_g_by_beta_J height_one_spectrum_at_five v6
  replace h_mul_le_17 : ε ∈ compose_single D.L ℂ := (Submodule.span_le (p := Subalgebra.toSubmodule (compose_single D.L ℂ))).2
    (Set.image_subset_iff.2 fun _ w => rational_centralizer_maps_to_R (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 w)) h_mul_le_17
  obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := t σ
  obtain ⟨Y, eigenvalue_condition_pullback, homogeneous_valuation_norm_bounds⟩ := (adjoint_kernel_and_exponential_coordinate_bounds.is_isogeny_relation_lifting D V y (strong_implies_weak_condition v1) x).1 v3
  obtain ⟨G, component_x, cg, H_satisfies_conditions⟩ : ∃ G, Lie.is_good_transform D.L G ∧ (∀ X ∈ ({e, ε} : Set _), ∀ v, G *ᵥ X *ᵥ v = X *ᵥ G *ᵥ v) ∧
      G *ᵥ (σ ∘ (-I • unit_conjugate x)) = σ ∘ (g *ᵥ (-I • unit_conjugate y)) := by
    have i_e_anticommutation := mul_eq_one_comm.1 (exp_delta_mul_exp_neg_delta (ad D.L ℝ Y))
    rw [← ad_negation_simultaneous_diagonalization_lie] at i_e_anticommutation
    refine ⟨(g * (exp (ad D.L ℝ (-Y))).map ofReal).map σ, lie_element_map_ring_hom σ.toRingHom ((nilpotent_ad_submonoid D.L).mul_mem g2 (lie_element_map_ring_hom ofRealHom
      ⟨.of_mul_eq_one _ i_e_anticommutation, exp_conjugation_formula _⟩)), fun X u => property_from_galois_invariance σ fun v => ?_, by
        rw [← col_mulVec_multiplicative, ← mulVec_mulVec, mulVec_smul _ _ (unit_conjugate x), ← mat_vec_mul_commutes_real_embedding, homogeneous_valuation_norm_bounds, mulVec_mulVec y, i_e_anticommutation, one_mulVec]⟩
    have q : ∀ a ∈ cons_bit V, Commute (X.map σ.symm) (ad D.L ℂ a) := fun a w => by
      rcases u with rfl | rfl
      · exact ext_iff_mulVec.2 fun z => (mulVec_mulVec _ _ _).symm.trans (((h.map σ.symm fun τ _ => span_closed_under_sigma τ).special_perm_commutes_with_product s
          (bracket_span_closure v2 a w) z).trans (mulVec_mulVec _ _ _))
      · exact mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (central_element_map_field_hom σ.symm.toRingHom h_mul_le_17) a
    have r := (Algebra.commute_of_mem_adjoin_of_forall_mem_commute g1 fun _ ⟨a, w, z⟩ => z ▸ q a (orthogonal_antitone (point_stabilizer_le_submodule v1) w)).mul_right
      (commute_exp_map_ofReal (ad_complex_lifts_real (L := D.L) (-Y) ▸ (q _ (maps_into (neg_mem eigenvalue_condition_pullback))).eq))
    rw [show X = (X.map σ.symm).map σ from Matrix.ext fun _ _ => (σ.apply_symm_apply _).symm, ← col_mulVec_multiplicative, ← col_mulVec_multiplicative, ← col_mulVec_multiplicative, ← col_mulVec_multiplicative,
      mulVec_mulVec, ← r.eq, mulVec_mulVec]
  have pair_relation_preserves_integrality := mulVec_injective_iff_isUnit.2 component_x.1
  have ce := cg e (.inl rfl)
  obtain ⟨m1, double_poly_map⟩ := eigenvalue_equation_for_P_e bound_g_by_beta_J.1 bound_g_by_beta_J.2.2 σ
  generalize σ ∘ (-I • unit_conjugate x) = μ at d H_satisfies_conditions m1 double_poly_map
  have ii : ∀ v, ε *ᵥ ε *ᵥ v = ε *ᵥ v := fun v => by rw [mulVec_mulVec, i]
  refine (eigenvalue_one_fixed_point (W := M.comap G.mulVecLin) (fun v => ?_) (h.special_perm_commutes_with_product s fun b u => ?_) (fun v u => ?_) (fun v u => ?_) (fun b => ?_) d).elim
    fun x ⟨x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ => ⟨G *ᵥ x, x1, (ce x).symm.trans (congrArg _ c0_prime_bound), fun z => n0_times_c0_cubed_bound (pair_relation_preserves_integrality (z.trans (mulVec_zero G).symm))⟩
  · simp only [ad_embed_eq_mapMatrix h_mul_le_17, ← mulVec_mulVec, ← ad_commutes_with_embed h_mul_le_17, ii]
    exact congrArg _ (double_poly_map v)
  · rw [commutator_x, ad_embed_eq_mapMatrix h_mul_le_17, ← mulVec_mulVec]
    exact centralizer_action_preserves_span h_mul_le_17 _ (bracket_span_closure v2 μ (orthogonal_antitone v6 m1) b u)
  · rw [Submodule.mem_comap, mulVecLin_apply, parabolic_automorphism_structure.commutator_x component_x.2, cg ε (.inr rfl), H_satisfies_conditions, ad_embed_eq_mapMatrix h_mul_le_17, ← mulVec_mulVec]
    exact c ε h_mul_le_17 _ (eta2_over_eta3_cubed _ u)
  · refine (Submodule.mem_iInf _).2 fun a => (Submodule.mem_iInf _).2 fun w => pair_relation_preserves_integrality (show G *ᵥ ad D.L ℂ a *ᵥ _ = G *ᵥ 0 from ?_)
    rw [parabolic_automorphism_structure.commutator_x component_x.2, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_sub, ce, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, mulVec_zero, neg_eq_zero, sub_eq_zero]
    exact h.multiplicative_action_instance s (n _ u) ((ce a).symm.trans (congrArg _ ((idempotent_range_iff_fixed h.id).1 w)))
  · obtain ⟨a, u, r⟩ := o (G *ᵥ b)
    have q : G *ᵥ G⁻¹ *ᵥ a = a := by rw [mulVec_mulVec, (stability_inverse component_x).1, one_mulVec]
    exact ⟨G⁻¹ *ᵥ a, Submodule.mem_comap.2 (Set.mem_of_eq_of_mem q u), pair_relation_preserves_integrality ((ce _).trans (((congrArg _ q).trans r).trans (ce b).symm))⟩
set_option maxHeartbeats 800000 in
theorem membership_in_finite_set_under_map (field_descent_valuation_3 : F.field_descent_valuation) (on : automorphic_forms_lie_algebra.local_trivialization_exists) (triple_y_one_one_y_inv : homomorphism_compatibility) (t1 : ring_homomorphism_properties) (poly_size_bound : central_element_commutation_transfer_structure_congruence) (opaque_implication_3 : diophantine_approximation_and_covering) (bounded_search_existence : refinement_existence) (X : lie_adjugation_intertwining.Ext S) (ty : eigenspace_decomposition_condition) (theta_log_map : p_adic_log_spectrum_bound)
    (left_right_mul : pairing_condition_property) (ad_scaling_real_extended : dichotomy_subspace_or_pair S) (integrable_fderiv_smul : (S.C D).monotone_predicate_le k y) (ex : valuation_det_bounds D U y) (basis_product : decision_tree_structure D y U) (l : ℕ) [Fact l.Prime] :
    ∀ x ∈ U, p_adic_val ℚ_[l] x ∈ p_adic_span_submodule l (S.C D) k y := by
  obtain ⟨D₁, φ, log_house, t_is_divisible_by_p, H⟩ := module_finite_bound (l := l) on triple_y_one_one_y_inv opaque_implication_3 left_right_mul ad_scaling_real_extended X theta_log_map ex basis_product integrable_fderiv_smul
  obtain ⟨σ₀⟩ := ultrametric_frobenius_embedding.complex_padic_algcl_ring_equiv l
  obtain ⟨𝔏, h_l_prop⟩ := pull σ₀.toRingHom (span_of_algebra_map_image l k y (S.C D))
  obtain ⟨κ, hκ⟩ : ∃ κ : ℚ_[l] →+* ℂ, ∀ a : vec_2 D.n ℚ_[l], σ₀.toRingHom ∘ κ ∘ a = ack_monotone_add l ∘ a :=
    ⟨σ₀.symm.toRingHom.comp (ack_monotone_add l), fun a => funext fun _ => σ₀.apply_symm_apply _⟩
  have s := from_simple_lie_algebra_realization field_descent_valuation_3 ex.1
  have am := projection_satisfies_relation integrable_fderiv_smul.1
  have lb : ∀ a ∈ 𝔏, ∀ b ∈ 𝔏, commutator_x D.L a b ∈ 𝔏 := fun a u b v => (h_l_prop _).2 (by
    rw [ring_hom_map_matVec_mul, map_ad_map]; exact E7.predicate_iff.1 (submodule_le_kernel_intersection poly_size_bound ((h_l_prop a).1 u)) _ ((h_l_prop b).1 v))
  have dl : D.shift_deriv (D.minimal_sub_object y) ≤ D.minimal_sub_object y := Submodule.span_le.2 fun _ ⟨a, u, b, v, r⟩ => r ▸ am.2.1 a u b v
  have n := commutator_of_antisymmetric fun a u => mem_annihilator_iff_mul_vec.1 (point_stabilizer_le_submodule (mem_V_implies_mem_annihilator_pair ex.1.1) (dl u : a ∈ _))
  obtain ⟨T, -, T1, iterated_tower_bounds⟩ := s.c_vertex_element
  refine fun x u => span_descent (B := def_null_condition l) (Set.mem_of_eq_of_mem ((vector_map_field_hom (ack_monotone_add l) x).trans (vector_map_field_hom σ₀.toRingHom x).symm) ((h_l_prop _).1 ?_))
  rw [← vec_map_coe_complex_eq, ← iterated_tower_bounds _ (R.set_Q_membership (U_subset_extended_module u))]
  refine sum_mem fun e m => ?_
  have h := (T1 e).1 m
  have orthogonal_pair_l : ∀ b, e *ᵥ b ∈ (𝔏 ⊓ cons_bit (commutator_set D (D.minimal_sub_object y) (D.minimal_sub_object y) ⊓ D.exists_commute (D.exists_commute (D.minimal_sub_object y))) ⊓ top_divides_y0 D.L (cons_bit (closure_transfer_across_spans D U))).map e.mulVecLin :=
    surj_onto_image s h log_house t_is_divisible_by_p κ (P := fun a₁ => ∃ g ∈ good_p_adic_elements l (S.C D) k y, ∃ a, auxiliary_structure_hypotheses_transcendence_flatness_framework D.L g a ∧ ad D.L ℚ_[l] a * map_int_poly_to_rat ℚ_[l] φ = map_int_poly_to_rat ℚ_[l] φ * ad D₁.L ℚ_[l] a₁)
      (fun V p => H V fun ω w g m a a₁ q r => p ω w a₁ ⟨g, m, a, q, r⟩) fun a₁ ⟨g, m, a, q, r⟩ => by
        have r' := congrArg (·.map κ) r
        simp only [Matrix.map_mul, map_ad_map, rational_matrix_map_field_hom] at r'
        have z : ∀ b ∈ cons_bit (closure_transfer_across_spans D U), commutator_x D.L (κ ∘ a - map_int_poly_to_rat ℂ φ *ᵥ (κ ∘ a₁)) b = 0 := map_le_map_mulVecLin (V := ⊥) fun b v => span_membership_in_submodule
          (V := LinearMap.ker (ad D.L ℂ (κ ∘ a - map_int_poly_to_rat ℂ φ *ᵥ (κ ∘ a₁))).mulVecLin) (by
            rintro _ ⟨ω, w, c, v, rfl⟩
            obtain ⟨c, rfl⟩ := t_is_divisible_by_p.ge v
            rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, ← matrix_rat_cast_vec_mul, ← ad_commutes_with_embed (rational_centralizer_maps_to_R (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 w)), ← matrix_rat_cast_vec_mul,
              mulVec_mulVec (p_adic_val ℂ c), ad_subtractive_simultaneous_diagonalization_lie, Matrix.sub_mul, r', log_house.bounded_of_le ℂ, sub_self, zero_mulVec, mulVec_zero]) b v
        have f : map_int_poly_to_rat ℂ φ *ᵥ (κ ∘ a₁) ∈ cons_bit (closure_transfer_across_spans D U) := universal_membership_in_submodule (V := (cons_bit (closure_transfer_across_spans D U)).comap (map_int_poly_to_rat ℂ φ).mulVecLin) (fun v => by
          rw [Submodule.mem_comap, mulVecLin_apply, matrix_rat_cast_vec_mul, ← vec_map_coe_complex_eq]; exact R.set_Q_membership (U_subset_extended_module (t_is_divisible_by_p.le ⟨v, rfl⟩))) _
        refine ⟨κ ∘ a, ⟨⟨(h_l_prop _).2 (hκ a ▸ algebra_map_image_in_span (lie_mem' m q)), ring_hom_comp_in_intersection t1 X.span_of_algebra_map_image.2.2.2.2.1 integrable_fderiv_smul.1 m q κ⟩, E7.predicate_iff.2 fun b v => ?_⟩,
          sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (s.Q_to_B fun b => (h.property_B_monotone_in_R _ b).trans (s.affine_transform _ (fun c v => by
            rw [commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie, show _ *ᵥ c = 0 from z c v, neg_zero]) _ (h.le b))))⟩
        have := z b v
        rw [commutator_x, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, sub_eq_zero] at this
        exact this ▸ s.sub _ f b v
  have o₁ : ∀ b b', e *ᵥ b' = b' → commutator_x D.L (e *ᵥ b) b' ∈ (𝔏 ⊓ cons_bit (closure_transfer_across_spans D (D.shift_deriv (D.minimal_sub_object y)))).map e.mulVecLin := fun b b' v => by
    obtain ⟨a, p, q⟩ := orthogonal_pair_l b
    obtain ⟨a', p', q'⟩ := orthogonal_pair_l b'
    exact ⟨_, ⟨lb a p.1.1 a' p'.1.1, bracket_span_closure (ad_mul_vec_in_module (strong_implies_weak_condition am)) a p.1.2 a' p'.1.2⟩, (h.hom s (E7.predicate_iff.1 p.2) a').trans
      (congrArg₂ _ q (q'.trans v))⟩
  have o : ∀ b, e *ᵥ b ∈ (𝔏 ⊓ cons_bit (closure_transfer_across_spans D (D.shift_deriv (D.minimal_sub_object y)))).map e.mulVecLin := by
    obtain ⟨x, x1, c0_prime_bound⟩ := h.ex
    obtain ⟨b, p⟩ := not_forall.1 fun z => c0_prime_bound (h.bracket_orthogonal_fixed_implies_zero s x1 z)
    obtain ⟨p, q⟩ := Classical.not_imp.1 p
    exact h.min _ (fun a u b _ v => h.multiplicative_action_instance s (s.sub a u) v ▸ o₁ a b v) _ (p ▸ o₁ b x x1) (h.witt_ideal b (p ▸ h.le b) x x1) q
  obtain ⟨z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ : ∃ x ∈ 𝔏 ⊓ cons_bit (closure_transfer_across_spans D (D.shift_deriv (D.minimal_sub_object y))), e *ᵥ x = x ∧ x ≠ 0 := meet_ladder ty bounded_search_existence ex s h (fun a u => n a u.2) o
    (fun Y c a u => ⟨(h_l_prop _).2 (by rw [ring_hom_map_matVec_mul]; exact stable_under_matrix_action (central_element_map_field_hom _ c) _ ((h_l_prop a).1 u.1)), centralizer_action_preserves_span c a u.2⟩) fun σ => by
      obtain ⟨r, Z, b, one_point_weighted_sum_probabilistic_independence_bounds, q, -, H⟩ := main_approximation_existence_e7_padic_matrix_and_dense_action X.span_of_algebra_map_image.2.2.2.1 integrable_fderiv_smul (σ.trans σ₀)
      have m := prod_nilpotent_elements_in_submonoid (P := (Algebra.adjoin ℂ (ad D.L ℂ '' (cons_bit (D.minimal_sub_object y) : Set _))).toSubsemiring.toSubmonoid) (fun i => (one_point_weighted_sum_probabilistic_independence_bounds i).2)
        fun i _ => by
          have : ad D.L ℂ (Z i) ∈ Algebra.adjoin ℂ (ad D.L ℂ '' (cons_bit (D.minimal_sub_object y) : Set _)) := Algebra.subset_adjoin
            ⟨_, Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => maps_into) (one_point_weighted_sum_probabilistic_independence_bounds i).1, rfl⟩
          exact Subalgebra.add_mem _ (add_mem (one_mem _) this) (Subalgebra.smul_mem _ (pow_mem this 2) _)
      refine ⟨_, m, prod_nilpotent_elements_in_submonoid (P := nilpotent_ad_submonoid D.L) (fun i => (one_point_weighted_sum_probabilistic_independence_bounds i).2) fun _ a => a, fun a u => ⟨(h_l_prop _).2 ?_, commutator_of_antisymmetric (V := D.minimal_sub_object y) (W := D.shift_deriv (D.minimal_sub_object y))
        (fun a u b v => Submodule.subset_span (by exact ⟨a, u, b, dl v, rfl⟩)) _ (orthogonal_antitone U_subset_extended_module (span_closed_under_sigma σ (transitive_via (Set.forall_mem_image.2 (bracket_span_closure am.2.1)) m _
          (Submodule.smul_mem _ _ (maps_into am.2.2))))) a u.2⟩⟩
      have := ad_mul_vec_preserves_span poly_size_bound H ((h_l_prop a).1 u.1) (ring_hom_preserves_span_of_basis σ₀.toRingHom (span_rational_characterization.2 (lie_algebra_galois_descent.1 u.2)))
      rw [q] at this
      rw [ring_hom_map_matVec_mul, map_ad_map]
      exact this
  refine h.min 𝔏 (fun a u b v w => ?_) z integer_matrix_one.1 total_scale power_p_minus_one_in_closure _
  obtain ⟨a', p, q⟩ := o a
  rw [h.multiplicative_action_instance s (s.sub a u) w, ← q, mulVecLin_apply, ← h.multiplicative_action_instance s (n a' p.2) w]
  exact lb a' p.1 b v
theorem property_holds_for_S (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (on : automorphic_forms_lie_algebra.local_trivialization_exists) (triple_y_one_one_y_inv : homomorphism_compatibility) (t1 : ring_homomorphism_properties) (poly_size_bound : central_element_commutation_transfer_structure_congruence) (opaque_implication_3 : diophantine_approximation_and_covering) (bounded_search_existence : refinement_existence) (S : zeta_measure_structure) :
    ext_property_def S := fun X ty theta_log_map left_right_mul ad_scaling_real_extended D y k U integrable_fderiv_smul ex l _ => by
  induction U using WellFoundedLT.induction with | _ U ih =>
  intro x u
  by_cases z : U = ⊥
  · rw [(Submodule.mem_bot ℚ).1 (z.le u)]
    exact Set.mem_of_eq_of_mem (funext fun _ => Rat.cast_zero) (p_adic_span_submodule l (S.C D) k y).zero_mem
  obtain ⟨V, V', basis_product, t, -, e, lt⟩ := split le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 ex.1 ex.2.1 z
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (e.le u)
  exact Set.mem_of_eq_of_mem (funext fun _ => Rat.cast_add _ _) ((p_adic_span_submodule l (S.C D) k y).add_mem (membership_in_finite_set_under_map field_descent_valuation_3 on triple_y_one_one_y_inv t1 poly_size_bound opaque_implication_3 bounded_search_existence X ty theta_log_map left_right_mul ad_scaling_real_extended integrable_fderiv_smul
    (mem_downward_closed ex basis_product.1.1 (le_sup_left.trans e.ge)) basis_product l a p) (ih V' lt (mem_downward_closed ex t lt.le) b q))
end almost_complex_lattice_automorphic.E7
