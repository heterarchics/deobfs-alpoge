import Proofs.p_adic_valuation_galois_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L
section
variable {n : ℕ} {F : Type} [Field F] [CharZero F]
theorem mem_span_full_space (x : vec_2 n F) : x ∈ weighted_l1_ball F (⊤ : nat_le_mul_class n) := span_rational_characterization.2 fun _ => trivial
theorem finrank_span_le_rational (U : nat_le_mul_class n) : Module.finrank F (weighted_l1_ball F U) ≤ Module.finrank ℚ U := by
  let b := Module.finBasis ℚ U
  refine (Submodule.finrank_mono (t := Submodule.span F (Set.range fun i => cast_vec_to_field F (b i).1)) (Submodule.span_le.2 ?_)).trans
    ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
  rintro _ ⟨x, m, rfl⟩
  refine (Submodule.mem_span_range_iff_exists_fun F).2 ⟨fun i => b.repr ⟨x, m⟩ i, funext fun j => ?_⟩
  have := congrArg (fun z : U => ((z.1 j : ℚ) : F)) (b.sum_repr ⟨x, m⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul] at this ⊢
  exact this
theorem mem_span_sup_range {U : nat_le_mul_class n} {α : sq_matrix n ℚ} (h : ∀ x, ∃ a ∈ U, ∃ z, x = a + α *ᵥ z) (x : vec_2 n F) :
    x ∈ weighted_l1_ball F U ⊔ LinearMap.range (α.map Rat.cast : sq_matrix n F).mulVecLin :=
  one_mulVec x ▸ submodule_span_extension 1 (fun x _ => by
    obtain ⟨a, m, z, rfl⟩ := h x
    exact Submodule.mem_sup.2 ⟨_, coe_mem_span m, _, ⟨cast_vec_to_field F z, adjoin_map_compatibility α z⟩, funext fun i => by simp [cast_vec_to_field]⟩) x (mem_span_full_space x)
theorem ad_abelian_extension {Lt : structure_alt_jac n} {U : nat_le_mul_class n} (h : ∀ a ∈ U, ∀ b ∈ U, ad Lt ℚ a *ᵥ b = 0) : ∀ a ∈ weighted_l1_ball F U, ∀ b ∈ weighted_l1_ball F U, ad Lt F a *ᵥ b = 0 :=
  fun a m => submodule_span_extension (W := ⊥) _ fun b m' => show _ = 0 by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, show ad Lt F (cast_vec_to_field F b) *ᵥ a = 0 from submodule_span_extension (W := ⊥) _ (fun x k => show _ = 0 by
      rw [ad_of_coe_eq_map_coe, adjoin_map_compatibility, h b m' x k, coe_zero_p_adic_valuation_galois_2]) a m, neg_zero]
theorem nilpotent_exponential_membership.matrix_conjugate {Lt : structure_alt_jac n} {g a a' : sq_matrix n F} (h : nilpotent_exponential_membership Lt g) (m : parabolic_automorphism_structure Lt a) (e : a * a' = 1) : nilpotent_exponential_membership Lt (a * g * a') := by
  rw [nilpotent_exponential_membership, Matrix.map_mul, Matrix.map_mul]
  exact (unipotent_submonoid_and_eigenvector_separation.unipotent_element_properties h).2.2 _ _ (ad_intertwining_map m _) (by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)])
theorem exists_nonzero_adjoint_pair {l : ℕ} {H : frobenius_lift_framework.graded_structure n l} (σ : algebraic_group_decomposition.Std H) {t : sq_matrix n F} (h : t ∈ algebraic_group_decomposition.T H ⊤) {i} (hi : H.wt i ≠ 0) (e : t i i = 1) :
    ∃ j, t j j = 1 ∧ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 ≠ 0 := by
  obtain ⟨j, o⟩ := algebraic_group_decomposition.differential_order.weight_inverse_exists σ i
  obtain ⟨m, ν, c⟩ := σ.matrix_block_embedding hi o
  obtain ⟨a, k⟩ := algebraic_group_decomposition.differential_order.mid c
  obtain ⟨u, -, rfl⟩ := algebraic_group_decomposition.differential_order.mem_torus_iff_diagonal.1 h
  refine ⟨j, ?_, fun z => k (by simpa [algebraic_group_decomposition.ad_single_basis_image] using congrFun z a)⟩
  have := congrArg Units.val (algebraic_group_decomposition.differential_order.prod_pow_units_add u (H.wt i) (H.wt j))
  simp only [algebraic_group_decomposition.differential_order.diagonal_torus_element_root_group_frobenius, diagonal_apply_eq] at e ⊢
  rw [o, algebraic_group_decomposition.differential_order.prod_pow_units_at_zero_equals_one, Units.val_mul, e, one_mul] at this
  exact this.symm
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p}
theorem shift_le_x.p_adic_span_submodule {P : triplet_structure e} {c x h} (a : shift_le_x P c x h) (u : Lie.is_good_transform e.H.L h) (z z') :
    P.E *ᵥ ad D.L ℂ z *ᵥ z' = ad e.H.L ℂ (P.E *ᵥ z) *ᵥ P.E *ᵥ z' := by
  obtain ⟨-, -, Q, ⟨d, -, α, k, -, -, g_inverse_lipschitz⟩, -, E₀, on, eventually_property_c_at_top⟩ := a
  have f := (c.fr _ _ _ on).2.1.2.1
  rw [← e.hH.2.1] at f
  simp only [← g_inverse_lipschitz, eventually_property_c_at_top, ← mulVec_mulVec]
  rw [← parabolic_automorphism_structure.commutator_x u.2, show matrix_degree_bounded.le_pow_base_bound α *ᵥ ad D.L ℂ z *ᵥ z' = _ from parabolic_automorphism_structure.commutator_x (ad_intertwining_map k.2.1.1 (Rat.castHom ℂ)) z z', mulVec_mulVec _ E₀, f,
    ← mulVec_mulVec]
  rfl

omit [Fact p.Prime] in
theorem main_existence_with_rank (property_downward : joint_property_prop) (central_element_fixed_point_property : central_element_fixed_point) (separable_order_and_nullspace_property : galois_fixing_property) (commute_D_recovered_from_ev : centralizer_is_torus_property) : tate_curve_property := fun D C g ite_choice => by
  obtain ⟨c2, -, property_downward⟩ := property_downward D C g ite_choice
  refine ⟨c2 + 3, by omega, fun p _ e eg hc Z c x h η j q a1 a2 h_eta_ne_one delta_x_expansion_sum ⟨d, cd, α, hk, e1, e2, g_inverse_lipschitz⟩ t_is_divisible_by_p => ?_⟩
  obtain ⟨h_floor_bounds, J_fast_growing_bounds_algebraic⟩ := property_downward p e eg (by omega)
  have two_pow_le_ack_three : 3 < p := by omega
  have one_point_measure_def := a1.2.1.2
  have integer_matrix_one := K.right_inverse_in_units_set two_pow_le_ack_three one_point_measure_def
  have total_scale := K.left_inverse_in_units_set two_pow_le_ack_three one_point_measure_def
  have nat_seq_to_real_seq : ∀ g ∈ e.good_p_adic_elements, ∀ q, nilpotent_exponential_membership D.L (ev_injective_second q (matrix_conjugate integer_matrix_one total_scale g)) := fun g m q => by
    rw [show matrix_conjugate integer_matrix_one total_scale g = _ * _ * _ from rfl, map_mul, map_mul]
    exact (h_floor_bounds g m q).matrix_conjugate (lie_condition_preserved_under_eval (J_fast_growing_bounds_algebraic _ one_point_measure_def).1 q).2 (by rw [← map_mul, integer_matrix_one, map_one])
  have f1 : semiconj_map p α⁻¹ * Z.a = Z.a * η := (congrArg (semiconj_map p α⁻¹ * ·) e2).trans (by
    rw [← Matrix.mul_assoc, K.inv_det_mul_det_eq_one hk, Matrix.one_mul]; rfl)
  have f2 : e.C j * Z.E = Z.E * matrix_degree_bounded.le_pow_base_bound α⁻¹ := by
    rw [← Matrix.mul_one (e.C j * Z.E), ← one_integral_extension_automorphism, ← K.right_inv_2 hk, mul_integral_extension_automorphism_4, ← Matrix.mul_assoc]
    exact congrArg (fun E : symplectic_change_of_basis e => E * matrix_degree_bounded.le_pow_base_bound α⁻¹) g_inverse_lipschitz
  have l_fixes_vector_c : matrix_degree_bounded.transpose_2 α⁻¹ Z.y = Z.y := (congrArg (matrix_degree_bounded.transpose_2 α⁻¹) e1).trans (by rw [← hom_composition_action, K.left_inv_2 hk, hom_identity_action]; rfl)
  have hδ := K.inv_integral_extension_automorphism hk
  generalize α⁻¹ = δ at f1 f2 l_fixes_vector_c hδ
  have bracket_mul_vec_commute_phi : semiconj_map p δ = matrix_conjugate integer_matrix_one total_scale η := delta_eta_symmetry integer_matrix_one f1
  obtain ⟨_, hy, -⟩ := a1.2.1.1
  obtain ⟨𝔱, mt, amf_construction⟩ := separable_order_and_nullspace_property D _ hy d δ ℚ_[q.1.1] hδ l_fixes_vector_c (bracket_mul_vec_commute_phi ▸ nat_seq_to_real_seq η h_eta_ne_one q : nilpotent_exponential_membership D.L (ev_injective_second q (semiconj_map p δ))) fun m m0 a b k k' => by
    have t : ∀ a, δ ^ m *ᵥ a = a → ev_injective_second q (η ^ m) *ᵥ ev_injective_second q Z.a⁻¹ *ᵥ cast_vec_to_field _ a = ev_injective_second q Z.a⁻¹ *ᵥ cast_vec_to_field _ a := fun a k => by
      rw [mulVec_mulVec, ← map_mul, show η ^ m * Z.a⁻¹ = Z.a⁻¹ * semiconj_map p (δ ^ m) by
        rw [map_pow_eq_pow_p_adic_valuation_galois_2_3, bracket_mul_vec_commute_phi, ← map_pow, show matrix_conjugate integer_matrix_one total_scale _ = _ * _ * _ from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, total_scale, Matrix.one_mul],
        map_mul, ← mulVec_mulVec, show ev_injective_second q (semiconj_map p (δ ^ m)) *ᵥ cast_vec_to_field _ a = _ from adjoin_map_compatibility _ a, k]
    have u := lie_condition_preserved_under_eval (J_fast_growing_bounds_algebraic _ (K.inverse_in_units_set two_pow_le_ack_three one_point_measure_def).2).1 q
    have := t_is_divisible_by_p m m0 _ _ (t a k) (t b k')
    rw [← parabolic_automorphism_structure.commutator_x u.2, ← mulVec_zero (ev_injective_second q Z.a⁻¹), (mulVec_injective_iff_isUnit.2 u.1).eq_iff, ad_of_coe_eq_map_coe, adjoin_map_compatibility, ← coe_zero_p_adic_valuation_galois_2] at this
    exact coe_injective_p_adic_valuation_galois_2 this
  have bracket_c_a_zero := amf_construction 1 one_pos
  rw [pow_one] at bracket_c_a_zero
  have i0 : is_toroidal_homomorphism D 𝔱 δ := ⟨hδ.2.1, (condition_implies_p_adic_valuation_galois_2 hδ).2.1, fun a m => (bracket_c_a_zero.1 a).2 m⟩
  refine ⟨𝔱, δ, d, mt, i0, cd, hδ, f1, f2, fun a => (bracket_c_a_zero.1 a).1, ?_, fun g m k a m' => ?_, fun ϱ t1 t2 => ?_⟩
  · have h1 := Submodule.finrank_add_le_finrank_add_finrank (weighted_l1_ball ℚ_[q.1.1] 𝔱)
      (LinearMap.range ((δ - 1).map Rat.cast : sq_matrix D.n ℚ_[q.1.1]).mulVecLin)
    rw [show _ ⊔ _ = ⊤ from eq_top_iff.2 fun x _ => mem_span_sup_range bracket_c_a_zero.2 x, finrank_top, Module.finrank_fin_fun] at h1
    have h2 : (ev_injective_second q (semiconj_map p (δ - 1))).rank ≤ (ev_injective_second q (η - 1)).rank := by
      rw [map_sub_eq_sub_map, map_preserves_one_p_adic_valuation_galois_2, bracket_mul_vec_commute_phi, ring_hom_sub_one, show matrix_conjugate integer_matrix_one total_scale _ = _ * _ * _ from rfl, map_mul, map_mul]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    exact h1.trans ((Nat.add_le_add (finrank_span_le_rational 𝔱) h2).trans_eq (add_comm _ _))
  · rw [mulVec_mulVec]
    exact matrix_eq_iff_componentwise.2 fun q' => (central_element_fixed_point_property D 𝔱 _ mt).1 δ i0 (fun m m0 a => ((amf_construction m m0).1 a).1) _ _ (nat_seq_to_real_seq g m q')
      (Commute.map (bracket_mul_vec_commute_phi ▸ Commute.map k (matrix_conjugate integer_matrix_one total_scale) : Commute _ (semiconj_map p δ)) (ev_injective_second q')) a m'
  · have σ := e.hH.1
    obtain ⟨rho_pos_2, h_inverse, h_inverse_2⟩ := inverse_in_group σ t1.1
    have twisted_coeval_term : ∀ i, e.H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → (ϱ⁻¹ * e.C j * ϱ) i i ^ m ≠ 1 := fun i hi m m0 k => by
      obtain ⟨s, hs⟩ := algebraic_group_decomposition.torus_element_is_diagonal t2.2
      have h1 : ∀ m : ℕ, diagonal (s ^ m) * (ϱ⁻¹ * Z.E) = ϱ⁻¹ * Z.E * matrix_degree_bounded.le_pow_base_bound (δ ^ m) := fun m => by
        induction m with
        | zero => rw [pow_zero, pow_zero, one_integral_extension_automorphism, Matrix.mul_one]; exact Matrix.one_mul _
        | succ m ih => rw [← diagonal_pow, pow_succ, diagonal_pow, Matrix.mul_assoc, ← hs, Matrix.mul_assoc _ ϱ, ← Matrix.mul_assoc ϱ,
            h_inverse, Matrix.one_mul, Matrix.mul_assoc ϱ⁻¹, f2, ← Matrix.mul_assoc ϱ⁻¹, ← Matrix.mul_assoc, ih, pow_succ, mul_integral_extension_automorphism_4,
            Matrix.mul_assoc]
      have h2 : ∀ i, (s ^ m) i = 1 → ∃ a ∈ weighted_l1_ball ℂ 𝔱, ϱ⁻¹ *ᵥ Z.E *ᵥ a = Pi.single i 1 := fun i k => by
        obtain ⟨y, hy⟩ := a1.exists_tau_matching_JQ a2.1 (ϱ *ᵥ Pi.single i 1)
        obtain ⟨a, m1, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (mem_span_sup_range (amf_construction m m0).2 y)
        have h3 : matrix_degree_bounded.le_pow_base_bound (δ ^ m) *ᵥ a - a = 0 := by
          have := submodule_span_extension (W := ⊥) (matrix_degree_bounded.le_pow_base_bound (δ ^ m) - 1) (fun x k => show _ = 0 by
            rw [sub_mulVec, one_mulVec, adjoin_map_compatibility, ((amf_construction m m0).1 x).2 k, sub_self]) a m1
          rwa [sub_mulVec, one_mulVec] at this
        have h4 : ∀ x l, (ϱ⁻¹ *ᵥ Z.E *ᵥ (matrix_degree_bounded.le_pow_base_bound (δ ^ m) *ᵥ x - x)) l = ((s ^ m) l - 1) * (ϱ⁻¹ *ᵥ Z.E *ᵥ x) l := fun x l => by
          rw [mulVec_mulVec, mulVec_sub, mulVec_mulVec, ← h1, ← mulVec_mulVec, Pi.sub_apply, mulVec_diagonal, mulVec_mulVec _ ϱ⁻¹,
            sub_one_mul]
        refine ⟨a, m1, funext fun l => ?_⟩
        have h5 := congrFun (congrArg (ϱ⁻¹ *ᵥ ·) hy) l
        have reduction_coordinate_height_dichotomy := h4 a l
        simp only [mulVec_add, mulVecLin_apply, Pi.add_apply] at h5
        rw [show ((δ ^ m - 1).map Rat.cast : sq_matrix D.n ℂ) = matrix_degree_bounded.le_pow_base_bound (δ ^ m) - matrix_degree_bounded.le_pow_base_bound 1 from map_sub (Rat.castHom ℂ).mapMatrix _ _, one_integral_extension_automorphism,
          sub_mulVec, one_mulVec, h4, mulVec_mulVec _ ϱ⁻¹ ϱ, h_inverse_2, one_mulVec] at h5
        rw [h3, mulVec_zero, mulVec_zero, Pi.zero_apply, zero_eq_mul] at reduction_coordinate_height_dichotomy
        by_cases o : (s ^ m) l - 1 = 0
        · rwa [o, zero_mul, add_zero] at h5
        · rw [reduction_coordinate_height_dichotomy.resolve_left o, Pi.single_eq_of_ne fun f => o (by rw [f, k, sub_self])]
      rw [hs, diagonal_apply_eq] at k
      obtain ⟨i', k', commutator_x⟩ := exists_nonzero_adjoint_pair σ (pow_mem t2.2 m) hi (by rwa [hs, diagonal_pow, diagonal_apply_eq])
      rw [hs, diagonal_pow, diagonal_apply_eq] at k'
      obtain ⟨a, m1, h3⟩ := h2 i k
      obtain ⟨b, double_poly_map, h4⟩ := h2 i' k'
      refine commutator_x ?_
      rw [← h3, ← h4, ← parabolic_automorphism_structure.commutator_x ((existence_bound_constant σ ℂ).G_is_in_domain rho_pos_2).2, ← a1.p_adic_span_submodule a2, ad_abelian_extension (fun a m b m' => (mt.2 b).1 m' a m) a m1 b double_poly_map,
        mulVec_zero, mulVec_zero]
    exact ⟨fun i hi f => twisted_coeval_term i hi 1 one_pos ((pow_one _).trans f), fun j' m s k => ⟨s, commute_D_recovered_from_ev _ _ _ σ ℂ _ t2.2 twisted_coeval_term _ (mul_mem (mul_mem rho_pos_2
      (map_preserves_group_membership two_ne_zero.isUnit e.K.subtype (fun _ _ => Subring.mem_top _) m)) t1.1)
      (Commute.map k ((matrix_conjugate h_inverse_2 h_inverse).comp e.K.subtype.mapMatrix))⟩⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
