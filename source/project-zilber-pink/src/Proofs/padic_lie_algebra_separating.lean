import Proofs.sl2_weight_eigenvector

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_algebra_padic_definitions.K
open Matrix Polynomial almost_complex_lattice_automorphic.L
open Lie (commutator_x is_good_transform)
open NormedSpace (exp)
open Lie Top Top.U
variable {D G H : data_bundle_almost_complex_lattice_automorphic}

theorem diagonal_one_padic_matrix_lie_algebra : adjoint_transfer_property D D 1 := fun x h h' _ c e _ => by
  rw [one_integral_extension_automorphism] at c e
  rw [mul_one, one_mul] at e
  exact ad_L_injective_char_zero D.mem e ▸ one_mulVec x ▸ c
theorem diagonal_mul_change_of_basis (scaling_factor_existence : adjoint_existence) {α β} (r : adjoint_transfer_property D G α) (l : intertwines_ad G.L H.L β) (i : Function.Injective β.mulVec)
    (f : complex_structure_matrix H (LinearMap.range β.mulVecLin)) : adjoint_transfer_property D H (β * α) := fun x h h' a c e z => by
  obtain ⟨γ, u, k⟩ := scaling_factor_existence G H β l i f
  have l' : intertwines_ad G.L H.L (le_pow_base_bound β) := l.bounded_of_le ℂ
  have v : ∀ y, γ *ᵥ le_pow_base_bound β *ᵥ y = y := fun y => by rw [mulVec_mulVec, u, one_mulVec]
  rw [mul_integral_extension_automorphism_4] at a c e z
  rw [← mulVec_mulVec] at a c
  refine r x h (γ *ᵥ h') (intertwiner_preserves_eigenvector_G u (l' _).symm a) (v _ ▸ intertwiner_preserves_inner_product k c :) ?_ fun b w => ?_
  · simpa only [← Matrix.mul_assoc, k, Matrix.mul_assoc _ γ, u, mul_one, Matrix.one_mul] using congrArg (γ * ·) e
  rw [← v b, commutator_x, ← intertwines_ad.commutator_x k, show _ *ᵥ le_pow_base_bound β *ᵥ b = 0 from z _ (by rw [← Matrix.mul_assoc, ← l', Matrix.mul_assoc, w, Matrix.mul_zero]),
    mulVec_zero]
theorem separating_family_implies_equality {m : ℕ} {F : Fin m → data_bundle_almost_complex_lattice_automorphic} {ι π} (d : transfer_structure_transfer_structure_and_integral_closure D F ι π) {x y : vec_2 D.n ℂ}
    (h : ∀ j, compatible_data (commutator_x (F j).L ℂ) (le_pow_base_bound (π j) *ᵥ x) (le_pow_base_bound (π j) *ᵥ y)) : compatible_data (commutator_x D.L ℂ) x y := by
  have o : ∀ i j, j ≠ i → ∀ v, le_pow_base_bound (π i) *ᵥ le_pow_base_bound (ι j) *ᵥ v = 0 := fun i j e v => by
    rw [mulVec_mulVec, ← mul_integral_extension_automorphism_4, d.weight_equiv_negation i j e, le_pow_base_bound, Matrix.map_zero _ Rat.cast_zero, zero_mulVec]
  have : ∀ s : Finset (Fin m), compatible_data (commutator_x D.L ℂ) x (x + ∑ j ∈ s, le_pow_base_bound (ι j) *ᵥ le_pow_base_bound (π j) *ᵥ (y - x)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using .refl
    | insert i s n k =>
      have S : theta_function_properties_trace_identities_and_valuation_bounds D.L (F i).L (le_pow_base_bound (ι i)) (le_pow_base_bound (π i)) := (d.submatrix_2 i).bounded_of_le ℂ
      obtain ⟨c, e⟩ : ∃ c, x + ∑ j ∈ s, le_pow_base_bound (ι j) *ᵥ le_pow_base_bound (π j) *ᵥ (y - x) = le_pow_base_bound (ι i) *ᵥ le_pow_base_bound (π i) *ᵥ x + c := ⟨_, (add_sub_cancel _ _).symm⟩
      have z := congrArg (le_pow_base_bound (π i) *ᵥ ·) e
      beta_reduce at z
      rw [mulVec_add, mulVec_add, mulVec_sum, Finset.sum_eq_zero fun j a => o i j (ne_of_mem_of_not_mem a n) _,
        mulVec_mulVec _ (le_pow_base_bound (π i)), S.one, one_mulVec, add_right_inj] at z
      rw [Finset.sum_insert n, add_left_comm, e, ← add_assoc, ← mulVec_add, ← mulVec_add, sub_add_cancel]
      exact (e ▸ k :).trans (real_matrix_conjugation_identity (le_pow_base_bound (ι i) *ᵥ · + c) (le_pow_base_bound (ι i) *ᵥ ·) (fun _ _ => by rw [add_sub_add_right_eq_sub, mulVec_sub])
        (fun a b => by
          rw [commutator_x, commutator_x, ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, ad_antisymmetric_simultaneous_diagonalization_lie _ c, ad_self_zero, S.log_house.commutator_x]
          simp only [mulVec_mulVec _ (ad D.L ℂ c), S.inverse_map_roundtrip c, ← z, ad_zero_simultaneous_diagonalization_lie, Matrix.mul_zero, zero_mulVec, neg_zero, add_zero]) (h i))
  have e : ∑ j, le_pow_base_bound (ι j) * le_pow_base_bound (π j) = 1 := by
    simp only [← mul_integral_extension_automorphism_4]
    exact (map_sum (Rat.castHom ℂ).mapMatrix _ _).symm.trans ((congrArg le_pow_base_bound d.sum).trans one_integral_extension_automorphism)
  simpa only [gaussian_sum_multidim_bound e, add_sub_cancel] using this .univ

theorem extension_and_simplicial_property (ext : lifting_property_def_spectral_diophantine_framework) (sp : transfer_structure_congruence.step_2_commutator_property) : main_implication_chain_two_lie_algebra_padic_definitions := fun hc linear_form_in_ideal gaussian_sum_modulus tower_one_lower_bound up _ scaling_factor_existence teichm_ller_lift trace_zero_sl2_subalgebra D sc_inv_lam_pow_c => by
  obtain ⟨m, F, π, a, b⟩ := Top.U.c_vertex_element hc D
  have implies_E : ∀ {G α}, morphism_data_spectral_diophantine_framework D G α 0 → Function.Injective α.mulVec := fun l => (injective_iff_map_eq_zero (mulVecLin _)).2 fun x e => by
    obtain ⟨⟨U, c, u1, double_submodule_via_product⟩, -⟩ := sp D
    exact c.inf_eq_bot.le ⟨(double_submodule_via_product _ sc_inv_lam_pow_c.1.1).2.2 _ sc_inv_lam_pow_c trivial, (u1 x).2 (l.ker x e)⟩
  have one : ∀ j, ∃ G α E, morphism_data_spectral_diophantine_framework (F j) G α 0 ∧ Function.Injective α.mulVec ∧ Nonempty (main_hypothesis_bundle_derivation_property_equivalence G E) ∧ finite_dg_structure G.L ∧ adjoint_transfer_property (F j) G α := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y⟩ := linear_form_in_ideal _ _ _ (F j).mem (a j).1
    have x' := connectedComponentIn_subset _ _ x
    have eisenstein_lambert_series : J ≠ 0 := fun z => (a j).2.1 (zero_basepoint_implies_trivial (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (F j).mem)))
    obtain ⟨σ, s⟩ := nonzero_mu_component P x' eisenstein_lambert_series
    by_cases t : Aᵀ = A ∧ 2 ≤ r
    · obtain ⟨n, L, φ, e1, e2, g_inverse_lipschitz, Q, f, e⟩ := ext _ _ _ x' _ _ _ P E cm cm le_rfl
      exact ⟨⟨n, L, _, e2⟩, _, E, intertwiner_trivial_at_zero hc (rank_preservation_under_integer_cast e1) (full_rank_integer_matrix_injective_on_rationals e1.1) x (integer_vector_coeq_real φ ▸ e2) (integer_vector_coeq_real φ ▸ mem_connectedComponentIn e2),
        full_rank_integer_matrix_injective_on_rationals e1.1, ⟨lift_to_extended_parameter_data (D := ⟨n, L, _, e2⟩) Q cm ⟨f, t.1, t.2, σ, e ▸ s⟩⟩, separating_polynomial_existence_for_L Q e2, 
        Matrix.mul_one (φ.map (Int.cast : ℤ → ℚ)) ▸ diagonal_mul_change_of_basis
          (H := ⟨n, L, _, e2⟩) scaling_factor_existence diagonal_one_padic_matrix_lie_algebra (rank_preservation_under_integer_cast e1) (full_rank_integer_matrix_injective_on_rationals e1.1) ⟨range_is_submodule_lie_algebra_intertwining (rank_preservation_under_integer_cast e1), g_inverse_lipschitz.trans (Submodule.span_mono
            fun _ ⟨ω, v, p, q⟩ => ⟨ω, p, _, ⟨v, rfl⟩, q⟩)⟩⟩
    obtain ⟨G, α, l, i, p, q, k, z⟩ := trace_zero_sl2_subalgebra ⟨_, _, J, x'⟩ E r A P cm eisenstein_lambert_series ((gaussian_sum_modulus r A _ P.eval_shift_hom.1 (Set.forall_mem_range.2 y)
      ⟨_, ⟨σ, rfl⟩, s⟩).resolve_right fun h => t (h.elim (fun h => (is_relation_implies_symmetry_and_dimension h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega)
        (·.elim (fun h => (is_relation_implies_symmetry_and_dimension h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega) fun h =>
          ⟨(is_relation_implies_symmetry_and_dimension h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩)))
    refine ⟨G, α, E, ⟨l.lie, l.exists_commute, fun y u => l.mem y ((connectedComponentIn_eq x).le u), fun v e y u => l.ker v e y
      ((connectedComponentIn_eq x).le u)⟩, i, p, q, fun v h h' g c e w => ?_⟩
    have l' : intertwines_ad (F j).L G.L (le_pow_base_bound α) := intertwines_ad.bounded_of_le ℂ l.lie
    obtain ⟨β, u⟩ := complement_mul_mu i
    replace u := (mul_integral_extension_automorphism_4 _ _).symm.trans ((congrArg le_pow_base_bound u).trans one_integral_extension_automorphism)
    obtain rfl := sub_eq_zero.1 (z (h' - le_pow_base_bound α *ᵥ h) (by rw [ad_subtractive_simultaneous_diagonalization_lie, Matrix.sub_mul, e, l', sub_self]) fun b o => by
      rw [commutator_x, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, show _ *ᵥ b = 0 from w b o, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, o, zero_mulVec, neg_zero, sub_zero])
    exact teichm_ller_lift ⟨_, _, J, x'⟩ E r A P t v h (intertwiner_preserves_eigenvector_G u (l' _).symm g) (intertwiner_preserves_eigenvector_G u e (bracket_equivalence_preserves_nilpotent_trace c g).1) fun σ => let ⟨_, d, f⟩ := k σ
      (f v).symm.trans (.trans ⟨submodule_closure_under_adjoint d (divisibility_symmetry c), submodule_closure_under_adjoint d c⟩ (f h))
  choose G α E' l i p s r using one
  choose k hk using fun j => up _ _ (p j)
  obtain ⟨G₀, ι, ρ, d⟩ := exists_partition_of_unity_for_function G
  obtain ⟨γ, g_at_base, g⟩ := d.lift_concat (fun j => (a j).2.2.1) b l
  obtain ⟨F₀, ι', ρ', d'⟩ := exists_partition_of_unity_for_function F
  obtain ⟨γ', g1, g'⟩ := d'.lift_concat (fun j => (a j).2.2.1) b fun j => intertwiner_trivial_at_zero (α := 1) hc (fun x => by simp) (fun _ _ => by simp)
    (mem_connectedComponentIn (F j).mem) (by simpa [coe_matrix_one] using (F j).mem) (by
      rw [coe_matrix_one, one_mulVec]; exact mem_connectedComponentIn (F j).mem)
  simp only [mulVec_zero, Finset.sum_const_zero, Matrix.one_mul] at g g' g1
  choose τ t using fun j => show ∃ τ : Matrix (Fin D.n) (Fin (F j).n) ℚ, π j * τ = 1 from
    let ⟨f, e⟩ := (toLin' (π j)).exists_rightInverse_of_surjective
      (Submodule.eq_top_of_finrank_eq ((a j).2.2.2.trans (Module.finrank_fin_fun ℚ).symm))
    ⟨LinearMap.toMatrix' f, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', e, toLin'_one])⟩
  obtain ⟨β', u', k'⟩ := scaling_factor_existence D F₀ γ' g'.lie (implies_E g') ⟨range_is_submodule_lie_algebra_intertwining g'.lie, fun v _ => gaussian_sum_multidim_bound d'.sum v ▸ sum_mem fun j _ =>
    Submodule.subset_span ⟨ι' j * ρ' j, fun z => by rw [Matrix.mul_assoc, (d'.submatrix_2 j).existence_of_commuting_projection, ← Matrix.mul_assoc, ← (d'.submatrix_2 j).inverse_map_roundtrip,
      Matrix.mul_assoc], _, ⟨τ j *ᵥ ρ' j *ᵥ v, rfl⟩, by
        rw [mulVecLin_apply, ← mulVec_mulVec, mulVec_mulVec _ (ρ' j), g1, mulVec_mulVec _ (π j), t, one_mulVec]⟩⟩
  have height_zero_real : adjoint_transfer_property D G₀ γ := fun x h h' q c e z => by
    have v : ∀ y, β' *ᵥ le_pow_base_bound γ' *ᵥ y = y := fun y => by rw [mulVec_mulVec, u', one_mulVec]
    refine v x ▸ v h ▸ intertwiner_preserves_inner_product k' (separating_family_implies_equality d' fun j => ?_)
    have S : theta_function_properties_trace_identities_and_valuation_bounds G₀.L (G j).L (le_pow_base_bound (ι j)) (le_pow_base_bound (ρ j)) := (d.submatrix_2 j).bounded_of_le ℂ
    have w : le_pow_base_bound (ρ j) * le_pow_base_bound γ = le_pow_base_bound (α j) * le_pow_base_bound (π j) := by rw [← mul_integral_extension_automorphism_4, g_at_base, mul_integral_extension_automorphism_4]
    have w' : le_pow_base_bound (α j) *ᵥ le_pow_base_bound (π j) *ᵥ x = le_pow_base_bound (ρ j) *ᵥ le_pow_base_bound γ *ᵥ x := by rw [mulVec_mulVec, mulVec_mulVec, w]
    rw [mulVec_mulVec, mulVec_mulVec, ← mul_integral_extension_automorphism_4, g1]
    refine r j _ _ (le_pow_base_bound (ρ j) *ᵥ h') (w' ▸ intertwiner_preserves_eigenvector_G S.one (S.inverse_map_roundtrip _) q) (w' ▸ intertwiner_preserves_inner_product S.existence_of_commuting_projection c) ?_ fun b o => ?_
    · have := congrArg (le_pow_base_bound (ρ j) * · * le_pow_base_bound (τ j)) e
      simp only [← Matrix.mul_assoc, S.existence_of_commuting_projection h', w] at this
      rwa [Matrix.mul_assoc _ _ (le_pow_base_bound γ), w, Matrix.mul_assoc (le_pow_base_bound (α j)), (show intertwines_ad D.L (F j).L (le_pow_base_bound (π j)) from intertwines_ad.bounded_of_le ℂ (a j).2.2.1.1) h,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_integral_extension_automorphism_4 (π j), t, one_integral_extension_automorphism, Matrix.mul_one,
        Matrix.mul_one] at this
    rw [← one_mulVec b, ← S.one, ← mulVec_mulVec, commutator_x, ← S.existence_of_commuting_projection.commutator_x, show _ *ᵥ le_pow_base_bound (ι j) *ᵥ b = 0 from z _ (by
      rw [S.inc, Matrix.mul_assoc, w, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (le_pow_base_bound (α j)), o]; simp), mulVec_zero]
  classical
  obtain ⟨q, E, r1, r2, cm, sp, e⟩ := tower_one_lower_bound (Finset.univ.image E') (G₀.n + ∑ j, k j) fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact (p j).some.cm
  obtain ⟨D', β, x, y, o, w⟩ := le_R_implies_le_E cm (fun j => (d.submatrix_2 j).hom (d.y0_in_domain_X j)) (fun j x => ⟨_, (d.submatrix_2 j).iInf_mem_x x⟩) (fun x h y _ => by
    rw [partition_of_unity_separation d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show int_to_rat_coe (0 : vec_2 G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    hk j E cm t.1 (le_trans (Nat.mul_le_mul_right _ (le_add_left
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) t.2)
  have c := composition_of_intertwiners g x
  rw [mulVec_zero, add_zero] at c
  refine ⟨D', _, _, ⟨c.lie, fun y u => add_zero (map_to_real_x (β * γ) *ᵥ y) ▸ c.mem y u⟩, implies_E c, ⟨y, E, o, w, q, r1, r2, fun ν n1 shift_two f f1 f2 =>
    sp ν n1 shift_two f f1 (f2.trans (le_add_right (β.mulVecLin.finrank_range_le.trans_eq (Module.finrank_fin_fun ℚ))))⟩,
    fun v => ⟨_, mulVec_mulVec v β γ⟩, diagonal_mul_change_of_basis scaling_factor_existence height_zero_real x.lie ((injective_iff_map_eq_zero β.mulVecLin).2 fun v (h : β *ᵥ v = 0) =>
      partition_of_unity_separation d.sum fun j => (ad_trivial_kernel (G j).mem (ext_iff_mulVec.2 fun z => ?_)).trans (mulVec_zero _).symm) y⟩
  have bound_iterated : ∀ u z, (β * ι j) *ᵥ ad (G j).L ℚ (ρ j *ᵥ u) *ᵥ z = ad D'.L ℚ (β *ᵥ u) *ᵥ (β * ι j) *ᵥ z := fun u z => by
    rw [mulVec_mulVec, Matrix.mul_assoc, ← (d.submatrix_2 j).inverse_map_roundtrip, ← Matrix.mul_assoc, x.lie, Matrix.mul_assoc, mulVec_mulVec]
  rcases (s j).2 (LinearMap.ker (β * ι j).mulVecLin) fun u z h => (((d.submatrix_2 j).log_house.mul x.lie).commutator_x u z).trans (by
    rw [show _ *ᵥ z = 0 from h, mulVec_zero]) with n | n
  · exact (n.le ((bound_iterated v z).trans (by rw [h, ad_zero_simultaneous_diagonalization_lie, zero_mulVec]))).trans (zero_mulVec z).symm
  refine ((a j).2.1 (special_element_embedding.injective_mul_vec_of_ker_eq_bot (LinearMap.ker_eq_bot.2 (i j)) ((add_zero _).symm.trans ((zero_basepoint_implies_trivial hc (ad_trivial_kernel (G j).mem
    (ext_iff_mulVec.2 fun z => (ad_real_span_closure (W := ⊥) (fun u _ => ?_) z mem_real_span_top).trans (zero_mulVec z).symm))
      ((l j).mem _ (mem_connectedComponentIn (F j).mem))).trans (mulVec_zero _).symm)))).elim
  rw [← d.y0_in_domain_X, ← (d.submatrix_2 j).iInf_mem_x u, ← coe_matrix_vecMul_commute, ← (map_preservation_lie_algebra_intertwining (d.submatrix_2 j).existence_of_commuting_projection).commutator_x, x.ker _ ((mulVec_mulVec u β (ι j)).trans (n.ge trivial)) _
    (mem_connectedComponentIn G₀.mem), mulVec_zero]
  exact zero_mem _

end almost_complex_lattice_automorphic.lie_algebra_padic_definitions.K
