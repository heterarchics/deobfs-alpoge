import Proofs.transfer_structure_congruence
import Proofs.rational_span_characterization
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)

variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ}

theorem membership_iff_algebraic_bounds_and_galois_orbit_estimates (h : y ∈ D.X) {a : vec_2 D.n ℚ} : a ∈ D.exists_commute (D.minimal_sub_object y) ↔ spectral_sl2_analytic D y a := by
  refine ⟨fun e => mem_span_iff_ad_zero.1 (coe_mem_real_span e) y (projection_satisfies_relation h).2.2, fun e => mem_iff_ad_zero.2 fun x hx => ?_⟩
  have s : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun z (b : ad D.L ℚ a *ᵥ z = 0) w (c : ad D.L ℚ a *ᵥ w = 0) =>
    show ad D.L ℚ a *ᵥ ad D.L ℚ z *ᵥ w = 0 by rw [twisted_discriminant, b, c, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero]
  have m : y ∈ real_span_lie (LinearMap.ker (ad D.L ℚ a).mulVecLin) := toR_mem_span_toR.2 fun φ => show ad D.L ℚ a *ᵥ (φ ∘ y) = 0 by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← ad_map_linear_eq, show ad D.L ℝ y *ᵥ int_to_rat_coe a = 0 from e, neg_eq_zero]
    exact funext fun _ => φ.map_zero
  have l : D.minimal_sub_object y ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin := sInf_le ⟨s, m⟩
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, show ad D.L ℚ a *ᵥ x = 0 from l hx, neg_zero]

theorem implies_four_properties (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) : polynomial_pairing := by
  refine fun D => ⟨fun U t y x sc_inv_lam_pow_c le ne hx p => lt_of_le_of_ne (sInf_le ⟨(projection_satisfies_relation sc_inv_lam_pow_c.1.1).2.1, ?_⟩) fun e => ne ?_,
    fun y hy => ⟨?_, fun N ⟨U, a, b, d⟩ => ⟨fun γ hγ => ?_, U, a, ?_, d⟩⟩⟩
  · exact sub_add_cancel x y ▸ add_mem (real_span_mono.2 le hx.2) (projection_satisfies_relation sc_inv_lam_pow_c.1.1).2.2
  · have c := mem_iff_ad_zero.1 ((membership_iff_algebraic_bounds_and_galois_orbit_estimates hx.1).2 (p.2 _ p.1 (ad_self_zero _)))
    have k : ∀ w ∈ real_span_lie U, ad D.L ℝ x *ᵥ w ∈ (⊥ : Submodule ℝ (vec_2 D.n ℝ)) :=
      ad_real_span_closure fun a ha => p.2 a ha (c a (e.ge (le ha)))
    refine le_bot_iff.1 ((((field_descent_valuation_3 D U y).2 sc_inv_lam_pow_c).1 x hx).2 ⊥ (bounded_lattice_approximation.trivial_submodule_point_properties hx.1).2.1 fun w hw => ?_)
    have := ad_y_squared_neg_one hx.1 hw.2
    rw [(Submodule.mem_bot ℝ).1 (k w hw.1), mulVec_zero, eq_comm, neg_eq_zero] at this
    exact this ▸ zero_mem _
  · obtain ⟨N, d⟩ := (le_H_plus_one_times_pi D _ y (strong_implies_weak_condition (projection_satisfies_relation hy))).1
    exact ⟨N, _, projection_satisfies_relation hy, (projection_satisfies_relation hy).2.1, d⟩
  · have property_N := (((lv D 3).1 γ).1 hγ).1
    have is := (lv D 3).2 γ property_N
    obtain ⟨c1, -, -, c2, -⟩ := action_preserves_subspace_and_rank D D _ U y is (strong_implies_weak_condition a)
    rw [bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding] at c1 c2
    refine ⟨_, ⟨c1.1, c1.2.1, bounded_lattice_approximation.span_membership_under_map a.2.2⟩, ?_, bounded_lattice_approximation.map_preserves_dependence property_N d⟩
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    refine c2.ge ⟨_, b z hz w hw, ?_⟩
    simp only [mulVecLin_apply]
    rw [mulVec_mulVec, is.2.2.1, mulVec_mulVec]
  · have l : D.minimal_sub_object y ≤ U := sInf_le a.2
    have e : real_span_lie U ⊓ D.pp y = real_span_lie (D.minimal_sub_object y) ⊓ D.pp y := by
      refine le_antisymm (fun w hw => ⟨?_, hw.2⟩) (inf_le_inf_right _ (real_span_mono.2 l))
      have := ad_real_span_pair_closure (L := D.L) (W := real_span_lie (D.minimal_sub_object y)) (fun z hz w hw => coe_mem_real_span (b z hz w hw)) y a.2.2 _
        (ad_real_span_closure (strong_implies_weak_condition a).2.2 w hw.1)
      rw [ad_y_squared_neg_one hy hw.2] at this
      exact neg_mem_iff.1 this
    rw [sd, product_height, product_height, e]

theorem normalize_proportional {κ : Type} {a b : κ → ℂ} (h : valid_params_probabilistic_independence_bounds a b) (i j : κ) : b i / b j = a i / a j := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0

theorem opaque_implication_3 (f1 : bilinear_form_shift_operator.solve_linear_system) : diophantine_approximation_and_covering := by
  classical
  intro D C k y ⟨hy, derive_transcendence_axioms_from_chain, hζ, hr⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  have one : ∀ x ∈ D.X, ∀ γ ∈ D.tag_of 3, C.is_Galois_equivariant_pair (RingEquiv.refl ℂ) x (multiplicative_action_instance γ x) fun _ => γ.1 := fun x hx γ hγ =>
    (C.one x hx _ _).2 ⟨γ, hγ, rfl, fun N _ i j => by rw [sub_self]; exact dvd_zero _⟩
  have matrix_conjugate : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ x x' v, C.is_Galois_equivariant_pair σ x x' v → valid_params_probabilistic_independence_bounds (fun i => σ (C.θ 3 x i)) (C.θ 3 x') :=
    fun σ h x x' v m => ((C.ex 3 σ three_pos dvd_rfl (h _ hζ)).2 x x' v m (C.wf _ _ _ _ m).2.2.1).2.2
  refine ⟨fun γ hγ => ?_, fun σ h => ?_, fun x S H => ?_⟩
  · have m := (C.wf _ _ _ _ (one y hy γ hγ)).2.1
    exact ⟨m, derive_transcendence_axioms_from_chain, hζ, fun i j => normalize_proportional ((B.sep y hy _ m).2 ⟨γ, hγ, rfl⟩) i j ▸ hr i j⟩
  · obtain ⟨y', u, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl (h _ hζ)).1 y hy
    have m' := (C.wf _ _ _ _ m).2.1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne y' m')
    have e : ∀ i, C.θ 3 y' i / C.θ 3 y' j = C.θ 3 y i / C.θ 3 y j := fun i =>
      (normalize_proportional (matrix_conjugate σ h _ _ _ m) i j).trans ((map_div₀ σ _ _).symm.trans (h _ (hr i j)))
    replace hj : C.θ 3 y' j ≠ 0 := hj
    have ring_int_embedding : C.θ 3 y j ≠ 0 := fun z => by
      have := e j
      rw [div_self hj, z, div_zero] at this
      exact one_ne_zero this
    obtain ⟨γ, hγ, e'⟩ := (B.sep y' m' y hy).1 ⟨C.θ 3 y j / C.θ 3 y' j, div_ne_zero ring_int_embedding hj, funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, e, div_mul_cancel₀ _ ring_int_embedding]⟩
    have := C.mul _ _ _ _ _ _ _ m (one y' m' γ hγ)
    rw [← e'] at this
    exact ⟨_, this⟩
  · obtain ⟨_, -, _, m⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
    obtain ⟨k₁, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := f1 k (Fin (C.r 3) × Fin (C.r 3)) (fun p => C.θ 3 x p.1 / C.θ 3 x p.2)
      (S.image fun z p => C.θ 3 z p.1 / C.θ 3 z p.2) fun σ hσ => by
        obtain ⟨x', hS, v, m⟩ := H σ hσ
        exact Finset.mem_image.2 ⟨x', hS, funext fun p => (normalize_proportional (matrix_conjugate σ hσ _ _ _ m) _ _).trans (map_div₀ σ _ _).symm⟩
    exact ⟨k₁, ⟨(C.wf _ _ _ _ m).1, a1, a2 hζ, fun i j => a_le_t_minus_invR_times_J_with_Q (i, j)⟩, a3.trans (Nat.mul_le_mul_left _ Finset.card_image_le)⟩

end almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
