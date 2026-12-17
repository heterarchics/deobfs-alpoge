import Proofs.matrix_valuation_descent
import Proofs.scaled_homomorphism_action

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q almost_complex_lattice_automorphic.matrix_degree_bounded.galois_span_eigenvectors
open almost_complex_lattice_automorphic.transfer_structure_congruence hiding k
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv growth_param_conditions transpose_2 le_pow_base_bound)
open LT.A (real_embed_injective real_embed_preserves_ad b_eq_ad_mul_vec)
variable {D : data_bundle_almost_complex_lattice_automorphic} {c : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n} {δ : sq_matrix D.n ℚ}

theorem algebraic_fixed_by_valuation {a : ℂ} (h : IsAlgebraic ℚ a) : contraction_like_map fun p v => a ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ, (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) →
    v.V.valuation (a ^ p - a) < 1 → σ a = a := by
  obtain ⟨P, P0, e⟩ := id h
  refine ab_monotone_implication (dense_intersection (dense_algebraic_membership h) (ab_bindall fun b : P.rootSet ℂ => dense_algebraic_membership (IsAlgebraic.sub
    ⟨P, P0, Polynomial.aeval_eq_zero_of_mem_rootSet b.2⟩ h).inv)) fun p v hp ⟨r, k⟩ => ⟨r, fun σ s l => ?_⟩
  have := Fact.mk hp
  have := residue_zero_iff_valuation_lt_one_etale_ring_hom hp v.lt
  obtain ⟨n, q⟩ := (mem_bot_iff_intCast p (IsLocalRing.ResidueField v.V)).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2
    (show IsLocalRing.residue v.V ⟨a, r⟩ ^ p = _ from sub_eq_zero.1 (by rw [← map_pow, ← map_sub]; exact (kernel_map_equality_iff _).2 l)))
  have q : v.V.valuation (a - n) < 1 := (kernel_map_equality_iff ((⟨a, r⟩ : v.V) - (n : v.V))).1 (by rw [map_sub, map_intCast, q, sub_self])
  have q' : v.V.valuation (σ (a - n)) < 1 := normed_field_ideal_divisibility.2 ((normed_field_ideal_divisibility.1 q).imp (fun z => by rw [z, map_zero]) fun z t =>
    z ((s _ (h.sub (isAlgebraic_int n)).inv).1 (map_inv₀ σ _ ▸ t)))
  have := v.V.valuation.map_sub_lt q' q
  rw [map_sub σ, map_intCast, sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.1 ((normed_field_ideal_divisibility.1 this).resolve_right fun z => z (k ⟨σ a, (Polynomial.mem_rootSet_of_ne P0).2
    ((Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom a P).trans (by rw [e, map_zero]))⟩))
theorem fixed_field_membership (K : filtration_structure_filtration_weight_decomposition) [FiniteDimensional ℚ K] : group_action_analytic_solution fun _ v => ∀ σ : ℂ ≃+* ℂ, (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) →
    ∀ a ∈ K, σ a = a := isUnit'_monotone (isUnit'_conj (finite_dim_number_field_valuation K) (unit_predicate_implies_finite_dim_field_lift (ab_bindall fun i => algebraic_fixed_by_valuation
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (Module.finBasis ℚ K i)).algHom K.val)))) fun _ _ _ ⟨s, h⟩ σ k a r =>
  LinearMap.congr_fun ((Module.finBasis ℚ K).ext (f₁ := (σ.toRingHom.toRatAlgHom.comp K.val).toLinearMap) (f₂ := K.val.toLinearMap)
    fun i => (h i).2 σ k (s _ (Module.finBasis ℚ K i).2 (h i).1)) ⟨a, r⟩
theorem sup_of_scaled_elements (b : growth_param_conditions D c 𝔱) {A A' : sq_matrix D.n ℚ} (h : ∀ a ∈ 𝔱, A *ᵥ a = 0 ∧ A * ad D.L ℚ a = ad D.L ℚ a * A)
    (h' : ∀ a ∈ 𝔱, A' *ᵥ a = 0 ∧ A' * ad D.L ℚ a = ad D.L ℚ a * A') : A * A' = A' * A := by
  obtain ⟨I, _, β, χ, e, s⟩ := eigenbasis_diagonalization_2.bound_n_H b.1 b.2.1
  have k : ∀ A : sq_matrix D.n ℚ, (∀ a ∈ 𝔱, A *ᵥ a = 0 ∧ A * ad D.L ℚ a = ad D.L ℚ a * A) → ∀ j, ∃ r : ℂ, r • β j = le_pow_base_bound A *ᵥ β j := fun A h j =>
    (s j).elim (fun z => ⟨0, (zero_smul _ _).trans (.symm ((span_le_iff (V := LinearMap.ker (le_pow_base_bound A).mulVecLin)).2 (fun u d => funext fun i =>
      (RingHom.map_mulVec (Rat.castHom ℂ) A u i).symm.trans (by simp [(h u d).1])) z))⟩) fun z => Submodule.mem_span_singleton.1
    (LT.eval_in_V_pow β fun l d => by_contra fun q => (z l fun o => q (o ▸ Submodule.mem_span_singleton_self _)).elim fun t g =>
      g (eigenbasis_diagonalization_2.co_gaussian_formula β (e t) (by
        rw [← mulVec_smul, ← e, b_eq_ad_mul_vec, b_eq_ad_mul_vec, mulVec_mulVec, mulVec_mulVec]
        exact congrArg (· *ᵥ β j) ((span_le_iff (V := LinearMap.eqLocus (LinearMap.mulRight ℂ (le_pow_base_bound A) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ)
          (LinearMap.mulLeft ℂ (le_pow_base_bound A) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ))).2 (fun u d => show ad D.L ℂ _ * le_pow_base_bound A = le_pow_base_bound A * ad D.L ℂ _ by
            rw [show ad D.L ℂ (LT.A.le_pow_base_bound u) = le_pow_base_bound (ad D.L ℚ u) from (map_matrix_adjoint_commutes D.L (Rat.castHom ℂ) u).symm, ← mul_integral_extension_automorphism_4, ← mul_integral_extension_automorphism_4, (h u d).2]) t.2)) d).symm)
  refine Matrix.map_injective (Rat.cast_injective (α := ℂ)) (toLin'.injective (β.ext fun j => ?_))
  obtain ⟨r, q⟩ := k A h j
  obtain ⟨r', q'⟩ := k A' h' j
  simp only [toLin'_apply, mul_integral_extension_automorphism_4, ← mulVec_mulVec, ← q, ← q', mulVec_smul, smul_comm r r']
theorem homomorphism_commutation (mk_indexed_function : ring_homomorphism_properties) (b : growth_param_conditions D c 𝔱) {C : D.galois_descent_data_approximation_admissibility} {σ u} (n : C.is_Galois_equivariant_pair σ c c u) (h : D.Hom D δ) (k : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    ad_mul_vec_swap_right u * mod_p_map δ = mod_p_map δ * ad_mul_vec_swap_right u := by
  obtain ⟨u', w, -⟩ := (zero_ring_subsingleton D (transfer_from_class C) σ _ _ u n).1
  have f : ∀ a ∈ 𝔱, ad_mul_vec_swap_right u *ᵥ semiconj_map a = semiconj_map a := fun a r => (equiv_iff_gen_eq w.c).1 (by
    obtain ⟨d, A, -, p, e, -⟩ := exists_common_denominator_for_two_vectors a a
    refine ⟨d, A, A, p, e, e, fun N l i => mk_indexed_function D C σ c u n A (real_embed_injective ((real_embed_preserves_ad _ _).trans ((eigenbasis_diagonalization_2.bilinear_form_vanishes_on_special_set b.2.1 (almost_complex_lattice_automorphic.LT.A.maps_into_submodule.2 b.1.2.2)
      (mem_span_iff_x.2 (e ▸ 𝔱.smul_mem _ r))).trans (funext fun _ => rfl)))) N i l⟩)
  have p_adic_prime_nonzero : ∀ (φ : local_data_structure_p_adic_valuation_galois_2 →ₗ[ℚ] ℚ) (x : local_data_structure_p_adic_valuation_galois_2) (q : ℚ), φ (x * algebraMap ℚ local_data_structure_p_adic_valuation_galois_2 q) = φ x * q := fun φ x q => by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have l : ∀ (φ : local_data_structure_p_adic_valuation_galois_2 →ₗ[ℚ] ℚ) (g : sq_matrix D.n local_data_structure_p_adic_valuation_galois_2) (A : sq_matrix D.n ℚ), (g * mod_p_map A).map φ = g.map φ * A ∧ (mod_p_map A * g).map φ = A * g.map φ :=
    fun φ g A => ⟨Matrix.ext fun i j => by simp [mul_apply, mod_p_map, p_adic_prime_nonzero],
      Matrix.ext fun i j => by simp [mul_apply, mod_p_map, ← Algebra.smul_def]⟩
  suffices (ad_mul_vec_swap_right u - 1) * mod_p_map (δ - 1) = mod_p_map (δ - 1) * (ad_mul_vec_swap_right u - 1) by
    rw [map_sub, rat_matrix_det_one] at this
    exact sub_eq_zero.1 (.trans (by noncomm_ring) (sub_eq_zero.2 this))
  refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => (map_sub φ _ _).trans (sub_eq_zero.2
    (congrFun₂ ((l φ _ _).1.trans ((sup_of_scaled_elements b (fun a r => ⟨funext fun i => ?_, ?_⟩) fun a r => ⟨?_, ?_⟩).trans (l φ _ _).2.symm)) i j)))
  · have := congrArg φ (congrFun (show (ad_mul_vec_swap_right u - 1) *ᵥ semiconj_map a = 0 by rw [sub_mulVec, f a r, one_mulVec, sub_self]) i)
    simpa [mulVec, dotProduct, semiconj_map, p_adic_prime_nonzero, -Matrix.sub_apply] using this
  · rw [← (l φ _ _).1, ← (l φ _ _).2, sub_mul, mul_sub, ← ad_coe_int_to_rat, w.h, f a r, one_mul, mul_one]
  · rw [sub_mulVec, k a r, one_mulVec, sub_self]
  · rw [sub_mul, mul_sub, h.1, k a r, one_mul, mul_one]
theorem star_preserves_lie_bracket : ext_implies_stabilizer_conjugation_bound := by
  intro _ _ fn mk_indexed_function cn _ A_factorial_bound nat_literal_bound _ D C c 𝔱 tower_one_lower_bound
  obtain ⟨K, _, fx⟩ := A_factorial_bound D C c 3 (nat_literal_bound D c 𝔱 tower_one_lower_bound).1 three_pos dvd_rfl
  refine isUnit'_monotone (isUnit'_conj (cn D c 𝔱 3 tower_one_lower_bound three_pos dvd_rfl) (fixed_field_membership K)) ?_
  rintro p v hp ⟨cn, derive_transcendence_axioms_from_chain⟩ δ ty _ ⟨γ, a, γ', a', rfl⟩
  have h := (cn δ ty).1
  have b := (mul_preserves_valuation_integral_closure_convergence (mul_preserves_valuation_integral_closure_convergence h a).2 a').1
  refine ⟨(pow_one p).symm ▸ b.1, b.2.1, fun σ β y y' y'' u u'' s n n'' li => ?_⟩
  obtain ⟨u₀, n₀⟩ := (fx σ (derive_transcendence_axioms_from_chain σ s)).2.1
  obtain ⟨u₁, w, n₁, -⟩ := (zero_ring_subsingleton D (transfer_from_class C) σ _ _ u₀ n₀).1
  obtain ⟨u', w', -⟩ := (zero_ring_subsingleton D (transfer_from_class C) σ _ _ u n).1
  have m₁ := twist_action_mul_inverse n a
  have m₂ := twist_action_mul_inverse n'' (inv_mem a')
  rw [← hom_group_action_equiv, ← hom_composition_action, ← mul_assoc, (inverse_property γ').1, one_mul, hom_composition_action, hom_group_action_equiv, inv_inv] at m₂
  obtain ⟨y₂, t, n₂, e⟩ := (transfer_from_class C).tot _ σ _ _ u₀ (Nat.mul_pos three_pos (pow_pos hp.pos 2)) (Dvd.intro _ rfl) n₀ _ (C.wf _ _ _ _ m₁).1
  obtain ⟨r, n₃, l, -⟩ := almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability.map_submodule_by_linear fn h.1 h.1 three_pos dvd_rfl w.c w.symm.c w.i (homomorphism_commutation mk_indexed_function tower_one_lower_bound n₀ h.1.2.1 ty.2.1) n₂ m₂ e
    (by simpa using approx_cong_mul (C.wf _ _ _ _ m₂).2.2.1 (C.wf _ _ _ _ n₁).2.2.1)
  obtain ⟨γ₁, g₁, -, e₁⟩ := two_relations_factor m₁ n₂
  obtain ⟨γ₂, g₂, -, e₂⟩ := two_relations_factor n₃ m₂
  replace e₁ := adjoint_map_commutes e₁
  replace e₂ := adjoint_map_commutes e₂
  rw [equiv_iff_rational_matrix_eq (galois_equivariant_pair_implies_approx_sequence n₂) (galois_equivariant_pair_implies_approx_sequence n₃)] at l
  rw [equiv_iff_rational_matrix_eq (galois_equivariant_pair_implies_approx_sequence n) (galois_equivariant_pair_implies_approx_sequence n'')] at li
  simp only [approx_to_adic_matrix_mul, of_real_implies_complex] at e₁ e₂
  refine ⟨γ₁, g₁, γ₂, g₂, matrix_cast_injective ?_⟩
  rw [← mul_one (mod_p_map β), ← w'.i, ← mul_assoc, ← li, rat_matrix_det_mul, rat_matrix_det_mul, rat_matrix_det_mul, rat_matrix_det_mul, ← mul_assoc (ad_mul_vec_swap_right u''), e₂, mul_assoc, mul_assoc,
    mul_assoc, ← mul_assoc (ad_mul_vec_swap_right r), l, e₁, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (mod_p_map (map_int_to_rat γ⁻¹.1)), ← rat_matrix_det_mul, (inverse_property γ).1, rat_matrix_det_one,
    one_mul, w'.i, mul_one]

end almost_complex_lattice_automorphic.valuation_integral_closure_convergence
