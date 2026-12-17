import Proofs.mat_intertwining_invariance
import Proofs.lie_bracket_weight_vectors
import Proofs.galois_orbit_membership_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
open almost_complex_lattice_automorphic.transfer_structure_congruence hiding k
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.cell_lifting_data.T
open almost_complex_lattice_automorphic.matrix_degree_bounded (multiplier_structure transpose_2 admissible_moduli transcendental_witness has_good_index matrix_inverse_data multiplicative_submultiplicative)

open LieAlgebra LieModule in
theorem tensor_balance_indicator_extended {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤)
    (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅y, x⁆ ∈ H) → y ∈ H) (S : Set (Module.End ℂ 𝔤))
    (h : ∀ A ∈ S, ∀ x ∈ H, A x = 0 ∧ ∀ y, A ⁅x, y⁆ = ⁅x, A y⁆) : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A := by
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => a' y ((H.mem_normalizer_iff y).1 m)) H.le_normalizer⟩
  have k : ∀ χ : Weight ℂ H 𝔤, ∀ A ∈ S, ∀ y ∈ genWeightSpace 𝔤 χ, ∃ c : ℂ, c • y = A y := fun χ A m y q => by
    by_cases y0_in_domain_X : y = 0
    · exact ⟨0, by simp [y0_in_domain_X]⟩
    by_cases z : χ.IsZero
    · exact ⟨0, (zero_smul ℂ y).trans (h A m y ((rootSpace_zero_eq ℂ 𝔤 H).le (z.eq ▸ q))).1.symm⟩
    have e : ∀ x : H, ⁅x.1, y⁆ = χ x • y := IsKilling.lie_eq_smul_of_mem_rootSpace q
    exact ((finrank_eq_one_iff_of_nonzero' (⟨y, q⟩ : rootSpace H χ) fun w => y0_in_domain_X (congrArg Subtype.val w)).1
      (IsKilling.finrank_rootSpace_eq_one χ z) ⟨A y, (mem_genWeightSpace _ _ _).2 fun x => ⟨1, by
        simpa [sub_eq_zero, e] using ((h A m x x.2).2 y).symm⟩⟩).imp fun c => congrArg Subtype.val
  refine fun A m B m' => LinearMap.ext fun y => ?_
  refine LieSubmodule.iSup_induction _ (motive := fun y => (A * B) y = (B * A) y) ((iSup_genWeightSpace_eq_top' ℂ H 𝔤).ge trivial)
    (fun χ y q => ?_) (by simp) fun y z i j => by simp only [map_add, i, j]
  obtain ⟨c, e⟩ := k χ A m y q
  obtain ⟨c', e'⟩ := k χ B m' y q
  simp only [Module.End.mul_apply, ← e, ← e', map_smul, smul_comm c]
theorem factorization_exponent_stability_result (sp : step_2_commutator_property) : lift_decomposition_property := by
  intro D y cm A B h
  have hd := fun a => p_adic_density_averaging.membership_iff_algebraic_bounds_and_galois_orbit_estimates (a := a) cm.1
  have weight_div_mul_left : D.minimal_sub_object y ≤ D.exists_commute (D.minimal_sub_object y) := fun a m => mem_iff_ad_zero.2 fun x k => cm.2.le (Submodule.subset_span ⟨x, k, a, m, rfl⟩)
  obtain ⟨U, ⟨u1, double_submodule_via_product⟩, max_bound_bounded_arithmetic_instances_3_2⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian ℚ (vec_2 D.n ℚ))
    {U | D.minimal_sub_object y ≤ U ∧ U ≤ D.exists_commute U} ⟨_, le_rfl, weight_div_mul_left⟩
  have hU : ∀ a ∈ D.exists_commute U, spectral_sl2_analytic D y a := fun a m => (hd a).1 (mem_iff_ad_zero.2 fun x k => mem_iff_ad_zero.1 m x (u1 k))
  have n : ∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U) → a ∈ U := fun a k => by
    have c : ∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0 := fun x m => funext fun i => Rat.cast_eq_zero.1 (congrFun (((sp D).2 y cm.1).2.1 _
      (hU _ (double_submodule_via_product (k x m))) (by
        rw [fixed_subfield_def, bounded_lattice_approximation.dot_prod_coe_commute, congrArg₂ dotProduct (ad_antisymmetric_simultaneous_diagonalization_lie a x) rfl, neg_dotProduct, ad_skew_orthogonality, mem_iff_ad_zero.1 (double_submodule_via_product (k x m)) x m]; simp)) i)
    by_contra q
    refine max_bound_bounded_arithmetic_instances_3_2 (U ⊔ .span ℚ {a}) ⟨le_sup_of_le_left u1, fun z i => mem_iff_ad_zero.2 fun w j => ?_⟩ (Submodule.lt_sup_iff_notMem.2 q)
    obtain ⟨z, i', _, ⟨s, rfl⟩, rfl⟩ := by simpa only [Submodule.mem_sup, Submodule.mem_span_singleton] using i
    obtain ⟨w, j', _, ⟨t, rfl⟩, rfl⟩ := by simpa only [Submodule.mem_sup, Submodule.mem_span_singleton] using j
    simp [ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, mem_iff_ad_zero.1 (double_submodule_via_product i') w j', ad_self_zero, ad_antisymmetric_simultaneous_diagonalization_lie w a, c w j', c z i']
  letI := LT.left_right_mul D.L ℂ; letI := LT.la D.L ℂ
  haveI := LT.membership_implies_lie_property D.L ℂ D.mem
  let κ := Rat.castHom ℂ
  have e1 : ∀ (M : sq_matrix D.n ℚ) x, M.map κ *ᵥ unit_conjugate (int_to_rat_coe x) = unit_conjugate (int_to_rat_coe (M *ᵥ x)) := fun M x => funext fun i => by
    simp [κ, unit_conjugate, int_to_rat_coe, mulVec, dotProduct]
  have e2 : ∀ x, ad D.L ℂ (unit_conjugate (int_to_rat_coe x)) = (ad D.L ℚ x).map κ := fun x => (congrArg _ (funext fun i => by simp [κ, unit_conjugate, int_to_rat_coe])).trans
    (map_matrix_adjoint_commutes D.L κ x).symm
  have ext : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (f : vec_2 D.n ℂ →ₗ[ℂ] E), (∀ x ∈ U, f (unit_conjugate (int_to_rat_coe x)) = 0) → ∀ x ∈ cons_bit U, f x = 0 :=
    fun f k => (Submodule.span_le (p := LinearMap.ker f)).2 (Set.image_subset_iff.2 k)
  have ad_orthogonality : ∀ x ∈ cons_bit U, ∀ z ∈ cons_bit U, ad D.L ℂ x *ᵥ z = 0 := fun x i => ext (mulVecLin _) fun z j => (ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (neg_eq_zero.2
    (ext (mulVecLin _) (fun w k => by rw [mulVecLin_apply, e2, e1, mem_iff_ad_zero.1 (double_submodule_via_product k) z j]; ext; simp [unit_conjugate, int_to_rat_coe]) x i))
  have k : ∀ M : sq_matrix D.n ℚ, (∀ a, spectral_sl2_analytic D y a → M *ᵥ a = 0 ∧ Commute M (ad D.L ℚ a)) → ∀ x ∈ cons_bit U, M.map κ *ᵥ x = 0 ∧
      ∀ z, M.map κ *ᵥ ad D.L ℂ x *ᵥ z = ad D.L ℂ x *ᵥ M.map κ *ᵥ z := fun M q x i =>
    ⟨ext (mulVecLin _) (fun w j => by rw [mulVecLin_apply, e1, (q w (hU w (double_submodule_via_product j))).1]; ext; simp [unit_conjugate, int_to_rat_coe]) x i, fun z => by
      rw [mulVec_mulVec, mulVec_mulVec]
      exact congrArg (· *ᵥ z) (sub_eq_zero.1 (ext ((LinearMap.mulLeft ℂ (M.map κ) - LinearMap.mulRight ℂ (M.map κ)) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℂ)
        (fun w j => sub_eq_zero.2 (show M.map κ * ad D.L ℂ (unit_conjugate (int_to_rat_coe w)) = ad D.L ℂ (unit_conjugate (int_to_rat_coe w)) * M.map κ by
          rw [e2, ← Matrix.map_mul, ← Matrix.map_mul, (q w (hU w (double_submodule_via_product j))).2]) ) x i))⟩
  have := tensor_balance_indicator_extended ⟨cons_bit U, fun i j => (ad_orthogonality _ i _ j).symm.subst (motive := (· ∈ cons_bit U)) (zero_mem _)⟩ ad_orthogonality (fun z q => lie_algebra_galois_descent.2 fun φ => n _ fun x i => by
      have := lie_algebra_galois_descent.1 (q _ (Submodule.subset_span ⟨x, i, rfl⟩)) φ
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_mem_iff]
      convert neg_mem this using 1
      change _ = -(φ ∘ (ad D.L ℂ z *ᵥ unit_conjugate (int_to_rat_coe x)))
      rw [ad_antisymmetric_simultaneous_diagonalization_lie z, e2]
      ext j; simp [κ, mulVec, dotProduct, ← Rat.smul_def]) {toLin' (A.map κ), toLin' (B.map κ)} (by
      rintro _ (rfl | rfl)
      exacts [k A fun a i => ⟨(h a i).1, (h a i).2.2.1⟩, k B fun a i => ⟨(h a i).2.1, (h a i).2.2.2⟩]) _ (.inl rfl) _ (.inr rfl)
  exact Matrix.map_injective κ.injective (toLin'.injective (by simp only [Matrix.map_mul, toLin'_mul]; exact this))

theorem map_mul_coe_commute {n : ℕ} (φ : local_data_structure_p_adic_valuation_galois_2 →ₗ[ℚ] ℚ) (A : sq_matrix n ℚ) (g : sq_matrix n local_data_structure_p_adic_valuation_galois_2) : (mod_p_map A * g).map φ = A * g.map φ ∧ (g * mod_p_map A).map φ = g.map φ * A := by
  constructor <;> ext i j <;> simp [mul_apply, mod_p_map, mul_comm (g _ _), ← Algebra.smul_def, mul_comm (φ _)]
theorem commute_via_all_linear_maps {n : ℕ} {g g' : sq_matrix n local_data_structure_p_adic_valuation_galois_2} (h : ∀ φ ψ : local_data_structure_p_adic_valuation_galois_2 →ₗ[ℚ] ℚ, Commute (g.map φ) (g'.map ψ)) : Commute g g' := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ local_data_structure_p_adic_valuation_galois_2
  have e : ∀ g : sq_matrix n local_data_structure_p_adic_valuation_galois_2, ∃ s : Finset _, g = ∑ i ∈ s, b i • mod_p_map (g.map (b.coord i)) := fun g =>
    ⟨Finset.univ.biUnion fun a : Fin n × Fin n => (b.repr (g a.1 a.2)).support, Matrix.ext fun i j => by
      rw [← b.linearCombination_repr (g i j), Finsupp.linearCombination_apply, Matrix.sum_apply]
      exact (Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun a : Fin n × Fin n => (b.repr (g a.1 a.2)).support)
        (Finset.mem_univ (i, j))) (fun k c => c • b k) fun _ _ => zero_smul _ _).trans (Finset.sum_congr rfl fun k _ => by
          rw [Matrix.smul_apply, smul_eq_mul, mul_comm, Algebra.smul_def]; rfl)⟩
  obtain ⟨s, e1⟩ := e g
  obtain ⟨t, e2⟩ := e g'
  rw [e1, e2]
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => (Commute.smul_left (show _ * _ = _ * _ by
    rw [← rat_matrix_det_mul, ← rat_matrix_det_mul, h]) _).smul_right _
theorem commute_adjoin_element (cartan_element_bracket_action : ring_homomorphism_properties) (first_coord_increases : lift_decomposition_property) {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {σ τ y u v} (cm : D.matrix_entrywise_bounded_analytic y) (m : C.is_Galois_equivariant_pair σ y y u) (m' : C.is_Galois_equivariant_pair τ y y v) :
    ∀ N, 0 < N → congruent_mod_n N (u N * v N) (v N * u N) := by
  have k : ∀ σ u, C.is_Galois_equivariant_pair σ y y u → ∀ (φ : local_data_structure_p_adic_valuation_galois_2 →ₗ[ℚ] ℚ) a, spectral_sl2_analytic D y a → (ad_mul_vec_swap_right u - 1).map φ *ᵥ a = 0 ∧ Commute ((ad_mul_vec_swap_right u - 1).map φ) (ad D.L ℚ a) :=
    fun σ u m φ a h => by
    obtain ⟨u', w, -⟩ := (zero_ring_subsingleton D (transfer_from_class C) σ _ _ u m).1
    obtain ⟨d, A, -, p, e, -⟩ := exists_common_denominator_for_two_vectors a a
    have f := (equiv_iff_gen_eq w.c).1 ⟨d, A, A, p, e, e, fun N q i => cartan_element_bracket_action D C σ y u m A (by
      rw [e, show int_to_rat_coe ((d : ℚ) • a) = (d : ℝ) • int_to_rat_coe a from funext fun i => by simp [int_to_rat_coe], mulVec_smul, show _ *ᵥ int_to_rat_coe a = 0 from h,
        smul_zero]) N i q⟩
    refine ⟨funext fun i => ?_, show _ * _ = _ * _ by
      rw [← (map_mul_coe_commute φ _ _).1, ← (map_mul_coe_commute φ _ _).2, ← ad_coe_int_to_rat, sub_mul, mul_sub, w.h, f, one_mul, mul_one]⟩
    have : (ad_mul_vec_swap_right u - 1) *ᵥ semiconj_map a = 0 := by rw [sub_mulVec, f, one_mulVec, sub_self]
    generalize ad_mul_vec_swap_right u - 1 = g at this
    simpa [mulVec, dotProduct, semiconj_map, mul_comm (g _ _), ← Algebra.smul_def, mul_comm (φ _)] using congrArg φ (congrFun this i)
  have := commute_via_all_linear_maps fun φ ψ => first_coord_increases D y cm _ _ fun a h => ⟨(k σ u m φ a h).1, (k τ v m' ψ a h).1, (k σ u m φ a h).2, (k τ v m' ψ a h).2⟩
  rw [zmod_matrix_equiv_iff ((galois_equivariant_pair_implies_approx_sequence m).mul (galois_equivariant_pair_implies_approx_sequence m')) ((galois_equivariant_pair_implies_approx_sequence m').mul (galois_equivariant_pair_implies_approx_sequence m)), approx_to_adic_matrix_mul, approx_to_adic_matrix_mul]
  simpa only [sub_add_cancel] using ((this.add_left (Commute.one_left _)).add_right (Commute.one_right _)).eq
theorem pair_action_identity (s : Finset ℂ) : ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k), ∀ σ : ℂ ≃+* ℂ,
    (∀ a ∈ k, σ a = a) ↔ ∀ a ∈ s, IsAlgebraic ℚ a → σ a = a :=
  haveI := (s.finite_toSet.sep (IsAlgebraic ℚ)).to_subtype
  haveI := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := {a ∈ (s : Set ℂ) | IsAlgebraic ℚ a}) fun _ m => m.2.isIntegral
  ⟨.adjoin ℚ {a ∈ (s : Set ℂ) | IsAlgebraic ℚ a}, {}, fun σ => ⟨fun h a i j => h a (IntermediateField.subset_adjoin _ _ ⟨i, j⟩), fun h =>
    (Subfield.closure_le (t := σ.toRingHom.eqLocusField (.id ℂ))).2 (by
      rintro a (⟨q, rfl⟩ | ⟨i, j⟩); exacts [map_ratCast σ q, h a i j])⟩⟩
theorem specialization_preserves_fixed_space_power_series_valuation_galois (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (field_special_element_in_closure : F.special_element_in_closure) (combined_symplectic_specialization_result : F.product_ideal_membership_ideal_membership_bounds) {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) {y} (cm : D.matrix_entrywise_bounded_analytic y) : polynomial_data_structure C y :=
  ⟨cm.1, fun i j => mem_algebraicClosure_iff.1 (ratio_of_theta_values_in_field property_N field_special_element_in_closure combined_symplectic_specialization_result C three_pos dvd_rfl cm i j)⟩

theorem opaque_identity_main_conclusion : main_theorem_hypotheses_power_series_valuation_galois := by
  classical
  intro property_N field_special_element_in_closure combined_symplectic_specialization_result fr cartan_element_bracket_action first_coord_increases D C y p v cm hp
  have al := specialization_preserves_fixed_space_power_series_valuation_galois property_N field_special_element_in_closure combined_symplectic_specialization_result C cm
  obtain ⟨k, _, hk⟩ := pair_action_identity (theta_ratio_finset C 3 y)
  obtain ⟨t, ta, ad_orthogonality⟩ := exists_transcendental_element_fixed_by_subgroup hp v.V v.lt k
  refine ⟨insert t (theta_ratio_finset C 3 y), fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  have f' := fun a m => f a (Finset.mem_insert_of_mem m)
  obtain ⟨u, m, -⟩ := existence_galois_fixed_sequence property_N three_pos dvd_rfl al f'
  refine ⟨u, m, fun j => ?_⟩
  have q' := set_closed_under_pow q j
  generalize Q ^ j = M at q'
  have o : C.is_Galois_equivariant_pair (1 : ℂ ≃ₐ[k] ℂ).toRingEquiv y y fun _ => 1 := (C.one y cm.1 _ _).2 ⟨1, one_mem _, (bounded_lattice_approximation.gl_rep_one y).symm, fun _ _ => congruent_mod_N_refl⟩
  have mu : ∀ {g g' : ℂ ≃ₐ[k] ℂ} {u u'}, C.is_Galois_equivariant_pair g.toRingEquiv y y u → C.is_Galois_equivariant_pair g'.toRingEquiv y y u' →
      C.is_Galois_equivariant_pair (g * g').toRingEquiv y y fun N => u N * u' N := fun a b => C.mul _ _ _ _ _ _ _ b a
  have mk : ∀ g : ℂ ≃ₐ[k] ℂ, ∃ u u', C.is_Galois_equivariant_pair g.toRingEquiv y y u ∧ C.is_Galois_equivariant_pair g⁻¹.toRingEquiv y y u' ∧ congruent_mod_n M (u M * u' M) 1 := fun g =>
    let ⟨u, a, _⟩ := existence_galois_fixed_sequence property_N three_pos dvd_rfl al ((hk g.toRingEquiv).1 fun a m => g.commutes ⟨a, m⟩)
    let ⟨u', b, c⟩ := C.inv _ _ _ _ a
    ⟨u, u', a, b, commutativity_of_invertible_product (c M q'.1)⟩
  obtain ⟨u', m', c⟩ := ad_orthogonality ⟨⟨⟨{g | ∃ u, C.is_Galois_equivariant_pair g.toRingEquiv y y u ∧ congruent_mod_n M (u M) 1}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ =>
    ⟨_, mu a c, by simpa using approx_cong_mul b d⟩⟩, _, o, congruent_mod_N_refl⟩, fun ⟨_, a, b⟩ => let ⟨u', c, d⟩ := C.inv _ _ _ _ a
      ⟨u', c, right_factor_coprime b (commutativity_of_invertible_product (d M q'.1))⟩⟩ (theta_ratio_finset C (3 * M) y) (fun g => by
      obtain ⟨u, u', a, a', b⟩ := mk g
      have two_pow_le_ack_three := Nat.mul_pos three_pos q'.1
      refine ⟨fun h => (existence_galois_fixed_sequence property_N two_pow_le_ack_three (Dvd.intro _ rfl) al h).imp fun w e => ⟨e.1, (divisor_index_coprime_equiv (galois_equivariant_pair_implies_approx_sequence e.1) two_pow_le_ack_three (Dvd.intro_left _ rfl)).2
        (approx_cong_of_dvd (Dvd.intro_left _ rfl) e.2)⟩, (prime_exponent_existence hp q' b).imp fun n e => ⟨e.1, fun N => u N ^ n, ?_, e.2⟩, fun τ => ?_⟩
      · clear e
        induction n with
        | zero => simpa only [pow_zero] using o
        | succ n i => simpa only [pow_succ] using mu i a
      · obtain ⟨w, w', c, c', d⟩ := mk τ
        refine ⟨_, mu (mu (mu a c) a') c', relation_M_transitive (approx_cong_mul (relation_M_transitive (approx_cong_mul (commute_adjoin_element cartan_element_bracket_action first_coord_increases cm a c M q'.1) congruent_mod_N_refl) ?_) congruent_mod_N_refl) d⟩
        simpa only [mul_assoc, mul_one] using approx_cong_mul (congruent_mod_N_refl (A := w M)) b)
    (.ofRingEquiv (f := σ) fun a => (hk σ).2 f' a a.2) (f t (Finset.mem_insert_self _ _) ta) i
  exact relation_M_transitive (same_relation_implies_coprime_ratio fr m' m q'.1) c

theorem sigma_mu_in_BX {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {g : T.G} {γ : gl_int D.n} (h : 1 * o.mat g = map_int_to_rat γ.1 * 1) (x : T.X) :
    scaled_y0 (D' := D) o 1 (g • x) = multiplicative_action_instance γ (scaled_y0 (D' := D) o 1 x) := (equiv_relation_under_group_action h x).trans (hom_group_action_equiv _ _)
theorem gamma_membership_divisibility_set {T : structure_equiv_lift} {D : data_bundle_almost_complex_lattice_automorphic} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {g : T.G} {γ : gl_int D.n} {N : ℕ} {A} (l : filtration_pair (D' := D) o 1 N A) (h : 1 * o.mat g = map_int_to_rat γ.1 * 1)
    (a : g ∈ A) : γ ∈ D.tag_of N :=
  let ⟨_, b, c⟩ := (l g).1 a; (Units.ext (norm_injective (by simpa only [Matrix.mul_one] using h.symm.trans c)) : γ = _) ▸ b
theorem opaque_proposition_assertion_2 : hypothesis_chain_a_thirteen_to_conclusion := by
  classical
  intro property_N combined_symplectic_specialization_result field_special_element_in_closure inverse_determinant_scalar sg fr ta st sp commutator_x triple_y_one_one_y_inv trace_zero_sl2_subalgebra D C
  obtain ⟨T, o, m, is⟩ := sub_fin_succ inverse_determinant_scalar C
  obtain ⟨bound_iterated, k_leq_R_bound, -, -, le_two_pow_T⟩ := commutator_x T D D o 1 C m (from_membership D) is
  obtain ⟨ζ, complex_norm_bound, triple_y_one_one_y_inv⟩ := triple_y_one_one_y_inv T D D o 1 C m (from_membership D) is
  obtain ⟨c, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (field_special_element_in_closure D).2.2 ⊤ _ ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, mem_real_span_top⟩⟩
  obtain ⟨x₀, rfl, r₀⟩ := bound_iterated c cm.1
  replace r₀ := r₀ (specialization_preserves_fixed_space_power_series_valuation_galois property_N field_special_element_in_closure combined_symplectic_specialization_result C cm)
  refine predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (sg T m o.can.1) (predicate_conjunction_power_series_valuation_galois ((sp T m m).2 x₀ r₀) (constant_positive_in_set D.n three_pos))) ?_
  rintro p V hp - ⟨h_mu_property, p₀, a3⟩ h y al it
  obtain ⟨s, us⟩ := trace_zero_sl2_subalgebra D C _ p ⟨V, h⟩ cm hp
  obtain ⟨x, rfl, r, one_point_to_k⟩ : ∃ x, scaled_y0 o 1 x = y ∧ m.rational_point_def algebraic_closure_Q_in_C x ∧ m.triplet_structure V x := by
    obtain ⟨x, rfl, r⟩ := bound_iterated y al.1
    obtain ⟨t, a, b⟩ := simultaneous_valuation_condition (r al) (((k_leq_R_bound x).2.2.2 p _).2 it).choose_spec
    exact ⟨_, homogeneous_in_weights t x, b, a⟩
  refine ⟨insert ζ (s ∪ theta_ratio_finset C 3 (scaled_y0 o 1 x) ∪ (Finset.univ.image (fun i => T.ev x (m.z i)) ∪ Finset.univ.image fun i => T.ev x₀ (m.z i))),
    fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  obtain ⟨u, k, -⟩ := existence_galois_fixed_sequence property_N three_pos dvd_rfl al fun a t => f a (by simp [t])
  refine ⟨u, k, fun j => ?_⟩
  have ev_negation_identity := set_closed_under_mul_representation_galois_scaled_hom a3 (set_closed_under_pow q j)
  have h_nonneg_product_2 := set_closed_under_mul_representation_galois_scaled_hom a3 ev_negation_identity
  obtain ⟨A, lv, l, fintype_index⟩ := le_two_pow_T _ ev_negation_identity.1 (Dvd.intro _ rfl)
  have etale_and_subring := ta T m V p h_mu_property A l (fintype_index p hp ev_negation_identity)
  obtain ⟨u₀, k₀, c₀⟩ := (us _ h_nonneg_product_2).2 σ i fun a t => f a (by simp [t])
  replace c₀ := c₀ 1
  rw [pow_one] at c₀
  obtain ⟨Φ, property_embedding_monotone_in_R, frobenius_lift_degree_bound_result, co, mv⟩ := triple_y_one_one_y_inv σ _ _ u₀ _ A (f ζ (by simp) complex_norm_bound) k₀ ev_negation_identity.1 lv l c₀
  obtain ⟨_, w, k', c'⟩ := (transfer_from_class C).tot _ σ _ _ u₀ h_nonneg_product_2.1 (Dvd.intro _ rfl) k₀ _ al.1
  obtain ⟨β, b, rfl, e⟩ := two_relations_factor k k'
  obtain ⟨g, hg⟩ := (commutator_x T D D o 1 C m (from_membership D) is).2.2.1 _ _ (set_member_has_divisor b).choose_spec
  have a := (is.tag_of g).2 ⟨β, b, hg⟩
  have m1 := mv x (g • x) w (sigma_mu_in_BX hg x ▸ k') (relation_M_transitive c' c₀) fun i => (ev_rho_action_identity a i).trans (f _ (by simp) (ev_is_algebraic_dense_approximation_module_transfer r _)).symm
  have := unit_in_set_implies_coprime (gamma_membership_divisibility_set lv hg ((fr T m V p h_mu_property A).1 l.op l.le etale_and_subring g a x ⟨one_point_to_k.smul a, one_point_to_k, fun b t => by
    have := Valuation.map_sub_lt _ (i _ (ev_is_algebraic_dense_approximation_module_transfer r b) (ev_maps_into_valuation one_point_to_k.1 t)) ((st T m V p h_mu_property A σ Φ x₀ l etale_and_subring property_embedding_monotone_in_R i frobenius_lift_degree_bound_result co p₀ r₀
      (mv x₀ x₀ u₀ k₀ c₀ fun i => (f _ (by simp) (ev_is_algebraic_dense_approximation_module_transfer r₀ _)).symm) b t).2.2 _ (one_point_to_k.smul a))
    rwa [map_sub (T.ev _), m1 b (m.mem_B_iff_mem_Galois_and_integral.1 t).1, sub_sub_sub_cancel_left] at this⟩))
  have h_derivation_result : Q ^ j ∣ 3 * (3 * Q ^ j) := (Dvd.intro_left _ rfl).mul_left 3
  exact (divisor_index_coprime_equiv (galois_equivariant_pair_implies_approx_sequence k) h_nonneg_product_2.1 h_derivation_result).2 (right_factor_coprime (approx_cong_of_dvd (Dvd.intro_left _ rfl) this) (approx_cong_of_dvd h_derivation_result (relation_M_transitive (relation_M_symmetric (e _ h_nonneg_product_2.1)) (relation_M_transitive c' c₀))))

theorem opaque_proposition_assertion_3 : hypothesis_chain_c_four_to_conclusion := by
  classical
  intro property_N monomial_to_poly sp D C
  obtain ⟨q, q0, sp⟩ := sp D C
  have ev_negation_identity := Nat.mul_pos three_pos q0
  refine ⟨3 * q, ev_negation_identity, predicate_implication_power_series_valuation_galois sp fun p V hp _ sp h s y un => by_contra fun upper_triangular_forces_zero_column => ?_⟩
  obtain ⟨k, _, hk⟩ := pair_action_identity (insert (C.ζ 3) s)
  obtain ⟨π, conditional_select, p0, p1, hπ⟩ := equiv_extension_preserves_injectivity hp V h k
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  have al : ∀ y a, polynomial_data_structure C y → valuation_structure_valuation_growth_bounds_2 (p := p) ⟨V, h⟩ C y a → IsAlgebraic ℚ a := fun y a u ⟨i, _, _, A, _, e⟩ =>
    mem_algebraicClosure_iff.1 (e ▸ prod_mem fun j _ => mem_algebraicClosure_iff.2 (u.2 j i))
  have key : ∀ n y a, submodule_extension_structure V C (3 * q) (insert (C.ζ 3) s) y → ¬ has_good_index (p := p) ⟨V, h⟩ C y → valuation_structure_valuation_growth_bounds_2 (p := p) ⟨V, h⟩ C y a →
      V.valuation a ≤ V.valuation π ^ 2 ^ n := fun n => by
    induction n with
    | zero =>
      intro y a u upper_triangular_forces_zero_column dp
      have a1 := al y a u.1 dp
      obtain ⟨i, n, w, A, hA, rfl⟩ := dp
      have lt := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (prod_mem fun j (_ : j ∈ A) => w j)) fun e => upper_triangular_forces_zero_column ⟨i, u.1.1, n, w, A, hA,
        (Finset.prod_eq_one_iff_of_le_one fun j _ => (V.valuation_le_one_iff _).2 (w j)).1 ((map_prod _ _ _).symm.trans e)⟩
      by_contra! c
      obtain ⟨σ, f, j, ne⟩ := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.div_p_in_V k (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.unit_norm_lift matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main) V hp.ne_zero h a1 fun b m e => by
        obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
        rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
        rw [← e, e', ← zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ z p1] at c
        simp at c; omega
      obtain ⟨w, m, -⟩ := u.2 σ j ((hk σ).1 f)
      exact ne ((map_prod σ _ _).trans (Finset.prod_congr rfl fun l _ => theta_ratio_preserved_under_sigma three_pos dvd_rfl ((hk σ).1 f _
        (Finset.mem_insert_self _ _) (C.base 3 three_pos dvd_rfl).2) m (C.wf _ _ _ _ m).2.2.1 l i))
    | succ n ih =>
      intro y a u upper_triangular_forces_zero_column dp
      obtain ⟨α, b, k, fourier_transform_sum_b_identity, le, make_tuple⟩ := sp h y u.1.1 a dp
      have d : 3 * q ^ 2 ∣ (3 * q) ^ 2 := ⟨3, by ring⟩
      rw [pow_succ, pow_mul]
      exact le.trans (pow_le_pow_left₀ zero_le (ih _ b (transfer_property_under_alpha property_N monomial_to_poly k ev_negation_identity (Finset.mem_insert_self _ _) u fun σ w _ m c =>
        (divisor_index_coprime_equiv (galois_equivariant_pair_implies_approx_sequence m) (pow_pos ev_negation_identity 2) d).2 (approx_cong_of_dvd d (c 2))) (mt make_tuple upper_triangular_forces_zero_column) fourier_transform_sum_b_identity) 2)
  obtain ⟨j, n, w⟩ := exists_index_with_bounded_ratios V.valuation.toMonoidWithZeroHom ((C.base 3 three_pos dvd_rfl).1.model.ne y un.1.1)
  obtain ⟨A, hA, ne⟩ := (C.base 3 three_pos dvd_rfl).1.model.Z_F_family y un.1.1
  have dp : valuation_structure_valuation_growth_bounds_2 (p := p) ⟨V, h⟩ C y _ := ⟨j, n, fun l => (V.valuation_le_one_iff _).1 (w l), A, hA, rfl⟩
  obtain ⟨e, l⟩ := valuation_power_decay hp V h (al _ _ un.1 dp) (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic k conditional_select) (Finset.prod_ne_zero_iff.2 fun i t =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 ne i t) n) p1
  exact l.not_ge ((key e y _ (property_monotone_finset (Finset.subset_insert _ _) un) upper_triangular_forces_zero_column dp).trans
    (pow_le_pow_of_le_one zero_le p1.le Nat.lt_two_pow_self.le))

end almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
