import Proofs.derivation_teichmuller
import Proofs.matrix_congruence_admissible
import Proofs.p_adic_valuation_charts
import Proofs.adic_approximation_units

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open frobenius_lift_framework (map_int_to_rat)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p d : ℕ} {α β : sq_matrix D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' : vec_2 D.n ℝ} {u : ℕ → sq_matrix D.n ℤ}

theorem core_morphism_map (property_N : algebraic_group_decomposition.structural_axioms) : jacobson_radical_condition := fun _ _ H s => (rho_commutes_with_smul property_N s).elim fun c g => ⟨c + 1, c.succ_pos, fun _ R k k' _ _ _ _ x x' a u h => by
  replace u : IsUnit (c.factorial : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial c.le_succ)) u
  have key : ∀ (k : Type) [Field k] (x : R →+* k), a.map x ∈ algebraic_group_decomposition.G H ⊤ ⊤ ↔ a.map (algebraMap R (FractionRing R)) ∈ algebraic_group_decomposition.G H ⊤ ⊤ :=
    fun k _ x => by
      have := RingHom.ker_isPrime x
      let L := Localization.AtPrime (RingHom.ker x)
      have u' : IsUnit (c.factorial : L) := map_natCast (algebraMap R L) _ ▸ u.map _
      have t : ∀ (k : Type) [Field k] (z : R →+* k), (∀ s : (RingHom.ker x).primeCompl, IsUnit (z s)) →
          (a.map z ∈ algebraic_group_decomposition.G H ⊤ ⊤ ↔ a.map (algebraMap R L) ∈ algebraic_group_decomposition.G H ⊤ ⊤) := fun k _ z i => by
        rw [← IsLocalization.lift_comp (S := L) i]
        exact ⟨g.desc (IsLocalization.lift i) u' (map_weight_support_and_adic_conditions_3 (Λ := ⊤) ⟨h, fun _ _ _ => trivial⟩ (algebraMap R L)),
          algebraic_group_decomposition.map_matrix_preserves_group (IsLocalization.lift i) (g.two u')⟩
      exact (t k x fun s => Ne.isUnit s.2).trans (t _ _ fun s => Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2
        (ne_zero_of_map (f := x) s.2))).symm
  exact fun m => (key k' x').2 ((key k x).1 m)⟩
theorem lift_equiv (ideal_map_preservation : algebraic_group_decomposition.is_bounded_matrix) (matrix_block_embedding : combined_implications) (trace_norm_lt_one_implies_x_small : finite_class_number_property) : interpolation_property := fun D s _ H p _ _ _ _ e σ hp h3 h q ⟨f1, f2, _⟩ => by
  have := Fact.mk hp
  obtain ⟨S, s1, -⟩ := B.finite_selection_bound (L.M_nonsingular D.mem) (e ▸ σ.transpose_relation) f1 f2
  exact (B.intertwining_unipotent_via_split_surjection s1 f2 (B.mem_submonoid_iff_complex_unit.1 (B.set_implies_mem_2 h3 ideal_map_preservation matrix_block_embedding (power_construction_in_modular_set h q)))).imp fun _ v => ⟨B.u_bounded_between_zero_and_c trace_norm_lt_one_implies_x_small σ (e ▸ v.1), v.2⟩
theorem eigenvalue_fixed_point_criterion (h : ∀ A, (∀ y ∈ D.X, transfer_structure_congruence.spectral_sl2_analytic D y (cast_vec_int_to_rat A)) → α *ᵥ cast_vec_int_to_rat A = cast_vec_int_to_rat A) : type_one_condition D α := fun a t => by
  obtain ⟨b, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) a
  choose A e using e
  have e' : cast_vec_int_to_rat A = (b.1 : ℚ) • a := funext fun i => (e i).trans (zsmul_eq_mul _ _)
  have := h A fun y m => by
    rw [transfer_structure_congruence.spectral_sl2_analytic, e', show int_to_rat_coe ((b.1 : ℚ) • a) = (b.1 : ℝ) • int_to_rat_coe a from funext fun i => by simp [int_to_rat_coe], mulVec_smul, t y m, smul_zero]
  rw [e', mulVec_smul] at this
  exact smul_right_injective _ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero b.2)) this
theorem refl_conjugation_membership {γ : gl_int D.n} (g : γ ∈ D.tag_of 3) (h : y ∈ D.X) : C.is_Galois_equivariant_pair (.refl ℂ) y (multiplicative_action_instance γ y) fun _ => γ.1 :=
  (C.one y h _ _).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩
theorem vanishing_implies_first_zero : uniqueness_of_fixed_element := fun D C => have X := mem_connectedComponentIn D.mem
  ⟨fun γ g => eigenvalue_fixed_point_criterion fun A t => funext fun i => ((Int.castRingHom ℚ).map_mulVec _ A i).symm.trans (congrArg Int.cast (sub_eq_zero.1
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (((C.wf _ _ _ _ (refl_conjugation_membership g X)).2.2.2.2 _ (Nat.succ_pos _) A).2 t i) (Nat.lt_succ_self _)))),
  fun s y E d d' α β f h h' t t' q => mulVec_injective (funext fun x => by
    by_contra n
    rw [← sub_eq_zero] at n
    set w := α *ᵥ x - β *ᵥ x with hw
    have m : ∀ α : sq_matrix D.n ℚ, Rat.castHom ℂ ∘ (α *ᵥ x) = le_pow_base_bound α *ᵥ (Rat.castHom ℂ ∘ x) := fun α => (phi_mul_vec_compat _ α x).symm
    have z : ∀ y ∈ D.X, transfer_structure_congruence.spectral_sl2_analytic D y w := fun y c => funext fun i => Complex.ofReal_injective (by
      have := congrFun ((f.2.2.1 (Rat.castHom ℂ ∘ (α *ᵥ x) - Rat.castHom ℂ ∘ (β *ᵥ x))).1 (by
        rw [m, m, mulVec_sub, mulVec_mulVec, mulVec_mulVec, show E * le_pow_base_bound α = E * le_pow_base_bound β from q, sub_self]) y c) i
      simpa [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad, mulVec, dotProduct, Matrix.sum_apply, unit_conjugate, int_to_rat_coe, w] using this)
    have k : ∀ {d α}, multiplier_structure D D d α → type_one_condition D α → (α *ᵥ x) ⬝ᵥ transpose_relation D.L ℚ *ᵥ w = x ⬝ᵥ transpose_relation D.L ℚ *ᵥ w := fun {_ α} h t => by
      conv_lhs => rw [← t w z, ← vecMul_transpose α x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, L.parabolic_automorphism_structure.transpose_relation h.2.1.1 (right_inv_2 h)]
    have o : w ⬝ᵥ transpose_relation D.L ℚ *ᵥ w = 0 := (sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((k h t).trans (k h' t').symm))
    have := D.mem.2.dotProduct_mulVec_pos (x := int_to_rat_coe w) fun c => n (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))
    rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z _ X, mulVec_zero, smul_zero, add_zero, one_mulVec,
      dotProduct_neg, neg_pos] at this
    exact this.ne (by simpa [mulVec, dotProduct, transpose_relation, int_to_rat_coe] using congrArg (Rat.cast : ℚ → ℝ) o))⟩
theorem derivation_closure_under_level_three_multiplication : derivation_closure_property_teichmuller_lifting_and_ramification := fun D C p v α y X γ g h σ y' u f m M j c => by
  have x : ∀ γ ∈ D.tag_of 3, ∀ y ∈ D.X, multiplicative_action_instance γ y ∈ D.X := fun γ g y X => hom_group_action_equiv γ y ▸ (unit_for g).2.1.2 y X
  obtain ⟨γ₁, g₁, a, ⟨k, A, b⟩, o⟩ := h σ y' _ f (C.mul _ _ _ _ _ _ _ (refl_conjugation_membership (inv_mem g) (x γ g y X)) ((action_inv_right γ y).symm ▸ m)) M j c
  have e : ∀ U, map_int_to_rat γ₁.1 * (α * map_int_to_rat γ.1) - map_int_to_rat U = (map_int_to_rat γ₁.1 * α - map_int_to_rat (U * γ⁻¹.1)) * map_int_to_rat γ.1 := fun U => by
    rw [sub_mul, ← mul_integral_extension_automorphism_2, Units.inv_mul_cancel_right, mul_assoc]
  refine ⟨γ₁, g₁, ((hom_composition_action α _ y).trans (congrArg _ (hom_group_action_equiv γ y))).symm ▸ a, ⟨k, A * γ.1, (congrArg _ (e _)).trans ?_⟩, fun z i t => ?_⟩
  · exact (smul_mul_assoc _ _ _).symm.trans ((congrArg (· * _) b).trans ((smul_mul_assoc _ _ _).trans (congrArg _ (mul_integral_extension_automorphism_2 _ _).symm)))
  · rw [show matrix_degree_bounded.map_int_to_rat γ₁.1 * (α * matrix_degree_bounded.map_int_to_rat γ.1) - matrix_degree_bounded.map_int_to_rat (u _) = _ from e _, mul_integral_extension_automorphism_4, ← mulVec_mulVec]
    refine o _ (fun i' => show ∑ l, le_pow_base_bound (map_int_to_rat γ.1) i' l * z l ∈ v.V from sum_mem fun l _ => mul_mem (by simp [map_int_to_rat]) (i l)) fun y X => ?_
    have := congrArg (· *ᵥ z) (B.ad_intertwining_map (Rat.castHom ℂ) (unit_for g).2.1.1 (unit_conjugate (multiplicative_action_instance γ⁻¹ y)))
    simp only [← mulVec_mulVec, show ad D.L ℂ _ *ᵥ z = 0 from t _ (x _ (inv_mem g) y X), mulVec_zero] at this
    rw [← action_inv_right γ⁻¹ y, inv_inv, data_bundle_almost_complex_lattice_automorphic.embed_right_real]
    refine (congrArg (ad D.L ℂ · *ᵥ _) (funext fun i => ?_)).trans this.symm
    simp [unit_conjugate, multiplicative_action_instance, int_vec_to_rat, mulVec, dotProduct]
variable [Fact p.Prime] (h3 : 3 < p)
include h3
omit h3 in
theorem eigenvalue_existence_teichmuller_lifting_and_ramification (m : C.is_Galois_equivariant_pair σ y y' u) : ∃ a : sq_matrix D.n (contraction_like_map p), structure_good_function u a :=
  ultralimit hasDerivAt_product_scaled (fun M => semiconj_map p (map_int_to_rat (u M))) fun M M' c _ d => congruent_implies_prime_congruence ((C.wf _ _ _ _ m).2.2.2.1 M M' c d)
theorem coprime_divisibility_result (m : C.is_Galois_equivariant_pair σ y y' u) (l : structure_good_function u (semiconj_map p β)) : type_one_condition D β := eigenvalue_fixed_point_criterion fun A t => funext fun i =>
  have k : structure_good_function (fun _ => of fun i _ => A i) (semiconj_map p (map_int_to_rat (of fun i _ => A i))) := fun _ _ _ => congruent_mod_N_refl
  congrFun₂ (embedding_rat_injective ((map_preserves_multiplication_p_adic_valuation_galois_2 _ _).trans (injective_idempotent_eigenvalue_bounds h3 (p_adic_seq_mul l k)
    (adic_limit_congruence k fun N n i _ => ((C.wf _ _ _ _ m).2.2.2.2 N n A).2 t i)))) i i
omit h3 in
theorem coprime_scalar_reduction (c : d.Coprime p) (l : structure_good_function u (semiconj_map p β)) (h : ∃ A, map_int_to_rat A = ((d * p * d : ℕ) : ℚ) • β) : ∃ A, map_int_to_rat A = (p : ℚ) • β := by
  obtain ⟨k, A, e⟩ := equiv_from_data one_pos (l 1 one_pos (Nat.coprime_one_left p))
  obtain ⟨B, b⟩ := h
  obtain ⟨s, t, q⟩ := Nat.isCoprime_iff_coprime.2 ((c.mul_left c).pow_right k)
  refine ⟨s • B + (t * p) • ((p : ℤ) ^ k • u 1 - A), Matrix.ext fun i j => ?_⟩
  have e := congrFun₂ e i j
  have b := congrFun₂ b i j
  have q := congrArg (Int.cast : ℤ → ℚ) q
  simp only [map_int_to_rat, map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul] at e b ⊢
  push_cast at e b q ⊢
  linear_combination s * b + t * p * e + p * β i j * q
omit h3
omit [Fact p.Prime] in
theorem jet_universe_contains_special_set (fn : homomorphism_compatibility) : spectral_data_statement := fun D C p v r m c 𝔱 δ σ u hp h3 s hd f fx mk => by
  have := Fact.mk hp
  have l : structure_good_function u (semiconj_map p δ) := fun M M0 k => by
    obtain ⟨γ, g, a, b, -⟩ := s.gamma_component_divisibility.1 σ c u f mk M 0 k
    rw [fx] at a
    have t := rel_mul_right (fun _ => int_reduction_norm_bounded (u (3 * M))) (embed_det_is_unit (inv_mem (((s.sub_fin_succ M 0 k).1 c c (approximation_from_convergence (approximation_implies_convergence (approximation_symm a)))).2 γ g a).1) hp)
    have t' := rel_mul_left (fun _ => base_element_satisfies_condition γ⁻¹) (equiv_of_eqv hp b)
    rw [← map_preserves_multiplication_p_adic_valuation_galois_2, ← mul_assoc, ← show int_vec_to_rat _ = _ * matrix_degree_bounded.map_int_to_rat _ from character_mul_homomorphism _ γ, inv_mul_cancel, gamma_map_mul_inverse, one_mul] at t'
    rw [one_mul] at t
    exact relation_M_transitive (congruent_implies_prime_congruence ((C.wf _ _ _ _ mk).2.2.2.1 M (3 * M) (by omega) (Dvd.intro_left 3 rfl)))
      (rel_divisor_down (Dvd.intro_left 3 rfl) (relation_M_symmetric (relation_M_transitive t' t)))
  refine ⟨coprime_divisibility_result h3 mk l, fun d α k hk => ?_⟩
  obtain ⟨d0, -, h1, h2, h4, h5⟩ := iff_integral_extension_automorphism.1 hk
  obtain ⟨z, u', m', -⟩ := (C.ex 3 σ three_pos dvd_rfl (s.fix σ (.inl f)).1).1 _ (h1.2 c (C.wf _ _ _ _ mk).1)
  obtain ⟨a, l'⟩ := eigenvalue_existence_teichmuller_lifting_and_ramification (p := p) m'
  obtain ⟨α', g, t, rfl⟩ := fn D D C C σ α c c z u u' h1 mk m'
  obtain ⟨β', g', t', -⟩ := fn D D C C σ α⁻¹ _ _ c u' u h2 m' (show C.is_Galois_equivariant_pair σ (transpose_2 α⁻¹ (transpose_2 α c)) c u by
    rwa [← hom_composition_action, left_inv_2 hk, hom_identity_action])
  have q := cross_relation_scalar h3 t l l'
  have i : β' * α' = 1 := embedding_rat_injective (cancel_mul_left h3 (alpha_construction_in_target_set hd) (by
    rw [map_preserves_multiplication_p_adic_valuation_galois_2, mul_assoc, q, ← mul_assoc, cross_relation_scalar h3 t' l' l, mul_assoc, inv_det_mul_det_eq_one hk, map_preserves_one_p_adic_valuation_galois_2, mul_one, one_mul]))
  obtain rfl := inv_eq_left_inv i
  have hk' := iff_integral_extension_automorphism.2 ⟨d0, mul_eq_one_comm.1 i, g, g', scalar_multiple_transfer t mk h4, scalar_multiple_transfer t' m' h5⟩
  obtain rfl : semiconj_map p (α' * δ * α⁻¹) = a := by rw [map_preserves_multiplication_p_adic_valuation_galois_2, map_preserves_multiplication_p_adic_valuation_galois_2, q, mul_assoc, det_mul_inv_eq_one hk, mul_one]
  have hb := mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 hk' hd) (inv_integral_extension_automorphism hk)
  obtain ⟨-, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ := iff_integral_extension_automorphism.1 hb
  obtain ⟨w, complement_wrt_subalgebra_sup, hw⟩ := C.inv _ _ _ _ m'
  obtain ⟨b, lb⟩ := eigenvalue_existence_teichmuller_lifting_and_ramification (p := p) complement_wrt_subalgebra_sup
  obtain rfl : b = _ := (inv_eq_left_inv (injective_idempotent_eigenvalue_bounds h3 (p_adic_seq_mul lb l') fun M M0 _ => by
    rw [← map_preserves_one_p_adic_valuation_galois_2, ← norm_one_integral_extension_automorphism]; exact congruent_implies_prime_congruence (hw M M0))).symm.trans (det_inv_eq_inv_det hb)
  have e : α' * δ * α⁻¹ * α = α' * δ := by rw [mul_assoc, left_inv_2 hk, mul_one]
  exact ⟨α', _, u', hk', m', t, e, ⟨iff_integral_extension_automorphism.2 ⟨hp.pos, bound_iterated, k_leq_R_bound, card_le_two_pow_T, coprime_scalar_reduction k l' block_matrix_assembly, coprime_scalar_reduction k lb le_two_pow_T⟩, norm_one_integral_extension_automorphism ▸ equiv_from_data three_pos
    (relation_M_transitive (relation_M_symmetric (l' 3 three_pos (abs_le_one_cases h3))) (congruent_implies_prime_congruence (C.wf _ _ _ _ m').2.2.1)), d, α, α', k, hk, hk', e⟩, coprime_divisibility_result h3 m' l'⟩

end almost_complex_lattice_automorphic.teichmuller_lifting_and_ramification
