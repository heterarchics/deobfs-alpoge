import Proofs.valuation_subring_lifting
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open IsLocalRing PowerSeries
variable {Λ : lie_algebra_basis_structure l}

theorem hypothesis_structure_nonzero_weights.product_of_special_elements_is_invertible (γ : hypothesis_structure_nonzero_weights H R) {t u : sq_matrix n R} (ht : t ∈ T H ⊤) (hu : u ∈ p_adic_field_data H Λ ⊤ 1) :
    t * u ∈ transcendence_flatness_framework H R (differential_matrix_data (l := l) 1) ∧ ∃ b ∈ transcendence_flatness_framework H R (differential_matrix_data (l := l) 1), t * u * b = 1 :=
  let ⟨_, a, b, _⟩ := T_has_inverses ht; let ⟨_, c, d, _⟩ := γ.U_has_inverses hu
  ⟨mul_mem (torus_le_unipotent_submonoid _ ht) (γ.unipotent_le_weight_submonoid (fun _ _ e => e.2.le) hu), _, mul_mem (γ.unipotent_le_weight_submonoid (fun _ _ e => e.2.le) c) (torus_le_unipotent_submonoid _ a), differential_order.product_of_inverses b d⟩
theorem factorial_power_bound_inductive_growth_and_conjugacy_bounds {A B : Type} [CommRing A] [CommRing B] (φ : R →+* A) (ψ : A →+* B) (g : sq_matrix n R) :
    ψ.mapMatrix (φ.mapMatrix g) = (ψ.comp φ).mapMatrix g := rfl
variable (H Λ R) in
def conjugacy_and_deformation_property : Prop := (∀ t₀ ∈ T H (⊤ : Subring R⟦X⟧), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring R⟦X⟧), comparison_condition (.span {X}) g t₀ → ∃ k ∈ G H Λ (⊤ : Subring R⟦X⟧), ∃ t ∈ T H (⊤ : Subring R⟦X⟧),
      comparison_condition (.span {X}) k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : vec_2 _ R⟦X⟧, cartan_involution_structure H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L R⟦X⟧ y₀ i i)) → (∀ i, (y - y₀) i ∈ Ideal.span {(X : R⟦X⟧)}) →
    ∃ k ∈ H.K (⊤ : Subring R⟦X⟧), comparison_condition (.span {X}) k 1 ∧ cartan_involution_structure H (k *ᵥ y)
theorem exists_uniform_bound_for_structural_properties (reg : ring_closure_property) (σ : Std H) : ∃ c, 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    unit_separated_ring H k ∧ graded_hopf_algebra_structure H k ∧ ∀ Λ, conjugacy_and_deformation_property H k Λ :=
  let ⟨c, a, b⟩ := σ.parameterized_level_map; let ⟨d, _, e⟩ := reg n l H σ
  ⟨c + d, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (differential_order.factorial_unit_implies (differential_order.factorial_le_tower_exp (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
variable {k : Type} [Field k] (γ : unit_separated_ring H k) (δ : graded_hopf_algebra_structure H k)
include γ δ
theorem unit_separated_ring.conjugating_element_in_subgroup {t t' h : sq_matrix n k} (ht : t ∈ T H ⊤) (ht' : t' ∈ T H ⊤) (hh : h ∈ G H Λ ⊤) (e : h * t = t' * h) :
    ∃ s ∈ cross_ratio_def H k Λ, s * t = t' * s := by
  obtain ⟨u, u1, s, s1, v, v1, rfl⟩ := γ.bruhat_decomposition_gauss (differential_order.all_ones_satisfies_weight_condition γ.constant_direction_field) (differential_order.all_ones_satisfies_weight_condition γ.constant_direction_field) hh
  obtain ⟨y, one_le_y_x, y2⟩ := differential_order.T_conjugates_U ht' u1
  obtain ⟨u', double_submodule_via_product, -, triple_product_of_t_minus_one_is_zero⟩ := γ.U_has_inverses u1
  obtain ⟨v', v2, v3, -⟩ := γ.U_has_inverses v1
  obtain ⟨r, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := T_has_inverses ht
  obtain ⟨z, integer_matrix_one, total_scale⟩ := differential_order.T_conjugates_U r1 v1
  obtain ⟨a, w, b, -⟩ := mul_mem (torus_le_submonoid ht') s1
  obtain ⟨a', w', b', -⟩ := mul_mem s1 (torus_le_submonoid ht)
  refine ⟨s, s1, (δ.joint_condition_transfer (γ.group_G_le_weight_submonoid a).1 (by simpa only [map_zero] using b.eval_shift_hom 0) a' b' (mul_mem double_submodule_via_product one_le_y_x) (mul_mem integer_matrix_one v2) ?_).symm⟩
  rw [mul_assoc u', ← mul_assoc y, ← y2, ← mul_one (t' * u * s), ← v3, ← mul_assoc _ v, mul_assoc t', mul_assoc t', ← e, ← mul_one z, ← minimum_exponential_sum_implies_zero_derivative,
    ← mul_assoc z, ← total_scale]
  simp only [mul_assoc, ← mul_assoc u', ← mul_assoc t r, triple_product_of_t_minus_one_is_zero, r2, one_mul]
variable [IsAlgClosed k] (t_is_divisible_by_p : conjugacy_and_deformation_property H k Λ)
include t_is_divisible_by_p
theorem unit_separated_ring.group_action_reach_target (y : vec_2 n k) : ∃ g ∈ G H ⊤ (⊤ : Subring k), g *ᵥ y ∈ vanishing_submodule_algebraic_group_decomposition H k (differential_matrix_data (l := l) 1) := by
  obtain ⟨h, d, hd, h0, d1, -⟩ := γ.at_4
  obtain ⟨F, _, ι, O, B, j, c, s, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, -⟩ := iterate_mem_iff_path k
  have ad_H_is_diagonalizable : ∀ a, (c a).1 = C a := RingHom.congr_fun p2
  obtain ⟨a, a1, -, a2⟩ := t_is_divisible_by_p.2 (C ∘ h) (B.subtype ∘ fun i => c (h i) + s * c (y i - h i)) (map_preserves_algebraic_group_decomposition_2 (C : k →+* k⟦X⟧) h0)
    (fun i f => by simpa [← map_ad_map, hd] using (d1 i f).map (C : k →+* k⟦X⟧)) fun i => Ideal.mem_span_singleton.2 ⟨C (y i - h i), by simp [two_pow_le_ack_three, ad_H_is_diagonalizable]⟩
  have t2 := (γ.map (C : k →+* k⟦X⟧)).two
  obtain ⟨u, u1, t, t1, b, bound_iterated, k_leq_R_bound⟩ := matrix_factorization_in_valuation (δ.map (j.comp c)) (map_matrix_preserves_group ι t2 ((K_equals_G_when_two_is_unit t2).le a1))
  have q := map_preserves_algebraic_group_decomposition_2 (residue O) (reflect_injective_algebraic_group_decomposition_2 O.subtype O.subtype_injective (y := b *ᵥ (j ∘ fun i => c (h i) + s * c (y i - h i))) (S := differential_matrix_data (l := l) 1) (by
    rw [← map_matrix_mul_vec_commute, k_leq_R_bound, ← mulVec_mulVec, ← Function.comp_assoc, ← RingHom.coe_comp, p1, RingHom.coe_comp, Function.comp_assoc, map_matrix_mul_vec_commute]
    exact mulVec_composite_vanishing (((δ.map (j.comp c)).map O.subtype).product_of_special_elements_is_invertible t1 u1).1.2 (map_preserves_algebraic_group_decomposition_2 (S := {0}) _ a2) (by rintro v a _ rfl; rwa [add_zero])))
  rw [← map_matrix_mul_vec_commute, show residue O ∘ j ∘ _ = (residue O).comp (j.comp c) ∘ y from funext fun i => by simp [pow_four_le_two_pow]] at q
  obtain ⟨A, c', χ, e1, e2, -, g, g1, g2⟩ := spec ((residue O).comp (j.comp c)) γ.two (map_matrix_preserves_group (residue O) (δ.map (j.comp c)).two bound_iterated) 0
  rw [g2, ← e1, RingHom.coe_comp, Function.comp_assoc, map_matrix_mul_vec_commute] at q
  have := map_preserves_algebraic_group_decomposition_2 χ (reflect_injective_algebraic_group_decomposition_2 _ A.subtype_injective q)
  rw [← map_matrix_mul_vec_commute, ← Function.comp_assoc, ← RingHom.coe_comp, e2] at this
  exact ⟨_, map_matrix_preserves_group χ (γ.map c').two g1, this⟩
theorem unit_separated_ring.element_satisfies_eventual_bound {g : sq_matrix n k} (hg : g ∈ G H Λ ⊤) : ∃ h ∈ G H Λ (⊤ : Subring k), eventual_bound_exists H h g := by
  classical
  obtain ⟨M, hM⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ 1).natAbs
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert 0 (Polynomial.nthRootsFinset M.factorial (1 : k)))
  rw [Finset.mem_insert, not_or, Polynomial.mem_nthRootsFinset M.factorial_pos] at hz
  obtain ⟨t₀, integer_matrix_one, total_scale⟩ : ∃ t₀ ∈ T H (⊤ : Subring k), ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1) :=
    ⟨_, differential_order.mem_T 1 (Units.mk0 z hz.1), fun i a b => (sub_ne_zero.2 fun e => hz.2 (by
      obtain ⟨f, hf⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (differential_order.all_ones_satisfies_weight_condition γ.constant_direction_field i a b)) (hM i)))
      rw [← _root_.zpow_natCast, hf, _root_.zpow_mul, show z ^ (H.wt i ⬝ᵥ 1) = 1 by simpa [graded_structure.nat_poly_bound_growth_bound_predicates] using e, _root_.one_zpow])).isUnit⟩
  obtain ⟨t', power_p_minus_one_in_closure, -, four_vector_interleave⟩ := T_has_inverses integer_matrix_one
  obtain ⟨F, _, ι, O, B, j, c, s, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := iterate_mem_iff_path k
  have δ' := δ.map (j.comp c)
  obtain ⟨p, a1, a2, a3⟩ := local_ring_matrix_factorization c (constantCoeff.comp B.subtype) ((residue O).comp j) (s := s) (by simp [two_pow_le_ack_three]) pow_four_le_two_pow ad_H_is_diagonalizable γ.two (mul_mem hg (torus_in_group_G power_p_minus_one_in_closure))
  obtain ⟨a, a_le_t_minus_invR_times_J_with_Q, t, ackermann_bound_by_A, -, iterate_ack_four_le_ack_six⟩ := t_is_divisible_by_p.1 _ (map_matrix_preserves_torus (C : k →+* k⟦X⟧) integer_matrix_one) (fun i a b => by simpa using (total_scale i a b).map (C : k →+* k⟦X⟧)) _
    (map_matrix_preserves_group B.subtype (γ.map c).two (mul_mem a1 (torus_in_group_G (map_matrix_preserves_torus c integer_matrix_one)))) fun a b => Ideal.mem_span_singleton.2 (X_dvd_iff.2
      (congrFun₂ (show (constantCoeff : k⟦X⟧ →+* k).mapMatrix (B.subtype.mapMatrix (p * c.mapMatrix t₀) - (C : k →+* k⟦X⟧).mapMatrix t₀) = 0 by
        rw [map_sub, map_mul, map_mul, factorial_power_bound_inductive_growth_and_conjugacy_bounds _ _ p, a2, one_mul, factorial_power_bound_inductive_growth_and_conjugacy_bounds c, p2, sub_self]) a b))
  obtain ⟨a', -, a7, -⟩ := (γ.map (C : k →+* k⟦X⟧)).G_has_inverses a_le_t_minus_invR_times_J_with_Q
  obtain ⟨u, u1, r, r1, b, bound_iterated, k_leq_R_bound⟩ := matrix_factorization_in_valuation δ' (map_matrix_preserves_group ι (γ.map (C : k →+* k⟦X⟧)).two a_le_t_minus_invR_times_J_with_Q)
  obtain ⟨f1, f, f2, l_fixes_vector_c⟩ := (δ'.map O.subtype).product_of_special_elements_is_invertible r1 u1
  have q := (eventual_bound_exists.preimage_2 O.subtype (g := j.mapMatrix (p * c.mapMatrix t₀)) O.subtype_injective (δ'.G_has_inverses bound_iterated).choose_spec.2.1
    ⟨_, k_leq_R_bound ▸ differential_order.product_of_inverses l_fixes_vector_c (by rw [← map_mul, a7, map_one]), by
      rw [k_leq_R_bound, factorial_power_bound_inductive_growth_and_conjugacy_bounds j, p1, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds _ ι, mul_assoc (r * u), mul_assoc (r * u), ← mul_assoc _ _ f, ← map_mul, ← map_mul, iterate_ack_four_le_ack_six, mul_assoc t, a7, mul_one]
      exact (mul_mem f1 (mul_mem (torus_le_unipotent_submonoid _ (map_matrix_preserves_torus _ ackermann_bound_by_A)) f2)).2⟩).map (residue O)
  rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds j, map_mul, a3, factorial_power_bound_inductive_growth_and_conjugacy_bounds c, ← map_mul, mul_assoc, four_vector_interleave, mul_one] at q
  obtain ⟨A, c', χ, e1, e2, -, h, h1, h2⟩ := spec (((residue O).comp j).comp c) γ.two (map_matrix_preserves_group (residue O) δ'.two bound_iterated) 0
  rw [h2, ← e1, ← factorial_power_bound_inductive_growth_and_conjugacy_bounds c'] at q
  have := (q.preimage_2 _ A.subtype_injective ((γ.map c').G_has_inverses h1).choose_spec.2.1).map χ
  rw [factorial_power_bound_inductive_growth_and_conjugacy_bounds c', e2] at this
  exact ⟨_, map_matrix_preserves_group χ (γ.map c').two h1, this⟩
theorem unit_separated_ring.decomposition_with_commuting_factors {g : sq_matrix n k} (hg : g ∈ G H Λ ⊤) :
    ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H ⊤, ∃ u ∈ p_adic_field_data H Λ ⊤ 1, h * g = t * u * h ∧ t * u = u * t := by
  obtain ⟨h, h1, _, h2, h3⟩ := γ.element_satisfies_eventual_bound δ t_is_divisible_by_p hg
  obtain ⟨h', h4, h5, reduction_coordinate_height_dichotomy⟩ := γ.G_has_inverses h1
  obtain rfl := right_inv_eq_right_inv h5 h2
  obtain ⟨t, t1, u, u1, e⟩ := γ.opaque_theorem_with_five_hypotheses δ (mul_mem (mul_mem h1 hg) h4) h3
  obtain ⟨v, v1, u', double_submodule_via_product, f, c⟩ := γ.commuting_element_in_normalizer_exists t1 u1
  exact ⟨_, mul_mem (mem_G_of_mem_G_prime v1) h1, t, t1, u', double_submodule_via_product, by rw [← mul_assoc _ v h, ← f, ← e]; simp only [mul_assoc, reduction_coordinate_height_dichotomy, mul_one], c⟩
theorem unit_separated_ring.semisimple_ad_reach_zero {y : vec_2 n k} (hy : Module.End.IsSemisimple (toLin' (ad H.L k y))) : ∃ g ∈ G H ⊤ (⊤ : Subring k), g *ᵥ y ∈ vanishing_submodule_algebraic_group_decomposition H k {0} := by
  obtain ⟨g, g1, g2⟩ := γ.group_action_reach_target δ t_is_divisible_by_p y
  obtain ⟨p, p1, p2⟩ := decompose_weighted_element (differential_order.all_ones_satisfies_weight_condition γ.constant_direction_field) g2
  obtain ⟨d, hd, d0⟩ : ∃ d, ad H.L k p = diagonal d ∧ ∀ a, H.wt a = 0 → d a = 0 :=
    let ⟨t, ht⟩ := γ.constant_direction_field.admissible_decomposition p1; ⟨_, ht, fun a e => by simp [e, dotProduct]⟩
  obtain ⟨u, u1, z, integer_matrix_one, total_scale, e⟩ := γ.diagonal_conjugation_decomposition (Λ := ⊤) (ρ := 1) hd p1 fun a f => p2 a fun b => f ⟨trivial, b⟩
  have s1 := mul_mem (mem_G_of_mem_G_prime u1) g1
  rw [mulVec_mulVec] at e
  generalize u * g = s at s1 e
  obtain ⟨s', -, s2, cancellation_mod_three⟩ := γ.G_has_inverses s1
  have m := (γ.group_G_le_weight_submonoid s1).1
  obtain ⟨h, d', hd', h0, d1, -⟩ := γ.at_4
  have kappa_injective : ∀ {v}, (∀ a, d a ≠ 0 → v a = 0) → ad H.L k p *ᵥ v = 0 := fun a => funext fun b => by
    rw [hd, mulVec_diagonal]; exact mul_eq_zero.2 ((em _).imp_right (a b))
  have cm := ad_antisymmetry_lie_algebra_adjoint_properties (L := H.L) p z
  rw [kappa_injective fun a b => total_scale a b.isUnit, ad_zero_simultaneous_diagonalization_lie, eq_comm, sub_eq_zero] at cm
  have : ∀ i : ℕ, ad H.L k p *ᵥ ad H.L k z ^ i *ᵥ h = 0 ∧ s *ᵥ ad H.L k y ^ i *ᵥ s' *ᵥ h = ad H.L k z ^ i *ᵥ h := fun i => by
    induction i with
    | zero => exact ⟨by rw [pow_zero, one_mulVec]; exact kappa_injective fun a b => h0 a (mt (d0 a) b), by simp [s2]⟩
    | succ i ih =>
      simp only [pow_succ', ← mulVec_mulVec]
      exact ⟨by rw [mulVec_mulVec, cm, ← mulVec_mulVec, ih.1, mulVec_zero], by rw [m.commutator_x, e, ih.2, ad_additive_adjoint_structure_constants, add_mulVec, ih.1, zero_add]⟩
  obtain ⟨i, hi⟩ := element_in_set_is_nilpotent (ρ := 1) (ad_vanishing_in_weight_support fun a b => integer_matrix_one a fun c => b c.2)
  have q := Module.End.mem_eigenspace_iff.1 ((hy.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace 0).le
    ((Module.End.mem_maxGenEigenspace _ 0 (s' *ᵥ h)).2 ⟨i, by
      rw [zero_smul, sub_zero, ← toLin'_pow, toLin'_apply, ← one_mulVec (_ *ᵥ _), ← cancellation_mod_three, ← mulVec_mulVec, (this i).2, hi, zero_mulVec, mulVec_zero]⟩))
  have q' := (this 1).2
  rw [pow_one, pow_one, ← toLin'_apply (ad H.L k y), q, zero_smul, mulVec_zero, ad_antisymmetric_simultaneous_diagonalization_lie, hd', zero_eq_neg] at q'
  exact ⟨s, s1, e ▸ add_mem p1 fun a b => (d1 a b).mul_right_eq_zero.1 ((mulVec_diagonal _ _ a).symm.trans (congrFun q' a))⟩
omit γ δ t_is_divisible_by_p
theorem separable_poly_implies_diagonalizable (reg : ring_closure_property) : separable_element := fun n l H σ => by
  obtain ⟨c, c0, hc⟩ := exists_uniform_bound_for_structural_properties reg σ
  refine ⟨c, c0, fun Λ k _ _ ok => ?_⟩
  obtain ⟨γ, δ, t_is_divisible_by_p⟩ := hc c le_rfl k ok.unit'
  exact ⟨fun g => γ.decomposition_with_commuting_factors δ (t_is_divisible_by_p Λ), fun y h => K_equals_G_when_two_is_unit γ.two ▸ γ.semisimple_ad_reach_zero δ (t_is_divisible_by_p Λ) h,
    fun t a t' b h c e => (γ.conjugating_element_in_subgroup δ a b c e).imp fun s f => ⟨γ.element_of_group_in_normalizer f.1, f.2⟩⟩

end almost_complex_lattice_automorphic.algebraic_group_decomposition
