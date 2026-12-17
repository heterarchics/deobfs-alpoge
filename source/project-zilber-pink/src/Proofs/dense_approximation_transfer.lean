import Proofs.dense_approximation_conditions
import Proofs.graded_algebra_evaluation

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.dense_approximation_module_transfer
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift
open almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q (integer_matrix_iff_scalar_multiple galois_equivariant_pair_implies_approx_sequence constant_positive_in_set set_closed_under_mul_representation_galois_scaled_hom theta_ratio_preserved_under_sigma exists_compatible_pair_with_theta_invariance hom_identity_action)
open almost_complex_lattice_automorphic.LT.A (B b_eq_ad_mul_vec integer_cast_bound_at_level complex_exponential_at_rational int_matrix_mul_compat_complex)
open almost_complex_lattice_automorphic.matrix_degree_bounded.galois_span_eigenvectors (span_le_iff)
open almost_complex_lattice_automorphic.transfer_structure_congruence (algebraic_structure_data_centralizer_adjoin_approximation map_int_to_rat embedding_mul_vec embedding_injective_transfer_structure_congruence exists_common_denominator_for_two_matrices spectral_sl2_analytic transfer_from_class approx_cong_of_dvd relation_M_symmetric relation_M_transitive approx_cong_vec_mul)
open almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 (mul_integral_extension_automorphism_2)
open almost_complex_lattice_automorphic.matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate toroidal_decomposition_data good_submodule_condition growth_param_conditions le_pow_base_bound admissible_moduli has_good_index ramification_controlled_set)
open almost_complex_lattice_automorphic.Top.special_element_embedding (mulvec_injective_cancellation mulvec_injective_trivial_kernel injective_mul_vec_of_ker_eq_bot algebra_map_int_to_real submodule_eq_image_of_mul_vec)

variable {N M p : ℕ} {D D' : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {x : T.X}
theorem algebraic_valuation_fixed_point {ζ : ℂ} (h : IsAlgebraic ℚ ζ) :
    contraction_like_map fun _ v => ζ ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ, v.V.valuation (σ ζ - ζ) < 1 → σ ζ = ζ := by
  obtain ⟨f, f_i_nonzero, e⟩ := id h
  refine dense_intersection (dense_algebraic_membership h) (ab_monotone_implication (ab_bindall fun a : f.rootSet ℂ => dense_algebraic_membership ((IsAlgebraic.sub ⟨f, Polynomial.mem_rootSet.1 a.2⟩ h).inv))
    fun p v _ k σ l => ((cell_lifting_data.T.normed_field_ideal_divisibility v.V).1 l).elim sub_eq_zero.1 fun n => (n (k ⟨σ ζ, Polynomial.mem_rootSet.2 ⟨f_i_nonzero, ?_⟩⟩)).elim)
  exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom ζ f).trans (by rw [e, map_zero])
theorem sub_fin_succ (inverse_determinant_scalar : germ_bijection_existence) (C : D.galois_descent_data_approximation_admissibility) : ∃ (T : structure_equiv_lift) (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (m : T.main_structure_graded_algebra_evaluation_complex), Is o 1 C 3 m :=
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  let ⟨T, o, h⟩ := inverse_determinant_scalar D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ =>
    ⟨Q.inverse_pair_gives_scaled_hom h h (one_mul _) (one_mul _), three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem ev_is_algebraic_dense_approximation_module_transfer {k : filtration_structure_filtration_weight_decomposition} (r : m.rational_point_def k x) (f : T.R) : IsAlgebraic k (T.ev x f) :=
  IsIntegral.isAlgebraic (cell_lifting_data.T.integral_criterion_via_valuation_subrings_valuation_galois_descent fun O h => m.valuation_ring_preserves_integrality_valuation_integral_closure_galois (T.ev x : T.R →+* ℂ) O
    (m.infl_bound_via_A (S := O.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ O))
      (cell_lifting_data.T.integral_element_in_valuation_subring_valuation_galois_descent ((mem_algebraicClosure_iff.1 c.2).tower_top k).isIntegral O h)) fun i => h ⟨_, r i⟩) (m.all_elements_integral f))
theorem unit_scaling_invariant (h : m.triplet_structure V x) : ∃ i, V.valuation (T.ev x (m.z i)) = 1 := by
  classical
  obtain ⟨c, k, u⟩ := h.2
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.degree_eq_e.1.ne (by simpa using m.degree_eq_e.2 _ k))
  have le := fun i => (V.valuation_le_one_iff _).2 (h.1 i)
  simp only [main_structure_graded_algebra_evaluation_complex.monomial_two_var, Finsupp.prod, map_prod, map_pow] at u
  rw [← Finset.mul_prod_erase _ _ r] at u
  exact ⟨i, (pow_eq_one_iff.1 (eq_one_of_one_le_mul_left (pow_le_one' (le i) _)
    (Finset.prod_le_one' fun j _ => pow_le_one' (le j) _) u.ge)).resolve_right (Finsupp.mem_support_iff.1 r)⟩
theorem pr_scalar_invariance (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
section
variable (is : Is o 1 C 3 m) (h : m.triplet_structure V x)
include is h
theorem normalize_unit_evaluation : ∃ x', m.triplet_structure V x' ∧ o.pr x' = o.pr x ∧ ∀ S : Subfield ℂ,
    (∀ i j, C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j ∈ S) → ∀ i, T.ev x' (m.z i) ∈ S := by
  obtain ⟨i, u⟩ := unit_scaling_invariant h
  have n : T.ev x (m.z i) ≠ 0 := fun z => by simp [z] at u
  have u' : V.valuation ((Units.mk0 _ n)⁻¹ : ℂˣ).1 = 1 := by simp [u]
  refine ⟨(Units.mk0 _ n)⁻¹ • x, ⟨fun l => (m.integer_matrix_one l _ x).symm.subst (motive := (· ∈ V))
    (mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u'.le) 1) (h.1 l)), h.2.imp fun c k => ⟨k.1, (congrArg _ (m.degree_valuation_property c _ x)).trans
      (by rw [map_mul, map_pow, u', one_pow, one_mul, k.2])⟩⟩, pr_scalar_invariance _ _, fun S r l => ?_⟩
  obtain ⟨_, ε, deriv_coefficient_vanishing, -⟩ := is.deriv_coefficient_vanishing
  obtain ⟨s, deriv_coefficient_vanishing⟩ := deriv_coefficient_vanishing x
  rw [show T.ev _ (m.z l) = T.ev x (m.z l) / T.ev x (m.z i) from (m.integer_matrix_one l _ x).trans (by simp [div_eq_inv_mul]), deriv_coefficient_vanishing, deriv_coefficient_vanishing,
    mul_div_mul_left _ _ fun z => by simp [deriv_coefficient_vanishing, z] at u, ← Finset.prod_div_distrib, hom_identity_action]
  exact prod_mem fun _ _ => r _ _
theorem exists_beta_commutation (S : Subfield ℂ) (r : ∀ i, T.ev x (m.z i) ∈ S) (i j) : C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j ∈ S := by
  obtain ⟨l, u⟩ := unit_scaling_invariant h
  obtain ⟨_, ε, deriv_coefficient_vanishing, -⟩ := is.deriv_coefficient_vanishing
  obtain ⟨s, deriv_coefficient_vanishing⟩ := deriv_coefficient_vanishing x
  by_cases z : C.θ 3 (o.pr x) j = 0
  · simp [z]
  have := div_mem (r (ε.symm (Fin.cons i fun _ => j))) (r (ε.symm fun _ => j))
  rw [deriv_coefficient_vanishing, deriv_coefficient_vanishing, mul_div_mul_left _ _ fun z => by simp [deriv_coefficient_vanishing, z] at u, hom_identity_action] at this
  simpa [Fin.prod_univ_succ, pow_succ', mul_div_mul_right _ _ (pow_ne_zero _ z)] using this
end

theorem triv (le_H_plus_one_times_pi : F.gram_matrix_determinant) (matrix_entry_bound_conjTranspose : transfer_structure_congruence.pair_zmod_function_space) (pc : transfer_structure_congruence.expressible_by_small_circuit) (sp : transfer_structure_congruence.step_2_commutator_property) {α z} (l : Top.morphism_data_spectral_diophantine_framework D D' α z) : ∃ d, 0 < d ∧
    ∀ (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility) σ y u u' M, C.is_Galois_equivariant_pair σ y y u → C'.is_Galois_equivariant_pair σ (map_to_real_x α *ᵥ y + z) (map_to_real_x α *ᵥ y + z) u' → 0 < M →
      congruent_mod_n (M * d) (u' (M * d)) 1 → congruent_mod_n M (u M) 1 := by
  obtain ⟨⟨U, bounded_integrality_implies_subring, ce, sc_inv_lam_pow_c⟩, -⟩ := sp D
  obtain ⟨g, hg⟩ := (α.mulVecLin ∘ₗ U.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x e =>
    Subtype.ext (Submodule.disjoint_def.1 bounded_integrality_implies_subring.disjoint _ x.2 ((ce _).2 (l.ker _ e))))
  obtain ⟨d, B, -, d0, hB, -⟩ := exists_common_denominator_for_two_matrices (LinearMap.toMatrix' (U.subtype ∘ₗ g)) 0
  have q : ∀ a A, cast_vec_int_to_rat a ∈ U → cast_vec_int_to_rat A = α *ᵥ cast_vec_int_to_rat a → B *ᵥ A = (d : ℤ) • a := fun a A u e => embedding_injective_transfer_structure_congruence (by
    rw [embedding_mul_vec, hB, smul_mulVec, e, map_smul_int, LinearMap.toMatrix'_mulVec]
    exact congrArg _ (congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, u⟩)))
  choose x x1 w w_of_EE_identity e using fun i => Submodule.mem_sup.1 (bounded_integrality_implies_subring.sup_eq_top.ge (Submodule.mem_top (x := cast_vec_int_to_rat (Pi.single i 1))))
  choose n a A n0 a1 a2 using fun i => transfer_structure_congruence.exists_common_denominator_for_two_vectors (x i) (α *ᵥ x i)
  have n1 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => n0 i
  refine ⟨d * ∏ i, n i, mul_pos d0 n1, fun C C' σ y u u' M m m' M0 c => ?_⟩
  have triangular_action_conditions := mul_pos M0 (mul_pos d0 n1)
  refine relation_M_transitive (galois_equivariant_pair_implies_approx_sequence m M _ triangular_action_conditions (Dvd.intro _ rfl)) fun i j => ?_
  have denominator_nonzero_modular_units_actions : cast_vec_int_to_rat (a j) ∈ U := a1 j ▸ U.smul_mem _ (x1 j)
  have A_monotone_in_k_bounded_matrix_rational_approximation : cast_vec_int_to_rat (A j) = α *ᵥ cast_vec_int_to_rat (a j) := by rw [a1, a2, mulVec_smul]
  obtain ⟨b, A', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := special_perm_commutes_with_product le_H_plus_one_times_pi matrix_entry_bound_conjTranspose (pc D D' C C') (v_implies_w_condition l (sc_inv_lam_pow_c y (C.wf _ _ _ _ m).1).1) m m' triangular_action_conditions denominator_nonzero_modular_units_actions A_monotone_in_k_bounded_matrix_rational_approximation
  have matrix_right_inverse := (((C.wf _ _ _ _ m).2.2.2.2 _ triangular_action_conditions ((n j : ℤ) • Pi.single j 1 - a j)).2 ((ce _).1 (by
    rw [show cast_vec_int_to_rat (_ - a j) = cast_vec_int_to_rat _ - cast_vec_int_to_rat (a j) from funext fun _ => Int.cast_sub _ _, map_smul_int, a1, ← e, Int.cast_natCast, ← smul_sub,
      add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (w_of_EE_identity j))) i)
  have matrix_left_inverse : ((M * (d * ∏ i, n i) : ℕ) : ℤ) ∣ (B *ᵥ (A j - A')) i := frechet_deriv_mul B (fun s => by
    simpa using dvd_sub (block_matrix_assembly s) (approx_cong_vec_mul c (A j) s)) i
  rw [mulVec_sub, q _ _ denominator_nonzero_modular_units_actions A_monotone_in_k_bounded_matrix_rational_approximation, q _ _ bound_iterated k_leq_R_bound] at matrix_left_inverse
  have unit_shift_lemma := (Int.natCast_dvd_natCast.2 (mul_dvd_mul_left M (mul_dvd_mul_left d (Finset.dvd_prod_of_mem n (Finset.mem_univ j))))).trans
    (dvd_sub ((dvd_add matrix_right_inverse (card_le_two_pow_T i)).mul_left d) matrix_left_inverse)
  refine Int.dvd_of_mul_dvd_mul_right (a := (d * n j : ℕ)) (Nat.cast_ne_zero.2 (mul_pos d0 (n0 j)).ne') ?_
  convert unit_shift_lemma using 1
  · push_cast; ring
  · simp only [mulVec_sub, mulVec_smul, mulVec_single_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, col_apply,
      one_apply, Pi.single_apply]
    push_cast; ring

theorem formally_unramified_finite_type_criterion : generic_point_implication := by
  classical
  rintro ⟨-, -, -, -, -, -, -, -, -, -, pc, -, -, sp, -⟩ le_H_plus_one_times_pi matrix_entry_bound_conjTranspose inverse_determinant_scalar implies_prop_c_from M_of amf_construction eval_shifted f_preserves_bound lm un S al D D' α z c 𝔱 l b
  obtain ⟨d, d0, trace_sequence⟩ := triv le_H_plus_one_times_pi matrix_entry_bound_conjTranspose pc sp l
  obtain ⟨T, o, m, is⟩ := sub_fin_succ inverse_determinant_scalar (S.C D')
  obtain ⟨T₁, o₁, m₁, h_sub_fin⟩ := sub_fin_succ inverse_determinant_scalar (S.C D)
  obtain ⟨T', m', e, L, can, pl, -⟩ := lm D' _ 3 T o m three_pos dvd_rfl is D _ 3 T₁ o₁ m₁ three_pos dvd_rfl h_sub_fin α z l
  have z0 := ((S.C D).base 3 three_pos dvd_rfl).2
  have integer_matrix_one := ((S.C D').base 3 three_pos dvd_rfl).2
  obtain ⟨N₀, triangular_action_conditions, h⟩ := ab_monotone_implication (R' := fun p v => ∀ M ∈ admissible_moduli D'.n p, ramification_controlled_set v (S.C D) M 0) (dense_intersection (dense_intersection (dense_intersection (algebraic_valuation_fixed_point z0) (algebraic_valuation_fixed_point integer_matrix_one))
    (dense_intersection (f_preserves_bound D' _ 3 T o m three_pos dvd_rfl is).2 (f_preserves_bound D _ 3 T₁ o₁ m₁ three_pos dvd_rfl h_sub_fin).2)) (dense_intersection (dense_intersection
      (dense_intersection (ab_iff_val_membership (implies_prop_c_from T' m' can)) (ab_iff_val_membership (M_of T T' m m' L).1)) (ab_iff_val_membership (amf_construction T' m' (Finset.univ.image₂ (fun a i => L.lam a (m.z i)) .univ))))
        (dense_intersection (un S al D' c 𝔱 b).1 (ab_iff_val_membership (constant_positive_in_set D'.n d0)))))
    fun p v hp ⟨⟨⟨f_i_nonzero, f1⟩, g, g₁⟩, ⟨⟨G', sl⟩, amf_construction⟩, un, ad⟩ M matrix_M_is_positive k σ y u scaling_factor_existence iterated_f_final_property pair_relation_preserves_integrality mk => by
      refine ⟨?_, fun x r _ i => ⟨_, (max_bound_bounded_arithmetic_instances_3_2 v.V).ideal_O_mul_vec_closed (fun i j => ?_) r i, ((congrArg (· * _) (pow_zero _)).trans (one_mul _)).symm⟩⟩
      swap
      · rw [content_sub, of_eq_dense_approximation_module_transfer, one_integral_extension_automorphism]; exact sub_mem (intCast_mem _ _) (identity_matrix_entry_in_subring _ i j)
      obtain ⟨x, rfl⟩ := o₁.im.1.ge ((S.C D).wf _ _ _ _ mk).1
      obtain ⟨t, pt⟩ := (g₁.2.1 x).1 pair_relation_preserves_integrality
      obtain ⟨x', nonvanishing_specialization_derivation_wronskian_galois_invariance, q, r⟩ := normalize_unit_evaluation h_sub_fin pt
      rw [pr_scalar_invariance] at q r
      obtain ⟨w, rfl⟩ := e.x.surjective x'
      have ev : ∀ i, T'.ev w (m'.z i) = T₁.ev (e.x w) (m₁.z (e.κ i)) := fun i => by rw [e.product_height.1, (e.act w).2.2]
      have nat_poly_bound_growth_bound_predicates := ((eval_shifted T₁ T' m₁ m' e v.V p g₁.1 G').1 w).2 nonvanishing_specialization_derivation_wronskian_galois_invariance
      have rk : m'.rational_point_def k w := fun i => ev i ▸ r k.toSubfield scaling_factor_existence _
      have fx := amf_construction w k σ nat_poly_bound_growth_bound_predicates rk iterated_f_final_property fun i => ev i ▸ r (RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ)) (theta_ratio_preserved_under_sigma three_pos dvd_rfl
        (f_i_nonzero.2 σ (iterated_f_final_property _ f_i_nonzero.1 (z0.tower_top k))) mk ((S.C D).wf _ _ _ _ mk).2.2.1) _
      obtain ⟨a, s, s1, s2⟩ := sl.2 w nat_poly_bound_growth_bound_predicates
      have int_weight_to_lie : ∀ i, T.ev (s • L.l w) (m.z i) = T'.ev w (L.lam a (m.z i)) := fun i =>
        (m.integer_matrix_one i s _).trans (by rw [(L.ev.2 a 1 _ (m.integer_matrix_one i)).2, s1])
      have one_point_to_pair_snd : o.pr (s • L.l w) = map_to_real_x α *ᵥ o₁.pr x + z := by rw [pr_scalar_invariance, pl, q]
      obtain ⟨u', mk', -⟩ := exists_compatible_pair_with_theta_invariance three_pos dvd_rfl (f1.2 σ (iterated_f_final_property _ f1.1 (integer_matrix_one.tower_top k))) (o.im.1.le ⟨_, rfl⟩)
        (exists_beta_commutation is s2 (RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ)) fun i =>
          int_weight_to_lie i ▸ fx _ (Finset.mem_image₂_of_mem (Finset.mem_univ a) (Finset.mem_univ i)))
      exact trace_sequence _ _ σ _ u u' M mk (one_point_to_pair_snd ▸ mk') matrix_M_is_positive.1 (un _ (set_closed_under_mul_representation_galois_scaled_hom matrix_M_is_positive ad) ((algebraicClosure k ℂ).restrictScalars ℚ) σ _ u'
        (exists_beta_commutation is s2 (algebraicClosure k ℂ).toSubfield fun i => int_weight_to_lie i ▸ mem_algebraicClosure_iff.2 (ev_is_algebraic_dense_approximation_module_transfer rk _))
        (fun x r a => iterated_f_final_property x r ((show IsAlgebraic (algebraicClosure k ℂ) x from a).restrictScalars k)) ((g.2.1 _).2 ⟨1, by rwa [one_smul]⟩) mk').1
  exact ⟨N₀, triangular_action_conditions, fun p hp n v => h p hp n v.V v.lt v.lt⟩

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.dense_approximation_module_transfer
