import Proofs.etale_valuation_ratio
import Proofs.integral_extn_automorphism
import Proofs.integral_dependence_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.etale_subring_valuation
open Set Function almost_complex_lattice_automorphic.evaluation_subspace.P almost_complex_lattice_automorphic.existence_large_set NumberField Filter Topology Matrix
open MvPolynomial (aeval X eval₂)
open arithmetic_galois_representation_data (algebraic_closure_Q_in_C structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is)
open integral_extension_automorphism (arithmetic_data_bundle_integral_extension_automorphism)

theorem ackermann_bound_by_A (vb : lift_to_module_element) (pt : hodge_locus_property) : integral_extension_automorphism.etale_subring_valuation := fun T D o C₀ m h_is_o_one C ε is li N K₁ triangular_action_conditions fd => by
  classical
  have va := valuation_instance_unconditional_frame_derivation_lift
  obtain ⟨s, l, H, ν, 𝒬, E₀, r, a, sh, u0, hk, block_to_move_alt⟩ : ∃ (s : matrix_degree_bounded.CoefficientData) (l : ℕ) (H : frobenius_lift_framework.graded_structure s.N l), ∃ ν 𝒬 E₀, ∃ (r : ℕ)
      (a : Fin r → main_hypothesis_bundle_derivation_property_equivalence o m H 𝒬 E₀), approx_condition_A s H ν 𝒬 ∧ (∀ j, (a j).u ≠ 0) ∧ (∀ i j, multiplier_structure (a i) (a j)) ∧ ∀ c ∈ m.χ,
        ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.span_implies m.Γ) ∧ m.monomial_two_var c ^ k = ∑ j, b j * (a j).u := by
    obtain ⟨s, l, H, ν, 𝒬, E₀, r, a, sh, -, hk, block_to_move_alt⟩ := vb T D o C₀ m h_is_o_one
    let e := (Fintype.equivFin {j // (a j).u ≠ 0}).symm
    refine ⟨s, l, H, ν, 𝒬, E₀, _, fun j => a (e j), sh, fun j => (e j).2, fun i j => hk _ _, fun c p => ?_⟩
    obtain ⟨k, b, bound_iterated, k_leq_R_bound⟩ := block_to_move_alt c p
    exact ⟨k, fun j => b (e j), fun j => bound_iterated _, k_leq_R_bound.trans (Fintype.sum_of_injective (fun j => (e j).1)
      (Subtype.val_injective.comp e.injective) _ _ (fun j q => mul_eq_zero_of_right _ (not_not.1 fun z => q ⟨e.symm ⟨j, z⟩, by simp⟩))
        fun _ => rfl).symm⟩
  choose δ hδ using fun i => exists_valuation_ratio_hom (m.integer_matrix_one i)
  obtain ⟨c1, c2⟩ := Z_F_family is li
  have units_map_matrix := fun j => (m.full _).1 (u_in_specialization_set (a j).toextended_chart_data)
  have U : ∀ j, ∃ A ∈ C.𝒯 3, ∃ (k d : ℕ) (Q : MvPolynomial (Fin (C.r 3)) algebraic_closure_Q_in_C), Q.IsHomogeneous d ∧
      aeval (m.z ∘ ε.symm) ((X (ε ((a j).I 0)) * ∏ l ∈ A, X l) * Q) = (a j).u ^ (k + 1) := fun j => by
    obtain ⟨c, p, d1, d2, -⟩ := (u_is_closed (a j).toextended_chart_data).2
    obtain ⟨A, q, h⟩ := c1 c p
    obtain ⟨k, u, u1, double_submodule_via_product⟩ := d1
    obtain ⟨k', u', triple_product_of_t_minus_one_is_zero, u4⟩ := p_adic_valuation_bound_spectral_decomposition_core.height_prod_le fun l p => (h l p).trans d2
    obtain ⟨k, d, Q, p, e⟩ := divides_power_poly ε (f := m.z ((a j).I 0) * ∏ l ∈ A, m.z (ε.symm l)) (j := 1 + A.card) (structure_equiv_lift.mul_reverses_order (m.integer_matrix_one _)
      fun t x => by simp [fun i => homogeneous_degree_char.1 (m.integer_matrix_one i) t x, Finset.prod_mul_distrib]) (a j).hu.1 (units_map_matrix j)
      ⟨k + k', _, mul_mem u1 triple_product_of_t_minus_one_is_zero, by rw [pow_add, double_submodule_via_product, u4, mul_mul_mul_comm]⟩
    exact ⟨A, q, k, d, Q, p, by simpa using e⟩
  choose A hA k d Q hQ modular_e4 using U
  have V : ∀ q : Finset (Fin (C.r 3)) × Fin (C.r 3), ∃ (M : ℕ) (b : Fin r → MvPolynomial (Fin (C.r 3)) algebraic_closure_Q_in_C), q.1 ∈ C.𝒯 3 →
      (∏ l ∈ insert q.2 q.1, m.z (ε.symm l)) ^ M = ∑ j, aeval (m.z ∘ ε.symm) (b j) * (a j).u ^ (k j + 1) := fun q => by
    by_cases h : q.1 ∈ C.𝒯 3
    · obtain ⟨c, p, v⟩ := c2 _ h q.2
      obtain ⟨_, b, bound_iterated, k_leq_R_bound⟩ := block_to_move_alt c p
      exact (power_expansion_in_adjoin ε units_map_matrix bound_iterated k_leq_R_bound (prod_mem fun _ _ => matrix_int_cast _) v fun j => k j + 1).imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨0, 0, (absurd · h)⟩
  choose M b hb using V
  obtain ⟨K, le, vanishing_set_function_family, j, d₀, d0, hj, hE⟩ := product_sum_eval K₁ (E := insert ⟨_, mem_algebraicClosure_iff.2 (C.base 3 three_pos dvd_rfl).2⟩
    (⋃ i, (a i).cs ∪ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs))) (Set.toFinite _)
  have : NumberField K := ⟨⟩
  obtain ⟨g, γ, hγ⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 K)
  let κ := j.comp (algebraMap (𝓞 K) K)
  have t_is_divisible_by_p := fun i N triangular_action_conditions (v : d₀ ∣ N) => ring1 (a i).toextended_chart_data (hδ _) κ hγ triangular_action_conditions
    (fun q p => (hE q (.inr (mem_iUnion.2 ⟨i, .inl p⟩))).2 N v) rfl
  have ch := fun i => (((va T).2.2 m _).2 (a i).tolocal_chart_structure_nonvanishing_interpolation).1
  have over_preserves_membership := fun i => (a i).ok.2.1
  have hx := fun i e => And.intro ((t_is_divisible_by_p i d₀ d0 dvd_rfl).2.1 ((over_preserves_membership i e).1 ▸ ((a i).P.t e).2)) ((t_is_divisible_by_p i d₀ d0 dvd_rfl).2.2.2.1 e)
  have kl : ∀ i (d : Derivation ℤ T.F T.F) f, (∀ b, d ((a i).t b) = 0) → d f = 0 := fun i d f h => by simp [ch i d f, h]
  choose d₁ d1 e1 using fun i => etale_existence (Int.castRingHom ℚ) Int.cast_injective (fun q => ⟨q.den, q.num, q.den_ne_zero, by simp⟩)
    _ _ _ (hx i) (fun e c => by rw [eq_ratCast, ← map_ratCast (algebraMap algebraic_closure_Q_in_C T.F), derivation_vanishes_on_ring_hom_image_frame_derivation_lift_3]) (fun b c => ((a i).ht c).2 b) (kl i)
  let := ((algebraMap algebraic_closure_Q_in_C T.F).comp j).toAlgebra
  choose d₂ d2 e2 using fun i => etale_existence (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective (exists_integral_multiple_of_algebraic_element K)
    _ _ _ (hx i) (fun e c => derivation_vanishes_on_ring_hom_image_frame_derivation_lift_3 (algebraMap algebraic_closure_Q_in_C T.F) ((a i).d e) (j c)) (fun b c => ((a i).ht c).2 b) (kl i)
  choose d₃ d3 g_inverse_lipschitz using fun i => (a i).ok.2.2
  obtain ⟨h_dvd_trans, D4_vec_mul_injective, eventually_property_c_at_top⟩ := div_p_in_V K
  have determinant_nat_abs : ∀ (S : Type) [CommRing S], (transpose_relation s.L S).det = ((transpose_relation s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (transpose_relation s.L ℤ)).symm
  obtain ⟨N₀, n0, v0, v1, v2, v3, bound_g_by_beta_J, height_one_spectrum_at_five⟩ : ∃ N₀, 0 < N₀ ∧ N ∣ N₀ ∧ d₀ ∣ N₀ ∧ 2 ∣ N₀ ∧ (transpose_relation s.L ℤ).det.natAbs ∣ N₀ ∧ h_dvd_trans ∣ N₀ ∧
      ∀ i, d₁ i ∣ N₀ ∧ d₂ i ∣ N₀ ∧ d₃ i ∣ N₀ := by
    have := Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((determinant_nat_abs ℚ).symm.trans_ne (sh.constant_direction_field.1 ▸ sh.constant_direction_field.2.1.transpose_relation)))
    refine ⟨_, (N + d₀ + 2 + (transpose_relation s.L ℤ).det.natAbs + h_dvd_trans + ∑ i, (d₁ i + d₂ i + d₃ i)).factorial_pos, Nat.dvd_factorial triangular_action_conditions (by omega),
      Nat.dvd_factorial d0 (by omega), Nat.dvd_factorial two_pos (by omega), Nat.dvd_factorial this (by omega),
      Nat.dvd_factorial D4_vec_mul_injective (by omega), fun i => ?_⟩
    have : d₁ i + d₂ i + d₃ i ≤ _ := Finset.single_le_sum (f := fun i => d₁ i + d₂ i + d₃ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    exact ⟨Nat.dvd_factorial (d1 i) (by omega), Nat.dvd_factorial (d2 i) (by omega), Nat.dvd_factorial (d3 i) (by omega)⟩
  have p_lifts_to_ring : ∀ (P : MvPolynomial (Fin (C.r 3)) algebraic_closure_Q_in_C) i, ↑P.coeffs ⊆ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs : Set algebraic_closure_Q_in_C) →
      ∃ P', MvPolynomial.map κ P' = .C (N₀ : algebraic_closure_Q_in_C) * P := fun P i h => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => by
    obtain ⟨e, q, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at q
    rw [MvPolynomial.coeff_C_mul]
    exact (hE _ (.inr (mem_iUnion.2 ⟨i, .inr (h (MvPolynomial.coeff_mem_coeffs e (right_ne_zero_of_mul q)))⟩))).2 _ v1
  choose Q' hQ' using fun i => p_lifts_to_ring (Q i) i subset_union_left
  choose b' hb' using fun q i => p_lifts_to_ring (b q i) i ((subset_iUnion (fun q => ((b q i).coeffs : Set algebraic_closure_Q_in_C)) q).trans subset_union_right)
  choose L ev hL inv_apply_2 using (va T).1 ⊥
  choose π hπ _ using (va T).2.1
  choose ζ hζ using fun g l => (T.range_characterization_of_embedding _).2 ⟨1, _, _, structure_equiv_lift.rho_invariant (g := g⁻¹) (m.integer_matrix_one (ε.symm l)), T.nu_nonzero_parabolic.2, rfl⟩
  choose c hc1 norm_inv_two_complex_le_one using fun i i' g => hk i i' g (π g) (hπ g)
  have R := fun i => t_is_divisible_by_p i N₀ n0 v1
  let pi_finsupp_prob_eq : T.G → T.F ≃ₐ[algebraic_closure_Q_in_C] T.F := fun g => .ofBijective ⟨π g, fun q => T.φ.injective ((hπ g _).trans (by
    rw [show T.φ (algebraMap algebraic_closure_Q_in_C T.F q) = _ from phi_of_base_ring_hom q, ext_iota_commutes]; exact congrArg _ ((T.ρ g⁻¹).commutes q)))⟩
    ⟨(π g).injective, projection_is_surjective va (hπ g)⟩
  let W : arithmetic_data_bundle_integral_extension_automorphism D C s K := ⟨T.F, fun y => L (o.sec y), fun y => ev (o.sec y), fun α => pi_finsupp_prob_eq (invFun o.mat α), T.k,
    fun α => ζ (invFun o.mat α), (algebraMap algebraic_closure_Q_in_C T.F).comp κ, r, fun i => ε ((a i).I 0),
    fun i => (X (ε ((a i).I 0)) * ∏ l ∈ A i, X l) * Q' i, fun i => pure_shimura_bounds_composite_structure (eqv_scaling (a i).toextended_chart_data (δ _) (κ ∘ γ)) N₀,
    fun i => up (a i).P (Subring.inclusion (R i).2.1) fun e => lift_zmod_equidistribution_approximation _ ((a i).d e) ((R i).2.2.2.1 e), fun i => (a i).d, 𝒬, E₀,
    fun i => (a i).E, fun i i' α => c i i' (invFun o.mat α)⟩
  have pair_relation_preserves_integrality := leftInverse_invFun o.inj.1
  have index_map_apply : ∀ x f z, W.set_indicator_representation (o.pr x) f z ↔ Val ⊥ x f z := fun x f z => by
    obtain ⟨t, e⟩ := (o.im.2 _ _).1 (o.sc _ (proj_mem_domain o x)).1.symm
    exact (and_iff_right (proj_mem_domain o x)).trans ((hL _ f z).symm.trans (e.symm ▸ ⟨fun h => inv_smul_smul t x ▸ val_scalar_mul_invariant t⁻¹ h, val_scalar_mul_invariant t⟩))
  have integer_matrix_one : ∀ l, T.φ (W.ζ 1 l) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := hζ (invFun o.mat (o.mat 1)) l
    rw [map_one] at this
    exact this.trans (by rw [← map_one o.mat, pair_relation_preserves_integrality]; simp)
  have wf : ∀ i, W.f i = δ (ε.symm i) ∘ m.z ∘ ε.symm := fun i => funext fun l => T.φ.injective ((map_div₀ _ _ _).trans (by
    rw [integer_matrix_one, integer_matrix_one, div_div_div_cancel_right₀ (inclusion_map_nonzero_preserved T.nu_nonzero_parabolic.1), Function.comp_apply, Function.comp_apply, hδ _ _ _ (m.integer_matrix_one _), pow_one]))
  have holds_quadratic_form_packing_bounds : ∀ i P, eval₂ W.κ (W.f i) P = δ (ε.symm i) (aeval (m.z ∘ ε.symm) (MvPolynomial.map κ P)) := fun i P => by
    rw [wf, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
  have unit_of_not_dvd : ∀ i, aeval (m.z ∘ ε.symm) (MvPolynomial.map κ (W.U i)) = N₀ * (a i).u ^ (k i + 1) := fun i => by
    rw [← modular_e4]; simp [W, hQ', mul_left_comm]
  have sl2f_apply_one_point : ∀ i, W.h (W.i i) i 1 = N₀ * δ ((a i).I 0) (a i).u ^ (k i + 1) := fun i => (holds_quadratic_form_packing_bounds _ _).trans (by
    rw [unit_of_not_dvd, show W.i i = ε _ from rfl, ε.symm_apply_apply, map_mul, map_natCast, map_pow])
  have sl : ∀ i x, W.S i ≤ W.L (o.pr x) ↔ T.ev x (a i).u ≠ 0 := fun i x => ⟨fun h => evaluation_nonzero_etale_subring_valuation _ (hδ _) (u0 i) fun f p =>
    ⟨_, (index_map_apply x f _).1 ⟨proj_mem_domain o x, h ((R i).2.1 p), rfl⟩⟩, fun h => (R i).2.2.1 _ (fun f p => ((index_map_apply x f _).2 (val_monotone_subgroup
      ((((pt T m _).1 _).2.1 x h).choose_spec.2 ⟨f, p⟩))).2.1) fun q _ => ((index_map_apply x _ _).2 (val_of_algebra_map ⊥ x q)).2.1⟩
  have approx_of_leq_R : ∀ i x (e : W.S i →+* ℂ), W.triplet_structure (o.pr x) e → (a i).shift_le_x x (e.comp (Subring.inclusion (R i).2.1)) := fun i x e h => by
    obtain ⟨e', p⟩ := ((pt T m _).1 _).2.1 x ((sl i x).1 fun f p => (h ⟨f, p⟩).2.1)
    exact ⟨p.1, fun f => valuation_value_unique_frame_derivation_lift_2 (val_monotone_subgroup (p.2 f)) ((index_map_apply x _ _).1 (h (Subring.inclusion (R i).2.1 f))) ▸ p.2 f⟩
  have un := fun i => N_is_unit_in_subring (eqv_scaling (a i).toextended_chart_data (δ ((a i).I 0)) (κ ∘ γ)) n0
  have q_bracket_bound : ∀ i, (W.P i).base_change_data := fun i => lift_preserves_valid_presentation (a i).ok.1 (fun e f => Subtype.ext ((over_preserves_membership i e).2 f).symm) fun e e' f =>
    Subtype.ext (sub_eq_zero.1 (kl i ⁅(a i).d e, (a i).d e'⁆ f fun t => by
      rw [Derivation.commutator_apply, ((a i).ht t).2, ((a i).ht t).2]; split_ifs <;> simp))
  have pm_identity : ∀ i, submodule_extension_structure s (W.S i) := fun i => ⟨isUnit_of_dvd_unit ((Nat.cast_two (R := W.S i)).symm.dvd.trans (Nat.cast_dvd_cast v2))
    (un i), isUnit_of_dvd_unit ((determinant_nat_abs _).dvd.trans ((Int.cast_dvd_cast _ _ (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 v3))).trans
      (Int.cast_natCast N₀).dvd)) (un i)⟩
  have ev_negation_identity : ∀ i, integral_extension_automorphism.good_homomorphism_data (W.P i).t := fun i => e1 i N₀ n0 (height_one_spectrum_at_five i).1 _ _
    (fun z => (map_intCast (W.S i).subtype z).trans (map_intCast (algebraMap ℚ T.F) z).symm) fun e => (over_preserves_membership i e).1
  have four_arg_typed_product : integral_extension_automorphism.auxiliary_data_weight_decomposition_proximity o m ε W (.refl _) := ⟨⟨is, li, rfl⟩, phi_of_base_ring_hom, index_map_apply,
    fun g f => (congrArg (fun g => T.φ (π g f)) (pair_relation_preserves_integrality g)).trans (hπ g f), fun g l =>
      (congrArg (fun g => T.φ (ζ g l) * T.ι T.ν) (pair_relation_preserves_integrality g)).trans (by rw [hζ, div_mul_cancel₀ _ (inclusion_map_nonzero_preserved T.nu_nonzero_parabolic.1)])⟩
  have field_extension_rational_function_closure : ∀ i, ∃ e, (W.U i).IsHomogeneous e := fun i => ⟨_, ((MvPolynomial.isHomogeneous_X _ _).mul
    (.prod _ _ (fun _ => 1) fun _ _ => MvPolynomial.isHomogeneous_X _ _)).mul (.of_map (f := κ) (j.injective.comp
      RingOfIntegers.coe_injective) ((congrArg (MvPolynomial.IsHomogeneous · _) (hQ' i)).mpr ((hQ i).C_mul _)))⟩
  have pointwise_has_witness : valuation_lifting.weight_lattice_compatibility s H (-ν) :=
    ⟨sh.constant_direction_field.1, sh.constant_direction_field.2.1, fun i => by rw [sh.constant_direction_field.2.2, dotProduct_neg]; ring⟩
  refine ⟨s, l, H, -ν, N₀, K, W, .refl _, pointwise_has_witness, v0, le, four_arg_typed_product, fun p hp q => eventually_property_c_at_top p hp fun z => q (z.trans bound_g_by_beta_J), fun _ =>
    ⟨⟨vanishing_set_function_family, (hE _ (.inl rfl)).1, n0, fun f q e => congrArg (algebraMap algebraic_closure_Q_in_C T.F) (Subtype.ext ((hj _).trans e.symm))⟩,
      fun i => ⟨?_, ?_, field_extension_rational_function_closure i, A i, hA i, dvd_mul_right _ _⟩, fun B p i z => ⟨2, M (B, i), b' (B, i), ?_⟩,
      fun i => ⟨ev_negation_identity i, q_bracket_bound i, pm_identity i, fun _ _ => rfl, fun κ' h => e2 i N₀ n0 (height_one_spectrum_at_five i).2.1 κ' _ h fun e => (over_preserves_membership i e).1⟩,
      fun i p e hp e0 F _ _ _ x h => ?_, fun i y e h => ?_, fun i y e₀ w h alpha_mul_w_zero w_is_grade_zero => ?_, fun i i' d α h => ?_⟩⟩
  · rw [sl2f_apply_one_point, wf, show W.i i = ε _ from rfl, ε.symm_apply_apply, ← Function.comp_assoc, ε.symm.surjective.range_comp]
    exact (R i).2.2.2.2 _ (u0 i)
  · rw [sl2f_apply_one_point]
    exact mul_ne_zero (Nat.cast_ne_zero.2 n0.ne') (pow_ne_zero _ ((map_ne_zero T.φ).1 (hδ _ _ _ (a i).hu.1 ▸ div_ne_zero
      (inclusion_map_nonzero_preserved (u0 i)) (pow_ne_zero _ (inclusion_map_nonzero_preserved ((u_is_closed (a i).toextended_chart_data).2.choose_spec.2.2.2 (u0 i)))))))
  · have := congrArg (δ (ε.symm i)) (hb (B, i) p)
    rw [map_pow, map_prod, Finset.prod_insert_of_eq_one_if_notMem (f := fun l => δ (ε.symm i) (m.z (ε.symm l)))
      fun _ => (congrFun (wf i) i).symm.trans (div_self z)] at this
    simp only [holds_quadratic_form_packing_bounds, map_mul, unit_of_not_dvd, hb', MvPolynomial.aeval_C, map_natCast]
    rw [wf]
    refine (congrArg _ this).trans ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
  · have := Fact.mk hp
    obtain ⟨R₁, _, ι, g, y, h1, h2, h3, h4⟩ := g_inverse_lipschitz i p e hp (fun z => ((un i).map x).ne_zero ((map_natCast x _).trans
      ((CharP.cast_eq_zero_iff F p _).2 (z.trans (height_one_spectrum_at_five i).2.2)))) e0 F (x.comp (Subring.inclusion (R i).2.1)) fun f => h _
    obtain ⟨R₂, _, ι', ψ, y', p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := push _ ι h1 x y h3 (iterateFrobenius F p e) h h4
    exact ⟨R₂, _, ι', g.map ψ, y', p1, lift_solution_correspondence.2 (p2 ▸ solution_map_along_ring_hom h2 ψ), two_pow_le_ack_three, pow_four_le_two_pow⟩
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨f1, f2, l_fixes_vector_c, -⟩ := (a i).fr x _ (approx_of_leq_R i x e h)
    refine ⟨f1.imp fun _ => lift_solution_correspondence.2, fun g q => (f2 g (lift_solution_correspondence.1 q).1).imp_right (· (lift_solution_correspondence.1 q)), fun β q => ?_⟩
    have t : ∀ (β : gl_int D.n) y, matrix_degree_bounded.transpose_2 (D := D) (D' := D) (matrix_degree_bounded.map_int_to_rat β.1) y = multiplicative_action_instance β y := fun β y =>
      congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
    have hm : ∀ β ∈ D.tag_of 3, D.Hom D (matrix_degree_bounded.map_int_to_rat β.1) := fun β q => ⟨almost_complex_lattice_automorphic.L.ad_int_equivariance (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition q), fun y p =>
      (congrArg (· ∈ D.X) (t β y)).mpr (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition q) p)⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, one_pos, hm β q, _, hm _ (inv_mem q), (almost_complex_lattice_automorphic.L.gl_int_to_matrix_R_inv β).2, (almost_complex_lattice_automorphic.L.gl_int_to_matrix_R_inv β).1, by simp⟩
    have := l_fixes_vector_c g ((h_is_o_one.tag_of g).2 ⟨β, q, by simp [e]⟩)
    rw [o.eqv, e, t] at this
    exact (congrArg ((a i).E _ * ·) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)).trans this
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨e₁, h1⟩ := (a i).perturbed_matrix x w (approx_of_leq_R i x _ h).1 alpha_mul_w_zero w_is_grade_zero
    have : ∀ z, ∃ e : W.S i →+* ℂ, T.ev (o.sec (w z)) (a i).u ≠ 0 → W.triplet_structure (o.pr (o.sec (w z))) e := fun z => by
      by_cases q : T.ev (o.sec (w z)) (a i).u ≠ 0
      exacts [⟨(W.ev _).comp (Subring.inclusion ((sl i _).2 q)), fun _ f => ⟨proj_mem_domain o _, _, rfl⟩⟩, ⟨e₀, (absurd · q)⟩]
    choose e he using this
    refine ⟨e, (h1.eventually_nhds.and (Metric.ball_mem_nhds 0 one_pos)).mono fun z ⟨p, q⟩ => ?_⟩
    obtain ⟨p1, p2, two_pow_le_ack_three⟩ := p.self_of_nhds
    have t : ∀ f, (e · (Subring.inclusion (R i).2.1 f)) =ᶠ[𝓝 z] (e₁ · f) := fun f => p.mono fun z p =>
      valuation_value_unique_frame_derivation_lift_2 ((approx_of_leq_R i _ _ (he z p.1.1)).2 f) (p.1.2 f)
    refine ⟨(o.sc _ (alpha_mul_w_zero.2.1 z q)).1 ▸ he z p1.1, fun f => ?_, fun u v => (two_pow_le_ack_three u v).congr_deriv
      (congrArg (fun M : sq_matrix s.N ℂ => (M * (a i).E (w z)) u v)
      (Finset.sum_congr rfl fun u _ => congrArg₂ _ (t _).deriv_eq.symm (Matrix.ext fun _ _ => (t _).self_of_nhds.symm)))⟩
    obtain ⟨f', t', e'⟩ := (R i).2.2.1 (Subring.map (W.S i).subtype
      { carrier := {f | DifferentiableAt ℂ (e · f) z}
        mul_mem' := fun p q => by simpa only [mem_setOf_eq, map_mul] using DifferentiableAt.fun_mul p q
        one_mem' := by simp
        add_mem' := fun p q => by simpa only [mem_setOf_eq, map_add] using DifferentiableAt.fun_add p q
        zero_mem' := by simp
        neg_mem' := fun p => by simpa only [mem_setOf_eq, map_neg] using DifferentiableAt.fun_neg p })
      (fun f u => ⟨_, (p2 ⟨f, u⟩).differentiableAt.congr_of_eventuallyEq (t _), rfl⟩) (fun c u => ⟨⟨_, u⟩,
        (differentiableAt_const (c : ℂ)).congr_of_eventuallyEq (p.mono fun z p =>
          valuation_value_unique_frame_derivation_lift_2 ((index_map_apply _ _ _).1 (he z p.1.1 ⟨_, u⟩)) (val_of_algebra_map ⊥ _ c)), rfl⟩) f.2
    exact (congrArg (fun f => DifferentiableAt ℂ (e · f) z) (Subtype.ext e' : f' = f)).mp t'
  · obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, h⟩
    rw [show W.π (o.mat g) = pi_finsupp_prob_eq g from congrArg pi_finsupp_prob_eq (pair_relation_preserves_integrality g), show W.c i i' (o.mat g) = c i i' g from congrArg _ (pair_relation_preserves_integrality g)]
    refine ⟨⟨fun e => ⟨fun _ => rfl, fun f => (pi_finsupp_prob_eq g).symm.injective ?_⟩, (hc1 i i' g).lie, (hc1 i i' g).to_module_map, (hc1 i i' g).flat,
      (hc1 i i' g).jac⟩, fun y p q q' => ?_⟩
    · refine (ch i' (.mk' (AddMonoidHom.mk' (fun f => (pi_finsupp_prob_eq g).symm ((a i).d e (pi_finsupp_prob_eq g f))) (by simp)).toIntLinearMap
        fun f f' => by simp) f).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ => ((map_mul _ _ _).trans (congrArg₂ _
        (congrArg (fun z => (pi_finsupp_prob_eq g).symm ((a i).d e (pi_finsupp_prob_eq g z))) (over_preserves_membership i' t).1) ((pi_finsupp_prob_eq g).symm_apply_apply _))).symm
    · obtain ⟨x, rfl⟩ := o.im.1.ge p
      rw [← o.eqv] at q' ⊢
      exact (norm_inv_two_complex_le_one i i' g x ((sl i x).1 q) ((sl i' _).1 q')).imp fun _ h => ⟨fun u v => (index_map_apply _ _ _).2 (h.1 u v), h.2⟩

end almost_complex_lattice_automorphic.evaluation_subspace.etale_subring_valuation
