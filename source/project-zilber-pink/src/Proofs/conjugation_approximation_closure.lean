import Proofs.valuation_subring_galois

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.combined_bound_conditions
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate map_int_to_rat le_pow_base_bound transpose_2 tower_10_pow_100 admissible_moduli growth_param_conditions has_good_index)
open transfer_structure_congruence (congruent_mod_N_refl approx_cong_of_dvd)
open filtration_structure_module_map_teichmuller_2.K (iff_integral_extension_automorphism right_inv_2 left_inv_2 inv_integral_extension_automorphism mul_integral_extension_automorphism_3 norm_one_is_unit mem_set_iff_norm_and_coprime set_antitone_in_M)
variable {D : data_bundle_almost_complex_lattice_automorphic} {d M N p j r : ℕ} {α β : sq_matrix D.n ℚ} {γ : gl_int D.n} {v : transcendental_witness p}
  {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {C : D.galois_descent_data_approximation_admissibility} {g η : T.G} {A : Subgroup T.G}

theorem scaled_hom_integer_matrix_exists (h : multiplier_structure D D d α) : ∃ A, int_to_rat_matrix_ring_hom A = (d : ℚ) • α := (iff_integral_extension_automorphism.1 h).2.2.2.2.1
theorem product_preserves_property_filtration_conjugation_approximation (h : power_equivalence_condition D r N α) (h' : power_equivalence_condition D r N β) : power_equivalence_condition D r N (α * β) := by
  obtain ⟨⟨j, a⟩, k, A, e⟩ := h
  obtain ⟨⟨j', b⟩, k', B, e'⟩ := h'
  obtain ⟨Z, z⟩ := scaled_hom_integer_matrix_exists a
  refine ⟨⟨j + j', pow_add r j j' ▸ mul_integral_extension_automorphism_3 a b⟩, k + k' + j, r ^ k • (Z * B) + r ^ (k' + j) • A, ?_⟩
  change _ = (N : ℚ) • int_to_rat_matrix_ring_hom _ at e e' ⊢
  rw [map_add, map_nsmul, map_nsmul, map_mul, smul_add, smul_comm (N : ℚ), smul_comm (N : ℚ), ← mul_smul_comm, ← e, ← e', z]
  simp only [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, smul_mul_assoc, mul_smul_comm, mul_sub, mul_one]
  module
theorem inverse_preserves_property_filtration_conjugation_approximation (h : power_equivalence_condition D r N α) : power_equivalence_condition D r N α⁻¹ := by
  obtain ⟨⟨j, a⟩, k, A, e⟩ := h
  obtain ⟨Z, z⟩ := scaled_hom_integer_matrix_exists (inv_integral_extension_automorphism a)
  refine ⟨⟨j, inv_integral_extension_automorphism a⟩, k + j, -(Z * A), ?_⟩
  change _ = (N : ℚ) • int_to_rat_matrix_ring_hom _ at e ⊢
  rw [map_neg, map_mul, smul_neg, ← mul_smul_comm, ← e, z]
  simp only [Nat.cast_pow, smul_mul_assoc, mul_smul_comm, mul_sub, mul_one, left_inv_2 a]
  module
theorem one_satisfies_property_filtration_conjugation_approximation : power_equivalence_condition D r N 1 := ⟨⟨0, norm_one_is_unit (pow_zero r ▸ one_pos)⟩, 0, 0, by simp⟩
theorem inverse_times_element_is_identity (h : multiplier_structure D D d α) (x : vec_2 D.n ℚ) : α⁻¹ *ᵥ α *ᵥ x = x := by rw [mulVec_mulVec, left_inv_2 h, one_mulVec]
theorem to_onnf_abbrev (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (P : sq_matrix D.n ℚ → Prop) (a : P 1) (b : ∀ α β, P α → P β → P (α * β)) (c : ∀ α, P α → P α⁻¹) : ∃ Δ, fast_growing_structure o P Δ :=
  ⟨⟨⟨⟨{g | P (o.mat g)}, fun h k => (congrArg P (map_mul o.mat _ _)).mpr (b _ _ h k)⟩, (congrArg P (map_one o.mat)).mpr a⟩,
    fun h => (congrArg P (hom_of_inverse_matrix o.mat _)).mpr (c _ h)⟩, fun _ => Iff.rfl⟩
theorem conjugate_membership_under_coprime (p0 : p ≠ 0) (h : multiplier_structure D D d (o.mat η)) (c : d.Coprime p) (a : g ∈ polynomial_nat_bounded_by_power o (congruence_subgroup_def v D (M * d ^ 2) j)) :
    η⁻¹ * g * η ∈ polynomial_nat_bounded_by_power o (congruence_subgroup_def v D M j) := by
  obtain ⟨δ, u, e⟩ := a
  exact (conjugate_lift_congruence p0 h c u).imp fun γ w => ⟨w.1, by rw [map_mul, map_mul, hom_of_inverse_matrix, e, w.2]⟩
theorem conjugate_membership_in_scaled_set (p0 : p ≠ 0) (h : multiplier_structure D D d (o.mat η)) (c : d.Coprime p) (a : g ∈ polynomial_nat_bounded_by_power o (congruence_subgroup_def v D (M * d ^ 2) j)) :
    η * g * η⁻¹ ∈ polynomial_nat_bounded_by_power o (congruence_subgroup_def v D M j) := by
  simpa only [inv_inv] using conjugate_membership_under_coprime (η := η⁻¹) p0 (hom_of_inverse_matrix o.mat η ▸ inv_integral_extension_automorphism h) c a
theorem valuation_subring_of_scaled_set (is : Is o 1 C M m) (M0 : 0 < M) (hp : p.Prime) (c : N.Coprime p) : OpSubgroupStructure m (polynomial_nat_bounded_by_power o (congruence_subgroup_def v D (M * N) j)) :=
  ⟨(o.op _).2 ⟨_, Nat.mul_pos (Nat.mul_pos M0 (Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using c))) (pow_pos hp.pos j),
    fun _ γ a e => ⟨γ, congruence_subset a, e⟩⟩, fun _ ⟨γ, a, e⟩ => (indicator_nnreal_module_map_teichmuller is).2 ⟨γ, set_antitone_in_M (Dvd.intro _ rfl) a.1, e⟩,
    ⟨fun n a g => let ⟨_, b, e⟩ := (indicator_nnreal_module_map_teichmuller is).1 g.2
      conjugate_membership_in_scaled_set (η := g.1) (g := n.1) hp.ne_zero (e ▸ congruence_element_maps_to_scalar b) (Nat.coprime_one_left p) (by rwa [one_pow, mul_one])⟩⟩
theorem group_action_fixes_vector (C : D.galois_descent_data_approximation_admissibility) (h : γ ∈ D.tag_of 3) {a : vec_2 D.n ℚ} (k : ∀ y ∈ D.X, transfer_structure_congruence.spectral_sl2_analytic D y a) : parameterized_level_map γ *ᵥ a = a := by
  obtain ⟨d, d0, A, e⟩ := matrix_quadratic_form_bounds.poly_q.rational_matrix_denominator_bound a
  replace e : cast_vec_int_to_rat A = (d : ℚ) • a := funext fun i => (e i).symm
  have w := (C.wf _ _ _ (fun _ => γ.1) ((C.one _ (mem_connectedComponentIn D.mem) _ _).2 ⟨γ, h, rfl, fun _ _ => congruent_mod_N_refl⟩)).2.2.2.2
  have : γ.1 *ᵥ A = A := funext fun i => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((w (((γ.1 *ᵥ A - A) i).natAbs + 1) (Nat.succ_pos _) A).2 (fun x u => by
      rw [show int_to_rat_coe (cast_vec_int_to_rat A) = (d : ℝ) • int_to_rat_coe a from funext fun i => by simp [e, int_to_rat_coe], mulVec_smul, k x u, smul_zero]) i)
    (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _))
  have := congrArg cast_vec_int_to_rat this
  rw [transfer_structure_congruence.embedding_mul_vec, e, mulVec_smul] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') this
theorem valuation_ring_membership_symmetry (nat_literal_bound : basis_diagonalization) {c : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n} (b : growth_param_conditions D c 𝔱) : contraction_like_map fun _ v => ∀ δ, weight_decomposition_data v c 𝔱 δ → matrix_preserves_V_on_solutions v.V δ ∧ matrix_preserves_V_on_solutions v.V δ⁻¹ := by
  obtain ⟨-, -, e, al, he⟩ := nat_literal_bound D c 𝔱 b
  let E : sq_matrix D.n algebraic_closure_Q_in_C := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (al i j)⟩
  have d0 : E.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := of e)).1
    e.linearIndependent)).ne_zero (((algebraMap algebraic_closure_Q_in_C ℂ).map_det E).symm.trans (by rw [z, map_zero]))
  have F : E⁻¹.map (algebraMap algebraic_closure_Q_in_C ℂ) * of e = 1 := (Matrix.map_mul (f := algebraMap algebraic_closure_Q_in_C ℂ) (L := E⁻¹) (M := E)).symm.trans (by
    rw [nonsing_inv_mul _ d0.isUnit]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have hc : Complex.I • unit_conjugate c ∈ cons_bit 𝔱 := Submodule.smul_mem _ _
    (L.lie_algebra_galois_descent.2 fun φ => L.toR_mem_span_toR.1 b.1.2.2 (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap))
  choose μ hμ using fun k => (he k).1 _ hc
  refine predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (finite_intersection_preserves_property fun q : _ × _ => ab_membership_in_valuations (al q.1 q.2))
    (finite_intersection_preserves_property fun q : _ × _ => ab_membership_in_valuations (mem_algebraicClosure_iff.1 (E⁻¹ q.1 q.2).2))) fun p V _ lt ⟨v1, v2⟩ _ δ ⟨⟨i, hk⟩, fx, _, ty⟩ => ?_
  choose l hl using fun k => (he k).2 (to_rat_alg_hom δ) (of_real_implies_complex hk.2.1.1) ((Submodule.span_le (p := LinearMap.eqLocus (to_rat_alg_hom δ).mulVecLin .id)).2 (by
    rintro _ ⟨x, u, rfl⟩; exact (option_elim_nat δ x).symm.trans (by rw [fx x u]; rfl)))
  have u : ∀ k, μ k = 0 → V.valuation (l k) = 1 := fun k z => by
    simpa using ty (e k) 0 (l k) (e.ne_zero k) (by rw [hμ, z, Int.cast_zero]) (hl k)
  have key : ∀ β : sq_matrix D.n ℚ, (∀ k, μ k = 0 → ∃ l ∈ V, to_rat_alg_hom β *ᵥ e k = l • e k) → matrix_preserves_V_on_solutions V β := fun β h x witt_index_inl derivation_vanishes_on_k0 i => by
    obtain ⟨a, volume_bound_measure, rfl⟩ : ∃ a : vec_2 D.n ℂ, (∀ k, a k ∈ V) ∧ x = ∑ k, a k • e k := ⟨x ᵥ* E⁻¹.map (algebraMap algebraic_closure_Q_in_C ℂ),
      fun k => V.toSubring.sum_mem (t := .univ) fun t _ => V.mul_mem _ _ (witt_index_inl t) (v2 (t, k)), (vecMul_one x).symm.trans (by
        rw [← F, ← vecMul_vecMul, vecMul_eq_sum]; rfl)⟩
    have z : ad D.L ℂ (Complex.I • unit_conjugate c) *ᵥ ∑ k, a k • e k = 0 := by
      rw [L.ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]; exact (congrArg _ (derivation_vanishes_on_k0 c b.1.1)).trans (smul_zero _)
    simp only [mulVec_sum, mulVec_smul, hμ, smul_smul] at z
    rw [mulVec_sum, Finset.sum_apply]
    refine sum_mem fun k _ => ?_
    obtain z | z := mul_eq_zero.1 (Fintype.linearIndependent_iff.1 e.linearIndependent _ z k)
    · simp [z]
    · obtain ⟨l, lv, w⟩ := h k z
      rw [mulVec_smul, w]; exact mul_mem (volume_bound_measure k) (mul_mem lv (v1 (k, i)))
  refine ⟨key _ fun k z => ⟨_, (V.valuation_le_one_iff _).1 (u k z).le, hl k⟩, key _ fun k z =>
    ⟨(l k)⁻¹, (V.valuation_le_one_iff _).1 (by rw [map_inv₀, u k z, inv_one]), ?_⟩⟩
  rw [eq_inv_smul_iff₀ (fun w => by simpa [w] using u k z), ← mulVec_smul, ← hl, scalar_mul_inverse_action (left_inv_2 hk)]

theorem auxiliary_hypotheses_imply_inductive_hypothesis (nat_literal_bound : basis_diagonalization) (amf_construction : lattice_element_comparison_property) : m_def_3 := fun D C M T o m M0 block_matrix_type is => by
  refine ⟨fun r N U => ?_, predicate_implication_power_series_valuation_galois (constant_positive_in_set D.n M0) fun p V hp _ al lt N j c => ⟨polynomial_nat_bounded_by_power o (congruence_subgroup_def ⟨V, lt⟩ D (M * N) j), fun _ => Iff.rfl,
    valuation_subring_of_scaled_set is M0 hp c, ?_, fun d η A' cd h l g a => conjugate_membership_in_scaled_set hp.ne_zero h cd ((l g).1 a)⟩, fun c 𝔱 b =>
      predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (valuation_ring_membership_symmetry nat_literal_bound b) (ab_coprime_n M0)) fun p V hp _ ⟨inverse_mul_self_eq_one_conjugate_transpose_eigenvalue, countable_mv_polynomial⟩ lt N j A δ cN l ty g hg fx => ?_⟩
  · obtain ⟨Δ, a⟩ := to_onnf_abbrev o (power_equivalence_condition D r N) one_satisfies_property_filtration_conjugation_approximation (fun _ _ => product_preserves_property_filtration_conjugation_approximation) fun _ => inverse_preserves_property_filtration_conjugation_approximation
    refine (to_onnf_abbrev o (invariant_submodule_eigenvalue_condition r N U) ⟨one_satisfies_property_filtration_conjugation_approximation, by simp, by simp⟩ (fun α β h k => ⟨product_preserves_property_filtration_conjugation_approximation h.1 k.1, fun x u => ?_, fun x u => ?_⟩)
      fun α h => ⟨inverse_preserves_property_filtration_conjugation_approximation h.1, fun x u => ?_, fun x u => ?_⟩).elim fun Δ' b => ⟨Δ, Δ', a, b⟩
    · rw [← mulVec_mulVec]; exact h.2.1 _ (k.2.1 x u)
    · rw [← mulVec_mulVec, k.2.2 x u, h.2.2 x u]
    · obtain ⟨_, k⟩ := h.1.1
      obtain ⟨z, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (α.mulVecLin.restrict h.2.1) from fun a b e =>
        Subtype.ext ((inverse_times_element_is_identity k _).symm.trans ((congrArg (α⁻¹ *ᵥ ·.1) e).trans (inverse_times_element_is_identity k _)))) ⟨x, u⟩
      rw [← show α *ᵥ z.1 = x from congrArg Subtype.val e, inverse_times_element_is_identity k]; exact z.2
    · exact (congrArg _ (h.2.2 x u).symm).trans (inverse_times_element_is_identity h.1.1.choose_spec x)
  · rintro rfl inverse_matrix_is_positive dvd_map
    have l := valuation_subring_of_scaled_set (v := ⟨V, lt⟩) (j := 0) is M0 hp c
    have := l.2.2
    have := Fact.mk hp
    have : Finite (m.Γ ⧸ (polynomial_nat_bounded_by_power o (congruence_subgroup_def ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) := Nat.finite_of_card_ne_zero (m.op.2 _ l.1)
    obtain ⟨s, valuation_scalar_bound⟩ := exists_prime_orderOf_dvd_card' (G := m.Γ ⧸ (polynomial_nat_bounded_by_power o (congruence_subgroup_def ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) p dvd_map
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
    obtain ⟨γ, u, f⟩ := (indicator_nnreal_module_map_teichmuller is).1 g.2
    obtain ⟨e, e1, e2⟩ := prime_exponent_existence hp (set_closed_under_mul_representation_galois_scaled_hom al inverse_matrix_is_positive) (A := γ.1) (B := γ⁻¹.1) (γ.mul_inv ▸ congruent_mod_N_refl)
    exact e1 (valuation_scalar_bound ▸ orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (g ^ e)).2 ⟨γ ^ e,
      congruence_subset (coprime_with_N_implies_in_set (pow_mem u e) (by rwa [pow_zero, mul_one])), (map_pow o.mat g.1 e).trans (by rw [f, map_pow])⟩))
  obtain rfl : A = polynomial_nat_bounded_by_power o (congruence_subgroup_def ⟨V, lt⟩ D (M * N) j) := Subgroup.ext l
  have lambda_slope := valuation_subring_of_scaled_set (v := ⟨V, lt⟩) (j := j) is M0 hp cN
  obtain ⟨γ, hγ, e⟩ := (indicator_nnreal_module_map_teichmuller is).1 hg
  obtain ⟨i, hk⟩ := ty.1
  obtain ⟨d, hd⟩ := (o.inj.2 (o.mat (δ * g * δ⁻¹))).1 ⟨_, rfl⟩
  obtain ⟨κ, hκ, w⟩ := amf_construction D d _ (tower_10_pow_100 ⟨V, lt⟩ D (M * N) j) hd (fun _ a => set_antitone_in_M (block_matrix_type.mul_right N) a.1) (fun a k => by
    rw [map_mul, map_mul, hom_of_inverse_matrix, e, ← mulVec_mulVec, ← mulVec_mulVec, group_action_fixes_vector C (set_antitone_in_M block_matrix_type hγ)
      (lattice_membership_iff_pointwise.1 (option_elim_nat _ a ▸ scalar_matrix_preserves_lattice (inv_integral_extension_automorphism hk) (lattice_membership_iff_pointwise.2 k))), mulVec_mulVec, right_inv_2 hk, one_mulVec]) fun y hy => by
    obtain ⟨x, rfl⟩ := o.im.1.ge hy
    obtain ⟨a, ⟨κ, u, w⟩, z⟩ := inst_mem_setOf lambda_slope.1 lambda_slope.2.1 fx x
    exact ⟨κ, u, by rw [← o.eqv, z, action_compatibility_filtration_conjugation_approximation w]⟩
  replace w : int_to_rat_matrix_ring_hom γ.1 = (o.mat δ)⁻¹ * int_to_rat_matrix_ring_hom κ.1 * o.mat δ := e.symm.trans (by
    rw [← show o.mat _ = int_to_rat_matrix_ring_hom κ.1 from w, ← hom_of_inverse_matrix, ← map_mul, ← map_mul]; congr 1; group)
  refine ⟨γ, ⟨coprime_with_N_implies_in_set hγ fun a b => ?_, (show map_int_to_rat γ.1 = _ from w) ▸
    conjugation_preserves_congruence_filtration_conjugation_approximation hp.ne_zero hk (inverse_mul_self_eq_one_conjugate_transpose_eigenvalue lt _ ty).1 (inverse_mul_self_eq_one_conjugate_transpose_eigenvalue lt _ ty).2 (congruence_element_maps_to_scalar hκ.1) hκ.2⟩, e⟩
  obtain ⟨Z, z⟩ := scaled_hom_integer_matrix_exists hk
  obtain ⟨Z', z'⟩ := scaled_hom_integer_matrix_exists (inv_integral_extension_automorphism hk)
  have k : (p ^ i * p ^ i) • (γ.1 - 1) = Z' * (κ.1 - 1) * Z := filtration_structure_module_map_teichmuller_2.K.norm_injective (show int_to_rat_matrix_ring_hom _ = int_to_rat_matrix_ring_hom _ by
    rw [map_nsmul, map_mul, map_mul, map_sub, map_sub, map_one, w, z, z', smul_mul_assoc, smul_mul_smul_comm, mul_sub, sub_mul, mul_one,
      left_inv_2 hk, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul])
  refine (Nat.isCoprime_iff_coprime.2 ((countable_mv_polynomial.mul_left cN).pow_right (i + i))).dvd_of_dvd_mul_left ?_
  rw [pow_add, ← nsmul_eq_mul, ← Matrix.smul_apply, k]
  simp only [mul_apply]
  exact Finset.dvd_sum fun s _ => (Finset.dvd_sum fun t _ => (unit_in_set_implies_coprime hκ.1 t s).mul_left _).mul_right _

theorem mem_B_iff_mem_Galois_and_integral {V : ValuationSubring ℂ} {f : T.R} (h : f ∈ m.B V A) : IsIntegral (m.A V ⊤) f :=
  (Subring.closure_le (t := (integralClosure (m.A V ⊤) T.R).toSubring)).2 (fun _ a => a.2) h
theorem five_hypotheses_imply_coprime_valuation_property (ta : measurable_bounded_measurable_bounded_integrability.primitive_root_conjugation) (h2 : measurable_bounded_measurable_bounded_integrability.equivalence_under_conjugation_subgroup_valuation_equivalence) (secondary_main_result_valuation_bound_substitution : subgroup_homomorphism_uniqueness) (lie_main_result : m_def_5) (theta_log_map : m_def_3) : coprime_valuation_property := fun D C M T o m M0 block_matrix_type is => by
  refine predicate_implication_power_series_valuation_galois (predicate_conjunction_power_series_valuation_galois (lie_main_result D C M T o m M0 block_matrix_type is).2 (theta_log_map D C M T o m M0 block_matrix_type is).2.1) fun p V _ _ ⟨commutator_x, theta_log_map⟩ lt pair_relation_preserves_integrality d cd al η h η' hη => ?_
  obtain ⟨G, pt, -⟩ := commutator_x lt
  obtain ⟨k, hk⟩ : ∃ k, multiplier_structure D D (d ^ k) (o.mat η') := by
    obtain ⟨Δ, hΔ⟩ := to_onnf_abbrev o (fun α => ∃ k, multiplier_structure D D (d ^ k) α) ⟨0, norm_one_is_unit (pow_pos h.1 0)⟩
      (fun _ _ ⟨a, u⟩ ⟨b, w⟩ => ⟨a + b, pow_add d a b ▸ mul_integral_extension_automorphism_3 u w⟩) fun _ => .imp fun _ => inv_integral_extension_automorphism
    exact (hΔ _).1 (Subgroup.zpowers_le.2 ((hΔ η).2 ⟨1, (pow_one d).symm ▸ h⟩) hη)
  have matrix_map_K_to_C := cd.pow_left k
  obtain ⟨A₀, -, l₀, -, log_cubed_bound_result⟩ := theta_log_map lt 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, l, fintype_index, -⟩ := theta_log_map lt _ 0 (matrix_map_K_to_C.pow_left 2)
  have etale_and_subring := al.elim (fun a => ta T m V p G A l (fintype_index rfl (set_closed_under_pow (set_closed_under_pow a k) 2))) fun a => a _ A (matrix_map_K_to_C.pow_left 2) iA
  have c₁ : ∀ a ∈ A, η' * a * η'⁻¹ ∈ m.Γ := fun a u => l₀.2.1 (log_cubed_bound_result _ η' A matrix_map_K_to_C hk (by rwa [mul_one]) u)
  have c₂ : ∀ a ∈ A, η'⁻¹ * a * η' ∈ m.Γ := fun a u => by
    simpa using l₀.2.1 (log_cubed_bound_result _ η'⁻¹ A matrix_map_K_to_C (hom_of_inverse_matrix o.mat η' ▸ inv_integral_extension_automorphism hk) (by rwa [mul_one]) u)
  have iso := h2 T m m V p η' A A o.can.1 G G l.2.1 l.2.1 etale_and_subring etale_and_subring c₁ c₂ fun x => by
    rw [← pt, ← pt]
    refine ⟨fun a => o.eqv η' x ▸ pair_relation_preserves_integrality _ _ _ hk a, fun a => ?_⟩
    have := pair_relation_preserves_integrality _ _ _ (inv_integral_extension_automorphism hk) a
    rwa [← hom_of_inverse_matrix, ← o.eqv, inv_smul_smul] at this
  refine ⟨iso, fun y I τ c i => (secondary_main_result_valuation_bound_substitution T m V p G A l.1 l.2.1 etale_and_subring).1 y I τ c _ (Subring.subset_closure ⟨fun a u => ?_, mem_B_iff_mem_Galois_and_integral
    ((iso.1 _).2 (Subring.subset_closure ⟨fun g a => z_in_gamma_invariant m i g (bot_le (a := m.Γ) a),
      isIntegral_algebraMap (x := (⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩ : m.A V ⊤))⟩))⟩)⟩
  rw [← rho_mul_graded_algebra_evaluation_complex, show a * η' = η' * (η'⁻¹ * a * η') by group, rho_mul_graded_algebra_evaluation_complex, z_in_gamma_invariant m i _ (c₂ a u)]
end almost_complex_lattice_automorphic.valuation_frobenius_approximation.combined_bound_conditions
