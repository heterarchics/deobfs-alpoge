import Proofs.fibonacci_growth_bounds
import Proofs.conjugation_approximation_closure
import Proofs.valuation_schwarzian_derivative
import Proofs.valuation_lattice_existence
import Proofs.implication_chain_conclusion
import Proofs.approximation_pred_closure
import Proofs.integral_valuation_bounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.combined_bound_conditions
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate map_int_to_rat le_pow_base_bound transpose_2 tower_10_pow_100 admissible_moduli growth_param_conditions has_good_index)
open transfer_structure_congruence (congruent_mod_N_refl approx_cong_of_dvd)
open filtration_structure_module_map_teichmuller_2.K (iff_integral_extension_automorphism right_inv_2 left_inv_2 inv_integral_extension_automorphism mul_integral_extension_automorphism_3 norm_one_is_unit mem_set_iff_norm_and_coprime set_antitone_in_M)
variable {D : data_bundle_almost_complex_lattice_automorphic} {d M N p j r : ℕ} {α β : sq_matrix D.n ℚ} {γ : gl_int D.n} {v : transcendental_witness p}
  {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {C : D.galois_descent_data_approximation_admissibility} {g η : T.G} {A : Subgroup T.G}
theorem iterated_field_invariant {ℱ : ℕ → ℕ} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (nat_literal_bound : fast_growing_bounds_algebraic.M.basis_diagonalization ℱ) {c : vec_2 D.n ℝ} {𝔱 : nat_le_mul_class D.n} {R} (z₀ : fast_growing_bounds_algebraic.M.dc_condition D c 𝔱 R) :
    fast_growing_bounds_algebraic.M.positive_dot_set (ℱ (ℱ R)) fun _ v => ∀ δ, weight_decomposition_data v c 𝔱 δ → matrix_preserves_V_on_solutions v.V δ ∧ matrix_preserves_V_on_solutions v.V δ⁻¹ := by
  obtain ⟨e, submatrix_2, he⟩ := nat_literal_bound D c 𝔱 R z₀
  have al := fun i j => fast_growing_bounds_algebraic.M.algebraic_from_coplurality (submatrix_2 i j)
  have b := z₀.2.1
  have := isomorphism_property_F.prod_pow_units z₀.1.1
  let E : sq_matrix D.n algebraic_closure_Q_in_C := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (al i j)⟩
  have d0 : E.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := of e)).1
    e.linearIndependent)).ne_zero (((algebraMap algebraic_closure_Q_in_C ℂ).map_det E).symm.trans (by rw [z, map_zero]))
  have F : E⁻¹.map (algebraMap algebraic_closure_Q_in_C ℂ) * of e = 1 := (Matrix.map_mul (f := algebraMap algebraic_closure_Q_in_C ℂ) (L := E⁻¹) (M := E)).symm.trans (by
    rw [nonsing_inv_mul _ d0.isUnit]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have hc : Complex.I • unit_conjugate c ∈ cons_bit 𝔱 := Submodule.smul_mem _ _
    (L.lie_algebra_galois_descent.2 fun φ => L.toR_mem_span_toR.1 b.1.2.2 (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap))
  choose μ hμ using fun k => (he k).1 _ hc
  refine fast_growing_bounds_algebraic.M.predicate_implication_power_series_valuation_galois (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois (fast_growing_bounds_algebraic.M.finite_intersection_preserves_property fun q : _ × _ => fast_growing_bounds_algebraic.M.ab_membership_in_valuations (submatrix_2 q.1 q.2))
    (fast_growing_bounds_algebraic.M.finite_intersection_preserves_property fun q : _ × _ => fast_growing_bounds_algebraic.M.ab_membership_in_valuations (c := (E⁻¹ q.1 q.2).1) (isomorphism_property_F.matrix_inv (E := of e) submatrix_2 F
      ((Fintype.card_fin _).trans_le (z₀.1.2.1.1.trans (isomorphism_property_F.inverse_right_mul_eq_one R))) (by omega) q.1 q.2))) fun p V _ lt ⟨v1, v2⟩ _ δ ⟨⟨i, hk⟩, fx, _, ty⟩ => ?_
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
theorem base_property_transfer_instance {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (amf_construction : lattice_element_comparison_property) (nat_literal_bound : fast_growing_bounds_algebraic.M.basis_diagonalization ℱ) : fast_growing_bounds_algebraic.M.m_def_3 (fast_growing_bounds_algebraic.iterate_99 ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, block_matrix_type, is, _, _⟩ := z₀.exists_witness_bounded_search_witness
  have := isomorphism_property_F.prod_pow_units z₀.sd.1
  refine ⟨fun r N U => ?_, fast_growing_bounds_algebraic.M.predicate_implication_power_series_valuation_galois (fast_growing_bounds_algebraic.M.constant_positive_in_set isomorphism_property_F R D.n M0) fun p V hp _ al lt N j c => ⟨polynomial_nat_bounded_by_power o (congruence_subgroup_def ⟨V, lt⟩ D (M * N) j), fun _ => Iff.rfl,
    valuation_subring_of_scaled_set is M0 hp c, ?_, fun d η A' cd h l g a => conjugate_membership_in_scaled_set hp.ne_zero h cd ((l g).1 a)⟩, fun c 𝔱 b =>
      fast_growing_bounds_algebraic.M.predicate_implication_power_series_valuation_galois (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois (iterated_field_invariant isomorphism_property_F nat_literal_bound b) (fast_growing_bounds_algebraic.M.ab_coprime_n M0)) fun p V hp _ ⟨inverse_mul_self_eq_one_conjugate_transpose_eigenvalue, countable_mv_polynomial⟩ lt N j A δ cN l ty g hg fx => ?_⟩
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
theorem property_transfer_2 {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (ta : measurable_bounded_measurable_bounded_integrability.primitive_root_conjugation) (h2 : measurable_bounded_measurable_bounded_integrability.equivalence_under_conjugation_subgroup_valuation_equivalence) (secondary_main_result_valuation_bound_substitution : subgroup_homomorphism_uniqueness) (lie_main_result : fast_growing_bounds_algebraic.M.m_def_5 ℱ S) (theta_log_map : fast_growing_bounds_algebraic.M.m_def_3 ℱ S) : fast_growing_bounds_algebraic.M.coprime_valuation_property (fast_growing_bounds_algebraic.iterate_99 ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, block_matrix_type, is, _, _⟩ := z₀.exists_witness_bounded_search_witness
  have := isomorphism_property_F.prod_pow_units z₀.sd.1
  refine fast_growing_bounds_algebraic.M.predicate_implication_power_series_valuation_galois (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois (lie_main_result D C M T o m R z₀).2 (theta_log_map D C M T o m R z₀).2.1) fun p V _ _ ⟨commutator_x, theta_log_map⟩ lt pair_relation_preserves_integrality d cd al η h η' hη => ?_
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
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.differentiability_determinant
open Matrix MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv good_submodule_condition growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2 admissible_moduli has_good_index matrix_inverse_data shift_le_out submodule_extension_structure nonvanishing_existence valuation_uniqueness_implies_alpha_existence)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {p j j' : ℕ} {A Δ : Subgroup T.G} {x : T.X} {v : transcendental_witness p} {y : vec_2 D.n ℝ}
  {f f' : T.R}
theorem prime_power_covering {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (five_hypotheses_imply_coprime_valuation_property : fast_growing_bounds_algebraic.M.coprime_valuation_property ℱ S) (al : fast_growing_bounds_algebraic.M.is_valid_section ℱ S) {M R r} (z₀ : fast_growing_bounds_algebraic.M.Z S R o C M m) (hr : r.Prime) (l : r ≤ R) :
    fast_growing_bounds_algebraic.M.cartan_matrix_condition (ℱ R) fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, multiplier_structure D D (r ^ j) (o.mat η)) → peirce_condition m v.V Δ := by
  refine fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.prime_predicate_of (five_hypotheses_imply_coprime_valuation_property _ _ _ _ o m R z₀)) (fast_growing_bounds_algebraic.M.finite_index_pow_mem isomorphism_property_F R D.n hr.pos z₀.sd.2.1.1 l z₀.sd.1)) (fast_growing_bounds_algebraic.M.prime_predicate_of (fast_growing_bounds_algebraic.M.closedness_under_twist al z₀.eq z₀.sd)))
    fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a c _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)
theorem property_transfer_derivative_vanishing_finite_index {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (lv : F.theta_abelian_variety_heights) (secondary_main_result_valuation_bound_substitution : subgroup_homomorphism_uniqueness) (integral_basis_decomposition_holds_valuation_bound_substitution : integral_basis_decomposition_valuation_frobenius_approximation) (conclusion_3 : auxiliary_conditions_statement) (nat_literal_bound : basis_diagonalization) (al : fast_growing_bounds_algebraic.M.is_valid_section ℱ S) (inverse_determinant_scalar : fast_growing_bounds_algebraic.M.existence_claim_2 ℱ S) (lie_main_result : fast_growing_bounds_algebraic.M.m_def_5 ℱ S)
    (auxiliary_hypotheses_imply_inductive_hypothesis : fast_growing_bounds_algebraic.M.m_def_3 ℱ S) (five_hypotheses_imply_coprime_valuation_property : fast_growing_bounds_algebraic.M.coprime_valuation_property ℱ S) (conclusion_from_opaque_hypotheses : fast_growing_bounds_algebraic.M.uniform_finite_span_property ℱ S) (h_matrix_eval : fast_growing_bounds_algebraic.M.parametrized_property ℱ S) (fixed_point_neighborhood_convergence : fast_growing_bounds_algebraic.M.hensel_lifting_etale ℱ S) : fast_growing_bounds_algebraic.M.density_of_submonoid_orbit (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  intro D c 𝔱 R fin2_to_int_embedding n n0 _
  have := isomorphism_property_F.prod_pow_units fin2_to_int_embedding.1.1
  have f_preserves_bound := fin2_to_int_embedding.2.1
  have M0 : 0 < 3 * n := by omega
  have block_matrix_type := dvd_mul_right 3 n
  obtain ⟨T, o, m, z₀⟩ := inverse_determinant_scalar.iterated_power_tower_bounded_height_finiteness (R := (ℱ R)) rfl (fast_growing_bounds_algebraic.M.monotone_in_rank_bound fin2_to_int_embedding.1) ⟨M0, block_matrix_type, isomorphism_property_F.mul R⟩
  have is := z₀.is
  obtain ⟨x, rfl, xs⟩ := (lie_main_result _ _ _ _ o m _ z₀).1 _ (nat_literal_bound D c 𝔱 f_preserves_bound).1 (fast_growing_bounds_algebraic.M.valuation_bound_monotone_in_radius fin2_to_int_embedding.2.2.1)
  have submatrix_reindex := xs.proportional_entries_from
  obtain ⟨I, -⟩ := m.derivative_injectivity x
  refine fast_growing_bounds_algebraic.M.transfer_bounded_integer_matrix_constructions (fast_growing_bounds_algebraic.M.isUnit'_conj (conclusion_from_opaque_hypotheses D _ 𝔱 _ T o m _ fin2_to_int_embedding.up z₀) (h_matrix_eval D _ 𝔱 _ T o m _ fin2_to_int_embedding.up z₀)) fun r _ hr _ ⟨p_lifts_to_ring, den⟩ => ?_
  have := isomorphism_property_F.prod_pow_units (show 65536 ≤ r by omega)
  choose W _ _ _ p_lifts_to_ring using fun U : {U | good_submodule_condition (o.pr x) 𝔱 U} => p_lifts_to_ring U U.2 x rfl xs.up I
  refine fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.finite_index_pi p_lifts_to_ring) (fast_growing_bounds_algebraic.M.isUnit'_conj den (prime_power_covering isomorphism_property_F five_hypotheses_imply_coprime_valuation_property al z₀.up hr le_rfl))) (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.prime_predicate_of (lie_main_result _ _ _ _ o m _ z₀).2)
    (fast_growing_bounds_algebraic.M.prime_predicate_of (auxiliary_hypotheses_imply_inductive_hypothesis _ _ _ _ o m _ z₀).2.1)) (fast_growing_bounds_algebraic.M.isUnit'_conj (fixed_point_neighborhood_convergence D _ 𝔱 _ T o m _ fin2_to_int_embedding.up z₀) (fast_growing_bounds_algebraic.M.valuation_from_predicate xs.scaled_y0))))
    fun p v hp ⟨⟨p_lifts_to_ring, den, K⟩, ⟨⟨G, commutator_x, op, _, op'⟩, theta_log_map⟩, etale_and_subring, one_point_to_k⟩ => ?_
  obtain ⟨Δ, -, g, -⟩ := (auxiliary_hypotheses_imply_inductive_hypothesis _ _ _ _ o m _ z₀).1 r (3 * n) ⊤
  have K₀ := K Δ fun η k => ((g η).1 k).1
  replace den := den Δ x g rfl one_point_to_k
  have top : ∀ η ∈ Δ, invariant_submodule_eigenvalue_condition r (3 * n) ⊤ (o.mat η) := fun η k => ⟨(g η).1 k, fun _ _ => trivial, fun a h => by
    rw [show a = 0 from L.ad_trivial_kernel D.mem (ext_iff_mulVec.2 fun z => by rw [L.ad_antisymmetric_simultaneous_diagonalization_lie, L.mem_iff_ad_zero.1 h z trivial, neg_zero, zero_mulVec]), mulVec_zero]⟩
  have out : ∀ {U} {Q : sq_matrix D.n ℚ → Prop}, (∃ α, invariant_submodule_eigenvalue_condition r (3 * n) U α ∧ Q α) → ∃ j α, multiplier_structure D D (r ^ j) α ∧ Eqv r (3 * n) α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
      (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ Q α := fun ⟨α, ⟨⟨⟨j, a⟩, b⟩, c, d⟩, e⟩ =>
    ⟨j, α, a, b, c, fun z h => d z (L.mem_iff_ad_zero.2 fun x k => by rw [L.ad_antisymmetric_simultaneous_diagonalization_lie, h x k, neg_zero]), e⟩
  have two : ∀ U, good_submodule_condition (o.pr x) 𝔱 U → ∀ A, OpSubgroupStructure m A → m.frame_structure_pade_approximation_main v.V A → ∀ O O', opaque_structure_prop v o m A O → opaque_structure_prop v o m A O' → (∃ y ∈ D.shifted_set U (o.pr x), y ∈ O) →
      (∃ y ∈ D.shifted_set U (o.pr x), y ∈ O') → ∃ α, invariant_submodule_eigenvalue_condition r (3 * n) U α ∧ transpose_2 α (o.pr x) ∈ O ∧ transpose_2 α (o.pr x) ∈ O' := by
    rintro U rk A l e O O' h h' ⟨y, w, a⟩ ⟨y', w', a'⟩
    obtain ⟨-, Δ, -, g⟩ := (auxiliary_hypotheses_imply_inductive_hypothesis _ _ _ _ o m _ z₀).1 r (3 * n) U
    have K := K Δ fun η k => ((g η).1 k).1.1
    obtain ⟨z, j, f, b, P, rfl, d, u, k⟩ := cocycle_ray_open commutator_x K one_point_to_k submatrix_reindex h a ((p_lifts_to_ring ⟨U, rk⟩).1 _ w)
    obtain ⟨z', j', f', b', P', rfl, d', u', k'⟩ := cocycle_ray_open commutator_x K one_point_to_k submatrix_reindex h' a' ((p_lifts_to_ring ⟨U, rk⟩).1 _ w')
    obtain ⟨η, s, t, t'⟩ := adic_complete_add_hom_zero K one_point_to_k b b' d d' fun t => by
      have i := (secondary_main_result_valuation_bound_substitution T m _ p G A l.1 l.2.1 e).1
      obtain ⟨_, rfl | rfl, q, -⟩ := (p_lifts_to_ring ⟨U, rk⟩).2 Δ j j' g f (mem_BV_of_le bot_le b) f' (mem_BV_of_le bot_le b') d d' (fun y I τ c => ⟨i y I τ c f b, i y I τ c f' b'⟩) t
      exacts [u.not_lt (q z P w), u'.not_lt (q z' P' w')]
    exact ⟨_, (g η).1 s, k η s t, k' η s t'⟩
  refine ⟨⟨fun k h h' d d' ⟨y, _, a⟩ ⟨y', _, a'⟩ => out ?_, fun U rk => ⟨fun k h h' d d' a a' => out ?_, (p_lifts_to_ring ⟨U, rk⟩).1⟩⟩,
    fun M cp U u i f f' b b' e a a' => out ?_⟩
  · obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := cocycle_ray_open commutator_x K₀ one_point_to_k submatrix_reindex (op k h d) a (a.imp fun _ => And.left)
    obtain ⟨z', j', f', b', P', rfl, c', u', k'⟩ := cocycle_ray_open commutator_x K₀ one_point_to_k submatrix_reindex (op _ h' d') a' (a'.imp fun _ => And.left)
    obtain ⟨η, s, t, t'⟩ := adic_complete_add_hom_zero K₀ one_point_to_k b b' c c' fun t => by
      have n : ∀ f (b : f ∈ m.B v.V m.Γ) z, m.triplet_structure v.V z → ⟨f, (integral_basis_decomposition_holds_valuation_bound_substitution T m _ p G).1.le b⟩ ∈ m.closure_transfer_across_spans v.V ⊤ → v.V.valuation (T.ev z f) < 1 := fun f b z P s =>
        (conclusion_3 T m _ p G).1 f (mem_BV_of_le bot_le b) (fun w W => (W _).2.2 s) z P
      obtain ⟨_, _, _, _, h_mu_property⟩ := G.2
      exact (h_mu_property.p_prime_in_ring.mem_or_mem (den (⟨f, _⟩ * ⟨f', _⟩) t)).elim (fun s => u.not_lt (n f b z P s)) fun s => u'.not_lt (n f' b' z' P' s)
    exact ⟨_, top η s, product_closed_in d' (k η s t) (k' η s t')⟩
  · obtain ⟨A, i, l, -⟩ := theta_log_map 1 0 (Nat.coprime_one_left p)
    have w : ∀ O, opaque_structure_prop v o m m.Γ O → opaque_structure_prop v o m A O := fun O h x P a => (h x P a).imp fun _ => .imp fun _ => .imp_left (mem_BV_of_le l.2.1)
    exact (two U rk A l (etale_and_subring 1 0 A (Nat.coprime_one_left p) i) _ _ (w _ (op k h d)) (w _ (op k h' d')) a a').imp fun _ t => ⟨t.1, product_closed_in d' t.2.1 t.2.2⟩
  obtain ⟨A, s, l, -⟩ := theta_log_map M 0 cp
  have E := etale_and_subring M 0 A cp s
  have op := (op' M 0 A cp s E).2.2 i
  obtain rfl | rk := u
  · obtain rfl := e rfl
    obtain ⟨y, -, a⟩ := a
    obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := cocycle_ray_open commutator_x K₀ one_point_to_k submatrix_reindex (op _ b) a ⟨i, a.1⟩
    obtain ⟨η, s, t, -⟩ := adic_complete_add_hom_zero K₀ one_point_to_k b b c c fun t => by
      have b := mem_BV_of_le bot_le (mul_mem b b)
      have := (conclusion_3 T m _ p G).1 _ b (((conclusion_3 T m _ p G).2 Δ x K₀ (cone_measure_le_p lv is g) one_point_to_k den).1 _ b t) z P
      simp [u] at this
    exact ⟨_, top η s, (k η s t).1, by rw [map_mul, (k η s t).2, one_mul]⟩
  · exact (two U rk A l E _ _ (op f b) (op f' b') a a').imp fun _ t => ⟨t.1, t.2.1.1, by rw [map_mul, t.2.1.2, t.2.2.2, one_mul]⟩
end almost_complex_lattice_automorphic.valuation_frobenius_approximation.differentiability_determinant
namespace almost_complex_lattice_automorphic.transfer_structure_and_integral_closure.valuation_ring_existence
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.valuation_frobenius_approximation.differentiability_determinant
open matrix_degree_bounded (transcendental_witness multiplier_structure toroidal_decomposition_data admissible_moduli has_good_index)
variable {D : data_bundle_almost_complex_lattice_automorphic} {p M N : ℕ} {v : transcendental_witness p} {V : ValuationSubring ℂ} {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {𝔱 : nat_le_mul_class D.n}
theorem property_transfer_5 {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (ta : torus_eigenvalue_factorization_condition) (div : valuation_bound_under_galois) (den : nullstellensatz_closure) (to_witness : valuation_frobenius_approximation.measurable_bounded_measurable_bounded_integrability.primitive_root_conjugation) (main_result_step_three : fast_growing_bounds_algebraic.M.m_def_11 ℱ S) (nb : fast_growing_bounds_algebraic.M.m_def_7 ℱ) (tor : fast_growing_bounds_algebraic.M.existence_x ℱ)
    (gp : fast_growing_bounds_algebraic.M.gl_n_over_l ℱ S) (five_hypotheses_imply_coprime_valuation_property : fast_growing_bounds_algebraic.M.coprime_valuation_property ℱ S) (lie_main_result : fast_growing_bounds_algebraic.M.m_def_5 ℱ S) : fast_growing_bounds_algebraic.M.m_def_13 (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  intro D 𝔱 ρ C M T o m R real_span_lie z₀
  obtain ⟨M0, block_matrix_type, is, _, _⟩ := z₀.exists_witness_bounded_search_witness
  have := isomorphism_property_F.prod_pow_units z₀.sd.1
  have on := real_span_lie.1
  obtain ⟨d, x, _, d0, one_point_to_k, xs, h⟩ := main_result_step_three D 𝔱 ρ C M T o m R real_span_lie z₀
  have r' := xs.proportional_entries_from
  obtain ⟨_, -, ta⟩ := ta D 𝔱 ρ C M T o m on M0 block_matrix_type is x one_point_to_k
  refine fast_growing_bounds_algebraic.M.transfer_bounded_integer_matrix_constructions (gp D 𝔱 ρ C M T o m R real_span_lie z₀) fun r _ hr _ gp => ?_
  have := isomorphism_property_F.prod_pow_units (show 65536 ≤ r by omega)
  refine fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.finite_dim_number_field_valuation (ℱ R))
    (tor D _ 𝔱 (M * d) (ℱ (ℱ R)) (real_span_lie.f_preserves_bound z₀.sd).up (Nat.mul_pos M0 d0) (isomorphism_property_F.mul _))) (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.finite_index_pow_mem isomorphism_property_F r D.n hr.pos) (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.valuation_from_predicate h)
      (fast_growing_bounds_algebraic.M.valuation_from_predicate (nb D 𝔱 ρ M R z₀.sd real_span_lie z₀.tower_10_pow_100))) (fast_growing_bounds_algebraic.M.prime_predicate_of gp)) (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.prime_predicate_of (five_hypotheses_imply_coprime_valuation_property D C M T o m R z₀)) (fast_growing_bounds_algebraic.M.prime_predicate_of (lie_main_result D C M T o m R z₀).2))))) ?_
  rintro p v hp ⟨⟨sp, tr⟩, al, ⟨⟨⟨G, cp, pt, n1, h⟩, nb⟩, gp⟩, iterate_f_bound, -, commutator_x, -⟩ Δ y to_onnf_abbrev one_point_to_pair_snd nonvanishing_specialization_derivation_wronskian_galois_invariance
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (integral_eigenvalue_implies_lattice ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r₀, R⟩ := field_ring_existence G
  obtain ⟨s, Φ, φ, f, -⟩ := h sp v.lt κ r₀ δ R h'
  have fintype_index : ∀ j, fintype_index m m (δ j)⁻¹ ≤ p + 1 := fun j => (is_vanishing_on_set.six_zero_instance hp (n1 (ρ.J (j.cast o.can.2)))).1 _ (by
    simpa only [Set.mem_preimage, one_mul, mul_one] using (nb _).2 v.lt 1 1 1 _ p.coprime_one_left (positive_d D) (mul_one _)
      (Commute.one_left _) (divisor_inheritance (by simp) (h' j)))
  have cr : ∀ j, main_hypothesis_bundle_derivations_valuations_frobenius m m v.V p (s j) (δ j) (Φ j) := fun j => by
    obtain ⟨t, l, l1, choice_q_H_pi_bound, m_divisible_by_three, -⟩ := ta (δ j) (h' j).2.1
    obtain ⟨i, z⟩ := zeta_one_nonzero m (δ j • x)
    have q := ev_smul_eq_mul_valuation_integral_closure_galois (m := m) t (δ j • x) i
    have q' := ev_smul_eq_mul_valuation_integral_closure_galois (m := m) (s j) (δ j • x) i
    rw [m_divisible_by_three] at q
    rw [(f.fix.2 j).1, q] at q'
    have lv : ∀ i, v.V.valuation (l (ρ.J i)) = if i = j.cast o.can.2 then v.V.valuation p else 1 := fun i => by
      have := (h' j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
        rw [ρ.wt]; simp [eq_comm]) (l1 _)
      split_ifs at this ⊢ <;> simpa using this
    refine ⟨⟨o.can.1, G, G, cp⟩, ⟨(f.pf j).pb, ?_⟩, fintype_index j⟩
    rw [← mul_right_cancel₀ z q']
    refine ⟨?_, by simpa [lv] using congrArg v.V.valuation choice_q_H_pi_bound⟩
    rw [eq_div_of_mul_eq z q.symm, ← inv_inv (δ j), ← rho_ev_commute]
    exact div_mem (r' _) (proportional_entries_from r' _)
  obtain ⟨Δ', le, 𝒦, 𝒥, g, l⟩ := gp δ Δ to_onnf_abbrev fun j => ⟨divisor_inheritance (dvd_mul_right M d) (h' j),
    div T m m v.V p _ _ _ x (cr j) ⟨pt, (f.fix.2 j).1.symm ▸ pt⟩⟩
  have bounded_of_succ := den T m m v.V p κ κ r₀ r₀ G G R R cp x s δ Φ φ Δ' 𝒦 𝒥 f r' (fun η a => by
    obtain ⟨j, k⟩ := ((to_onnf_abbrev η).1 (le a)).1
    refine iterate_f_bound (fun _ α c k ⟨_, i⟩ => ?_) _ (coprime_from_set_membership hp (al j)) (.inl (al j)) η k η (Subgroup.mem_zpowers η)
    obtain ⟨x', e⟩ : matrix_degree_bounded.transpose_2 α c ∈ Set.range o.pr := o.im.1.ge (k.2.1.2 c i.1)
    exact e ▸ (commutator_x x').2 (annihilator_is_zero cp x')) g fintype_index fun j => ⟨(l j).1, to_witness T m v.V p G _ (l j).1 (l j).2⟩
  obtain ⟨t, rfl⟩ := (o.im.2 x y).1 (one_point_to_k.trans one_point_to_pair_snd.symm)
  refine fun a va => bounded_of_succ a fun η k u u1 => ?_
  have := va η (le k) (u * t⁻¹) (by simp [u1, normalize_unit_evaluation pt nonvanishing_specialization_derivation_wronskian_galois_invariance])
  rwa [T.mapped_G_satisfies_condition, mul_smul, inv_smul_smul] at this
end almost_complex_lattice_automorphic.transfer_structure_and_integral_closure.valuation_ring_existence
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation
open Matrix MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate toroidal_decomposition_data good_submodule_condition growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2 tower_10_pow_100 admissible_moduli has_good_index matrix_inverse_data multiplicative_submultiplicative shift_le_out submodule_extension_structure ramification_controlled_set chain_and_tails_property mellin_transform_zeta nonvanishing_existence valuation_uniqueness_implies_alpha_existence span_condition_with_coprimality_and_red)
theorem property_transfer_4 {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (h_intro_70 : good_point_characterization_derivations_valuations_frobenius) (hRA : uniformly_expressible_family) (hr_applied : basis_diagonalization) (h_solution_mod : p_adic_multiplicativity_property_valuation_frobenius_approximation) (h_assumption_4 : fast_growing_bounds_algebraic.M.existence_x ℱ) (h_intro_117 : fast_growing_bounds_algebraic.M.prime_lifting_property ℱ S) (h_m_def : fast_growing_bounds_algebraic.M.m_def_5 ℱ S)
    (h_assumption_3 : fast_growing_bounds_algebraic.M.valuation_and_prime ℱ) (h_41 : fast_growing_bounds_algebraic.M.m_def_3 ℱ S) (h_intro_9 : fast_growing_bounds_algebraic.M.auxiliary_predicate_property ℱ S) (obtain_result_7 : fast_growing_bounds_algebraic.M.parametrized_property ℱ S) : fast_growing_bounds_algebraic.M.hensel_lifting_etale (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  intro D c 𝔱 M T o m R fin2_to_int_embedding z₀
  have := isomorphism_property_F.prod_pow_units fin2_to_int_embedding.1.1
  have h_growth_conditions_2 := fin2_to_int_embedding.2.1
  obtain ⟨r, -, hr, -, l, h_aeval_nonzero⟩ := h_assumption_3.ex (obtain_result_7 D c 𝔱 M T o m R fin2_to_int_embedding z₀) (ℱ R)
  have := isomorphism_property_F.mono l
  have combined_height_2 := h_intro_117 D _ M T o m (ℱ (ℱ (ℱ R))) z₀.up c 𝔱 r fin2_to_int_embedding.up (h_intro_9 D _ c 𝔱 R rfl fin2_to_int_embedding).up hr (by omega) h_aeval_nonzero.up
  obtain ⟨x, hxc, xs⟩ := (h_m_def D _ M T o m R z₀).1 c (hr_applied D c 𝔱 h_growth_conditions_2).1 fin2_to_int_embedding.2.2.1
  have hxQ := xs.proportional_entries_from
  have h_divisibility_3 := (h_solution_mod D c 𝔱 h_growth_conditions_2).1
  have hL := h_41 D _ M T o m R z₀
  refine fast_growing_bounds_algebraic.M.isUnit'_monotone (fast_growing_bounds_algebraic.M.isUnit'_conj (fast_growing_bounds_algebraic.M.isUnit'_conj combined_height_2 (h_assumption_4 D c 𝔱 3 R fin2_to_int_embedding three_pos (by omega))) (fast_growing_bounds_algebraic.M.unit_predicate_implies_finite_dim_field_lift
    (fast_growing_bounds_algebraic.M.dense_intersection (h_m_def D _ M T o m R z₀).2 (fast_growing_bounds_algebraic.M.dense_intersection hL.2.1 (fast_growing_bounds_algebraic.M.dense_intersection (hL.2.2 c 𝔱 fin2_to_int_embedding) (fast_growing_bounds_algebraic.M.ab_iff_val_membership xs.scaled_y0)))))) ?_
  rintro p v - ⟨⟨hb, ht⟩, hgd, linear_le_tower, h_witness_50, existence_special_eigenvector⟩ N j A hN hA
  obtain ⟨δ', h_delta_prime_bound⟩ := ht _ h_divisibility_3
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := h_delta_prime_bound.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (h_intro_70 T m v.V p hgd.1 x).1 existence_special_eigenvector
  obtain ⟨s, Φ, log_height_bound_10, -⟩ := hb δ x I τ h_delta_prime_bound hxc hxQ hτ
  obtain ⟨A', hA', h_fderiv_dot, -⟩ := linear_le_tower N j hN
  have exp_cancel : A = A' := Subgroup.ext fun g => (hA g).trans (hA' g).symm
  subst exp_cancel
  exact hRA T m v.V p hgd.1 s δ Φ x I τ A log_height_bound_10 h_fderiv_dot (h_witness_50 N j A δ hN hA h_delta_prime_bound)
end almost_complex_lattice_automorphic.valuation_frobenius_approximation
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv toroidal_decomposition_data growth_param_conditions map_int_to_rat transpose_2 has_good_index)
theorem property_transfer_3 {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (h_intro_70 : good_point_characterization_derivations_valuations_frobenius) (h_bound_52 : opaque_monotone_property_definition) (al : fast_growing_bounds_algebraic.M.is_valid_section ℱ S) (h_intro_117 : fast_growing_bounds_algebraic.M.prime_lifting_property ℱ S) (h_m_def : fast_growing_bounds_algebraic.M.m_def_5 ℱ S) (h_assumption_3 : fast_growing_bounds_algebraic.M.valuation_and_prime ℱ)
    (h_41 : fast_growing_bounds_algebraic.M.m_def_3 ℱ S) (h_intro_9 : fast_growing_bounds_algebraic.M.auxiliary_predicate_property ℱ S) (h_intro_ctx_2 : fast_growing_bounds_algebraic.M.coprime_valuation_property ℱ S) (obtain_result_7 : fast_growing_bounds_algebraic.M.parametrized_property ℱ S) (h_intro_var_47 : fast_growing_bounds_algebraic.M.hensel_lifting_etale ℱ S) (density_of_good_elements : fast_growing_bounds_algebraic.M.delta_existence_property_bounded_integer_matrix_constructions ℱ S) : fast_growing_bounds_algebraic.M.strong_frobenius_property (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  intro D 𝔱 T o m x R fin2_to_int_embedding z₀ xs m₀ hm₀ weight_div_mul_left
  have := isomorphism_property_F.prod_pow_units fin2_to_int_embedding.1.1
  have hxQ := xs.proportional_entries_from
  have h_finset_exists_2 := density_of_good_elements D _ 𝔱 R fin2_to_int_embedding m₀ hm₀ weight_div_mul_left
  obtain ⟨r, -, hr, _, l, map_r_eq_s, norm_quotient_ge_one⟩ := h_assumption_3.ex (fast_growing_bounds_algebraic.M.isUnit'_conj h_finset_exists_2.2 (obtain_result_7 D _ 𝔱 3 T o m R fin2_to_int_embedding z₀)) (ℱ R)
  have := isomorphism_property_F.mono l
  have := isomorphism_property_F.mul R (a := 3) (c := m₀)
  have combined_height_2 := h_intro_117 D _ 3 T o m (ℱ (ℱ (ℱ R))) z₀.up _ 𝔱 r fin2_to_int_embedding.up (h_intro_9 D _ _ 𝔱 R rfl fin2_to_int_embedding).up hr (by omega) norm_quotient_ge_one.up
  have hL := h_41 D _ 3 T o m R z₀
  obtain ⟨Δ, -, hΔ, -⟩ := hL.1 r 3 𝔱
  have hR := fast_growing_bounds_algebraic.M.monotone_up_bounded_integer_matrix_constructions (b := fast_growing_bounds_algebraic.iterate_99 ℱ R) (fast_growing_bounds_algebraic.M.isUnit'_conj map_r_eq_s (fast_growing_bounds_algebraic.M.isUnit'_conj combined_height_2 (fast_growing_bounds_algebraic.M.isUnit'_conj (h_intro_var_47 D _ 𝔱 3 T o m R fin2_to_int_embedding z₀) norm_quotient_ge_one)))
  refine ⟨r, by omega, hr, Nat.not_dvd_of_pos_of_lt (by omega) (by omega), fast_growing_bounds_algebraic.M.ab_monotone_implication (fast_growing_bounds_algebraic.M.dense_intersection hR (fast_growing_bounds_algebraic.M.dense_intersection h_finset_exists_2.1 (fast_growing_bounds_algebraic.M.dense_intersection (h_m_def D _ 3 T o m R z₀).2
    (fast_growing_bounds_algebraic.M.dense_intersection hL.2.1 (fast_growing_bounds_algebraic.M.dense_intersection (h_intro_ctx_2 D _ 3 T o m R z₀) (fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.closedness_under_twist al rfl fin2_to_int_embedding.1) (fast_growing_bounds_algebraic.M.dense_intersection (fast_growing_bounds_algebraic.M.ab_iff_val_membership xs.scaled_y0) (fast_growing_bounds_algebraic.M.large_prime_predicate r)))))))) ?_⟩
  rintro p v hp ⟨mul_inv_cancel_3, hunr, ⟨hgd, h_poly_comb, -⟩, linear_le_tower, hkp, implies_hecke_eigenvec_and_sl2_triple_3, existence_special_eigenvector, hpr⟩
  refine ⟨hunr, fun h1 => ?_⟩
  obtain ⟨⟨δ', hS2⟩, hb, he, hd⟩ := mul_inv_cancel_3 h1
  have h_t_eq_s : weight_decomposition_data v (o.pr x) 𝔱 δ' := triple_step_reduction hS2.opaque_composition_claim
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := h_t_eq_s.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (h_intro_70 T m v.V p hgd x).1 existence_special_eigenvector
  obtain ⟨s, Φ, log_height_bound_10, -⟩ := hb δ x I τ h_t_eq_s rfl hxQ hτ
  refine ⟨δ, hS2, ⟨hgd, ?_, ?_, ?_, ⟨s, Φ, I, τ, log_height_bound_10⟩, ?_⟩⟩
  · intro M' A hM' term_jnpmxa h_pos_zero_two
    obtain ⟨A', hA', h_fderiv_dot, -⟩ := linear_le_tower M' 0 hM'
    refine h_bound_52 T m v.V p hgd A A' h_fderiv_dot (he M' 0 A' hM' hA') (fun g hg => ?_) term_jnpmxa
    obtain ⟨γ, hγ, h_n_2⟩ := (hA' g).1 hg
    exact h_pos_zero_two g γ (denominator_divisibility 3 M' hγ.1) h_n_2
  · intro d g hd l_maps_to_zero
    exact (hkp implies_hecke_eigenvec_and_sl2_triple_3 d hd (Or.inr fun N A hN hA => he N 0 A hN hA) g l_maps_to_zero g (Subgroup.mem_zpowers g)).1
  · intro g y hy
    obtain ⟨d, hdk⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    have h2 := implies_hecke_eigenvec_and_sl2_triple_3 d _ _ hdk ((h_poly_comb y).2 ⟨1, by simpa using hy⟩)
    rw [← o.eqv g y] at h2
    exact (h_poly_comb (g • y)).1 h2
  · refine ⟨Δ, fun g hg => ?_, hd Δ x hΔ rfl existence_special_eigenvector⟩
    obtain ⟨⟨j, hj⟩, hq⟩ := (hΔ g).1 hg
    refine ⟨r ^ (j + 1), Nat.Coprime.pow_left _ ((Nat.coprime_primes hr hp).2 hpr.ne), ?_, equiv_power_preservation hq⟩
    rw [pow_succ]
    exact relation_mul_preservation hj hr.pos
end almost_complex_lattice_automorphic.valuation_frobenius_approximation
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.bounded_integral_element_bounds
open almost_complex_lattice_automorphic.cell_lifting_data.T
theorem property_transfer {ℱ : ℕ → ℕ} {S : zeta_measure_structure} (isomorphism_property_F : fast_growing_bounds_algebraic.fast_growing_structure ℱ) (property_embedding_monotone_in_R : fast_growing_bounds_algebraic.M.consequences ℱ) (nm : fast_growing_bounds_algebraic.M.m_def ℱ S) (h_main_result_15 : fast_growing_bounds_algebraic.M.divisibility_and_coprime_property ℱ S) : fast_growing_bounds_algebraic.M.existence_of_c_n (fast_growing_bounds_algebraic.iterate_99 ℱ) S := by
  classical
  intro D R s₀ ite_choice
  have := isomorphism_property_F.prod_pow_units s₀.1
  obtain ⟨𝔱, b⟩ := (property_embedding_monotone_in_R D R s₀).2 ite_choice
  have h := fun p (hp : Nat.Prime p) n => (h_main_result_15 D _ 𝔱 _ b).1 p hp (not_le.1 (mt hp.dvd_factorial.2 n))
  have triangular_action_conditions := Nat.factorial_pos (ℱ (ℱ R))
  have l1 := isomorphism_property_F.bounded_factorial_instance (ℱ (ℱ R)) le_rfl
  have := isomorphism_property_F.mul (ℱ (ℱ (ℱ R))) (a := 3) (c := (ℱ (ℱ (ℱ R))))
  have choice_q_H_pi_bound := (nm D _ R rfl s₀ 3 fast_growing_bounds_algebraic.M.compatible_structure_from_base).r
  generalize Nat.factorial (ℱ (ℱ R)) = N₀ at h triangular_action_conditions l1
  generalize S.C D = C at h choice_q_H_pi_bound ⊢
  refine ⟨N₀ + C.r 3 + 3, by omega, fun y k η hi ⟨eta_pos, s, s0, hs⟩ => ?_⟩
  have := hi.2.1
  let a : Fin (C.r 3) → k := fun i => ⟨s * C.θ 3 y i, (hs i).1⟩
  let F := Finset.univ.filter fun i => C.θ 3 y i ≠ 0
  have tuple_x : ((∏ i ∈ F, a i : k) : ℂ) = ∏ i ∈ F, s * C.θ 3 y i := map_prod k.val a F
  obtain ⟨r, height_zero_real, bool_flag_fin4, uniform_exponent_for_power_equality_in_number_fields⟩ := p_adic_norm_formula k (∏ i ∈ F, a i) (Finset.prod_ne_zero_iff.2 fun i m z =>
    mul_ne_zero s0 (Finset.mem_filter.1 m).2 (congrArg Subtype.val z)) (by rw [tuple_x]; exact IsIntegral.prod _ fun i _ => (hs i).2.1)
    (B := Real.exp η ^ C.r 3) fun σ => by
      rw [tuple_x, map_prod, norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (hs i).2.2 σ).trans ?_
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ (Real.one_le_exp eta_pos) (F.card_le_univ.trans (Fintype.card_fin _).le)
  refine ⟨N₀ * r, mul_pos triangular_action_conditions height_zero_real, ?_, fun N q O σ u N' q' nd al lt iterated_f_final_property _ mk => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 triangular_action_conditions.ne') (Nat.cast_ne_zero.2 height_zero_real.ne')]
    refine (add_le_add (Real.log_le_self N₀.cast_nonneg) ((Real.log_le_log (Nat.cast_pos.2 height_zero_real) bool_flag_fin4).trans_eq ?_)).trans (property_C_monotone _ _ _ eta_pos)
    rw [Real.log_pow, Real.log_pow, Real.log_exp]
  have product_height := (C.base 3 three_pos dvd_rfl).1.model
  have u1 : ∀ i, C.θ 3 y i ≠ 0 → O.valuation (s * C.θ 3 y i) = 1 := fun i z => val_phi_finset_prod O F _ (fun i => (hs i).2.1)
    (by rw [← tuple_x]; exact uniform_exponent_for_power_equality_in_number_fields O (valuation_of_coprime_natural_number_valuation_galois_descent O q' lt fun d => nd (d.mul_left _))) i (Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩)
  obtain ⟨i, z⟩ := Function.ne_iff.1 (product_height.ne y hi.1)
  obtain ⟨T, t, poly_size_bound⟩ := product_height.Z_F_family y hi.1
  have w : ∀ j, O.valuation (C.θ 3 y j / C.θ 3 y i) = O.valuation (s * C.θ 3 y j) := fun j => by
    rw [← mul_div_mul_left _ _ s0, map_div₀, u1 i z, div_one]
  exact (h q q' (fun d => nd (d.mul_right _)) O lt lt N ⟨N', al⟩ k σ y u hi.2.2.2 (fun x m c => iterated_f_final_property x m (c.restrictScalars ℚ))
    ⟨i, hi.1, z, fun j => (O.valuation_le_one_iff _).1 ((w j).trans_le ((O.valuation_le_one_iff _).2 (integral_implies_mem_R O (hs j).2.1))), T, t,
      fun j m => (w j).trans (u1 j (Finset.prod_ne_zero_iff.1 poly_size_bound j m))⟩ mk).1
end almost_complex_lattice_automorphic.valuation_frobenius_approximation.bounded_integral_element_bounds
