module
public import Proofs.period_pair_c4_c6_invariants
public import Proofs.lattice_torsion_height
public import Proofs.weierstrass_torsion_determinant
public import Proofs.p_torsion_lift
public import Proofs.period_pair_torsion_points
public import Proofs.torsion_algebraicity
public import Proofs.alg_closed_ring_hom_surj
public import Proofs.algebraic_closure_automorphism
public import Proofs.complex_mult_integer
public import Proofs.torsion_height_bounds
public import Proofs.zeta_eisenstein_identities
public import Proofs.gl2_subgroup_dichotomy

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix NumberField Module IntermediateField Polynomial Topology
open scoped MatrixGroups Classical

namespace modular_forms_core.C
variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]

theorem primitive_root_extension_exists (h : ¬(p : ℤ) ∣ discr F) {ζ ξ : AlgebraicClosure F} (z : IsPrimitiveRoot ζ p) (x : IsPrimitiveRoot ξ p) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ξ := by
  have pp : p.Prime := Fact.out
  have i : IsIntegral F ζ := Algebra.IsIntegral.isIntegral ζ
  have := adjoin.finiteDimensional i
  have : NumberField F⟮ζ⟯ := .of_module_finite F _
  have z' : IsPrimitiveRoot (AdjoinSimple.gen F ζ) p := z.of_map_of_injective (f := algebraMap F⟮ζ⟯ _) Subtype.val_injective
  have := z'.intermediateField_adjoin_isCyclotomicExtension ℚ
  have := IsCyclotomicExtension.isGalois {p} ℚ ℚ⟮AdjoinSimple.gen F ζ⟯
  let e := (IsScalarTower.toAlgHom ℚ F F⟮ζ⟯).equivFieldRange
  have d := (linearDisjoint_of_isGalois_isCoprime_discr F⟮ζ⟯ ℚ⟮AdjoinSimple.gen F ζ⟯
    (IsScalarTower.toAlgHom ℚ F F⟮ζ⟯).fieldRange (by
      rw [IsCyclotomicExtension.Rat.discr_prime p, ← discr_eq_discr_of_algEquiv F e]
      exact (isCoprime_one_left.neg_left.pow_left).mul_left
        (((Nat.prime_iff_prime_int.1 pp).irreducible.coprime_iff_not_dvd.2 h).pow_left))).finrank_sup
  have le := d ▸ (ℚ⟮AdjoinSimple.gen F ζ⟯ ⊔ (IsScalarTower.toAlgHom ℚ F F⟮ζ⟯).fieldRange).toSubmodule.finrank_le
  rw [IsCyclotomicExtension.Rat.finrank p, ← e.toLinearEquiv.finrank_eq, ← finrank_mul_finrank ℚ F F⟮ζ⟯, mul_comm,
    adjoin.finrank i] at le
  have r : ∀ {ξ : AlgebraicClosure F}, IsPrimitiveRoot ξ p → aeval ξ (cyclotomic p F) = 0 := fun x => by
    rw [aeval_def, ← eval_map, map_cyclotomic]; exact x.isRoot_cyclotomic pp.pos
  refine minpoly.exists_algEquiv_of_root' i.isAlgebraic ?_
  rw [← eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic i) (cyclotomic.monic p F) (minpoly.dvd F ζ (r z))
    (by rw [natDegree_cyclotomic]; exact le_of_mul_le_mul_left le finrank_pos)]
  exact r x

theorem int_valuation (hΔ : W.Δ ≠ 0) (b : elliptic_curve_torsion_height.growth_param_conditions W p) (h : ¬(p : ℤ) ∣ discr F) : elliptic_curve_torsion_height.normalization_structure W p := by
  obtain ⟨e, i, a, b⟩ := b
  refine ⟨e, i, a, fun g => ?_⟩
  obtain ⟨r, hr⟩ := galois_representation_from_torsion_valuation_height_bounds_5_2 F W p e ⟨i, a⟩
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) p
  obtain ⟨σ, s⟩ := primitive_root_extension_exists h z (z.pow_of_coprime _ (ZMod.val_coe_unit_coprime (GeneralLinearGroup.det g)))
  have d : (r σ).1.det = g.1.det := ZMod.val_injective p (z.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    ((from_hypotheses_valuation_height_bounds_5 (uniformization_from_finiteness_valuation_height_bounds_5_2 weierstrass_p_main_result) p_torsion_product_number_field_valuation_height_bounds_5_2 F W p hΔ e ⟨i, a⟩ ζ z σ _ (hr σ)).symm.trans s))
  obtain ⟨σ', s'⟩ := b ⟨g.1 * (r σ)⁻¹.1, by rw [det_mul, ← d, ← det_mul]; simp⟩
  refine ⟨σ' * σ, fun v => ?_⟩
  have m : ∀ T, elliptic_curve_torsion_height.base_tag_true W (σ' * σ) T = elliptic_curve_torsion_height.base_tag_true W σ' (galois_action_on_weierstrass_points W σ T) := fun T => by cases T <;> rfl
  rw [m, hr, s', mulVec_mulVec]
  simp

theorem equivariance_of_ring_homomorphism {σ : ℂ ≃+* ℂ} {τ : ℍ} {M φ : mat2_zmod_p p} {t : ZMod p} (c : no_nontrivial_self_pairs τ) (j : σ (modular_j_invariant_ratio τ) = modular_j_invariant_ratio τ)
    (u : IsUnit M.det) (h : ∀ a ≠ 0, σ (scaled_weierstrass_triple 0 p a τ) = scaled_weierstrass_triple 0 p (M *ᵥ a) τ) (k : M * φ = t • (φ * M)) :
    is_g_invariant_measurable σ τ φ := by
  obtain ⟨w, e⟩ := IsAlgClosed.exists_pow_nat_eq (discriminant_j_invariant τ) (n := 6) (by omega)
  obtain ⟨P, rfl⟩ : ∃ P : dual_pair_separation, P.τ = τ := ⟨⟨τ, w, e⟩, rfl⟩
  obtain ⟨P', t', h₄, h₆⟩ := galois_action_preserves_period_pair j
  refine ⟨P, P', M, t, rfl, t', ⟨h₄, h₆, u, fun a a0 => ?_⟩, k⟩
  have := h a a0
  rw [eisenstein_series_relation_c4_c6, ← t', eisenstein_series_relation_c4_c6, ← h₄, ← h₆] at this
  simpa [(c4_c6_nonzero c).1, (c4_c6_nonzero c).2] using this

theorem lift_to_away_den (hΔ : W.Δ ≠ 0) (c : elliptic_curve_torsion_height.no_nontrivial_self_pairs W) : ∃ (f : AlgebraicClosure F →+* ℂ) (τ : ℍ)
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (r : _ →* GL (Fin 2) (ZMod p)), full_p_torsion_embedding W p e ∧
    (∀ g v, galois_action_on_weierstrass_points W g (e v) = e ((r g).1 *ᵥ v)) ∧ ∀ (K : IntermediateField F (AlgebraicClosure F)) φ, φ ≠ 0 →
      φ.trace = 0 → (∀ g ∈ K.fixingSubgroup, ∃ t : ZMod p, (r g).1 * φ = t • (φ * (r g).1)) →
      good_ordinary_point (f.comp (algebraMap K _)) τ φ := by
  obtain ⟨ι⟩ : Nonempty (F →+* ℂ) := inferInstance
  obtain ⟨f, rfl⟩ := gen_sub_iterate ι
  have D : (W.map (f.comp (algebraMap F _))).Δ ≠ 0 := by rw [W.map_Δ]; exact (_root_.map_ne_zero _).2 hΔ
  obtain ⟨Λ, e_map_i_idempotent, hΛ, im, i, a, x⟩ := p_torsion_injection_weierstrass existence_of_period_pair_valuation_height_bounds_5_3 (uniformization_from_finiteness_valuation_height_bounds_5_2 weierstrass_p_main_result) _ D p
  obtain ⟨e, he, b⟩ := p_torsion_lift_to_base_change W f p e_map_i_idempotent i a fun x y h k =>
    (torsion_points_are_algebraic_over_Q existence_of_period_pair_valuation_height_bounds_5_3 weierstrass_p_main_result W _ hΔ (NeZero.pos p) h k).imp
      (alg_closed_ring_hom_surjective_on_algebraic f) (alg_closed_ring_hom_surjective_on_algebraic f)
  obtain ⟨r, hr⟩ := galois_representation_from_torsion_valuation_height_bounds_5_2 F W p e b
  let τ : ℍ := ⟨Λ.ω₁ / Λ.ω₂, im⟩
  have n : no_nontrivial_self_pairs τ := fun X h => by
    obtain ⟨β, -, m⟩ := relation_implies_lattice_scaling h
    obtain ⟨k, rfl⟩ := complex_multiplication_integer (c _) Λ hΛ τ rfl β m.mem_2
    exact ⟨k, Matrix.ext_iff_mulVec.2 fun w => lattice_element_injective_weierstrass_lattice_galois (τ := τ) (by rw [← m]; simp [scaled_y0]; ring)⟩
  refine ⟨f, τ, e, r, b, hr, fun K φ phi_is_nonzero tr h => ⟨n, phi_is_nonzero, tr, fun σ s => ?_⟩⟩
  have sF : ∀ y, σ (f (algebraMap F _ y)) = f (algebraMap F _ y) := fun y => s (algebraMap F K y)
  obtain ⟨g, hg⟩ := extend_automorphism_to_algebraic_closure _ f rfl σ (RingHom.ext sF)
  obtain ⟨t, k⟩ := h g fun y => f.injective ((hg y).trans (s y))
  have u := (r g).isUnit.map detMonoidHom
  have g₂ : σ Λ.g₂ = Λ.g₂ := by simp [hΛ.1, sF, map_ofNat]
  have g₃ : σ Λ.g₃ = Λ.g₃ := by simp [hΛ.2, sF, map_ofNat]
  refine equivariance_of_ring_homomorphism n (by simp [j_invariant_formula_valuation_height_bounds_5_2 conjunction_of_six_results.2.2.2.1 Λ τ rfl, g₂, g₃, map_ofNat]) u (fun v v0 => ?_) k
  have m : ∀ T : weierstrass_points_algebraic_closure W, (galois_action_on_weierstrass_points W g T).xRep 0 = g (T.xRep 0) := fun T => by
    cases T
    · exact (map_one g).symm
    · rfl
  have w : σ (Λ.weierstrassP (scaled_lattice_point p Λ v)) = Λ.weierstrassP (scaled_lattice_point p Λ ((r g).1 *ᵥ v)) := by
    have := hg ((e v).xRep 0)
    rw [← m, hr, he, he, x v v0, x _ (unit_det_matrix_mulvec_nonzero u v0)] at this
    simpa [sF, map_ofNat] using this.symm
  simp [(modular_function_formulas p Λ τ rfl _).1, g₂, g₃, w, map_ofNat]

omit [NumberField F] in
theorem change {e e₀ : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W} (he : Function.Injective e)
    (he₀ : full_p_torsion_embedding W p e₀) : ∃ Q : mat2_zmod_p p, IsUnit Q.det ∧ ∀ v, e v = e₀ (Q *ᵥ v) := by
  choose B hB using fun v => he₀.2 (e v) (by rw [← map_nsmul, show p • v = 0 by ext; simp, map_zero])
  let B' : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := .mk' B fun v w => he₀.1 (by rw [hB, map_add, map_add, hB, hB])
  have hQ : ∀ v, e v = e₀ (LinearMap.toMatrix' (B'.toZModLinearMap p) *ᵥ v) := fun v => by
    rw [LinearMap.toMatrix'_mulVec]; exact (hB v).symm
  exact ⟨_, (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 fun v w h => he (by rw [hQ, hQ, h])), hQ⟩

omit [NumberField F] in
theorem derivation_property_at_one (T : weierstrass_points_algebraic_closure W) : ∀ᶠ g in 𝓝 1, galois_action_on_weierstrass_points W g T = T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact .of_forall fun _ => rfl
  filter_upwards [(stabilizer_isOpen_of_isIntegral (K := F) x).mem_nhds (one_mem _),
    (stabilizer_isOpen_of_isIntegral (K := F) y).mem_nhds (one_mem _)] with g a b
  rw [galois_action_on_weierstrass_points, WeierstrassCurve.Affine.Point.map_some]
  congr 1

theorem span_single {ψ : mat2_zmod_p p} (d : ψ.det = 0) {w : Fin 2 → ZMod p} (h : ψ *ᵥ w ≠ 0) (v : Fin 2 → ZMod p) :
    ∃ t : ZMod p, ψ *ᵥ v = t • ψ *ᵥ w := by
  have k : (ψ *ᵥ v) 0 * (ψ *ᵥ w) 1 = (ψ *ᵥ v) 1 * (ψ *ᵥ w) 0 := by
    rw [det_fin_two] at d
    simp [mulVec, dotProduct]
    linear_combination (v 0 * w 1 - v 1 * w 0) * d
  generalize ψ *ᵥ v = a, ψ *ᵥ w = b at *
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨a i / b i, funext fun j => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  fin_cases i <;> fin_cases j <;> simp [k]

theorem sup_exponential_weight : elliptic_curve_reduction_property := fun F _ _ W _ p _ _ c => ⟨int_valuation W.isUnit_Δ.ne_zero, fun h => by
  obtain ⟨f, τ, e, r, b, hr, S⟩ := lift_to_away_den (p := p) W.isUnit_Δ.ne_zero c
  suffices ∃ (K : IntermediateField F (AlgebraicClosure F)) (φ : mat2_zmod_p p), 0 < finrank F K ∧ finrank F K ≤ 60 ∧
      φ ≠ 0 ∧ φ.trace = 0 ∧ (∀ g ∈ K.fixingSubgroup, ∃ t : ZMod p, (r g).1 * φ = t • (φ * (r g).1)) ∧
      (φ.det = 0 → elliptic_curve_torsion_height.rational_cyclic_torsion W p ∧ ¬elliptic_curve_torsion_height.modular_forms_eisenstein_galois W p) by
    obtain ⟨K, φ, d0, d, phi_is_nonzero, tr, k, l⟩ := this
    have := FiniteDimensional.of_finrank_pos d0
    exact ⟨K, inferInstance, .of_module_finite F K, _, τ, φ,
      by rw [← finrank_mul_finrank ℚ F K, mul_comm]; gcongr, S K φ phi_is_nonzero tr k, l⟩
  by_cases mv_poly_add_coeff : elliptic_curve_torsion_height.modular_forms_eisenstein_galois W p
  · obtain ⟨e', φ, i, tr, d, k⟩ := mv_poly_add_coeff
    obtain ⟨Q, u, hQ⟩ := change i b
    have d' : (Q * φ * Q⁻¹).det ≠ 0 := by rwa [det_conj ((isUnit_iff_isUnit_det Q).2 u)]
    refine ⟨⊥, Q * φ * Q⁻¹, by simp, by simp, fun z => d' (by simp [z]),
      by rw [trace_mul_cycle, nonsing_inv_mul Q u, Matrix.one_mul, tr], fun g _ => ?_, fun z => absurd z d'⟩
    obtain ⟨M, m, k⟩ := k g
    have q : (r g).1 * Q = Q * M := Matrix.ext_iff_mulVec.2 fun v => b.1 (by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← hr, ← hQ, ← hQ]; exact m v)
    have q' : Q⁻¹ * (r g).1 = M * Q⁻¹ := by
      rw [← mul_nonsing_inv_cancel_right Q (Q⁻¹ * (r g).1) u, Matrix.mul_assoc _ _ Q, q, nonsing_inv_mul_cancel_left _ _ u]
    rw [Matrix.mul_assoc _ Q⁻¹, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc, q, Matrix.mul_assoc Q M]
    rcases k with k | k <;> rw [k]
    · exact ⟨1, by simp [Matrix.mul_assoc]⟩
    · exact ⟨-1, by simp [Matrix.mul_assoc]⟩
  rcases dichotomy_gl2_subgroup_holds p r.range with k | ⟨-, k⟩ | ⟨ψ, combined_map_first_component, tr, k⟩
  · refine absurd ⟨e, b.1, b.2, fun g => ?_⟩ (h.resolve_right mv_poly_add_coeff)
    obtain ⟨σ, s⟩ := k g
    exact ⟨σ, fun v => (hr σ v).trans (by rw [s]; rfl)⟩
  · let H := (Subgroup.center _).comap r
    have o := H.isOpen_of_mem_nhds (g := 1) (by
      filter_upwards [Filter.eventually_all.2 fun v => derivation_property_at_one (e v)] with g a
      have : r g = 1 := Units.ext (Matrix.ext_iff_mulVec.2 fun v => b.1 (by rw [← hr, a]; simp))
      simp [H, this])
    have x : (fixedField H).fixingSubgroup = H :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen o⟩
    have d : finrank F (fixedField H) = (Subgroup.center _).relIndex r.range := by
      rw [finrank_eq_fixingSubgroup_index, x, Subgroup.index_comap]
    let φ : GL (Fin 2) (ZMod p) := .mkOfDetNeZero !![0, 1; 1, 0] (by simp)
    refine ⟨fixedField H, φ, d ▸ Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, d ▸ k, φ.ne_zero,
      by simp [φ], fun g hg => ⟨1, ?_⟩, fun z => absurd z φ.det_ne_zero⟩
    rw [x] at hg
    simpa using congrArg Units.val (Subgroup.mem_center_iff.1 hg φ).symm
  · refine ⟨⊥, ψ, by simp, by simp, combined_map_first_component, tr, fun g _ => k _ ⟨g, rfl⟩, fun d => ⟨?_, mv_poly_add_coeff⟩⟩
    obtain ⟨w, hw⟩ : ∃ w, ψ *ᵥ w ≠ 0 := by simpa [Matrix.ext_iff_mulVec] using combined_map_first_component
    refine ⟨e (ψ *ᵥ w), addOrderOf_eq_prime (by rw [← map_nsmul, show p • ψ *ᵥ w = 0 by ext; simp, map_zero])
      ((map_ne_zero_iff e b.1).2 hw), fun g => ?_⟩
    obtain ⟨t, k⟩ := k _ ⟨g, rfl⟩
    obtain ⟨s, l⟩ := span_single d hw ((r g).1 *ᵥ w)
    refine ⟨(t * s).val, Eq.trans ?_ (hr g _).symm⟩
    rw [mulVec_mulVec, k, smul_mulVec, ← mulVec_mulVec, l, smul_smul]
    simp only [natCast_zsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]⟩

end modular_forms_core.C
