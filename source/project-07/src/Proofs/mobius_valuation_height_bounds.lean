module
public import Proofs.modular_invariant_axioms
public import Proofs.weber_function_lattice
public import Proofs.heegner_point_valuation
public import Proofs.sl2_integrality_bound
public import Proofs.sl2z_valuation_bounds_2
public import Proofs.prime_quadratic_form
public import Proofs.lattice_equiv_j_invariant
public import Proofs.stabilizer_generators
public import Proofs.eisenstein_j_invariant_values

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
private lemma affine_point_map_x_coordinate_valuation_height_bounds_5 {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (W : WeierstrassCurve K) (f : L →ₐ[K] L') (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P
  exacts [(map_one f).symm, rfl]

open Classical in
private lemma galois_commutes_with_coordinate {K L : Type} [Field K] [Field L] [Algebra K L] (k : Fin 3) (p : ℕ)
    (W : WeierstrassCurve K) (σ : L ≃ₐ[K] L) (P : (W.baseChange L).toAffine.Point) :
    σ (weber_function_value k p W P) =
      weber_function_value k p W (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) P) := by
  fin_cases k <;>
  simp only [weber_function_value, affine_point_map_x_coordinate_valuation_height_bounds_5, map_mul, map_div₀, map_add, map_pow, map_natCast, map_ofNat,
    AlgEquiv.commutes, AlgEquiv.coe_toAlgHom]

private lemma valuation_triangle_lt_one_valuation_height_bounds_5_3 {M : Type} [Field M]
    (v : Valuation M (WithZero (Multiplicative ℤ))) {a b c : M}
    (hab : v (a - b) < 1) (hbc : v (b - c) < 1) : v (a - c) < 1 := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact v.map_add_lt hab hbc

private lemma nonsingular_matrix_mulvec_nonzero {p : ℕ} [Fact p.Prime]
    {B : Matrix (Fin 2) (Fin 2) (ZMod p)} (hB : B.det ≠ 0) {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0) :
    B.mulVec v ≠ 0 := by
  intro h
  have := congrArg (Matrix.mulVec B.adjugate) h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  exact boolean_component_weight ((smul_eq_zero.1 this).resolve_left hB)

private lemma SL2Z_action_implies_mobius (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : perm_preserves_agreement_sets g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h0
    have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h0
    simp at hasFDeriv_im_of_hasDerivAt hasFDeriv_re_of_hasDerivAt
    have hc : g 1 0 = 0 := by
      rcases hasFDeriv_im_of_hasDerivAt with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using hasFDeriv_re_of_hasDerivAt
    have det_bound_divisibility := g.2
    rw [Matrix.det_fin_two] at det_bound_divisibility
    simp [hc, hd] at det_bound_divisibility
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma mobius_composition_valuation_height_bounds_5_3 {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ σ ρ : ℍ} (hX : perm_preserves_agreement_sets X τ σ)
    (hY : perm_preserves_agreement_sets Y σ ρ) : perm_preserves_agreement_sets (Y * X) τ ρ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hY.1 hX.1, ?_⟩
  obtain ⟨-, hX⟩ := hX
  obtain ⟨-, hY⟩ := hY
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ + X 1 1) * hY + ((Y 0 0 : ℂ) - Y 1 0 * ρ) * hX

private lemma relation_invariance_under_sl2z (g : SL(2, ℤ)) {A : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ}
    (h : perm_preserves_agreement_sets A τ τ) : perm_preserves_agreement_sets (g.1 * (A * (g⁻¹).1)) (g • τ) (g • τ) :=
  mobius_composition_valuation_height_bounds_5_3 (mobius_composition_valuation_height_bounds_5_3 (SL2Z_action_implies_mobius g⁻¹ (inv_smul_smul g τ)) h) (SL2Z_action_implies_mobius g rfl)

private lemma adjugate_preserves_relation_valuation_height_bounds_5 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : perm_preserves_agreement_sets X τ τ) :
    perm_preserves_agreement_sets X.adjugate τ τ := by
  refine ⟨by simpa [Matrix.det_adjugate] using h.1, ?_⟩
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Int.cast_neg]
  linear_combination -h.2

private lemma j_invariant_involution {c : ℕ} (hc : c = 0 ∨ c = 1728) : modular_j_invariant_ratio (special_point_in_upper_half_plane c) = c := by
  rcases hc with rfl | rfl
  · have h : special_point_in_upper_half_plane 0 = UpperHalfPlane.ρ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [special_point_in_upper_half_plane, UpperHalfPlane.ρ]
    rw [h, j_invariant_vanishes_at_rho]
    simp
  · have h : special_point_in_upper_half_plane 1728 = UpperHalfPlane.I := by simp [special_point_in_upper_half_plane]
    rw [h, equals_1728]
    norm_num

private lemma map_commutes_with_j_invariant {F F' : Type} [Field F] [Field F'] (f : F →+* F') (W : WeierstrassCurve F) :
    j_invariant_variant (W.map f) = f (j_invariant_variant W) := by
  simp [j_invariant_variant, map_div₀, map_pow]

private lemma stabilizer_conjugation_valuation_height_bounds_5 (c : ℕ) (g U : SL(2, ℤ))
    (hU : U • (g • special_point_in_upper_half_plane c) = g • special_point_in_upper_half_plane c) :
    ∃ U₀ ∈ stabilizer_generators c, U = g * U₀ * g⁻¹ := by
  refine ⟨g⁻¹ * U * g, (stabilizer_characterization_valuation_height_bounds_5 c _).1 ?_, by group⟩
  rw [mul_smul, mul_smul, hU, inv_smul_smul]

open Classical in
theorem lift_modular_matrix_mod_p (hT : axiom_bundle_for_modular_invariant_program) {K L : Type} [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, period_pair_matches_invariants (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0)
    (l : ℕ) (hl : l.Prime) (h_norm_bound_5 : 5 ≤ l) (ring_equiv_mul_div_identity : l ≠ p) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (hj : (j_invariant_variant W = 0 ∧ l % 3 = 1) ∨ (j_invariant_variant W = 1728 ∧ l % 4 = 1))
    (σ : L ≃ₐ[K] L) (hσ : fixed_point_mod_prime_ideal l w σ) (h_matrix : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h_sum_log_nonneg : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (h_matrix.mulVec v)) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ perm_preserves_agreement_sets A' τ τ ∧
      A'.map ((↑) : ℤ → ZMod p) = h_matrix := by
  classical
  have h_nonneg : 7 ≤ p := by omega
  obtain ⟨Λ, hΛ, lattice_bound, -⟩ := id hτ
  have flat_section : (W.map (ι.comp (algebraMap K L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have j_ratio_eq : modular_j_invariant_ratio τ = (ι.comp (algebraMap K L)) (j_invariant_variant W) := by
    rw [j_invariant_equality_for_weierstrass_curve hT.j_invariant_ratio _ flat_section Λ hΛ τ lattice_bound, map_commutes_with_j_invariant]
  obtain ⟨c, hc, hjc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ : ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ j_invariant_variant W = c ∧
      ((c = 0 ∧ l % 3 = 1) ∨ (c ≠ 0 ∧ l % 4 = 1)) := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, Or.inl rfl, by simpa using h1, Or.inl ⟨rfl, h2⟩⟩
    · exact ⟨1728, Or.inr rfl, by rw [h1]; norm_num, Or.inr ⟨by norm_num, h2⟩⟩
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℤ), g • special_point_in_upper_half_plane c = τ :=
    (hT.fiber_cardinality_bound_weierstrass_curve_lattice_embedding.2 _ _).1 (by rw [j_invariant_involution hc, j_ratio_eq, hjc, map_natCast])
  obtain ⟨A₀, hA₀, h_prime_det⟩ := exists_prime_det_matrix_for_special_point c l hl nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  set A : Matrix (Fin 2) (Fin 2) ℤ := g.1 * (A₀ * (g⁻¹).1) with ha_def_2
  have hA : A.det = l := by
    rw [ha_def_2, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, hA₀, one_mul, mul_one]
  have h_tau_pos : perm_preserves_agreement_sets A τ τ := by
    rw [← hg]
    exact relation_invariance_under_sl2z g h_prime_det
  set k := index_select_by_c c with hk
  set Ξ : (Fin 2 → ZMod p) → L := fun v => weber_function_value k p W (e v) with weber_fn_def
  have h_stabilizer_3 : ∀ v, v ≠ 0 → ι (Ξ v) = power_of_twelve_p k p * scaled_weierstrass_triple k p v τ := fun v boolean_component_weight =>
    weber_function_analytic_identity ι p W e he τ hτ hΔ k v boolean_component_weight
  have h_log_height_7 : ((l : 𝓞 L)) ∈ w.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have hcop : Nat.gcd l (6 * p) = 1 := by
    refine Nat.Coprime.mul_right ?_ ((Nat.coprime_primes hl Fact.out).2 ring_equiv_mul_div_identity)
    refine (Nat.Prime.coprime_iff_not_dvd hl).2 fun h => ?_
    have reduction_coordinate_height_dichotomy := Nat.le_of_dvd (by norm_num) h
    interval_cases l
    all_goals omega
  have h_not_in_ideal : ((6 * p : ℕ) : 𝓞 L) ∉ w.asIdeal := by
    intro reduction_coordinate_height_dichotomy
    have h := Nat.gcd_eq_gcd_ab l (6 * p)
    rw [hcop] at h
    have h' := congrArg (Int.cast : ℤ → 𝓞 L) h
    push_cast at h' reduction_coordinate_height_dichotomy
    have h1 : (1 : 𝓞 L) ∈ w.asIdeal := by
      rw [h']
      exact add_mem (Ideal.mul_mem_right _ _ h_log_height_7) (Ideal.mul_mem_right _ _ reduction_coordinate_height_dichotomy)
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hint : ∀ v, v ≠ 0 → w.valuation L (Ξ v) ≤ 1 := fun v boolean_component_weight =>
    height_one_valuation_bound_valuation_height_bounds_5 hT ι p w hl τ A hA h_tau_pos k v boolean_component_weight _ (h_stabilizer_3 v boolean_component_weight)
  have h_extra_37 : ∀ v, σ (Ξ v) = Ξ (h_matrix.mulVec v) := fun v => by
    simp only [weber_fn_def, galois_commutes_with_coordinate, h_sum_log_nonneg]
  have kernel_nonzero : ∀ v, v ≠ 0 → h_matrix.mulVec v ≠ 0 := by
    intro v boolean_component_weight h
    have h1 := h_sum_log_nonneg v
    rw [h, map_zero] at h1
    have h2 : e v = 0 := WeierstrassCurve.Affine.Point.map_injective (W' := W)
      (f := (σ : L →ₐ[K] L)) (by rw [h1, map_zero])
    exact boolean_component_weight (he.1 (by rw [h2, map_zero]))
  have h_coeff_product : ∀ v, v ≠ 0 → w.valuation L (Ξ (h_matrix.mulVec v) - Ξ v ^ l) < 1 := fun v boolean_component_weight => by
    rw [← h_extra_37 v]
    exact hσ _ (hint v boolean_component_weight)
  have hsep : ∀ a b, a ≠ 0 → b ≠ 0 → w.valuation L (Ξ a - Ξ b) < 1 →
      ∃ U : SL(2, ℤ), U • τ = τ ∧ b = (U.1.map ((↑) : ℤ → ZMod p)).mulVec a := by
    intro a b ha hb hab
    by_contra hcon
    push Not at hcon
    refine hab.ne (valuation_of_difference_is_one hT ι p h_nonneg w h_not_in_ideal c g Ξ
      (fun v boolean_component_weight => by rw [hg]; exact h_stabilizer_3 v boolean_component_weight) a b ha hb fun U hU => hcon U ?_)
    rwa [hg] at hU
  set μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) := (stabilizer_generators c).image
    fun U₀ => ((g * U₀ * g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod p)
    with hμ
  have h_card_le_six : μ.card ≤ 6 := Finset.card_image_le.trans (stabilizer_card_le_six c)
  have h_stabilizer_in_mu : ∀ U : SL(2, ℤ), U • τ = τ → U.1.map ((↑) : ℤ → ZMod p) ∈ μ := by
    intro U hU
    rw [← hg] at hU
    obtain ⟨U₀, hU₀, rfl⟩ := stabilizer_conjugation_valuation_height_bounds_5 c g U hU
    exact Finset.mem_image_of_mem _ hU₀
  obtain ⟨V₁, hV₁⟩ : ∃ V, V ∈ μ := ⟨_, Finset.mem_image_of_mem _ (stabilizer_contains_identity c)⟩
  have h_perm_preserves : ∀ V ∈ μ, ∃ U : SL(2, ℤ), perm_preserves_agreement_sets U.1 τ τ ∧
      U.1.map ((↑) : ℤ → ZMod p) = V := by
    intro V hV
    obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.1 hV
    refine ⟨g * U₀ * g⁻¹, SL2Z_action_implies_mobius _ ?_, rfl⟩
    rw [← hg, mul_smul, mul_smul, inv_smul_smul, (stabilizer_characterization_valuation_height_bounds_5 c U₀).2 hU₀]
  set B : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hB
  have log_nonneg_5 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact ring_equiv_mul_div_identity ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have is_unit_preserved_under_ring_map : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
      Z.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix Z := fun _ => rfl
  have c_pow_le_det : B.det = l := by
    rw [hB, is_unit_preserved_under_ring_map, ← RingHom.map_det, hA]
    simp
  have h_b_stable : ∀ v, v ≠ 0 → B.mulVec v ≠ 0 := fun v boolean_component_weight =>
    nonsingular_matrix_mulvec_nonzero (c_pow_le_det ▸ log_nonneg_5) boolean_component_weight
  have forall_pq_poly : ∀ X Y : Matrix (Fin 2) (Fin 2) ℤ,
      (X * Y).map ((↑) : ℤ → ZMod p) = X.map ((↑) : ℤ → ZMod p) * Y.map ((↑) : ℤ → ZMod p) :=
    fun X Y => by rw [is_unit_preserved_under_ring_map, is_unit_preserved_under_ring_map, is_unit_preserved_under_ring_map, map_mul]
  rcases heegner_point_valuation_dichotomy hT ι p l hl h_norm_bound_5 ring_equiv_mul_div_identity w h_log_height_7 τ A hA h_tau_pos k Ξ h_stabilizer_3 with h1 | h2
  ·
    have existence_special_eigenvector : ∀ a, ∃ U ∈ μ, h_matrix.mulVec a = U.mulVec (B.mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨V₁, hV₁, by simp [ha]⟩
      have hc : w.valuation L (Ξ (B.mulVec a) - Ξ (h_matrix.mulVec a)) < 1 :=
        valuation_triangle_lt_one_valuation_height_bounds_5_3 _ (h1 a ha) (by rw [Valuation.map_sub_swap]; exact h_coeff_product a ha)
      obtain ⟨U, hU, heq⟩ := hsep _ _ (h_b_stable a ha) (kernel_nonzero a ha) hc
      exact ⟨_, h_stabilizer_in_mu U hU, heq⟩
    obtain ⟨V, hV, h_diag_result⟩ := hT.linear p μ h_matrix B h_nonneg h_card_le_six existence_special_eigenvector
    obtain ⟨U, open_subset_x, rfl⟩ := h_perm_preserves V hV
    refine ⟨U.1 * A, by rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, hA, one_mul],
      mobius_composition_valuation_height_bounds_5_3 h_tau_pos open_subset_x, ?_⟩
    rw [forall_pq_poly, h_diag_result]
  ·
    have existence_special_eigenvector : ∀ a, ∃ U ∈ μ, (h_matrix * B).mulVec a =
        U.mulVec (((l : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨V₁, hV₁, by simp [ha]⟩
      have hla : (l : ZMod p) • a ≠ 0 := smul_ne_zero log_nonneg_5 ha
      have hc : w.valuation L (Ξ ((l : ZMod p) • a) - Ξ (h_matrix.mulVec (B.mulVec a))) < 1 := by
        rw [Valuation.map_sub_swap]
        exact valuation_triangle_lt_one_valuation_height_bounds_5_3 _ (h_coeff_product _ (h_b_stable a ha)) (h2 a ha)
      obtain ⟨U, hU, heq⟩ := hsep _ _ hla (kernel_nonzero _ (h_b_stable a ha)) hc
      refine ⟨_, h_stabilizer_in_mu U hU, ?_⟩
      rw [← Matrix.mulVec_mulVec, heq, Matrix.smul_mulVec, Matrix.one_mulVec]
    obtain ⟨V, hV, h_diag_result⟩ := hT.linear p μ (h_matrix * B) _ h_nonneg h_card_le_six existence_special_eigenvector
    have left_cancellation_x : h_matrix = V * B.adjugate := by
      have h3 : (l : ZMod p) • h_matrix = (l : ZMod p) • (V * B.adjugate) := by
        have h4 := congrArg (· * B.adjugate) h_diag_result
        simp only [Matrix.mul_assoc, Matrix.mul_adjugate, c_pow_le_det, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul] at h4
        exact h4
      exact smul_right_injective _ log_nonneg_5 h3
    have hadj : A.adjugate.map ((↑) : ℤ → ZMod p) = B.adjugate := by
      rw [hB, is_unit_preserved_under_ring_map, is_unit_preserved_under_ring_map, RingHom.map_adjugate]
    have h_adj_det : A.adjugate.det = l := by
      rw [Matrix.det_adjugate, hA]
      simp
    obtain ⟨U, open_subset_x, rfl⟩ := h_perm_preserves V hV
    refine ⟨U.1 * A.adjugate, by rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, h_adj_det, one_mul],
      mobius_composition_valuation_height_bounds_5_3 (adjugate_preserves_relation_valuation_height_bounds_5 h_tau_pos) open_subset_x, ?_⟩
    rw [forall_pq_poly, hadj, left_cancellation_x]

end valuation_height_bounds_4
