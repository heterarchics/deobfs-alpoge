module
public import Proofs.modular_valuation_height
public import Proofs.q_expansion_conjecture_2
public import Proofs.hasse_invariant_eisenstein
public import Proofs.valuation_ramification_sum
public import Proofs.stabilizer_generators
public import Proofs.sl2z_theta_modular_action

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

private lemma sl2_int_mul_map_zmod_mul {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

private lemma sl2_int_inv_mod_p {p : ℕ} (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
  rw [← sl2_int_mul_map_zmod_mul, mul_inv_cancel]
  simp

private lemma sl2z_map_mul_inv_mod_p {p : ℕ} (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
  rw [← sl2_int_mul_map_zmod_mul, inv_mul_cancel]
  simp

private lemma integral_element_has_bounded_valuation {K : Subfield ℂ} (v' : Valuation K ℝ≥0) {A : Subring ℂ}
    (hA : ∀ z ∈ A, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1) {y : ℂ} (hy : y ∈ K) (hint : IsIntegral A y) :
    v' ⟨y, hy⟩ ≤ 1 := by
  let f : A →+* v'.integer :=
    { toFun := fun z => ⟨⟨z, (hA z z.2).1⟩, (hA z z.2).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨Q, h_witness_exists, hQ⟩ := hint
  have hint' : IsIntegral v'.integer (⟨y, hy⟩ : K) := by
    refine ⟨Q.map f, h_witness_exists.map f, Subtype.val_injective ?_⟩
    change K.subtype (Polynomial.eval₂ (algebraMap v'.integer K) ⟨y, hy⟩ (Q.map f)) = K.subtype 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero]
    exact hQ
  exact (Valuation.integer.integers v').mem_of_integral hint'

end Helpers

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma affine_point_map_x_coordinate_valuation_height_bounds_5 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

lemma galois_action_on_curve_coefficients {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : galois_action_on_torsion_valuation_height_bounds_5 e σ M) (k : Fin 3)
    (a : Fin 2 → ZMod p) : σ (hasse_invariant_component e k a) = hasse_invariant_component e k (M *ᵥ a) := by
  have hx : σ ((e a).xRep 0) = (e (M *ᵥ a)).xRep 0 := by
    rw [← hM a, affine_point_map_x_coordinate_valuation_height_bounds_5]
  fin_cases k <;>
    simp [hasse_invariant_component, map_div₀, map_mul, map_add, map_pow, AlgEquiv.commutes, hx, map_ofNat]

end Torsion

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem conjugate_matrix_in_sl2z_image
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (power_ineq_hy1 : galois_compatibility_of_beta_valuation_height_bounds_5) (noetherian_implies_local_constancy : eisenstein_relations)
    (h_tau_2 : distinct_j_invariants_and_beta_pair) (h_jacobian_comp : matrix_factorization_finite_set) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3)
    (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : Weierstrass_cyclotomic_data F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v) (le_self_pow_six : valuation_log_at v (6 * p : F) = 0)
    (hj : v.valuation F (j_invariant_variant W) ≤ 1) {c : ℕ} (hc : c = 0 ∨ c = 1728) {g : SL(2, ℤ)}
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) (group_morphism_eq_of_hom_eq : valuation_from_height_spectrum ι w K hK v')
    (h_apply : modular_values_in_subfield K p c)
    (hg : valuation_closeness_condition ι w p (index_select_by_c c) P.τ (special_point_in_upper_half_plane c) g K v') {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : valuation_fixed_by_galois_valuation_height_bounds_5 w σ) (hM : galois_action_on_torsion_valuation_height_bounds_5 P.e σ M) :
    ∃ U : SL(2, ℤ), U • special_point_in_upper_half_plane c = special_point_in_upper_half_plane c ∧
      M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set k := index_select_by_c c with hk
  set τ₀ := special_point_in_upper_half_plane c with h_tau0_nonneg
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := g.1.map ((↑) : ℤ → ZMod p) with hG
  set index_type_b_index_type_construction : Matrix (Fin 2) (Fin 2) (ZMod p) := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with coeff_zero_ne
  have map_mul_inv_eq_one : G * index_type_b_index_type_construction = 1 := sl2_int_inv_mod_p g
  have h_inv_mul_self : index_type_b_index_type_construction * G = 1 := sl2z_map_mul_inv_mod_p g
  have h_mul_vec_nonzero : ∀ b, b ≠ 0 → index_type_b_index_type_construction *ᵥ b ≠ 0 := by
    intro b hb h
    apply hb
    have := congrArg (G *ᵥ ·) h
    simp only [mulVec_mulVec, map_mul_inv_eq_one, one_mulVec, mulVec_zero] at this
    exact this
  have analyticity_hyp : ∀ b, scaled_weierstrass_triple k p b (g • τ₀) = scaled_weierstrass_triple k p (index_type_b_index_type_construction *ᵥ b) τ₀ := by
    intro b
    have h := det_bound k p g (index_type_b_index_type_construction *ᵥ b) τ₀
    rwa [mulVec_mulVec, map_mul_inv_eq_one, one_mulVec] at h
  have h_is_pull_family_3 := galois_action_on_curve_coefficients hM k
  have analytic_at_m : ∀ a, a ≠ 0 → M *ᵥ a ≠ 0 := by
    intro a ha h0
    apply ha
    apply P.e_injective
    apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[F] L))
    rw [hM a, h0, map_zero, map_zero]
  have hι : ∀ a, a ≠ 0 → ι (hasse_invariant_component P.e k a) = scaled_weierstrass_triple k p a P.τ :=
    fun a ha => hasse_invariant_matches_eisenstein hΔ P k ha
  have hint : ∀ b, b ≠ 0 → w.valuation L (hasse_invariant_component P.e k b) ≤ 1 := by
    intro b hb
    obtain ⟨h₁, h₂, hle, hlt⟩ := hg b hb
    set x := hasse_invariant_component P.e k b with hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have e : (⟨ι x, hK x⟩ : K) = (⟨_, h₁⟩ - ⟨_, h₂⟩) + ⟨_, h₂⟩ := by
      rw [sub_add_cancel]
      exact Subtype.ext (hι b hb)
    have h1 : v' ⟨ι x, hK x⟩ ≤ 1 := by
      rw [e]
      exact (v'.map_add _ _).trans (max_le hlt.le hle)
    rw [group_morphism_eq_of_hom_eq x hx0, zpow_le_one_iff_right₀ one_lt_two, neg_nonpos] at h1
    unfold valuation_log_at at h1
    rw [neg_nonneg, ← WithZero.exp_le_exp, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx0),
      WithZero.exp_zero] at h1
    exact h1
  have h_approx_bound_5 : ∀ a, a ≠ 0 → ∀ (h₁ : scaled_weierstrass_triple k p (M *ᵥ a) P.τ ∈ K) (h₂ : scaled_weierstrass_triple k p a P.τ ∈ K),
      v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1 := by
    intro a ha h₁ h₂
    set x := hasse_invariant_component P.e k (M *ᵥ a) - hasse_invariant_component P.e k a with hx
    have e : (⟨_, h₁⟩ - ⟨_, h₂⟩ : K) = ⟨ι x, hK x⟩ :=
      Subtype.ext (by
        change _ - _ = ι x
        rw [hx, map_sub, hι a ha, hι _ (analytic_at_m a ha)])
    rw [e]
    by_cases hx0 : x = 0
    · have : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx0])
      rw [this, map_zero]
      exact zero_lt_one
    have hlt : w.valuation L x < 1 := by
      have := hσ _ (hint a ha)
      rwa [h_is_pull_family_3] at this
    rw [group_morphism_eq_of_hom_eq x hx0, zpow_lt_one_iff_right₀ one_lt_two, neg_neg_iff_pos]
    have cons_le_sum_pairs : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
    have hl : WithZero.log (w.valuation L x) < 0 := by
      rwa [WithZero.log_lt_iff_lt_exp cons_le_sum_pairs, WithZero.exp_zero]
    unfold valuation_log_at
    omega
  have hcyc : ∀ z ∈ teichmuller_ring p, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
    have hle : teichmuller_ring p ≤ (v'.integer).map K.subtype := by
      rw [teichmuller_ring, Subring.closure_le, Set.singleton_subset_iff]
      have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
      have house_pow_le_pow_house : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
        rw [← AddChar.map_nsmul_eq_pow]
        simp
      obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one house_pow_le_pow_house
      refine ⟨⟨ι (ζ ^ i), hK _⟩, ?_, by simp [hi]⟩
      have h1 : (⟨ι (ζ ^ i), hK _⟩ : K) ^ p = 1 := by
        apply Subtype.ext
        simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
        rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, map_one]
      have h2 : v' ⟨ι (ζ ^ i), hK _⟩ ^ p = 1 := by rw [← map_pow, h1, map_one]
      have h3 : v' ⟨ι (ζ ^ i), hK _⟩ ≤ 1 := by
        by_contra h
        push Not at h
        exact (one_lt_pow₀ h hp0).ne' h2
      exact (Valuation.mem_integer_iff _ _).2 h3
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 (hle hz)
    exact ⟨y.2, hy⟩
  have h_not_in_ideal_3 : v' ((6 * p : ℕ) : K) = 1 := by
    have hx0 : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ :=
      Subtype.ext (by
        show _ = ι _
        rw [map_natCast]
        norm_cast)
    have ho : valuation_log_at w ((6 * p : ℕ) : L) = 0 := by
      have : ((6 * p : ℕ) : L) = algebraMap F L (6 * p : F) := by
        rw [map_mul, map_natCast, map_ofNat]
        push_cast
        ring
      rw [this, valuation_compatibility_algebra_map hwv, le_self_pow_six, mul_zero]
    rw [e, group_morphism_eq_of_hom_eq _ hx0, ho, neg_zero, zpow_zero]
  have hsep : ∀ a, a ≠ 0 → ∃ U ∈ stabilizer_generators c,
      index_type_b_index_type_construction *ᵥ (M *ᵥ a) = (U.1.map ((↑) : ℤ → ZMod p)) *ᵥ (index_type_b_index_type_construction *ᵥ a) := by
    intro a ha
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    obtain ⟨hne', m, hy⟩ := theta_distinct_and_integrality_general h_q_plus_one_bound (h_mul_vec_nonzero a ha)
      (h_mul_vec_nonzero _ (analytic_at_m a ha)) kernel_nonzero
    obtain ⟨h₁, h₂, -, h_result⟩ := hg a ha
    obtain ⟨h₁', h₂', -, eval_lt_exp⟩ := hg (M *ᵥ a) (analytic_at_m a ha)
    rw [← analyticity_hyp, ← analyticity_hyp] at hne' hy
    set D : K := ⟨_, h₂'⟩ - ⟨_, h₂⟩ with hD
    have hD0 : D ≠ 0 := fun h => hne' (by simpa [hD, sub_eq_zero] using congrArg Subtype.val h)
    have h_discr_lt_one : v' D < 1 := by
      have e : D = (⟨_, h₂'⟩ - ⟨_, h₁'⟩) + ((⟨_, h₁'⟩ - ⟨_, h₁⟩) + (⟨_, h₁⟩ - ⟨_, h₂⟩)) := by
        rw [hD]
        ring
      rw [e]
      refine v'.map_add_lt ?_ (v'.map_add_lt (h_approx_bound_5 a ha h₁' h₁) h_result)
      rw [Valuation.map_sub_swap]
      exact eval_lt_exp
    set Y : K := ((6 * p : ℕ) : K) ^ m / D with hY
    have h_continuous_ext : (Y : ℂ) = (6 * p : ℂ) ^ m /
        (scaled_weierstrass_triple k p (M *ᵥ a) (g • τ₀) - scaled_weierstrass_triple k p a (g • τ₀)) := by
      rw [hY, hD]
      push_cast
      rfl
    have h_card_sum_bound : v' Y ≤ 1 := by
      have := integral_element_has_bounded_valuation v' hcyc Y.2 (by rw [h_continuous_ext]; exact hy)
      exact this
    have h_finite_union_decomp : Y * D = ((6 * p : ℕ) : K) ^ m := div_mul_cancel₀ _ hD0
    have complex_sign_to_zmod2 := congrArg v' h_finite_union_decomp
    rw [map_mul, map_pow, h_not_in_ideal_3, one_pow] at complex_sign_to_zmod2
    have hlt : v' Y * v' D < 1 :=
      calc v' Y * v' D ≤ 1 * v' D := mul_le_mul_left h_card_sum_bound _
        _ < 1 := by rwa [one_mul]
    exact hlt.ne complex_sign_to_zmod2
  have hconj : ∀ U : SL(2, ℤ),
      (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) = G * U.1.map (↑) * index_type_b_index_type_construction := by
    intro U
    rw [sl2_int_mul_map_zmod_mul, sl2_int_mul_map_zmod_mul]
  set μ := (stabilizer_generators c).image
    (fun U : SL(2, ℤ) => (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)) with hμ
  have hcard : μ.card ≤ 6 := Finset.card_image_le.trans (stabilizer_card_le_six c)
  obtain ⟨U', h_u_prime, hMU⟩ := h_jacobian_comp p μ M 1 (by omega) hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨_, Finset.mem_image_of_mem _ (stabilizer_contains_identity c), by simp [ha]⟩
    · obtain ⟨U, hU, h_all_in_k0⟩ := hsep a ha
      refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
      rw [one_mulVec, hconj, ← mulVec_mulVec, ← mulVec_mulVec, ← h_all_in_k0, mulVec_mulVec, map_mul_inv_eq_one,
        one_mulVec])
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 h_u_prime
  exact ⟨U, (stabilizer_characterization_valuation_height_bounds_5 c U).2 hU, by rw [hMU, Matrix.mul_one]⟩

end valuation_height_bounds_3
