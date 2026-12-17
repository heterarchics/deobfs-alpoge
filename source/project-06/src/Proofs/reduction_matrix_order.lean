module
public import Proofs.galois_torsion_weierstrass
public import Proofs.elliptic_invariants_lattice
public import Proofs.elliptic_valuation_period

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma valuation_six_p_nonzero_implies_p_not_in_ideal {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0) (le_self_pow_six : valuation_log_at v (6 * p : F) = 0) :
    (p : 𝓞 F) ∉ v.asIdeal := by
  intro hmem
  have reduction_coordinate_height_dichotomy : ((6 * p : ℕ) : 𝓞 F) ∈ v.asIdeal := by
    rw [Nat.cast_mul]
    exact v.asIdeal.mul_mem_left _ hmem
  have hlt := (v.valuation_lt_one_iff_mem (K := F) _).mpr reduction_coordinate_height_dichotomy
  have hcast : algebraMap (𝓞 F) F ((6 * p : ℕ) : 𝓞 F) = (6 * p : F) := by
    rw [map_natCast]; push_cast; rfl
  change v.valuation F (algebraMap (𝓞 F) F ((6 * p : ℕ) : 𝓞 F)) < 1 at hlt
  rw [hcast] at hlt
  have kernel_nonzero : v.valuation F (6 * p : F) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hp)
  have house_one_le_one_house_function_and_theta_polynomials : v.valuation F (6 * p : F) = 1 := by
    unfold valuation_log_at at le_self_pow_six
    rw [← WithZero.exp_log kernel_nonzero, neg_eq_zero.mp le_self_pow_six, WithZero.exp_zero]
  exact (ne_of_lt hlt) house_one_le_one_house_function_and_theta_polynomials

section short_element_data

variable {L : Type} [Field L] [NumberField L]

private lemma residue_zero_iff_valuation_lt_one_valuation_height_bounds_5 {w : HeightOneSpectrum (𝓞 L)}
    (x : (w.valuation L).valuationSubring) :
    IsLocalRing.residue _ x = 0 ↔ w.valuation L x < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one]

private lemma residues_equal_iff_valuation_diff_lt_one {w : HeightOneSpectrum (𝓞 L)}
    (x y : (w.valuation L).valuationSubring) :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ w.valuation L ((x : L) - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_zero_iff_valuation_lt_one_valuation_height_bounds_5]
  rfl

end short_element_data

private lemma no_sum_of_p_roots_of_unity {K : Type*} [Field K] {p : ℕ} (ne_proof : Nat.Coprime p 12)
    (hp_w : (p : K) ≠ 0) {r : K} (h12 : r ^ 12 = 1) (hsum : ∑ k ∈ Finset.range p, r ^ k = 0) :
    False := by
  have hrp : r ^ p = 1 := by
    have h := geom_sum_mul r p
    rw [hsum, zero_mul] at h
    exact (sub_eq_zero.mp h.symm)
  have hr : r = 1 := by
    have h := (pow_gcd_eq_one (a := r) (m := p) (n := 12)).2 ⟨hrp, h12⟩
    rwa [ne_proof.gcd_eq_one, pow_one] at h
  subst hr
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  exact hp_w hsum

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma affine_point_map_x_coordinate_valuation_height_bounds_5 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

end Torsion

private lemma order_p_matrix_properties {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (finite_prod_swap : orderOf M = p) :
    (∀ k : ℕ, ∀ x, (M ^ k).mulVec x = 0 → x = 0) ∧
      ∃ b, M.mulVec b ≠ b ∧ M.mulVec b ≠ -b := by
  have hpp : p.Prime := Fact.out
  have hMp : M ^ p = 1 := by
    have h := pow_orderOf_eq_one M
    rwa [finite_prod_swap] at h
  have hinj : ∀ k : ℕ, ∀ x, (M ^ k).mulVec x = 0 → x = 0 := by
    intro k x hx
    have house_one_le_one_house_function_and_theta_polynomials : M ^ (p * k - k) * M ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hpp.pos), pow_mul, hMp, one_pow]
    rw [← Matrix.one_mulVec x, ← house_one_le_one_house_function_and_theta_polynomials, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  refine ⟨hinj, ?_⟩
  have hM1 : M ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at finite_prod_swap
    exact hpp.one_lt.ne finite_prod_swap
  obtain ⟨b, hb⟩ : ∃ b, M.mulVec b ≠ b := by
    by_contra! h
    exact hM1 (Matrix.toLin'.injective (LinearMap.ext fun b => by simpa using h b))
  refine ⟨b, hb, fun h => ?_⟩
  have hk : ∀ k : ℕ, (M ^ k).mulVec b = (-1 : ZMod p) ^ k • b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, pow_succ, mul_smul,
        neg_one_smul]
  have uniform_height_bound_for_large_k := hk p
  rw [hMp, Matrix.one_mulVec, (hpp.odd_of_ne_two hp2).neg_one_pow, neg_one_smul] at uniform_height_bound_for_large_k
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have k_nonneg : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at k_nonneg
    have := Nat.le_of_dvd two_pos k_nonneg
    have := hpp.two_le
    omega
  have hb2 : (2 : ZMod p) • b = 0 := by
    rw [two_smul]
    nth_rw 1 [uniform_height_bound_for_large_k]
    exact neg_add_cancel b
  rcases smul_eq_zero.mp hb2 with h0 | h0
  · exact h2 h0
  · exact hb (by rw [h0, Matrix.mulVec_zero])

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem order_of_reduction_matrix_ne_p
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (noetherian_implies_local_constancy : eisenstein_relations) (h_tau_2 : distinct_j_invariants_and_beta_pair)
    (h_intro_var_13 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : Weierstrass_cyclotomic_data F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v) (le_self_pow_six : valuation_log_at v (6 * p : F) = 0)
    (boolean_component_weight : 0 ≤ valuation_log_at v (j_invariant_variant W)) (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hσ : valuation_fixed_by_galois_valuation_height_bounds_5 w σ) (hM : galois_action_on_torsion_valuation_height_bounds_5 P.e σ M) : orderOf M ≠ p := by
  intro finite_prod_swap
  have hpp : p.Prime := Fact.out
  have hMp : M ^ p = 1 := by
    have h := pow_orderOf_eq_one M
    rwa [finite_prod_swap] at h
  obtain ⟨hinj, b, hb, hb'⟩ := order_p_matrix_properties (by omega) finite_prod_swap
  set c : ℕ → (Fin 2 → ZMod p) := fun k => (M ^ k).mulVec b with hc
  have h_pair_elim : ∀ k, (M ^ k).mulVec b = c k := fun _ => rfl
  have hcs : ∀ k, M.mulVec (c k) = c (k + 1) := fun k => by
    simp only [hc, Matrix.mulVec_mulVec, pow_succ']
  have hcs' : ∀ k, c (k + 1) = (M ^ k).mulVec (M.mulVec b) := fun k => by
    simp only [hc, Matrix.mulVec_mulVec, pow_succ]
  have hcp : c p = c 0 := by simp only [hc, hMp, pow_zero]
  have corollary_Q : b ≠ 0 := by
    rintro rfl
    exact hb (Matrix.mulVec_zero M)
  have hc0 : ∀ k, c k ≠ 0 := fun k h => corollary_Q (hinj k b h)
  have kernel_nonzero : ∀ k, c (k + 1) ≠ c k := fun k h => hb (sub_eq_zero.mp (hinj k _ (by
    rw [Matrix.mulVec_sub, ← hcs', h_pair_elim, h, sub_self])))
  have hne' : ∀ k, c (k + 1) ≠ -c k := fun k h => hb' (eq_neg_iff_add_eq_zero.mpr (hinj k _ (by
    rw [Matrix.mulVec_add, ← hcs', h_pair_elim, h, neg_add_cancel])))
  set x : ℕ → L := fun k => (P.e (c k)).xRep 0 with hx
  have h_val_ge_one : ∀ k, σ (x k) = x (k + 1) := fun k => by
    simp only [hx]
    rw [← affine_point_map_x_coordinate_valuation_height_bounds_5 σ, hM (c k), hcs k]
  set D : L := algebraMap F L W.Δ with hd_def
  have unitary_from_special : σ D = D := AlgEquiv.commutes σ W.Δ
  have hD : D ≠ 0 := (map_ne_zero _).2 hΔ
  set s : ℕ → L := fun k => x (k + 1) - x k with hs
  have bounded_dependence_3 : ∀ k, σ (s k) = s (k + 1) := fun k => by
    simp only [hs, map_sub, h_val_ge_one]
  have hd : ∀ k, w.valuation L (s k ^ 12 / D ^ 2) = 1 := fun k =>
    valuation_exact_one_difference_x_coords det_bound h_w_le_lift noetherian_implies_local_constancy h_tau_2 h_intro_var_13 h_jacobian_comp h_gen_membership left_kernel_of_one_minus_eps hΔ hp hζ P hwv le_self_pow_six boolean_component_weight
      (c (k + 1)) (c k) (hc0 _) (hc0 _) (kernel_nonzero k) (hne' k)
  have hs0 : ∀ k, s k ≠ 0 := by
    intro k h
    have h' := hd k
    rw [h] at h'
    simp at h'
  set ρ : ℕ → L := fun k => s (k + 1) / s k with hρ
  have sigma_lt_rho : ∀ k, σ (ρ k) = ρ (k + 1) := fun k => by
    simp only [hρ, map_div₀, bounded_dependence_3]
  have h_scaled_variance : ∀ k, w.valuation L (ρ k) = 1 := by
    intro k
    have h : w.valuation L (ρ k) ^ 12 = 1 := by
      have he : ρ k ^ 12 = (s (k + 1) ^ 12 / D ^ 2) / (s k ^ 12 / D ^ 2) := by
        simp only [hρ]
        field_simp [hs0 k, hD]
      rw [← map_pow, he, map_div₀, hd, hd, div_one]
    rcases lt_trichotomy (w.valuation L (ρ k)) 1 with hl | he | hg
    · exact absurd h (pow_lt_one₀ zero_le hl (by norm_num)).ne
    · exact he
    · exact absurd h (one_lt_pow₀ hg (by norm_num)).ne'
  let A := (w.valuation L).valuationSubring
  let R : ℕ → A := fun k => ⟨ρ k, (h_scaled_variance k).le⟩
  have hR : ∀ k, IsLocalRing.residue A (R (k + 1)) = IsLocalRing.residue A (R k) := by
    intro k
    rw [residues_equal_iff_valuation_diff_lt_one]
    have h := hσ (ρ k) (h_scaled_variance k).le
    rw [sigma_lt_rho] at h
    exact h
  set r := IsLocalRing.residue A (R 0) with hr
  have h_transform_set_2 : ∀ k, IsLocalRing.residue A (R k) = r := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hR, ih]
  let E : ℕ → A := fun k => ⟨s k ^ 12 / D ^ 2, (hd k).le⟩
  have hE : IsLocalRing.residue A (E 1) = IsLocalRing.residue A (E 0) := by
    rw [residues_equal_iff_valuation_diff_lt_one]
    have h := hσ _ (hd 0).le
    rw [map_div₀, map_pow, map_pow, bounded_dependence_3, unitary_from_special] at h
    exact h
  have h_e_eq_zero : IsLocalRing.residue A (E 0) ≠ 0 := by
    rw [Ne, residue_zero_iff_valuation_lt_one_valuation_height_bounds_5]
    exact (hd 0).not_lt
  have hRE : R 0 ^ 12 * E 0 = E 1 := by
    apply Subtype.ext
    push_cast
    simp only [R, E, hρ]
    field_simp [hs0 0, hD]
  have h_num_pow_eq_one : r ^ 12 = 1 := by
    apply mul_right_cancel₀ h_e_eq_zero
    rw [one_mul, hr, ← map_pow, ← map_mul, hRE, hE]
  have hT : ∀ k, ((∏ j ∈ Finset.range k, R j : A) : L) = s k / s 0 := by
    intro k
    induction k with
    | zero => simp [hs0 0]
    | succ k ih =>
      rw [Finset.prod_range_succ, MulMemClass.coe_mul, ih]
      simp only [R, hρ]
      field_simp [hs0 0, hs0 k]
  have hsum : ∑ k ∈ Finset.range p, (∏ j ∈ Finset.range k, R j) = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp_rw [hT]
    rw [← Finset.sum_div, Finset.sum_range_sub (f := x), hx]
    simp only [hcp, sub_self, zero_div]
    rfl
  have h_geom_sum : ∑ k ∈ Finset.range p, r ^ k = 0 := by
    have h := congrArg (IsLocalRing.residue A) hsum
    simpa only [map_sum, map_prod, h_transform_set_2, Finset.prod_const, Finset.card_range, map_zero] using h
  have hp_w : ((p : ℕ) : IsLocalRing.ResidueField A) ≠ 0 := by
    have h_selector_def := valuation_six_p_nonzero_implies_p_not_in_ideal hpp.ne_zero le_self_pow_six
    have h_submodule_pow_le : (p : 𝓞 L) ∉ w.asIdeal := by
      intro h
      apply h_selector_def
      rw [← hwv, Ideal.mem_comap, map_natCast]
      exact h
    have h_mmf_bound : ¬ w.valuation L (p : L) < 1 := by
      intro h
      apply h_submodule_pow_le
      rw [← w.valuation_lt_one_iff_mem (K := L)]
      simpa using h
    rw [← map_natCast (IsLocalRing.residue A), Ne, residue_zero_iff_valuation_lt_one_valuation_height_bounds_5]
    push_cast
    exact h_mmf_bound
  have ne_proof : Nat.Coprime p 12 := hpp.coprime_iff_not_dvd.2 fun h => by
    have := Nat.le_of_dvd (by norm_num) h
    omega
  exact no_sum_of_p_roots_of_unity ne_proof hp_w h_num_pow_eq_one h_geom_sum

end valuation_height_bounds_3
