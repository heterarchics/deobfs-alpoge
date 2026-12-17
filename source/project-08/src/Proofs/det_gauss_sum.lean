module
public import Proofs.weierstrass_height_bounds_2

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module WeierstrassCurve Matrix
open scoped MatrixGroups

private def det_2x2 {R : Type} [CommRing R] (x y : Fin 2 → R) : R := x 0 * y 1 - x 1 * y 0

private lemma det_scaled_matrix_mul {R : Type} [CommRing R] (t : R) (G : Matrix (Fin 2) (Fin 2) R)
    (x y : Fin 2 → R) :
    det_2x2 (![x 0, t * x 1] ᵥ* G) (![y 0, t * y 1] ᵥ* G) = G.det * t * det_2x2 x y := by
  simp [det_2x2, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private lemma det_scalar_bilinear {R : Type} [CommRing R] (l s c : R) (u b : Fin 2 → R) :
    det_2x2 (l • u) (s • b + c • u) = l * s * det_2x2 u b := by
  simp [det_2x2]
  ring

private lemma existence_n_s_k (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, is_admissible_triple_valuation_height_bounds_5 p n s k := by
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h_g3_fixed : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have z_sub_x_ne_zero : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  obtain ⟨s, k, hsk⟩ : ∃ s k : ℕ, p % 3 = 2 ∧ s = 1 ∧ k = 2 ∨ p % 3 = 1 ∧ s = 17 ∧ k = 10 := by
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
    · exact ⟨17, 10, Or.inr ⟨h, rfl, rfl⟩⟩
    · exact ⟨1, 2, Or.inl ⟨h, rfl, rfl⟩⟩
  unfold is_admissible_triple_valuation_height_bounds_5
  rcases z_sub_x_ne_zero with h | h | h | h
  · exact ⟨7, s, k, by simp, by omega, hsk⟩
  · exact ⟨13, s, k, by simp, by omega, hsk⟩
  · exact ⟨19, s, k, by simp, by omega, hsk⟩
  · exact ⟨1, s, k, by simp, by omega, hsk⟩

private lemma primitive_root_from_std_add_char {F : Type} [Field F] (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (ζ : AlgebraicClosure F)
    (hζ : ι ζ = ZMod.stdAddChar (1 : ZMod p)) : IsPrimitiveRoot ζ p := by
  refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
  rw [hζ]
  have house_pow_le_pow_house : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p)) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [house_pow_le_pow_house, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [house_pow_le_pow_house, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma exists_embedding_to_complex (F : Type) [Field F] [NumberField F] :
    Nonempty (AlgebraicClosure F →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  exact ⟨(IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure F) (M := ℂ)).toRingHom⟩

private lemma add_hom_zmod_smul {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M]
    (φ : (Fin 2 → ZMod p) →+ M) (r : ZMod p) (z : Fin 2 → ZMod p) :
    φ (r • z) = r.val • φ z := by
  rw [← map_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

private lemma zmod_p_smul_eq_zero_valuation_height_bounds_5 {p : ℕ} (z : Fin 2 → ZMod p) : p • z = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma valuation_lt_one_pos {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (x : F)
    (hx : x ≠ 0) (h : w.valuation F x < 1) : 0 < local_deficiency w x := by
  have h0 : w.valuation F x ≠ 0 := by simpa using hx
  have : WithZero.log (w.valuation F x) < WithZero.log (1 : WithZero (Multiplicative ℤ)) :=
    (WithZero.log_lt_log h0 one_ne_zero).2 h
  simp only [WithZero.log_one] at this
  unfold local_deficiency
  omega

theorem main_theorem_p_torsion_eigenvalue_existence : main_theorem_part_two_valuation_height_bounds_5 := by
  classical
  intro h_intro_assumption_2 hf_2 hTS h_w_le_lift h_one_le_max F _ _ W p _ w e hΔ hp_lower_bound hwp he degree_bound_eq_2 S hS
  have hp : p.Prime := Fact.out
  obtain ⟨n, s₀, k, hType⟩ := existence_n_s_k p hp (by omega)
  obtain ⟨κ, hκ⟩ := hTS n hType.1
  obtain ⟨ρ, hρ⟩ := h_w_le_lift p (by omega)
  obtain ⟨ι⟩ := exists_embedding_to_complex F
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hinj := (ι.comp (algebraMap F (AlgebraicClosure F))).injective
    have h_1728_ne_zero : (1728 : F) * W.Δ = 0 := by
      apply hinj
      simp only [RingHom.comp_apply, map_zero]
      rw [W.c_relation, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
    exact hΔ ((mul_eq_zero.1 h_1728_ne_zero).resolve_left (by norm_num))
  obtain ⟨τ, μ, -, infimum_related_value, -⟩ := h_one_le_max _ _ hc
  obtain ⟨e', f, ζ, coroot_commutes_with_other_e, -, hζ, hact⟩ := hf_2 F W p n s₀ k κ ρ ι τ μ hΔ hp_lower_bound hType hκ hρ infimum_related_value
  have hprim : IsPrimitiveRoot ζ p := primitive_root_from_std_add_char p ι ζ hζ
  obtain ⟨v, D, u', h_one_le_prod, hu', h_ratio_in_oval, hD, h_stability⟩ := h_intro_assumption_2 F W p w e' hΔ (by omega) hwp coroot_commutes_with_other_e degree_bound_eq_2
  obtain ⟨σ, unitary_from_special, t, g, htS, h_sigma_7⟩ : ∃ σ ∈ D, ∃ (t : ZMod p) (g : SL(2, ZMod p)), t ∉ S ∧
      ∀ a, galois_action_on_weierstrass_points W σ (e' a) = e' (![a 0, t * a 1] ᵥ* g.1) := by
    by_contra hcon
    push Not at hcon
    have hsub : {y | ∃ σ ∈ D, σ ζ = y} ⊆
        ((S.image fun t : ZMod p => ζ ^ t.val : Finset (AlgebraicClosure F)) :
          Set (AlgebraicClosure F)) := by
      rintro y ⟨σ, hσ, rfl⟩
      obtain ⟨t, g, h1, h2, -⟩ := hact σ
      rw [Finset.coe_image]
      refine ⟨t, ?_, h1.symm⟩
      by_contra htS
      obtain ⟨a, ha⟩ := hcon σ hσ t g htS
      exact ha (h2 a)
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : (S.image fun t : ZMod p => ζ ^ t.val).card ≤ S.card := Finset.card_image_le
    have h3 := h_stability ζ hprim
    have h4 : finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard ≤ finrank ℚ F * S.card :=
      Nat.mul_le_mul_left _ (h1.trans h2)
    omega
  obtain ⟨s, hs, hsa⟩ := hD σ unitary_from_special
  have discrete_gaussian_lattice : ∀ a, ∃ c : ZMod p, ![a 0, t * a 1] ᵥ* g.1 = s • a + c • u' := by
    intro a
    obtain ⟨c, hc⟩ := hsa a
    exact ⟨c, coroot_commutes_with_other_e.1 ((h_sigma_7 a).symm.trans hc)⟩
  obtain ⟨curry_pair, hcu⟩ := discrete_gaussian_lattice u'
  have hlu : ![u' 0, t * u' 1] ᵥ* g.1 = (s + curry_pair) • u' := by rw [hcu, add_smul]
  obtain ⟨b, hb⟩ : ∃ b : Fin 2 → ZMod p, det_2x2 u' b ≠ 0 := by
    by_cases h1 : u' 1 = 0
    · have h0 : u' 0 ≠ 0 := by
        intro h0
        apply hu'
        funext i
        fin_cases i <;> simp [h0, h1]
      exact ⟨![0, 1], by simpa [det_2x2] using h0⟩
    · exact ⟨![1, 0], by simpa [det_2x2] using h1⟩
  obtain ⟨tuple_x, hcb⟩ := discrete_gaussian_lattice b
  have det_bound_divisibility := det_scaled_matrix_mul t g.1 u' b
  rw [hlu, hcb, det_scalar_bilinear, Matrix.SpecialLinearGroup.det_coe, one_mul] at det_bound_divisibility
  have hls : (s + curry_pair) * s = t := mul_right_cancel₀ hb det_bound_divisibility
  have pfaffian_as_determinant_of_submatrix : s * s = 1 := by rcases hs with rfl | rfl <;> ring
  have hlt : s + curry_pair = t * s := by rw [← hls, mul_assoc, pfaffian_as_determinant_of_submatrix, mul_one]
  have bound_helper : ∀ x, p • e' x = 0 := fun x => by rw [← map_nsmul, zmod_p_smul_eq_zero_valuation_height_bounds_5, map_zero]
  obtain ⟨u, hu⟩ := he.2 _ (bound_helper u')
  refine ⟨σ, u, t, s, ?_, htS, hs, ?_, ?_, ?_⟩
  · rintro rfl
    apply hu'
    apply coroot_commutes_with_other_e.1
    rw [← hu, map_zero, map_zero]
  · rw [hu, h_sigma_7, hlu, hlt, add_hom_zmod_smul, add_hom_zmod_smul e, hu]
  · intro a
    have hypotheses_imply_all_satisfying : p • e a = 0 := by rw [← map_nsmul, zmod_p_smul_eq_zero_valuation_height_bounds_5, map_zero]
    obtain ⟨x, hx⟩ := coroot_commutes_with_other_e.2 _ hypotheses_imply_all_satisfying
    obtain ⟨c, hc⟩ := hsa x
    refine ⟨c, ?_⟩
    rw [← hx, hc]
    simp only [map_add, add_hom_zmod_smul, hx, hu]
  · intro x y hx hy
    rw [hu]
    set r := division_polynomial_product (W.baseChange (AlgebraicClosure F)) p (e' u')
    obtain ⟨hna, -, complex_sign_to_zmod2, -, -⟩ := h_one_le_prod
    have hN : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
      have h0 : Ideal.absNorm w.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot
      have h1 : Ideal.absNorm w.asIdeal ≠ 1 :=
        Ideal.absNorm_eq_one_iff.not.mpr w.isPrime.ne_top
      exact_mod_cast (by omega : 1 < Ideal.absNorm w.asIdeal)
    have h_valuation_lt_one : ∀ z : F, w.valuation F z < 1 → v (algebraMap F _ z) < 1 := by
      intro z hz
      by_cases norm_nonneg_z : z = 0
      · simp [norm_nonneg_z]
      rw [complex_sign_to_zmod2 z norm_nonneg_z]
      exact zpow_lt_one_of_neg₀ hN (by linarith [valuation_lt_one_pos w z norm_nonneg_z hz])
    have hpos : 0 < local_deficiency w (p : F) :=
      valuation_lt_one_pos w _ (Nat.cast_ne_zero.mpr hp.ne_zero) hwp
    have deficiency_neg : local_deficiency w (j_invariant_variant W) < 0 := by
      by_contra hj
      push Not at hj
      have : (0 : ℤ) < (p : ℤ) ^ 2 - 1 := by
        have : (20 : ℤ) ≤ p := by exact_mod_cast hp_lower_bound
        nlinarith
      nlinarith
    have hj0 : j_invariant_variant W ≠ 0 := by
      intro h
      rw [h] at deficiency_neg
      simp [local_deficiency] at deficiency_neg
    have h_j_bound : 1 < v (algebraMap F _ (j_invariant_variant W)) := by
      rw [complex_sign_to_zmod2 _ hj0]
      exact one_lt_zpow₀ hN (by linarith)
    have coord_i_le_k_sq : 1 < v r := by
      have : v (algebraMap F _ (j_invariant_variant W)) ≤ v (algebraMap F _ (j_invariant_variant W)) ^ (p - 1) :=
        le_self_pow₀ h_j_bound.le (by omega)
      linarith
    intro heq
    have norm_inv_two_real_le_one : r ^ 2 = algebraMap F _ x * r + -algebraMap F _ y := by linear_combination heq
    have hle := hna (algebraMap F _ x * r) (-algebraMap F _ y)
    rw [← norm_inv_two_real_le_one, map_pow, map_mul, v.map_neg] at hle
    have hx' := h_valuation_lt_one x hx
    have hy' := h_valuation_lt_one y hy
    have h0 : 0 ≤ v (algebraMap F _ x) := v.nonneg _
    rcases le_max_iff.1 hle with h | h
    · nlinarith
    · nlinarith

end valuation_height_bounds_4
