module
public import Proofs.torsion_x_shift_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Module WeierstrassCurve Matrix
open scoped MatrixGroups

private def det_2x2 {R : Type} [CommRing R] (x y : Fin 2 → R) : R := x 0 * y 1 - x 1 * y 0

private lemma det_scaled_matrix_mul {R : Type} [CommRing R] (t : R) (G : Matrix (Fin 2) (Fin 2) R)
    (x y : Fin 2 → R) :
    det_2x2 (![x 0, t * x 1] ᵥ* G) (![y 0, t * y 1] ᵥ* G) = G.det * t * det_2x2 x y := by
  simp [det_2x2, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private lemma additive_in_first_arg {R : Type} [CommRing R] (x y z : Fin 2 → R) :
    det_2x2 (x + y) z = det_2x2 x z + det_2x2 y z := by
  simp [det_2x2]
  ring

private lemma det_pair_add_right {R : Type} [CommRing R] (x y z : Fin 2 → R) :
    det_2x2 x (y + z) = det_2x2 x y + det_2x2 x z := by
  simp [det_2x2]
  ring

private lemma det_pair_smul_left {R : Type} [CommRing R] (r : R) (x y : Fin 2 → R) :
    det_2x2 (r • x) y = r * det_2x2 x y := by
  simp [det_2x2]
  ring

private lemma det_pair_smul_right {R : Type} [CommRing R] (r : R) (x y : Fin 2 → R) :
    det_2x2 x (r • y) = r * det_2x2 x y := by
  simp [det_2x2]
  ring

private lemma det_pair_self_zero {R : Type} [CommRing R] (x : Fin 2 → R) : det_2x2 x x = 0 := by
  simp [det_2x2]
  ring

private lemma det_pair_nondegenerate_mod_p {p : ℕ} [Fact p.Prime] (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ∃ b : Fin 2 → ZMod p, det_2x2 u b ≠ 0 := by
  by_cases h1 : u 1 = 0
  · have h0 : u 0 ≠ 0 := by
      intro h0
      apply hu
      funext i
      fin_cases i <;> simp [h0, h1]
    exact ⟨![0, 1], by simpa [det_2x2] using h0⟩
  · exact ⟨![1, 0], by simpa [det_2x2] using h1⟩

private lemma det_pair_equivariant_scaling {p : ℕ} [Fact p.Prime] (L : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hL : ∀ x, ∃ r : ZMod p, L x = r • x) (a : Fin 2 → ZMod p) (c : ZMod p) (ha : L a = c • a)
    (b : Fin 2 → ZMod p) (hb : det_2x2 a b ≠ 0) :
    det_2x2 (L a) (L b) = c ^ 2 * det_2x2 a b := by
  obtain ⟨l, hl⟩ := hL b
  obtain ⟨m, hm⟩ := hL (a + b)
  have hsum : c • a + l • b = m • a + m • b := by rw [← ha, ← hl, ← map_add, hm, smul_add]
  have h1 := congrArg (fun x => det_2x2 x b) hsum
  have h2 := congrArg (fun x => det_2x2 a x) hsum
  simp only [additive_in_first_arg, det_pair_add_right, det_pair_smul_left, det_pair_smul_right,
    det_pair_self_zero] at h1 h2
  have preservation : c = m := mul_right_cancel₀ hb (by linear_combination h1)
  have hlm : l = m := mul_right_cancel₀ hb (by linear_combination h2)
  rw [ha, hl, det_pair_smul_left, det_pair_smul_right, hlm, ← preservation]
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

private lemma zmod_p_smul_eq_zero_valuation_height_bounds_5 {p : ℕ} (z : Fin 2 → ZMod p) : p • z = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma add_hom_compat_zmod_smul {p : ℕ} {M : Type} [AddCommGroup M]
    (φ : (Fin 2 → ZMod p) →+ M) (n : ℤ) (z : Fin 2 → ZMod p) :
    n • φ z = φ ((n : ZMod p) • z) := by
  rw [← map_zsmul, Int.cast_smul_eq_zsmul]

theorem height_spectrum_implication_chain : height_spectrum_implication := by
  classical
  intro hf_2 hTS h_w_le_lift h_one_le_max h_param_8 F _ _ W p K w v D T hΔ hp hp_lower_bound hK hwp h_one_le_prod algebra_map_eq_c hT h_lies_over_height_one
  have : Fact p.Prime := ⟨hp⟩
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
  obtain ⟨e, f, ζ, he, -, hζ, hact⟩ := hf_2 F W p n s₀ k κ ρ ι τ μ hΔ hp_lower_bound hType hκ hρ infimum_related_value
  have hprim : IsPrimitiveRoot ζ p := primitive_root_from_std_add_char p ι ζ hζ
  have bound_helper : ∀ x, p • e x = 0 := fun x => by rw [← map_nsmul, zmod_p_smul_eq_zero_valuation_height_bounds_5, map_zero]
  obtain ⟨sum_selected_in_T, h_15⟩ := he.2 T (by rw [← hT]; exact addOrderOf_nsmul_eq_zero T)
  have sum_ne_zero : sum_selected_in_T ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_15
    have h1 : addOrderOf T = 1 := by rw [← h_15, addOrderOf_zero]
    rw [hT] at h1
    exact hp.one_lt.ne' h1
  obtain ⟨b, hb⟩ := det_pair_nondegenerate_mod_p sum_selected_in_T sum_ne_zero
  have hsub : {y | ∃ σ, near_identity_galois_element K v σ ∧ σ ζ = y} ⊆
      (((Polynomial.nthRootsFinset 6 (1 : ZMod p)).image fun t : ZMod p => ζ ^ t.val :
        Finset (AlgebraicClosure F)) : Set (AlgebraicClosure F)) := by
    rintro y ⟨σ, hσ, rfl⟩
    obtain ⟨c, h_case, h_cost_bound⟩ := h_lies_over_height_one σ hσ
    obtain ⟨t, g, h_sigma_fixes_zeta, h_sigma_7, -⟩ := hact σ
    let L : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
      { toFun := fun x => ![x 0, t * x 1] ᵥ* g.1
        map_zero' := by
          simp only [Pi.zero_apply, mul_zero]
          rw [show (![0, 0] : Fin 2 → ZMod p) = 0 by funext i; fin_cases i <;> rfl]
          exact Matrix.zero_vecMul _
        map_add' := fun x y => by
          rw [← Matrix.add_vecMul]
          congr 1
          funext i
          fin_cases i <;> simp [mul_add] }
    have h_measure_bound_3 : ∀ x, galois_action_on_weierstrass_points W σ (e x) = e (L x) := h_sigma_7
    have hL : ∀ x, ∃ r : ZMod p, L x = r • x := by
      intro x
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (algebra_map_eq_c σ hσ.1 (e x) (bound_helper x))
      refine ⟨(m : ZMod p), he.1 ?_⟩
      rw [← h_measure_bound_3, ← hm, add_hom_compat_zmod_smul]
    have h_analytic_on_ball : L sum_selected_in_T = (c : ZMod p) • sum_selected_in_T := by
      apply he.1
      rw [← h_measure_bound_3, h_15, h_case, ← h_15, add_hom_compat_zmod_smul]
    have det_bound_divisibility := det_scaled_matrix_mul t g.1 sum_selected_in_T b
    rw [Matrix.SpecialLinearGroup.det_coe, one_mul] at det_bound_divisibility
    have hdet' : det_2x2 (L sum_selected_in_T) (L b) = t * det_2x2 sum_selected_in_T b := det_bound_divisibility
    rw [det_pair_equivariant_scaling L hL sum_selected_in_T (c : ZMod p) h_analytic_on_ball b hb] at hdet'
    have ht : t = (c : ZMod p) ^ 2 := (mul_right_cancel₀ hb hdet').symm
    rw [Finset.coe_image]
    refine ⟨t, ?_, h_sigma_fixes_zeta.symm⟩
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (by norm_num), ht, ← pow_mul]
    exact h_cost_bound
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have reduction_coordinate_height_dichotomy : (Polynomial.nthRootsFinset 6 (1 : ZMod p)).card ≤ 6 :=
    by
      unfold Polynomial.nthRootsFinset
      convert (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 6 (1 : ZMod p))
  have h2 := h1.trans (Finset.card_image_le.trans reduction_coordinate_height_dichotomy)
  have h3 := h_param_8 F K w v D p ζ hp hK hwp h_one_le_prod hprim
  calc p - 1 ≤ finrank F K * finrank ℚ F * {y | ∃ σ, near_identity_galois_element K v σ ∧ σ ζ = y}.ncard := h3
    _ ≤ finrank F K * finrank ℚ F * 6 := Nat.mul_le_mul_left _ h2
    _ = 6 * finrank F K * finrank ℚ F := by ring

end valuation_height_bounds_4
