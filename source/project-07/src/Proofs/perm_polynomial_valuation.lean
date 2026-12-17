module
public import Proofs.modular_valuation_height
public import Proofs.q_expansion_conjecture_2
import Proofs.hasse_invariant_eisenstein
import Proofs.valuation_ramification_sum
import Proofs.lattice_equiv_j_invariant
import Proofs.eisenstein_j_invariant_values
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Linear

variable {ι : Type} [Fintype ι]

private noncomputable def perm_polynomial {R : Type} [CommRing R] (E : Finset (Equiv.Perm ι))
    (y : ι → R) : MvPolynomial (Option ι) R :=
  ∏ e ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a)))

private lemma perm_polynomial_map_commutes {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map f (perm_polynomial E y) = perm_polynomial E (f ∘ y) := by
  simp [perm_polynomial, map_prod, map_sub, map_sum, map_mul]

private lemma perm_polynomial_lift {K S A : Type} [CommRing K] [CommRing S] [CommRing A]
    (f : K →+* S) (hf : Function.Injective f) (φ : A →+* K) (j : K) {E : Finset (Equiv.Perm ι)}
    (H : MvPolynomial (Option ι) (Polynomial A)) {y : ι → K}
    (h : perm_polynomial E (f ∘ y) = MvPolynomial.map (Polynomial.eval₂RingHom (f.comp φ) (f j)) H) :
    perm_polynomial E y = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H := by
  apply MvPolynomial.map_injective f hf
  have e : f.comp (Polynomial.eval₂RingHom φ j) = Polynomial.eval₂RingHom (f.comp φ) (f j) :=
    Polynomial.ringHom_ext (fun c => by simp) (by simp)
  rw [perm_polynomial_map_commutes, MvPolynomial.map_map, e, h]

private lemma integral_from_perm_polynomial {R K A : Type} [CommRing R] [Field K] [Algebra R K]
    [CommRing A] (hR : Function.Injective (algebraMap R K)) (φ : A →+* R) (j : R)
    {E : Finset (Equiv.Perm ι)} (hE : 1 ∈ E) (H : MvPolynomial (Option ι) (Polynomial A))
    {y : ι → K}
    (h : perm_polynomial E y = MvPolynomial.map ((algebraMap R K).comp (Polynomial.eval₂RingHom φ j)) H)
    (a : ι) : IsIntegral R (y a) := by
  let seq_E6_toM : Option ι → Polynomial R := fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let unit_inverse_in_group : Option ι → Polynomial K := fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial R :=
    MvPolynomial.eval₂Hom Polynomial.C seq_E6_toM (MvPolynomial.map (Polynomial.eval₂RingHom φ j) H)
  have key : (Polynomial.mapRingHom (algebraMap R K)).comp (MvPolynomial.eval₂Hom Polynomial.C seq_E6_toM) =
      (MvPolynomial.eval₂Hom Polynomial.C unit_inverse_in_group).comp (MvPolynomial.map (algebraMap R K)) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp) (fun o => ?_)
    cases o with
    | none => simp [seq_E6_toM, unit_inverse_in_group]
    | some b => by_cases hb : b = a <;> simp [seq_E6_toM, unit_inverse_in_group, hb]
  have hQ : Q.map (algebraMap R K) = ∏ e ∈ E, (Polynomial.X - Polynomial.C (y (e a))) := by
    have := congrArg (fun f => f (MvPolynomial.map (Polynomial.eval₂RingHom φ j) H)) key
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom] at this
    rw [this, MvPolynomial.map_map, ← h]
    simp [perm_polynomial, map_prod, unit_inverse_in_group, ite_mul, Finset.sum_ite_eq']
  have h_nat_degree_bound : (Q.map (algebraMap R K)).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  refine ⟨Q, Polynomial.monic_of_injective hR h_nat_degree_bound, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hQ, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hE (by simp)

end Linear

private def valuation_open_ideal {K : Type} [Field K] (v : Valuation K ℝ≥0) : Ideal v.integer where
  carrier := {x | v (x : K) < 1}
  add_mem' {x y} hx hy := by
    change v ((x : K) + y) < 1
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' c x hx := by
    change v ((c : K) * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (show v (c : K) ≤ 1 from c.2)) hx

private lemma valuation_ideal_is_prime_j_invariant_torsion {K : Type} [Field K] (v : Valuation K ℝ≥0) :
    (valuation_open_ideal v).IsPrime where
  ne_top' h := by
    have h1 : (1 : v.integer) ∈ valuation_open_ideal v := h ▸ Submodule.mem_top
    change v ((1 : v.integer) : K) < 1 at h1
    simp at h1
  mem_or_mem' {x y} hxy := by
    by_contra hn
    rcases not_or.1 hn with ⟨hx, hy⟩
    change ¬ v (x : K) < 1 at hx
    change ¬ v (y : K) < 1 at hy
    change v ((x : K) * y) < 1 at hxy
    have hx1 : v (x : K) ≤ 1 := x.2
    have hy1 : v (y : K) ≤ 1 := y.2
    rw [map_mul, le_antisymm hx1 (not_lt.1 hx), le_antisymm hy1 (not_lt.1 hy), one_mul] at hxy
    exact lt_irrefl _ hxy

private lemma valuation_close_roots {ι : Type} [Fintype ι] {K A : Type} [Field K]
    [CommRing A] (v : Valuation K ℝ≥0) (φ : A →+* K) (hφ : ∀ c, v (φ c) ≤ 1)
    {E : Finset (Equiv.Perm ι)} (hE : 1 ∈ E) (H : MvPolynomial (Option ι) (Polynomial A))
    {j₁ j₀ : K} (hj₁ : v j₁ ≤ 1) (sieve_bound : v j₀ ≤ 1) (hj : v (j₁ - j₀) < 1) {y₁ y₀ : ι → K}
    (h₁ : perm_polynomial E y₁ = MvPolynomial.map (Polynomial.eval₂RingHom φ j₁) H)
    (h₀ : perm_polynomial E y₀ = MvPolynomial.map (Polynomial.eval₂RingHom φ j₀) H) :
    ∃ e ∈ E, ∀ a, v (y₀ (e a)) ≤ 1 ∧ v (y₁ a - y₀ (e a)) < 1 := by
  let O := v.integer
  let h_char_coeff_range : A →+* O := φ.codRestrict O hφ
  have phi_in_o : ∀ c, (h_char_coeff_range c : K) = φ c := fun c => rfl
  have hψ : ∀ (j : K) (hj : v j ≤ 1),
      O.subtype.comp (Polynomial.eval₂RingHom h_char_coeff_range ⟨j, hj⟩) = Polynomial.eval₂RingHom φ j :=
    fun j hj => Polynomial.ringHom_ext (fun c => by simp [phi_in_o]) (by simp)
  have hint : ∀ (j : K) (hj : v j ≤ 1) (y : ι → K),
      perm_polynomial E y = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H → ∀ a, v (y a) ≤ 1 := by
    intro j hj y h a
    have hI := integral_from_perm_polynomial (R := O) Subtype.val_injective h_char_coeff_range ⟨j, hj⟩ hE H (y := y)
      (by rw [h, show (algebraMap O K).comp (Polynomial.eval₂RingHom h_char_coeff_range ⟨j, hj⟩) =
        Polynomial.eval₂RingHom φ j from hψ j hj]) a
    exact (Valuation.integer.integers v).mem_of_integral hI
  have hi₁ := hint j₁ hj₁ y₁ h₁
  have hi₀ := hint j₀ sieve_bound y₀ h₀
  let Y₁ : ι → O := fun a => ⟨y₁ a, hi₁ a⟩
  let Y₀ : ι → O := fun a => ⟨y₀ a, hi₀ a⟩
  have hO : ∀ (j : K) (hj : v j ≤ 1) (Y : ι → O),
      perm_polynomial E (O.subtype ∘ Y) = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H →
        perm_polynomial E Y = MvPolynomial.map (Polynomial.eval₂RingHom h_char_coeff_range ⟨j, hj⟩) H :=
    fun j hj Y h => perm_polynomial_lift O.subtype Subtype.val_injective h_char_coeff_range ⟨j, hj⟩ H (by
      have e : Polynomial.eval₂RingHom (O.subtype.comp h_char_coeff_range) (O.subtype ⟨j, hj⟩) =
          Polynomial.eval₂RingHom φ j :=
        Polynomial.ringHom_ext (fun c => by simp [phi_in_o]) (by simp)
      rw [e]
      exact h)
  have g₁ := hO j₁ hj₁ Y₁ h₁
  have g₀ := hO j₀ sieve_bound Y₀ h₀
  have := valuation_ideal_is_prime_j_invariant_torsion v
  let red := Ideal.Quotient.mk (valuation_open_ideal v)
  have h_main_bound : red.comp (Polynomial.eval₂RingHom h_char_coeff_range ⟨j₁, hj₁⟩) =
      red.comp (Polynomial.eval₂RingHom h_char_coeff_range ⟨j₀, sieve_bound⟩) := by
    refine Polynomial.ringHom_ext (fun c => by simp) ?_
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact Ideal.Quotient.eq.2 hj
  let σ : Option ι → MvPolynomial ι (O ⧸ valuation_open_ideal v) :=
    fun o => o.elim (∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y₁ a))) MvPolynomial.X
  let set_indicator_representation := MvPolynomial.eval₂Hom (MvPolynomial.C.comp red) σ
  have h_eval_eq_5 : ∀ Y : ι → O, set_indicator_representation (perm_polynomial E Y) = ∏ e ∈ E,
      (∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y₁ a)) -
        ∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y (e a)))) := by
    intro Y
    simp [set_indicator_representation, σ, perm_polynomial, map_prod]
  have hz₁ : set_indicator_representation (perm_polynomial E Y₁) = 0 := by
    rw [h_eval_eq_5]
    exact Finset.prod_eq_zero hE (by simp)
  have hz₀ : set_indicator_representation (perm_polynomial E Y₀) = 0 := by
    rw [← hz₁, g₁, g₀]
    simp only [set_indicator_representation, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, RingHom.comp_assoc, h_main_bound]
  rw [h_eval_eq_5, Finset.prod_eq_zero_iff] at hz₀
  obtain ⟨e, he, hz⟩ := hz₀
  refine ⟨e, he, fun a => ⟨hi₀ _, ?_⟩⟩
  have hc := congrArg (MvPolynomial.eval fun b => if b = a then (1 : O ⧸ valuation_open_ideal v) else 0) hz
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero, sub_eq_zero] at hc
  exact Ideal.Quotient.eq.1 hc

section Helpers

@[instance_reducible]
private noncomputable def sl2z_action_on_zmodp_valuation_height_bounds_5_2 (p : ℕ) : MulAction SL(2, ℤ) (Fin 2 → ZMod p) where
  smul g b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec b
  one_smul b := by
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b
    simp
  mul_smul g h b := by
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma sl2z_action_preserves_nonzero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have det_bound_divisibility : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, det_bound_divisibility, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma valuation_extension_formula_valuation_height_bounds_5_3 {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : lies_over_height_one w v) (x : F) :
    w.valuation L (algebraMap F L x) = v.valuation F x ^ v.asIdeal.ramificationIdx' w.asIdeal := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  exact (HeightOneSpectrum.valuation_liesOver L v w x).symm

private lemma valuation_nonneg_iff_le_one_j_invariant_torsion {v : HeightOneSpectrum (𝓞 F)} (x : F) :
    0 ≤ valuation_log_at v x ↔ v.valuation F x ≤ 1 := by
  unfold valuation_log_at
  by_cases hx : v.valuation F x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma valuation_of_naturals_bounded {v : HeightOneSpectrum (𝓞 F)} (n : ℕ) :
    v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (n : 𝓞 F)

private lemma valuation_of_twelve_p {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (le_self_pow_six : valuation_log_at v (6 * p : F) = 0) : v.valuation F (12 * p : F) = 1 := by
  have reduction_coordinate_height_dichotomy : v.valuation F (6 * p : F) = 1 := by
    have kernel_nonzero : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold valuation_log_at at le_self_pow_six
    rw [← WithZero.exp_log kernel_nonzero, neg_eq_zero.1 le_self_pow_six, WithZero.exp_zero]
  have h2 : v.valuation F (2 : F) ≤ 1 := by exact_mod_cast valuation_of_naturals_bounded (v := v) 2
  have h3 : v.valuation F (3 * p : F) ≤ 1 := by
    exact_mod_cast valuation_of_naturals_bounded (v := v) (3 * p)
  have h2' : v.valuation F (2 : F) = 1 := by
    refine le_antisymm h2 (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt h3
    rw [← map_mul, show (2 : F) * (3 * p) = 6 * p by ring, reduction_coordinate_height_dichotomy] at this
    exact lt_irrefl _ this
  rw [show (12 * p : F) = 2 * (6 * p) by ring, map_mul, h2', reduction_coordinate_height_dichotomy, one_mul]

private lemma valuation_lt_one_implies_positive_valuation_height_bounds_5_3 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : v.valuation F x < 1) : 0 < valuation_log_at v x := by
  have kernel_nonzero : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold valuation_log_at
  rw [neg_pos, WithZero.log_lt_iff_lt_exp kernel_nonzero, WithZero.exp_zero]
  exact h

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem weierstrass_curve_height_one_existence
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (noetherian_implies_local_constancy : theta_cubic_identities) (h_tau : distinct_vectors_ratio_approximation)
    (h_intro_var_14 : sl2_action_polynomial_identity) (h_gen_membership : j_invariant_surjective_equiv) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3)
    (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : Weierstrass_cyclotomic_data F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v) (le_self_pow_six : valuation_log_at v (6 * p : F) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : v.valuation F (j_invariant_variant W - c) < 1)
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0)
    (group_morphism_eq_of_hom_eq : valuation_from_height_spectrum ι w K hK v') (h_apply : modular_values_in_subfield K p c) :
    ∃ g : SL(2, ℤ), valuation_closeness_condition ι w p (index_select_by_c c) P.τ (special_point_in_upper_half_plane c) g K v' := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have j_invariant_ratio_eq : modular_j_invariant_ratio (special_point_in_upper_half_plane c) = c := by
    rcases hc with rfl | rfl
    · have e : special_point_in_upper_half_plane 0 = UpperHalfPlane.ρ := UpperHalfPlane.ext (Complex.ext
        (by simp [special_point_in_upper_half_plane, UpperHalfPlane.ρ]) (by simp [special_point_in_upper_half_plane, UpperHalfPlane.ρ]))
      rw [e, j_invariant_vanishes_at_rho, Nat.cast_zero]
    · have e : special_point_in_upper_half_plane 1728 = UpperHalfPlane.I := by simp [special_point_in_upper_half_plane]
      rw [e, equals_1728, Nat.cast_ofNat]
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have delta_ne_zero_4 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have j_ratio_eq : modular_j_invariant_ratio P.τ = ι (algebraMap F L (j_invariant_variant W)) := by
    rw [j_invariant_equality_for_weierstrass_curve left_kernel_of_one_minus_eps _ delta_ne_zero_4 Λ hΛ P.τ hτ]
    simp [j_invariant_variant, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  set k := index_select_by_c c with hk
  set τ₀ := special_point_in_upper_half_plane c with h_tau0_nonneg
  set m : ℕ := power_of_twelve_p k p with hm
  have hm0 : (m : ℂ) ≠ 0 := by simp [m, power_of_twelve_p, hp0]
  have h_minimal_norm_2 : ∀ x : L, w.valuation L x ≤ 1 → v' ⟨ι x, hK x⟩ ≤ 1 := by
    intro x hx
    by_cases h0 : x = 0
    · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [h0])
      rw [e, map_zero]
      exact zero_le_one
    · rw [group_morphism_eq_of_hom_eq x h0]
      exact zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.2 ((valuation_nonneg_iff_le_one_j_invariant_torsion x).2 hx))
  have minpoly_nat_degree_ne_zero : v' (m : K) = 1 := by
    have h_support_finite_5 : w.valuation L (m : L) = 1 := by
      have h : (m : L) = algebraMap F L ((12 * p : F) ^ (k.val + 1)) := by
        simp only [m, power_of_twelve_p, map_pow, map_mul, map_natCast, map_ofNat, Nat.cast_pow,
          Nat.cast_mul, Nat.cast_ofNat]
      rw [h, valuation_extension_formula_valuation_height_bounds_5_3 hwv, map_pow, valuation_of_twelve_p hp0 le_self_pow_six, one_pow, one_pow]
    have e : (m : K) = ⟨ι (m : L), hK _⟩ := Subtype.ext (by simp)
    have m_ne_zero : (m : L) ≠ 0 := by
      intro h
      rw [h, map_zero] at h_support_finite_5
      exact zero_ne_one h_support_finite_5
    rw [e, group_morphism_eq_of_hom_eq _ m_ne_zero]
    simp [valuation_log_at, h_support_finite_5]
  let := sl2z_action_on_zmodp_valuation_height_bounds_5_2 p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (m : ℂ) * scaled_weierstrass_triple k p b τ with h_stabilizer_3
  have exp_nilpotent_intertiner : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ cyclotomic_subring p) ∧ qparam_expansion_property p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := h_w_le_lift k p b hb
      have h1 : Ξ b = fun τ => (m : ℂ) * scaled_weierstrass_triple k p b τ := funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) b τ, Ξ (g • b) (g • τ) = Ξ b τ := by
    intro g b τ
    change Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) (g • τ) = Ξ b τ
    by_cases hb : b = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, sl2z_action_preserves_nonzero g hb, ↓reduceIte]
      rw [det_bound k p g b τ]
  obtain ⟨H, hH⟩ := h_intro_var_14 (cyclotomic_subring p) (Fin 2 → ZMod p) p p Ξ
    (Fact.out : p.Prime).pos exp_nilpotent_intertiner hinv
  obtain ⟨E, h_eval_factorization, fourier_parity, h_apply_8⟩ : ∃ E : Finset (Equiv.Perm (Fin 2 → ZMod p)),
      (∀ e ∈ E, ∃ g : SL(2, ℤ), ∀ b, g • b = e b) ∧ 1 ∈ E ∧ ∀ τ : ℍ,
        perm_polynomial E (fun b => Ξ b τ) =
          MvPolynomial.map (Polynomial.eval₂RingHom (cyclotomic_subring p).subtype (modular_j_invariant_ratio τ)) H := by
    refine ⟨_, ?_, ?_, hH⟩
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · exact Finset.mem_filter.2 ⟨by convert Finset.mem_univ _, 1, fun b => one_smul _ b⟩
  set R₀ : Subring ℂ := ((w.valuation L).integer).map ι with hR₀
  have h_coeff_bounded_2 : cyclotomic_subring p ≤ R₀ := by
    rw [cyclotomic_subring, Subring.closure_le, Set.singleton_subset_iff]
    have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
    have house_pow_le_pow_house : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one house_pow_le_pow_house
    refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
    have h_last_4 : (w.valuation L).Integers (w.valuation L).integer := Valuation.integer.integers _
    have zeta_is_integral : IsIntegral (w.valuation L).integer ζ := ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 hp0, by simp [hζ.pow_eq_one]⟩
    exact Subring.pow_mem _ (h_last_4.mem_of_integral zeta_is_integral) i
  have hRK : ∀ z ∈ R₀, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨hK x, h_minimal_norm_2 x hx⟩
  let φK : cyclotomic_subring p →+* K :=
    (cyclotomic_subring p).subtype.codRestrict K fun a => (hRK _ (h_coeff_bounded_2 a.2)).1
  have h_phi_le_s : ∀ a, v' (φK a) ≤ 1 := fun a => (hRK _ (h_coeff_bounded_2 a.2)).2
  have h_subtype_comp : K.subtype.comp φK = (cyclotomic_subring p).subtype := RingHom.ext fun _ => rfl
  let j₁ : K := ⟨ι (algebraMap F L (j_invariant_variant W)), hK _⟩
  let j₀ : K := ⟨ι (c : L), hK _⟩
  have index_bound : v.valuation F (j_invariant_variant W) ≤ 1 := by
    have e : j_invariant_variant W = (j_invariant_variant W - c) + c := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le hjc.le (valuation_of_naturals_bounded c))
  have hj₁ : v' j₁ ≤ 1 := h_minimal_norm_2 _ (by rw [valuation_extension_formula_valuation_height_bounds_5_3 hwv]; exact pow_le_one' index_bound _)
  have sieve_bound : v' j₀ ≤ 1 := h_minimal_norm_2 _ (by
    have h := valuation_of_naturals_bounded (v := v) c
    have e : ((c : ℕ) : L) = algebraMap F L (c : F) := by simp
    rw [e, valuation_extension_formula_valuation_height_bounds_5_3 hwv]
    exact pow_le_one' h _)
  have h_j_def : v' (j₁ - j₀) < 1 := by
    have e : j₁ - j₀ = ⟨ι (algebraMap F L (j_invariant_variant W - c)), hK _⟩ := Subtype.ext (by simp [j₁, j₀])
    rw [e]
    by_cases hz : j_invariant_variant W - (c : F) = 0
    · have e0 : (⟨ι (algebraMap F L (j_invariant_variant W - c)), hK _⟩ : K) = 0 := Subtype.ext (by simp [hz])
      rw [e0, map_zero]
      exact zero_lt_one
    · rw [group_morphism_eq_of_hom_eq _ ((map_ne_zero _).2 hz)]
      refine zpow_lt_one_of_neg₀ one_lt_two (neg_neg_of_pos ?_)
      rw [valuation_compatibility_algebra_map hwv]
      have he : 0 < ramification_index_of_height_one (F := F) w := by
        unfold ramification_index_of_height_one
        exact Ideal.ramificationIdx_pos _ _
      exact mul_pos (by exact_mod_cast he) (valuation_lt_one_implies_positive_valuation_height_bounds_5_3 hz hjc)
  have h_mem_witness : ∀ b, Ξ b P.τ ∈ K := by
    intro b
    by_cases hb : b = 0
    · simp only [Ξ, hb, ↓reduceIte]
      exact K.zero_mem
    · have e : Ξ b P.τ = ι ((m : L) * hasse_invariant_component P.e k b) := by
        simp [Ξ, hb, hasse_invariant_matches_eisenstein hΔ P k hb]
      rw [e]
      exact hK _
  have h_nilpotent_2 : ∀ b, Ξ b τ₀ ∈ K := by
    intro b
    by_cases hb : b = 0
    · simp only [Ξ, hb, ↓reduceIte]
      exact K.zero_mem
    · simp only [Ξ, hb, ↓reduceIte]
      have h := (h_apply 1 k b b).1
      rw [one_smul] at h
      exact K.mul_mem (natCast_mem K m) h
  let y₁ : (Fin 2 → ZMod p) → K := fun b => ⟨Ξ b P.τ, h_mem_witness b⟩
  let y₀ : (Fin 2 → ZMod p) → K := fun b => ⟨Ξ b τ₀, h_nilpotent_2 b⟩
  have h₁ : perm_polynomial E y₁ = MvPolynomial.map (Polynomial.eval₂RingHom φK j₁) H :=
    perm_polynomial_lift K.subtype Subtype.val_injective φK j₁ H (by
      rw [h_subtype_comp, show K.subtype j₁ = modular_j_invariant_ratio P.τ from j_ratio_eq.symm]
      exact h_apply_8 P.τ)
  have h₀ : perm_polynomial E y₀ = MvPolynomial.map (Polynomial.eval₂RingHom φK j₀) H :=
    perm_polynomial_lift K.subtype Subtype.val_injective φK j₀ H (by
      rw [h_subtype_comp, show K.subtype j₀ = modular_j_invariant_ratio τ₀ by simp [j₀, j_invariant_ratio_eq]]
      exact h_apply_8 τ₀)
  obtain ⟨e, heE, he⟩ := valuation_close_roots v' φK h_phi_le_s fourier_parity H hj₁ sieve_bound h_j_def h₁ h₀
  obtain ⟨g, hg⟩ := h_eval_factorization e heE
  refine ⟨g⁻¹, fun a ha => ?_⟩
  have hga : e a ≠ 0 := by
    rw [← hg a]
    exact sl2z_action_preserves_nonzero g ha
  have analyticity_hyp : scaled_weierstrass_triple k p a (g⁻¹ • τ₀) = scaled_weierstrass_triple k p (e a) τ₀ := by
    rw [← hg a]
    have h := det_bound k p g⁻¹ (g • a) τ₀
    rwa [show ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (g • a) = a from inv_smul_smul g a] at h
  have h_in_set_3 : scaled_weierstrass_triple k p a P.τ ∈ K := by
    rw [← hasse_invariant_matches_eisenstein hΔ P k ha]
    exact hK _
  have scaled_triple_in_k : scaled_weierstrass_triple k p a (g⁻¹ • τ₀) ∈ K := (h_apply g⁻¹ k a a).1
  have h_val_invariant : ∀ z : K, v' ((m : K)⁻¹ * z) = v' z := fun z => by
    rw [map_mul, map_inv₀, minpoly_nat_degree_ne_zero, inv_one, one_mul]
  have e₁ : (⟨_, h_in_set_3⟩ : K) = (m : K)⁻¹ * y₁ a :=
    Subtype.ext (by simp [y₁, Ξ, ha, hm0])
  have e₂ : (⟨_, scaled_triple_in_k⟩ : K) = (m : K)⁻¹ * y₀ (e a) :=
    Subtype.ext (by
      change scaled_weierstrass_triple k p a (g⁻¹ • τ₀) = _
      rw [analyticity_hyp]
      simp [y₀, Ξ, hga, hm0])
  refine ⟨h_in_set_3, scaled_triple_in_k, ?_, ?_⟩
  · rw [e₂, h_val_invariant]
    exact (he a).1
  · rw [e₁, e₂, ← mul_sub, h_val_invariant]
    exact (he a).2

end valuation_height_bounds_4
