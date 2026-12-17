module
public import Proofs.hasse_invariant_eisenstein
import Proofs.lattice_equiv_j_invariant
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

@[instance_reducible]
private noncomputable def sl2z_action_on_zmodp_valuation_height_bounds_5_2 (p : ℕ) : MulAction SL(2, ℤ) (Fin 2 → ZMod p) where
  smul g b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec b
  one_smul b := by
    show ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b
    simp
  mul_smul g h b := by
    show ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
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

private lemma valuation_of_twelve_p {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (le_self_pow_six : valuation_log_at v (6 * p : F) = 0) : v.valuation F (12 * p : F) = 1 := by
  have reduction_coordinate_height_dichotomy : v.valuation F (6 * p : F) = 1 := by
    have kernel_nonzero : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold valuation_log_at at le_self_pow_six
    rw [← WithZero.exp_log kernel_nonzero, neg_eq_zero.1 le_self_pow_six, WithZero.exp_zero]
  have hn : ∀ n : ℕ, v.valuation F (n : F) ≤ 1 := fun n => by
    exact_mod_cast v.valuation_le_one (K := F) (n : 𝓞 F)
  have h2 : v.valuation F (2 : F) ≤ 1 := by simpa using hn 2
  have h3 : v.valuation F (3 * p : F) ≤ 1 := by simpa using hn (3 * p)
  have h2' : v.valuation F (2 : F) = 1 := by
    refine le_antisymm h2 (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt h3
    rw [← map_mul, show (2 : F) * (3 * p) = 6 * p by ring, reduction_coordinate_height_dichotomy] at this
    exact lt_irrefl _ this
  rw [show (12 * p : F) = 2 * (6 * p) by ring, map_mul, h2', reduction_coordinate_height_dichotomy, one_mul]

private lemma mvPolynomial_eval_perm_product {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset (Equiv.Perm ι))
    (f : ι → ℍ → ℂ) (τ : ℍ) (a : ι) (g : Option ι → Polynomial ℂ) (hg0 : g none = Polynomial.X)
    (hg1 : ∀ b, g (some b) = if b = a then 1 else 0) :
    MvPolynomial.eval₂Hom Polynomial.C g (∏ e ∈ S, (MvPolynomial.X none -
      ∑ b, MvPolynomial.X (some b) * MvPolynomial.C (f (e b) τ))) =
    ∏ e ∈ S, (Polynomial.X - Polynomial.C (f (e a) τ)) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, hg0,
    hg1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem height_one_spectrum_valuation_bound_valuation_height_bounds_5_2
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (noetherian_implies_local_constancy : theta_cubic_identities) (h_tau : distinct_vectors_ratio_approximation)
    (h_intro_var_14 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : Weierstrass_cyclotomic_data F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v) (le_self_pow_six : valuation_log_at v (6 * p : F) = 0)
    (hj : 0 ≤ valuation_log_at v (j_invariant_variant W)) (k : Fin 3) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    w.valuation L (hasse_invariant_component P.e k a) ≤ 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hw : ∀ x : F, v.valuation F x ≤ 1 → w.valuation L (algebraMap F L x) ≤ 1 := fun x hx => by
    rw [valuation_extension_formula_valuation_height_bounds_5_3 hwv]
    exact pow_le_one' hx _
  set T := (w.valuation L).integer
  have h_last_4 : (w.valuation L).Integers T := Valuation.integer.integers _
  have hinj : Function.Injective ι := ι.injective
  set R : Subring ℂ := T.map ι
  have h_coeff_bounded_2 : cyclotomic_subring p ≤ R := by
    rw [cyclotomic_subring, Subring.closure_le, Set.singleton_subset_iff]
    have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective hinj
    have house_pow_le_pow_house : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one house_pow_le_pow_house
    refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
    have zeta_is_integral : IsIntegral T ζ := ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 hp0, by simp [hζ.pow_eq_one]⟩
    exact Subring.pow_mem _ (h_last_4.mem_of_integral zeta_is_integral) i
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have delta_ne_zero_4 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have j_ratio_eq : modular_j_invariant_ratio P.τ = ι (algebraMap F L (j_invariant_variant W)) := by
    rw [j_invariant_equality_for_weierstrass_curve left_kernel_of_one_minus_eps _ delta_ne_zero_4 Λ hΛ P.τ hτ]
    simp [j_invariant_variant, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have h_j_lt_bound : modular_j_invariant_ratio P.τ ∈ R := j_ratio_eq ▸ ⟨_, hw _ ((valuation_nonneg_iff_le_one_j_invariant_torsion _).1 hj), rfl⟩
  let _ := sl2z_action_on_zmodp_valuation_height_bounds_5_2 p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p b τ
  have exp_nilpotent_intertiner : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ cyclotomic_subring p) ∧ qparam_expansion_property p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := h_w_le_lift k p b hb
      have h1 : Ξ b = fun τ => (power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p b τ :=
        funext fun τ => by simp [Ξ, hb]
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
  let ψ : Polynomial (cyclotomic_subring p) →+* R :=
    Polynomial.eval₂RingHom (Subring.inclusion h_coeff_bounded_2) ⟨modular_j_invariant_ratio P.τ, h_j_lt_bound⟩
  have hψ : R.subtype.comp ψ = Polynomial.eval₂RingHom (cyclotomic_subring p).subtype (modular_j_invariant_ratio P.τ) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [ψ]
  let seq_E6_toM : Option (Fin 2 → ZMod p) → Polynomial R :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let gap_expression : Option (Fin 2 → ZMod p) → Polynomial ℂ :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial R := MvPolynomial.eval₂Hom Polynomial.C seq_E6_toM (MvPolynomial.map ψ H)
  have key : ∀ Hc : MvPolynomial (Option (Fin 2 → ZMod p)) R,
      (MvPolynomial.eval₂Hom Polynomial.C seq_E6_toM Hc).map R.subtype =
        MvPolynomial.eval₂Hom Polynomial.C gap_expression (MvPolynomial.map R.subtype Hc) := by
    intro Hc
    induction Hc using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
    | mul_X f o hf =>
      simp only [map_mul, Polynomial.map_mul, hf, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      congr 1
      cases o with
      | none => simp [seq_E6_toM, gap_expression]
      | some b => by_cases h : b = a <;> simp [seq_E6_toM, gap_expression, h]
  have hQ := congrArg (MvPolynomial.eval₂Hom Polynomial.C gap_expression) (hH P.τ)
  rw [← hψ, ← MvPolynomial.map_map, ← key,
    mvPolynomial_eval_perm_product _ _ _ a gap_expression rfl fun b => rfl] at hQ
  have h_nat_degree_bound : (Q.map R.subtype).Monic := by
    rw [← hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  have h_witness_exists : Q.Monic := Polynomial.monic_of_injective Subtype.val_injective h_nat_degree_bound
  have bounded_integral_power_and_root : (Q.map R.subtype).eval (Ξ a P.τ) = 0 := by
    rw [← hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := Equiv.refl _) ?_ (by simp)
    refine Finset.mem_filter.2 ⟨?_, 1, fun b => one_smul _ b⟩
    convert Finset.mem_univ (Equiv.refl (Fin 2 → ZMod p))
  let eT : T ≃+* R := T.equivMapOfInjective ι hinj
  let all_valid_partitions_finset : Polynomial T := Q.map (eT.symm : R →+* T)
  set y : L := (power_of_twelve_p k p : L) * hasse_invariant_component P.e k a with hy
  have y_eq_xi_a : ι y = Ξ a P.τ := by
    simp only [y, map_mul, map_natCast, hasse_invariant_matches_eisenstein hΔ P k ha, Ξ, ha, ↓reduceIte]
  have hint : IsIntegral T y := by
    refine ⟨all_valid_partitions_finset, h_witness_exists.map _, hinj ?_⟩
    rw [Polynomial.hom_eval₂, map_zero, y_eq_xi_a, Polynomial.eval₂_map, ← bounded_integral_power_and_root, Polynomial.eval_map]
    congr 1
    ext x
    change ι ((eT.symm x : T) : L) = (x : ℂ)
    rw [← Subring.coe_equivMapOfInjective_apply T ι hinj, RingEquiv.apply_symm_apply]
  have hy1 : w.valuation L y ≤ 1 := h_last_4.mem_of_integral hint
  have h12 : w.valuation L (power_of_twelve_p k p : L) = 1 := by
    have h : (power_of_twelve_p k p : L) = algebraMap F L ((12 * p : F) ^ (k.val + 1)) := by
      simp [power_of_twelve_p, map_ofNat]
    rw [h, valuation_extension_formula_valuation_height_bounds_5_3 hwv, map_pow, valuation_of_twelve_p hp0 le_self_pow_six, one_pow, one_pow]
  rwa [hy, map_mul, h12, one_mul] at hy1

end valuation_height_bounds_4
