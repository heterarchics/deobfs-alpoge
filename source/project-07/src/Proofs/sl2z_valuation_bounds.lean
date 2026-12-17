module
public import Proofs.modular_invariant_axioms
public import Proofs.modular_approximation
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical WithZero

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

private lemma element_of_is_integral {p : ℕ} [Fact p.Prime] {y : ℂ}
    (hy : y ∈ cyclotomic_subring p) : IsIntegral ℤ y := by
  have hle : cyclotomic_subring p ≤ (integralClosure ℤ ℂ).toSubring := by
    unfold cyclotomic_subring
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have house_pow_le_pow_house : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    show IsIntegral ℤ _
    refine ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 (Fact.out : p.Prime).ne_zero, ?_⟩
    simp [house_pow_le_pow_house]
  exact hle hy

private lemma valuation_bound_for_j0_multiple (hT : axiom_bundle_for_modular_invariant_program) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (w' : HeightOneSpectrum (𝓞 M)) (τ₀ : ℍ) (j₀ : M)
    (sieve_bound : ιM j₀ = modular_j_invariant_ratio τ₀) (hj₁ : w'.valuation M j₀ ≤ 1) {a : Fin 2 → ZMod p} (ha : a ≠ 0)
    (y : M) (hy : ιM y = power_of_twelve_p 0 p * scaled_weierstrass_triple 0 p a τ₀) : w'.valuation M y ≤ 1 := by
  set T := (w'.valuation M).integer
  have h_last_4 : (w'.valuation M).Integers T := Valuation.integer.integers _
  have hinj : Function.Injective ιM := ιM.injective
  set R : Subring ℂ := T.map ιM
  set B : Subalgebra R ℂ := integralClosure R ℂ
  have hAB : ∀ z ∈ cyclotomic_subring p, z ∈ B := fun z hz =>
    (element_of_is_integral hz).tower_top
  have h_j_lt_bound : modular_j_invariant_ratio τ₀ ∈ R := sieve_bound ▸ ⟨j₀, hj₁, rfl⟩
  have h_valuation_bound_8 : modular_j_invariant_ratio τ₀ ∈ B := isIntegral_algebraMap (R := R) (x := ⟨modular_j_invariant_ratio τ₀, h_j_lt_bound⟩)
  let _ := sl2z_action_on_zmodp_valuation_height_bounds_5_2 p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (power_of_twelve_p 0 p : ℂ) * scaled_weierstrass_triple 0 p b τ
  have exp_nilpotent_intertiner : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ cyclotomic_subring p) ∧ qparam_expansion_property p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := hT.beta_seq_height_bound_5 0 p b hb
      have h1 : Ξ b = fun τ => (power_of_twelve_p 0 p : ℂ) * scaled_weierstrass_triple 0 p b τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) b τ, Ξ (g • b) (g • τ) = Ξ b τ := by
    intro g b τ
    change Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) (g • τ) = Ξ b τ
    by_cases hb : b = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, sl2z_action_preserves_nonzero g hb, ↓reduceIte]
      rw [hT.theta_covariance 0 p g b τ]
  obtain ⟨H, hH⟩ := hT.symmetric (cyclotomic_subring p) (Fin 2 → ZMod p) p p Ξ
    (Fact.out : p.Prime).pos exp_nilpotent_intertiner hinv
  let ψ : Polynomial (cyclotomic_subring p) →+* B :=
    Polynomial.eval₂RingHom ((cyclotomic_subring p).subtype.codRestrict B fun z => hAB z z.2)
      ⟨modular_j_invariant_ratio τ₀, h_valuation_bound_8⟩
  have hψ : (algebraMap B ℂ).comp ψ =
      Polynomial.eval₂RingHom (cyclotomic_subring p).subtype (modular_j_invariant_ratio τ₀) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [ψ]
      rfl
    · simp [ψ]
  let block_count_with_ceil : Option (Fin 2 → ZMod p) → Polynomial B :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let gap_expression : Option (Fin 2 → ZMod p) → Polynomial ℂ :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial B := MvPolynomial.eval₂Hom Polynomial.C block_count_with_ceil (MvPolynomial.map ψ H)
  have key : ∀ Hc : MvPolynomial (Option (Fin 2 → ZMod p)) B,
      (MvPolynomial.eval₂Hom Polynomial.C block_count_with_ceil Hc).map (algebraMap B ℂ) =
        MvPolynomial.eval₂Hom Polynomial.C gap_expression (MvPolynomial.map (algebraMap B ℂ) Hc) := by
    intro Hc
    induction Hc using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
    | mul_X f o hf =>
      simp only [map_mul, Polynomial.map_mul, hf, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      congr 1
      cases o with
      | none => simp [block_count_with_ceil, gap_expression]
      | some b => by_cases h : b = a <;> simp [block_count_with_ceil, gap_expression, h]
  have hQ := congrArg (MvPolynomial.eval₂Hom Polynomial.C gap_expression) (hH τ₀)
  rw [← hψ, ← MvPolynomial.map_map, ← key,
    mvPolynomial_eval_perm_product _ _ _ a gap_expression rfl fun b => rfl] at hQ
  have h_nat_degree_bound : (Q.map (algebraMap B ℂ)).Monic := by
    rw [← hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  have h_witness_exists : Q.Monic := Polynomial.monic_of_injective Subtype.val_injective h_nat_degree_bound
  have bounded_integral_power_and_root : (Q.map (algebraMap B ℂ)).eval (Ξ a τ₀) = 0 := by
    rw [← hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := Equiv.refl _) ?_ (by simp)
    refine Finset.mem_filter.2 ⟨?_, 1, fun b => one_smul _ b⟩
    convert Finset.mem_univ (Equiv.refl (Fin 2 → ZMod p))
  have h_indexed_eq : IsIntegral B (Ξ a τ₀) := ⟨Q, h_witness_exists, by rw [← Polynomial.eval_map]; exact bounded_integral_power_and_root⟩
  obtain ⟨P, p_eq_maximal_ideal, hP⟩ : IsIntegral R (Ξ a τ₀) := isIntegral_trans _ h_indexed_eq
  let eT : T ≃+* R := T.equivMapOfInjective ιM hinj
  have y_eq_xi_a : ιM y = Ξ a τ₀ := by simp only [hy, Ξ, ha, ↓reduceIte]
  have hint : IsIntegral T y := by
    refine ⟨P.map (eT.symm : R →+* T), p_eq_maximal_ideal.map _, hinj ?_⟩
    rw [Polynomial.hom_eval₂, map_zero, y_eq_xi_a, Polynomial.eval₂_map, ← hP]
    congr 1
    ext x
    change ιM ((eT.symm x : T) : M) = (x : ℂ)
    rw [← Subring.coe_equivMapOfInjective_apply T ιM hinj, RingEquiv.apply_symm_apply]
  exact h_last_4.mem_of_integral hint

private lemma valuation_of_divisors_of_six_p {M : Type} [Field M] [NumberField M] {p : ℕ}
    {w' : HeightOneSpectrum (𝓞 M)} (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) {n : ℕ}
    (hn : n ∣ 6 * p) : w'.valuation M (n : M) = 1 := by
  obtain ⟨k, hk⟩ := hn
  rw [← map_natCast (algebraMap (𝓞 M) M), HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro h
  exact hw' (by rw [hk, Nat.cast_mul]; exact w'.asIdeal.mul_mem_right _ h)

private lemma units_order_twelve_trivial {x : ℤᵐ⁰} (h : x ^ 12 = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (pow_lt_one₀ zero_le hx (by norm_num)).ne
  · exact hx
  · exact absurd h (one_lt_pow' hx (by norm_num)).ne'

theorem valuation_of_difference_of_j_invariants (hT : axiom_bundle_for_modular_invariant_program) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (w' : HeightOneSpectrum (𝓞 M))
    (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) (τ₀ : ℍ) (j₀ : M) (sieve_bound : ιM j₀ = modular_j_invariant_ratio τ₀)
    (h_val_j0_eq_one : w'.valuation M j₀ = 1) (h_val_1728 : w'.valuation M (j₀ - 1728) = 1)
    (Ξ : (Fin 2 → ZMod p) → M) (h_stabilizer_3 : ∀ v, v ≠ 0 → ιM (Ξ v) = power_of_twelve_p 0 p * scaled_weierstrass_triple 0 p v τ₀)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    w'.valuation M (Ξ a - Ξ b) = 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hinj : Function.Injective ιM := ιM.injective
  have h_val_eq_one_2 : w'.valuation M ((12 * p : ℕ) : M) = 1 := by
    rw [show 12 * p = 2 * (6 * p) by ring, Nat.cast_mul, map_mul,
      valuation_of_divisors_of_six_p hw' (Dvd.dvd.mul_right (by norm_num) p),
      valuation_of_divisors_of_six_p hw' dvd_rfl, one_mul]
  have hvp : w'.valuation M (p : M) = 1 := valuation_of_divisors_of_six_p hw' (dvd_mul_left p 6)
  have hj0 : j₀ ≠ 0 := fun h => by simp [h] at h_val_j0_eq_one
  have hj1 : j₀ - 1728 ≠ 0 := fun h => by simp [h] at h_val_1728
  set c₄ := eisenstein_g2_scaled τ₀ with c4_def
  set c₆ := eisenstein_g3_scaled τ₀ with h_g3_scaled
  set Δ := discriminant_j_invariant τ₀ with h_discriminant_2
  have left_kernel_of_one_minus_eps : c₄ ^ 3 / Δ = ιM j₀ := by rw [sieve_bound, ← hT.j_invariant_ratio τ₀]; rfl
  have iota_m_ne_zero : ιM j₀ ≠ 0 := (map_ne_zero ιM).2 hj0
  have hΔ : Δ ≠ 0 := fun h => iota_m_ne_zero (by rw [← left_kernel_of_one_minus_eps, h, div_zero])
  have hc₄ : c₄ ≠ 0 := fun h => iota_m_ne_zero (by rw [← left_kernel_of_one_minus_eps, h]; simp)
  have hrel : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2 := by
    rw [h_discriminant_2, discriminant_j_invariant]; ring
  have hJ' : c₆ ^ 2 / Δ = ιM (j₀ - 1728) := by
    rw [map_sub, ← left_kernel_of_one_minus_eps, map_ofNat, eq_comm, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination -hrel
  have c6_ne_zero_2 : c₆ ≠ 0 := fun h =>
    (map_ne_zero ιM).2 hj1 (by rw [← hJ', h]; simp)
  set D : M := ((12 * p : ℕ) : M) ^ 12 * j₀ ^ 4 * (j₀ - 1728) ^ 6 with h_disc_eq
  have h_denominator_one : w'.valuation M D = 1 := by
    simp only [h_disc_eq, map_mul, map_pow, h_val_eq_one_2, h_val_j0_eq_one, h_val_1728, one_pow, one_mul]
  have hD0 : D ≠ 0 := fun h => by simp [h] at h_denominator_one
  let U : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → M := fun x => (Ξ x.1 - Ξ x.2) ^ 12 / D
  have h_nonzero_pair : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      ιM (U x) = eta_quotient_ratio p x.1 x.2 τ₀ := by
    intro x h₁ h₂
    have h_iota_m_formula : ιM D = ((12 * p : ℕ) : ℂ) ^ 12 * (c₄ ^ 3 / Δ) ^ 4 * (c₆ ^ 2 / Δ) ^ 6 := by
      rw [left_kernel_of_one_minus_eps, hJ', h_disc_eq]; simp only [map_mul, map_pow, map_natCast]
    have h12 : ((12 * p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    simp only [U, map_div₀, map_pow, map_sub, h_stabilizer_3 _ h₁, h_stabilizer_3 _ h₂, h_iota_m_formula]
    simp only [power_of_twelve_p, scaled_weierstrass_triple, eta_quotient_ratio, Fin.val_zero, zero_add, pow_one]
    rw [← c4_def, ← h_g3_scaled, ← h_discriminant_2]
    field_simp
  have valuation_bound : ∀ v, v ≠ 0 → w'.valuation M (Ξ v) ≤ 1 := fun v boolean_component_weight =>
    valuation_bound_for_j0_multiple hT ιM p w' τ₀ j₀ sieve_bound h_val_j0_eq_one.le boolean_component_weight (Ξ v) (h_stabilizer_3 v boolean_component_weight)
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w'.valuation M (U x) ≤ 1 := by
    intro x h₁ h₂
    simp only [U, map_div₀, map_pow, h_denominator_one, div_one]
    refine pow_le_one' ((w'.valuation M).map_sub _ _ |>.trans (max_le (valuation_bound _ h₁) (valuation_bound _ h₂))) _
  obtain ⟨s, k, m, c, y, map_4, hk, hs, -, hy, h_smul_eq, H_product_rule⟩ :=
    existence_of_modular_approximation hT.symmetric hT.fiber_cardinality_bound_weierstrass_curve_lattice_embedding p a b ha hb hab hab'
  set u : M := (∏ x ∈ s, (p : M) ^ 24 * U x) ^ k with hu
  have h_obtained_3 : ιM u = c := by
    rw [← H_product_rule τ₀, hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (h_nonzero_pair x (hs x hx).1 (hs x hx).2.1)
  have hc0 : c ≠ 0 := by
    intro h
    have hp' : ((p : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp0)
    exact hp' (by rw [← h_smul_eq, h, zero_mul])
  have hu0 : u ≠ 0 := fun h => hc0 (by rw [← h_obtained_3, h, map_zero])
  set y' : M := (p : M) ^ m / u with def_y_prime
  have map_y_eq_y : ιM y' = y := by
    rw [def_y_prime, map_div₀, map_pow, map_natCast, h_obtained_3, ← h_smul_eq]
    field_simp
  have is_integral_pow : IsIntegral ℤ y' :=
    (isIntegral_algHom_iff ιM.toIntAlgHom hinj).1 (map_y_eq_y ▸ element_of_is_integral hy)
  have h_y_prime_exists : w'.valuation M y' ≤ 1 := w'.valuation_le_one (⟨y', is_integral_pow⟩ : 𝓞 M)
  have huy : u * y' = (p : M) ^ m := by rw [def_y_prime, mul_div_cancel₀ _ hu0]
  have independent_on_Z : 1 ≤ w'.valuation M u := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w'.valuation M) huy
    rw [map_mul, map_pow (w'.valuation M) (p : M) m, hvp, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt h_y_prime_exists).ne h
  have hvu : w'.valuation M u = (∏ x ∈ s, w'.valuation M (U x)) ^ k := by
    rw [hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, hvp, one_pow, one_mul]
  have h_valuation_eq_one_2 : w'.valuation M (U (a, b)) = 1 := by
    refine le_antisymm (hint (a, b) ha hb) (not_lt.1 fun hlt => ?_)
    have hlt' : ∏ x ∈ s, w'.valuation M (U x) < 1 := by
      rw [← Finset.mul_prod_erase s _ map_4]
      refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
      have hxs := hs x (Finset.mem_of_mem_erase hx)
      exact hint x hxs.1 hxs.2.1
    have h := pow_lt_one₀ zero_le hlt' hk.ne'
    rw [← hvu] at h
    exact absurd independent_on_Z (not_le.2 h)
  have house_pow_le_pow_house : (Ξ a - Ξ b) ^ 12 = U (a, b) * D := by
    simp only [U]
    rw [div_mul_cancel₀ _ hD0]
  have h12 : w'.valuation M (Ξ a - Ξ b) ^ 12 = 1 := by
    rw [← map_pow, house_pow_le_pow_house, map_mul, h_valuation_eq_one_2, h_denominator_one, one_mul]
  exact units_order_twelve_trivial h12

end valuation_height_bounds_4
