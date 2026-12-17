module
public import Mathlib

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.minimal_prime_specialization.Derivation
open MvPolynomial

section Chain
variable {ι A : Type} [Fintype ι] [CommRing A] [Algebra ℚ A]

theorem derivation_chain_rule_mvpolynomial_derivations_monotonicity_valuations (D : Derivation ℚ A A) (x : ι → A) (q : MvPolynomial ι ℚ) :
    D (aeval x q) = ∑ l, aeval x (pderiv l q) * D (x l) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, Derivation.leibniz, map_add, pderiv_X,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

omit [Fintype ι] in
theorem ring_hom_eq_aeval_derivation_quotient_rule (f : MvPolynomial ι ℚ →+* A) (r : MvPolynomial ι ℚ) :
    f r = aeval (fun l => f (X l)) r := by
  have : f = (aeval (fun l => f (X l))).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun q => ?_) (fun l => by simp)
    simpa using RingHom.congr_fun (Subsingleton.elim (f.comp C) (algebraMap ℚ A)) q
  exact RingHom.congr_fun this r

end Chain

section Minimal
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem minimal_prime_element_membership {I p : Ideal R} (hp : p ∈ I.minimalPrimes) {f : R} (hf : f ∈ p) :
    ∃ s ∉ p, ∃ N : ℕ, s * f ^ N ∈ I := by
  haveI : p.IsPrime := hp.1.1
  let A := Localization.AtPrime p
  have delta_bound_hypothesis := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := A) p I hp
  have hfA : algebraMap R A f ∈ (I.map (algebraMap R A)).radical := by
    rw [delta_bound_hypothesis]; exact Ideal.mem_map_of_mem _ hf
  obtain ⟨N, hN⟩ := hfA
  rw [← map_pow, IsLocalization.mem_map_algebraMap_iff p.primeCompl] at hN
  obtain ⟨⟨⟨a, ha⟩, ⟨t, ht⟩⟩, h⟩ := hN
  simp only [← map_mul] at h
  obtain ⟨⟨c, hc⟩, hc'⟩ := (IsLocalization.eq_iff_exists p.primeCompl A).1 h
  refine ⟨c * t, fun hmem => ?_, N, ?_⟩
  · rcases Ideal.IsPrime.mem_or_mem inferInstance hmem with h1 | h1
    · exact hc h1
    · exact ht h1
  · have : c * t * f ^ N = c * a := by simpa [mul_comm, mul_left_comm, mul_assoc] using hc'
    rw [this]; exact I.mul_mem_left c ha

theorem derivation_power_ideal_membership (D : Derivation ℚ R R) {I : Ideal R} (hI : ∀ a ∈ I, D a ∈ I) {u f : R} {m : ℕ}
    (h : u * f ^ (m + 1) ∈ I) : u ^ 2 * D f * f ^ m ∈ I := by
  have h1 : D (u * f ^ (m + 1)) ∈ I := hI _ h
  have h2 : u * D (u * f ^ (m + 1)) - D u * (u * f ^ (m + 1)) = ((m + 1 : ℕ) : R) * (u ^ 2 * D f * f ^ m) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast; ring
  have h3 : ((m + 1 : ℕ) : R) * (u ^ 2 * D f * f ^ m) ∈ I := by
    rw [← h2]; exact I.sub_mem (I.mul_mem_left _ h1) (I.mul_mem_left _ h)
  have h4 : algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹ * ((m + 1 : ℕ) : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have := I.mul_mem_left (algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹) h3
  rwa [← mul_assoc, h4, one_mul] at this

theorem derivation_preserves_minimal_prime (D : Derivation ℚ R R) {I p : Ideal R} (hI : ∀ a ∈ I, D a ∈ I)
    (hp : p ∈ I.minimalPrimes) {f : R} (hf : f ∈ p) : D f ∈ p := by
  haveI : p.IsPrime := hp.1.1
  obtain ⟨s, hs, N, hN⟩ := minimal_prime_element_membership hp hf
  by_contra hD
  have key : ∀ m : ℕ, ∀ u ∉ p, u * f ^ m ∈ I → False := by
    intro m
    induction m with
    | zero => intro u hu h; exact hu (hp.1.2 (by simpa using h))
    | succ m ih =>
      intro u hu h
      refine ih (u ^ 2 * D f) (fun hmem => ?_) (derivation_power_ideal_membership D hI h)
      rcases Ideal.IsPrime.mem_or_mem inferInstance hmem with h1 | h1
      · exact hu (Ideal.IsPrime.mem_of_pow_mem inferInstance 2 h1)
      · exact hD h1
  exact key N s hs hN

end Minimal

section Fraction
variable {R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]

def fraction_surjective (f : R →+* K) : Prop := ∀ y : K, ∃ a b : R, f b ≠ 0 ∧ f a / f b = y

variable {f : R →+* K} (D : Derivation ℚ R R)

def quotient_rule_derivation (hf : fraction_surjective f) (y : K) : K :=
  (f (D (hf y).choose) * f (hf y).choose_spec.choose - f (hf y).choose * f (D (hf y).choose_spec.choose)) /
    f (hf y).choose_spec.choose ^ 2

theorem quotient_rule_formula (hf : fraction_surjective f) (existence_of_differentiable_determinant_function : ∀ r, f r = 0 → f (D r) = 0) {a b : R} (hb : f b ≠ 0) :
    quotient_rule_derivation D hf (f a / f b) = (f (D a) * f b - f a * f (D b)) / f b ^ 2 := by
  have key : ∀ a' b' : R, f b' ≠ 0 → f a' / f b' = f a / f b →
      (f (D a') * f b' - f a' * f (D b')) / f b' ^ 2 = (f (D a) * f b - f a * f (D b)) / f b ^ 2 := by
    intro a' b' hb' h
    have e1 : f a' * f b = f a * f b' := (div_eq_div_iff hb' hb).1 h
    have e2 := existence_of_differentiable_determinant_function (a' * b - a * b') (by simp [e1])
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, map_add, map_mul] at e2
    rw [div_eq_div_iff (pow_ne_zero _ hb') (pow_ne_zero _ hb)]
    linear_combination (f b' * f b) * e2 + (-(f b * f (D b')) - f b' * f (D b)) * e1
  exact key _ _ (hf (f a / f b)).choose_spec.choose_spec.1 (hf (f a / f b)).choose_spec.choose_spec.2

def induced_derivation_on_field (hf : fraction_surjective f) (existence_of_differentiable_determinant_function : ∀ r, f r = 0 → f (D r) = 0) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := quotient_rule_derivation D hf
      map_add' := by
        intro y z
        obtain ⟨a, b, hb, rfl⟩ := hf y
        obtain ⟨c, d, hd, rfl⟩ := hf z
        have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : f (b * d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hd
        have : f a / f b + f c / f d = f (a * d + c * b) / f (b * d) := by
          rw [map_add, map_mul, map_mul, map_mul]; field_simp
        rw [this, quotient_rule_formula D hf existence_of_differentiable_determinant_function homogeneous_poly_eval_bound_galois_valuation_analytic_structure, quotient_rule_formula D hf existence_of_differentiable_determinant_function hb, quotient_rule_formula D hf existence_of_differentiable_determinant_function hd]
        simp only [map_add, map_mul, Derivation.leibniz, smul_eq_mul]
        field_simp
        ring
      map_smul' := by
        intro q y
        obtain ⟨a, b, hb, rfl⟩ := hf y
        have hq : ∀ r : R, f (q • r) = (q : K) * f r := by
          intro r
          rw [Algebra.smul_def, map_mul]
          congr 1
          simpa using RingHom.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ R)) (algebraMap ℚ K)) q
        have : q • (f a / f b) = f (q • a) / f b := by rw [hq, Rat.smul_def, mul_div_assoc]
        rw [this, quotient_rule_formula D hf existence_of_differentiable_determinant_function hb, quotient_rule_formula D hf existence_of_differentiable_determinant_function hb, D.map_smul, hq, hq,
          RingHom.id_apply, Rat.smul_def]
        ring }
    (by
      intro y z
      obtain ⟨a, b, hb, rfl⟩ := hf y
      obtain ⟨c, d, hd, rfl⟩ := hf z
      have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : f (b * d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hd
      have : f a / f b * (f c / f d) = f (a * c) / f (b * d) := by rw [map_mul, map_mul]; field_simp
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [this, quotient_rule_formula D hf existence_of_differentiable_determinant_function homogeneous_poly_eval_bound_galois_valuation_analytic_structure, quotient_rule_formula D hf existence_of_differentiable_determinant_function hb, quotient_rule_formula D hf existence_of_differentiable_determinant_function hd]
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]
      field_simp
      ring)

theorem induced_derivation_agrees_on_image (hf : fraction_surjective f) (existence_of_differentiable_determinant_function : ∀ r, f r = 0 → f (D r) = 0) (r : R) :
    induced_derivation_on_field D hf existence_of_differentiable_determinant_function (f r) = f (D r) := by
  have h := quotient_rule_formula D hf existence_of_differentiable_determinant_function (a := r) (b := 1) (by simp)
  simp only [map_one, div_one, Derivation.map_one_eq_zero, map_zero, mul_zero, sub_zero, mul_one, one_pow] at h
  exact h

theorem derivation_vanishing_on_image_is_zero (hf : fraction_surjective f) (E : Derivation ℚ K K) (hE : ∀ r, E (f r) = 0) :
    E = 0 := by
  ext y
  obtain ⟨a, b, hb, rfl⟩ := hf y
  have h := E.leibniz (f a / f b) (f b)
  rw [div_mul_cancel₀ _ hb, hE, hE, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at h
  simpa [hb, eq_comm] using h

end Fraction

end bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence.minimal_prime_specialization.Derivation
