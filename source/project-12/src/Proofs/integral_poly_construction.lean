import Proofs.normalized_height_bound

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main.Field

open Classical MvPolynomial bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main IntermediateField NumberField Height Module
open IsDedekindDomain valuation_derivation_core

namespace integral_construction_framework

def is_integral_over_complex {L : Type} [Field L] [Algebra ℂ L] (x e : L) : Prop :=
  @IsIntegral (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra e

def exists_bounded_mv_poly_rep (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (B : ℕ) (e : L) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℂ, P.totalDegree ≤ B ∧ aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e

def good_pair_condition_integral_construction_framework (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y e : L) : Prop :=
  exists_bounded_mv_poly_rep n f x y (polynomial_seventh_power_bound n) e ∧ ∃ r : Fin n → Polynomial ℂ, (∀ j, (r j).natDegree ≤ polynomial_seventh_power_bound n) ∧
    e ^ n + ∑ j, Polynomial.aeval x (r j) * e ^ (j : ℕ) = 0

def auxiliary_system_condition (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y ϖ : L)
    (ε : Fin 4 → Fin 7 → L) : Prop :=
  ∃ (γ η : L) (E : Fin 4 → Fin 7 → Fin 4 → L), good_pair_condition_integral_construction_framework n f x y γ ∧ good_pair_condition_integral_construction_framework n f x y η ∧
    (∀ i a j, good_pair_condition_integral_construction_framework n f x y (E i a j)) ∧ ϖ ^ n = Polynomial.aeval x f * γ ∧
    ∑ i, ∑ a, ε i a = 1 + Polynomial.aeval x f * η ∧
    ∀ i a, a ≠ 0 → ε i a * linear_2 c 1 x y i = ϖ * E i a 0 + Polynomial.aeval x f * E i a 1 ∧
      ε i a * ϖ ^ (a : ℕ) = linear_2 c 1 x y i * E i a 2 + Polynomial.aeval x f ^ 7 * E i a 3

def polynomial_identities_condition (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y ϖ : L) (ε : Fin 4 → Fin 7 → L) :
    Prop :=
  ∃ (A U : MvPolynomial (Fin 2) ℂ) (r : Polynomial ℂ) (E : Fin 4 → Fin 7 → Fin 2 → L),
    (∀ i a j, good_pair_condition_integral_construction_framework n f x y (E i a j)) ∧ A.totalDegree ≤ polynomial_seventh_power_bound n ∧ U.totalDegree ≤ polynomial_seventh_power_bound n ∧
    A.totalDegree + 2 * quadratic_growth_bound_diophantine_approximation_framework_3 n < quadratic_growth_bound_diophantine_approximation_framework_3 n * f.natDegree ∧ r.Monic ∧ r.natDegree ≤ polynomial_seventh_power_bound n ∧
    aeval ![x, y] U * aeval ![x, y] A = Polynomial.aeval x r ∧
    ∀ i a, ε i a * aeval ![x, y] A = ϖ ^ (quadratic_growth_bound_diophantine_approximation_framework_3 n / index_divisor a) * E i a 0 + Polynomial.aeval x f ^ quadratic_growth_bound_diophantine_approximation_framework_3 n * E i a 1

def full_construction_condition (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) :
    Prop :=
  ∃ (ϖ : L) (ε : Fin 4 → Fin 7 → L), good_pair_condition_integral_construction_framework n f x y ϖ ∧ (∀ i a, good_pair_condition_integral_construction_framework n f x y (ε i a)) ∧
    auxiliary_system_condition n c f x y ϖ ε ∧ polynomial_identities_condition n f x y ϖ ε

def is_minimal_polynomial_divisor (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ P : MvPolynomial (Fin 2) ℂ, aeval ![x, y] P = 0 → Φ ∣ P

def bounded_representative_condition (n : ℕ) (Φ : MvPolynomial (Fin 2) ℂ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L]
    (x y : L) : Prop :=
  ∀ e, is_integral_over_complex x e → ∃ P : MvPolynomial (Fin 2) ℂ, (∀ m ∈ P.support, m 1 < Φ.totalDegree) ∧
    aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e

def galois_character_descend (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e, is_integral_over_complex x e → ∀ m : ℕ, ∃ e' w, is_integral_over_complex x e' ∧ is_integral_over_complex x w ∧ e = e' + Polynomial.aeval x f ^ m * w ∧
    exists_bounded_mv_poly_rep n f x y ((m + 2 * n ^ 2) * f.natDegree + n) e'

def multivariate_to_univariate_degree_bound (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e, is_integral_over_complex x e → ∀ (G : Polynomial ℂ) (Q : MvPolynomial (Fin 2) ℂ) (B : ℕ), G ≠ 0 → Q.totalDegree ≤ B →
    aeval ![x, y] Q = Polynomial.aeval x G * (Polynomial.aeval x f ^ (2 * n ^ 2) * e) → exists_bounded_mv_poly_rep n f x y B e

def degree_bound_implies_approximation (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e (D : ℕ), is_integral_over_complex x e → exists_bounded_mv_poly_rep n f x y D e → n * (D + n) ≤ polynomial_seventh_power_bound n → good_pair_condition_integral_construction_framework n f x y e

def bivariate_to_univariate_factorization (n : ℕ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ A : MvPolynomial (Fin 2) ℂ, aeval ![x, y] A ≠ 0 → ∃ (U : MvPolynomial (Fin 2) ℂ) (r : Polynomial ℂ),
    r.Monic ∧ aeval ![x, y] U * aeval ![x, y] A = Polynomial.aeval x r ∧
    U.totalDegree ≤ 2 * n * (A.totalDegree + n) ∧ r.natDegree ≤ n * (A.totalDegree + n)

def prefix_filter_set (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L) (T : Finset (Valuation L Γ)) : Prop :=
  ∀ v, v ∈ T ↔ theory_with_continuous_lub ℂ v ∧ (∃ t, valuation_int_part (v t) = 1) ∧ v (Polynomial.aeval x f) < 1

def valuation_classification_property (c : Fin 4 → Fin 3 → ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ))
    (cl : Valuation L Γ → Fin 4 × Fin 7) : Prop :=
  ∀ v ∈ T, ((cl v).2 = 0 ∨ valuation_int_part (v (linear_2 c 1 x y (cl v).1)) = (cl v).2) ∧ ∀ g : Fin 2 → L,
    (∀ j, v (g j) ≤ 1) → ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1

def valuation_division_property_integral_construction_framework (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L) (T : Finset (Valuation L Γ)) :
    Prop :=
  ∀ u w : L, is_integral_over_complex x u → is_integral_over_complex x w → ∀ m : ℕ, (∀ v ∈ T, u = 0 ∨ (w ≠ 0 ∧ valuation_int_part (v w) ≤ valuation_int_part (v u)) ∨
    (m : ℤ) * valuation_int_part (v (Polynomial.aeval x f)) ≤ valuation_int_part (v u)) →
    ∃ b c, is_integral_over_complex x b ∧ is_integral_over_complex x c ∧ u = w * b + Polynomial.aeval x f ^ m * c

def approximation_existence_property_integral_construction_framework (Φ : MvPolynomial (Fin 2) ℂ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L)
    (T : Finset (Valuation L Γ)) : Prop :=
  (∀ v ∈ T, ∀ e, is_integral_over_complex x e → v e ≤ 1) ∧ (∀ v ∈ T, valuation_int_part (v (Polynomial.aeval x f)) ≤ Φ.totalDegree) ∧
  ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
    ∃ e, is_integral_over_complex x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ valuation_int_part (v (e - τ v))

def auxiliary_polynomial_existence_integral_construction_framework (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ))
    (cl : Valuation L Γ → Fin 4 × Fin 7) : Prop :=
  ∃ A : MvPolynomial (Fin 2) ℂ, A.totalDegree + 2 * quadratic_growth_bound_diophantine_approximation_framework_3 n < quadratic_growth_bound_diophantine_approximation_framework_3 n * f.natDegree ∧ aeval ![x, y] A ≠ 0 ∧
    ∀ v ∈ T, ((quadratic_growth_bound_diophantine_approximation_framework_3 n / index_divisor (cl v).2 : ℕ) : ℤ) ≤ valuation_int_part (v (aeval ![x, y] A))

def refined_division_with_approximation (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ)) :
    Prop :=
  ∀ u w : L, is_integral_over_complex x u → is_integral_over_complex x w → ∀ m transcendence_valuation_approximation inclusion_maps_integral_closure_into_val_ideal : ℕ, exists_bounded_mv_poly_rep n f x y transcendence_valuation_approximation u → exists_bounded_mv_poly_rep n f x y inclusion_maps_integral_closure_into_val_ideal w → m ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n →
    transcendence_valuation_approximation + inclusion_maps_integral_closure_into_val_ideal ≤ 10 ^ 5 * n ^ 6 → (∀ v ∈ T, u = 0 ∨ (w ≠ 0 ∧ valuation_int_part (v w) ≤ valuation_int_part (v u)) ∨
      (m : ℤ) * valuation_int_part (v (Polynomial.aeval x f)) ≤ valuation_int_part (v u)) →
    ∃ b c, good_pair_condition_integral_construction_framework n f x y b ∧ good_pair_condition_integral_construction_framework n f x y c ∧ u = w * b + Polynomial.aeval x f ^ m * c

def special_elements_existence (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (T : Finset (Valuation L Γ)) (cl : Valuation L Γ → Fin 4 × Fin 7) (ϖ : L) (ε : Fin 4 → Fin 7 → L) : Prop :=
  is_integral_over_complex x ϖ ∧ exists_bounded_mv_poly_rep n f x y (30 * n ^ 4) ϖ ∧ good_pair_condition_integral_construction_framework n f x y ϖ ∧
  (∀ i a, is_integral_over_complex x (ε i a) ∧ exists_bounded_mv_poly_rep n f x y (1600 * n ^ 4) (ε i a) ∧ good_pair_condition_integral_construction_framework n f x y (ε i a)) ∧
  ∀ v ∈ T, valuation_int_part (v ϖ) = 1 ∧ ∀ i a, (cl v = (i, a) → ε i a = 1 ∨ (quadratic_growth_bound_diophantine_approximation_framework_3 n : ℤ) ≤ valuation_int_part (v (ε i a - 1))) ∧
    (cl v ≠ (i, a) → ε i a = 0 ∨ (quadratic_growth_bound_diophantine_approximation_framework_3 n : ℤ) ≤ valuation_int_part (v (ε i a)))

theorem fin2_finsupp_sum_eq (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem aeval_bivariate_expansion_integral_construction_framework {R L : Type} [CommRing R] [Field L] [Algebra R L] (x y : L)
    (Q : MvPolynomial (Fin 2) R) :
    aeval ![x, y] Q = ∑ s ∈ Q.support, algebraMap R L (Q.coeff s) * (x ^ (s 0) * y ^ (s 1)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two]

theorem support_degree_le_total_degree_integral_construction_framework {R : Type} [CommSemiring R] (Q : MvPolynomial (Fin 2) R)
    (s : Fin 2 →₀ ℕ) (hs : s ∈ Q.support) : s 0 + s 1 ≤ Q.totalDegree := by
  have := MvPolynomial.le_totalDegree hs
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem dedekind_domain_bezout_from_valuations {R : Type} [CommRing R] [IsDedekindDomain R] {u w g : R} (hu : u ≠ 0)
    (hg : g ≠ 0) (h : ∀ P : IsDedekindDomain.HeightOneSpectrum R, g ∈ P.asIdeal →
      (w ≠ 0 ∧ multiplicity P.asIdeal (Ideal.span {w}) ≤ multiplicity P.asIdeal (Ideal.span {u})) ∨
      multiplicity P.asIdeal (Ideal.span {g}) ≤ multiplicity P.asIdeal (Ideal.span {u})) :
    ∃ b c, u = w * b + g * c := by
  have hgs : Ideal.span {g} ≠ ⊥ := by simpa using hg
  have hus : Ideal.span {u} ≠ ⊥ := by simpa using hu
  have hI : Ideal.span {w} ⊔ Ideal.span {g} ≠ ⊥ := ne_bot_of_le_ne_bot hgs le_sup_right
  have hdvd : Ideal.span {w} ⊔ Ideal.span {g} ∣ Ideal.span {u} := by
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI hus,
      Multiset.le_iff_count]
    intro K
    by_cases hK : K ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {w} ⊔ Ideal.span {g})
    · have hpr : Prime K := UniqueFactorizationMonoid.prime_of_normalized_factor K hK
      have h_k_ne_zero : K ≠ ⊥ := hpr.ne_zero
      let P : IsDedekindDomain.HeightOneSpectrum R := ⟨K, Ideal.isPrime_of_prime hpr, h_k_ne_zero⟩
      change Multiset.count P.asIdeal _ ≤ Multiset.count P.asIdeal _
      rw [P.count_normalizedFactors_eq_multiplicity hI,
        P.count_normalizedFactors_eq_multiplicity hus]
      have h_multiplicity_le := P.multiplicity_le_of_ideal_ge
        (le_sup_right : Ideal.span {g} ≤ Ideal.span {w} ⊔ Ideal.span {g}) hgs
      by_cases integer_primitive : g ∈ P.asIdeal
      · rcases h P integer_primitive with ⟨hw, hwu⟩ | hgu
        · have hws : Ideal.span {w} ≠ ⊥ := by simpa using hw
          exact (P.multiplicity_le_of_ideal_ge
            (le_sup_left : Ideal.span {w} ≤ Ideal.span {w} ⊔ Ideal.span {g}) hws).trans hwu
        · exact h_multiplicity_le.trans hgu
      · have h0 : multiplicity P.asIdeal (Ideal.span {g}) = 0 := by
          refine multiplicity_eq_zero_of_not_dvd ?_
          rw [Ideal.dvd_span_singleton]
          exact integer_primitive
        omega
    · rw [Multiset.count_eq_zero.mpr hK]
      exact Nat.zero_le _
  have hmem : u ∈ Ideal.span {w} ⊔ Ideal.span {g} :=
    Ideal.le_of_dvd hdvd (Ideal.mem_span_singleton_self u)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  exact ⟨b, c, by rw [← hyz]; ring⟩

def int_to_lex_ordered_group_hom : ℤ →+ ℝ ×ₗ ℤ where
  toFun k := toLex (0, k)
  map_zero' := rfl
  map_add' a b := by
    rw [← toLex_add, Prod.mk_add_mk, add_zero]

def int_to_gamma_hom : WithZero (Multiplicative ℤ) →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative int_to_lex_ordered_group_hom)

theorem int_to_gamma_exp_eq_lex (k : ℤ) :
    int_to_gamma_hom (WithZero.exp k) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem int_to_gamma_val_and_unitary (k : ℤ) : valuation_int_part (int_to_gamma_hom (WithZero.exp k)) = -k ∧
    log_cubed_bound (int_to_gamma_hom (WithZero.exp k)) = 0 := by
  rw [int_to_gamma_exp_eq_lex]
  constructor
  · simp only [valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rfl
  · simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rfl

theorem int_to_gamma_monotone : Monotone int_to_gamma_hom := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]
    exact zero_le
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm hab zero_le)
  rw [← WithZero.exp_log ha, ← WithZero.exp_log hb] at hab ⊢
  rw [WithZero.exp_le_exp] at hab
  rw [int_to_gamma_exp_eq_lex, int_to_gamma_exp_eq_lex, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  exact Or.inr ⟨rfl, hab⟩

theorem int_to_gamma_lt_one {a : WithZero (Multiplicative ℤ)} (ha : a < 1) : int_to_gamma_hom a < 1 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [map_zero]
    exact zero_lt_one
  rw [← WithZero.exp_log ha0] at ha ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  rw [← map_one int_to_gamma_hom, ← WithZero.exp_zero, int_to_gamma_exp_eq_lex, int_to_gamma_exp_eq_lex,
    WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, ha⟩

def p_adic_valuation {R : Type} (L : Type) [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] (P : IsDedekindDomain.HeightOneSpectrum R) : Valuation L Γ :=
  (P.valuation L).map int_to_gamma_hom int_to_gamma_monotone

theorem p_adic_valuation_properties {R L : Type} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] (P : IsDedekindDomain.HeightOneSpectrum R) :
    (∀ g, log_cubed_bound (p_adic_valuation L P g) = 0) ∧ (∃ t, valuation_int_part (p_adic_valuation L P t) = 1) ∧
    (∀ r : R, r ≠ 0 →
      valuation_int_part (p_adic_valuation L P (algebraMap R L r)) = multiplicity P.asIdeal (Ideal.span {r})) ∧
    (∀ r : R, r ∈ P.asIdeal → p_adic_valuation L P (algebraMap R L r) < 1) ∧
    (∀ r : R, p_adic_valuation L P (algebraMap R L r) ≤ 1) := by
  refine ⟨fun g => ?_, ?_, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [p_adic_valuation, Valuation.map_apply]
    rcases eq_or_ne (P.valuation L g) 0 with h | h
    · rw [h, map_zero]
      simp [log_cubed_bound]
    · rw [← WithZero.exp_log h]
      exact (int_to_gamma_val_and_unitary _).2
  · obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer L
    refine ⟨π, ?_⟩
    rw [p_adic_valuation, Valuation.map_apply, hπ, (int_to_gamma_val_and_unitary _).1]
    rfl
  · rw [p_adic_valuation, Valuation.map_apply, P.valuation_of_algebraMap,
      P.intValuation_eq_exp_neg_multiplicity hr, (int_to_gamma_val_and_unitary _).1, neg_neg]
  · rw [p_adic_valuation, Valuation.map_apply]
    exact int_to_gamma_lt_one ((P.valuation_lt_one_iff_mem (K := L) r).mpr hr)
  · rw [p_adic_valuation, Valuation.map_apply, ← map_one int_to_gamma_hom]
    exact int_to_gamma_monotone (P.valuation_le_one (K := L) r)

theorem valuation_of_lex_pair (r : ℝ) (k : ℤ) :
    valuation_int_part ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -k := by
  unfold valuation_int_part
  rw [dite_cond_eq_false (eq_false WithZero.coe_ne_zero), WithZero.unzero_coe]
  simp

theorem lex_le_iff_int_le (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem lex_lt_iff_int_lt (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a < b := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem lex_mul_adds_integers (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), a + b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp

theorem one_eq_lex_zero :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_one]
  rfl

theorem gamma_eq_lex_from_valuation (γ : Γ) (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -valuation_int_part γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨⟨r, k⟩, rfl⟩ : ∃ q : ℝ × ℤ, u = Multiplicative.ofAdd (toLex q) :=
    ⟨ofLex (Multiplicative.toAdd u), by simp⟩
  have hr : r = 0 := by
    unfold log_cubed_bound at hl
    rw [dite_cond_eq_false (eq_false WithZero.coe_ne_zero), WithZero.unzero_coe] at hl
    simpa using hl
  subst hr
  rw [valuation_of_lex_pair]
  simp

theorem valuation_nonneg_part_is_integer {L : Type} [Field L] {v : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) (g : L)
    (hg : g ≠ 0) : ∃ k : ℤ, v g =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ∧ valuation_int_part (v g) = k :=
  ⟨valuation_int_part (v g), gamma_eq_lex_from_valuation (v g) ((Valuation.ne_zero_iff v).mpr hg) (boolean_component_weight g), rfl⟩

theorem valuation_le_iff_int_bound {L : Type} [Field L] {v : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) (g : L)
    (M : ℤ) : (g = 0 ∨ M ≤ valuation_int_part (v g)) ↔
      v g ≤ ((Multiplicative.ofAdd (toLex ((0 : ℝ), -M)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  by_cases hg : g = 0
  · subst hg
    simp
  · obtain ⟨k, hk, hk'⟩ := valuation_nonneg_part_is_integer boolean_component_weight g hg
    rw [hk', hk, lex_le_iff_int_le]
    simp only [hg, false_or]
    omega

theorem valuation_full_property_bundle {L : Type} [Field L] {v : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) :
    (∀ g : L, g ≠ 0 →
      v g = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -valuation_int_part (v g))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)) ∧
    (∀ g h : L, g ≠ 0 → h ≠ 0 → valuation_int_part (v (g * h)) = valuation_int_part (v g) + valuation_int_part (v h)) ∧
    (∀ g : L, g ≠ 0 → valuation_int_part (v g⁻¹) = -valuation_int_part (v g)) ∧
    (∀ g : L, g ≠ 0 → (v g ≤ 1 ↔ 0 ≤ valuation_int_part (v g))) ∧
    (∀ g : L, g ≠ 0 → (v g < 1 ↔ 0 < valuation_int_part (v g))) ∧
    (∀ g : L, g ≠ 0 → (v g = 1 ↔ valuation_int_part (v g) = 0)) ∧
    (∀ g h : L, g ≠ 0 → h ≠ 0 → (v g ≤ v h ↔ valuation_int_part (v h) ≤ valuation_int_part (v g))) ∧
    (∀ (M : ℤ) (g h : L), (g = 0 ∨ M ≤ valuation_int_part (v g)) → (h = 0 ∨ M ≤ valuation_int_part (v h)) →
      g + h = 0 ∨ M ≤ valuation_int_part (v (g + h))) ∧
    ∀ {ι : Type} (S : Finset ι) (g : ι → L) (M : ℤ), (∀ i ∈ S, g i = 0 ∨ M ≤ valuation_int_part (v (g i))) →
      ∑ i ∈ S, g i = 0 ∨ M ≤ valuation_int_part (v (∑ i ∈ S, g i)) := by
  refine ⟨fun g hg => gamma_eq_lex_from_valuation (v g) ((Valuation.ne_zero_iff v).mpr hg) (boolean_component_weight g), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    obtain ⟨k, hk, hk'⟩ := valuation_nonneg_part_is_integer boolean_component_weight g hg
    obtain ⟨l, hl, hl'⟩ := valuation_nonneg_part_is_integer boolean_component_weight h hh
    rw [hk', hl', map_mul, hk, hl, lex_mul_adds_integers, valuation_of_lex_pair]
    ring
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := valuation_nonneg_part_is_integer boolean_component_weight g hg
    obtain ⟨l, hl, hl'⟩ := valuation_nonneg_part_is_integer boolean_component_weight g⁻¹ (inv_ne_zero hg)
    have h1 : v (g⁻¹ * g) = 1 := by rw [inv_mul_cancel₀ hg, map_one]
    rw [map_mul, hl, hk, lex_mul_adds_integers, one_eq_lex_zero, WithZero.coe_inj,
      Multiplicative.ofAdd.injective.eq_iff, toLex_inj] at h1
    simp only [Prod.mk.injEq, true_and] at h1
    rw [hk', hl']
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := valuation_nonneg_part_is_integer boolean_component_weight g hg
    rw [hk', hk, one_eq_lex_zero, lex_le_iff_int_le]
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := valuation_nonneg_part_is_integer boolean_component_weight g hg
    rw [hk', hk, one_eq_lex_zero, lex_lt_iff_int_lt]
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := valuation_nonneg_part_is_integer boolean_component_weight g hg
    rw [hk', hk, one_eq_lex_zero, WithZero.coe_inj, Multiplicative.ofAdd.injective.eq_iff, toLex_inj]
    simp only [Prod.mk.injEq, true_and]
    omega
  · intro g h hg hh
    obtain ⟨k, hk, hk'⟩ := valuation_nonneg_part_is_integer boolean_component_weight g hg
    obtain ⟨l, hl, hl'⟩ := valuation_nonneg_part_is_integer boolean_component_weight h hh
    rw [hk', hl', hk, hl, lex_le_iff_int_le]
    omega
  · intro M g h hg hh
    exact (valuation_le_iff_int_bound boolean_component_weight _ M).2
      (v.map_add_le ((valuation_le_iff_int_bound boolean_component_weight g M).1 hg) ((valuation_le_iff_int_bound boolean_component_weight h M).1 hh))
  · intro ι S g M hS
    exact (valuation_le_iff_int_bound boolean_component_weight _ M).2
      (v.map_sum_le fun i hi => (valuation_le_iff_int_bound boolean_component_weight (g i) M).1 (hS i hi))

theorem valuation_eval_leading_term {L : Type} [Field L] (v : Valuation L Γ) (g : Polynomial L) (z : L)
    (hc : ∀ i, v (g.coeff i) ≤ 1) (hl : v g.leadingCoeff = 1) (hz : 1 < v z) :
    v (g.eval z) = v z ^ g.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  have hlead : v (g.coeff g.natDegree * z ^ g.natDegree) = v z ^ g.natDegree := by
    rw [map_mul, map_pow, Polynomial.coeff_natDegree, hl, one_mul]
  rw [← hlead]
  apply Valuation.map_add_eq_of_lt_right
  rw [hlead]
  apply v.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hz)))
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow]
  calc v (g.coeff i) * v z ^ i ≤ v z ^ i := mul_le_of_le_one_left' (hc i)
    _ < v z ^ g.natDegree := pow_lt_pow_right₀ hz hi

theorem valuation_int_part_zero_maps_to_zero : valuation_int_part (0 : Γ) = 0 := by
  simp [valuation_int_part]

theorem pow_int_mul {L : Type} [Field L] {v : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0)
    {t : L} (height_of_finite_family_nonneg : t ≠ 0) (j : ℕ) : valuation_int_part (v (t ^ j)) = (j : ℤ) * valuation_int_part (v t) := by
  obtain ⟨-, hA2, -⟩ := valuation_full_property_bundle boolean_component_weight
  induction j with
  | zero =>
    have h1 := hA2 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h1
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ j ih =>
    rw [pow_succ, hA2 _ _ (pow_ne_zero _ height_of_finite_family_nonneg) height_of_finite_family_nonneg, ih]
    push_cast
    ring

theorem mv_poly_aeval_degree_bound {R : Type} [CommRing R] (P : MvPolynomial (Fin 2) ℤ) (D : ℕ) (u : R)
    (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
      (aeval ![Polynomial.C u, Polynomial.X] P).coeff D = (P.coeff (Finsupp.single 1 D) : R) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P = ∑ m ∈ P.support,
      Polynomial.C ((P.coeff m : R) * u ^ (m 0)) * Polynomial.X ^ (m 1) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul, Polynomial.C_pow, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega)
  · rw [hsum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm kernel_nonzero_3
      rw [if_neg]
      intro hD
      have h0 : m 0 = 0 := by have := hP m hm; omega
      apply kernel_nonzero_3
      ext i
      fin_cases i <;> simp [h0, hD]
    · intro hm
      rw [MvPolynomial.notMem_support_iff] at hm
      simp [hm]

theorem aeval_aeval_composition_integral_construction_framework {K E : Type} [Field K] [Field E] [Algebra K E] (x' : K) (y : E)
    (P : MvPolynomial (Fin 2) ℤ) :
    Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
      aeval ![algebraMap K E x', y] P := by
  rw [show Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
    ((Polynomial.aeval y).restrictScalars ℤ) (aeval ![Polynomial.C x', Polynomial.X] P) from rfl,
    MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g : Fin 2 → E => aeval g P) (funext fun i => ?_)
  fin_cases i <;> simp

theorem val_pow_nat {L : Type} [Field L] {v : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0)
    (g : L) (hg : g ≠ 0) (n : ℕ) : valuation_int_part (v (g ^ n)) = n * valuation_int_part (v g) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ((valuation_full_property_bundle boolean_component_weight).2.2.2.2.2.1 1 one_ne_zero).1 (map_one v)
  | succ n ih =>
    rw [pow_succ, (valuation_full_property_bundle boolean_component_weight).2.1 _ _ (pow_ne_zero n hg) hg, ih]
    push_cast
    ring

theorem valuation_order_preserving_integral_construction_framework {L : Type} [Field L] {v v' : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0)
    (hv' : ∀ g, log_cubed_bound (v' g) = 0) (h : ∀ g, v g ≤ 1 → v' g ≤ 1) (g k : L) (hg : g ≠ 0) (hk : k ≠ 0)
    (hle : valuation_int_part (v k) ≤ valuation_int_part (v g)) : valuation_int_part (v' k) ≤ valuation_int_part (v' g) := by
  obtain ⟨-, m1, choice_I2_lower_bound, l1, -⟩ := valuation_full_property_bundle boolean_component_weight
  obtain ⟨-, max_val_second_pair, choice_alpha_exponential_bound, height_2_decomposition, -⟩ := valuation_full_property_bundle hv'
  have hk' : k⁻¹ ≠ 0 := inv_ne_zero hk
  have hgk : g * k⁻¹ ≠ 0 := mul_ne_zero hg hk'
  have h1 : v (g * k⁻¹) ≤ 1 := by
    rw [l1 _ hgk, m1 _ _ hg hk', choice_I2_lower_bound _ hk]
    omega
  have h2 := (height_2_decomposition _ hgk).1 (h _ h1)
  rw [max_val_second_pair _ _ hg hk', choice_alpha_exponential_bound _ hk] at h2
  omega

theorem distinct_valuations_separated_integral_construction_framework {L : Type} [Field L] {v v' : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0)
    (hv' : ∀ g, log_cubed_bound (v' g) = 0) (ht : ∃ t, valuation_int_part (v t) = 1) (ht' : ∃ t, valuation_int_part (v' t) = 1) (kernel_nonzero_3 : v ≠ v') :
    ∃ g, v g ≤ 1 ∧ 1 < v' g := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ := ht
  obtain ⟨t', ht'⟩ := ht'
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rintro rfl
    simp [valuation_int_part] at ht
  have t_ne_zero_2 : t' ≠ 0 := by
    rintro rfl
    simp [valuation_int_part] at ht'
  obtain ⟨e1, -, choice_I2_lower_bound, l1, -⟩ := valuation_full_property_bundle boolean_component_weight
  obtain ⟨e2, -, choice_alpha_exponential_bound, height_2_decomposition, -⟩ := valuation_full_property_bundle hv'
  have hk : 0 ≤ valuation_int_part (v' t) := (height_2_decomposition t height_of_finite_family_nonneg).1 (hcon t ((l1 t height_of_finite_family_nonneg).2 (by omega)))
  have pos : ∀ g : L, g ≠ 0 → ∀ n : ℕ, valuation_int_part (v g) = n → valuation_int_part (v' g) = n * valuation_int_part (v' t) := by
    intro g hg n hn
    have hp := pow_ne_zero n height_of_finite_family_nonneg
    have q : valuation_int_part (v (t ^ n)) = n := by rw [val_pow_nat boolean_component_weight t height_of_finite_family_nonneg, ht, mul_one]
    have a1 := valuation_order_preserving_integral_construction_framework boolean_component_weight hv' hcon g (t ^ n) hg hp (le_of_eq (q.trans hn.symm))
    have a2 := valuation_order_preserving_integral_construction_framework boolean_component_weight hv' hcon (t ^ n) g hp hg (le_of_eq (hn.trans q.symm))
    rw [val_pow_nat hv' t height_of_finite_family_nonneg] at a1 a2
    exact le_antisymm a2 a1
  have key : ∀ g : L, g ≠ 0 → valuation_int_part (v' g) = valuation_int_part (v' t) * valuation_int_part (v g) := by
    intro g hg
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (valuation_int_part (v g))
    · rw [pos g hg n hn, hn]
      ring
    · have hi := pos g⁻¹ (inv_ne_zero hg) n (by rw [choice_I2_lower_bound g hg, hn, neg_neg])
      rw [choice_alpha_exponential_bound g hg] at hi
      rw [hn]
      linear_combination (-1 : ℤ) * hi
  have from_membership : valuation_int_part (v' t) = 1 := by
    have := key t' t_ne_zero_2
    rw [ht'] at this
    exact Int.eq_one_of_mul_eq_one_right hk this.symm
  apply kernel_nonzero_3
  apply Valuation.ext
  intro g
  by_cases hg : g = 0
  · simp [hg]
  · have e : valuation_int_part (v' g) = valuation_int_part (v g) := by rw [key g hg, from_membership, one_mul]
    rw [e1 g hg, e2 g hg, e]

theorem val_pow_nat_u {L : Type} [Field L] {u : Valuation L Γ} (hu : ∀ g, log_cubed_bound (u g) = 0)
    {z : L} (hz : z ≠ 0) (m : ℕ) : valuation_int_part (u (z ^ m)) = m * valuation_int_part (u z) := by
  induction m with
  | zero =>
    simpa using ((valuation_full_property_bundle hu).2.2.2.2.2.1 1 one_ne_zero).1 (map_one u)
  | succ k ih =>
    rw [pow_succ, (valuation_full_property_bundle hu).2.1 _ _ (pow_ne_zero _ hz) hz, ih]
    push_cast; ring

theorem val_pow_nat_v {L : Type} [Field L] {v : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0)
    {g : L} (hg : g ≠ 0) (k : ℕ) : valuation_int_part (v (g ^ k)) = k * valuation_int_part (v g) := by
  have transfer_structure_congruence := valuation_full_property_bundle boolean_component_weight
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact (transfer_structure_congruence.2.2.2.2.2.1 1 one_ne_zero).1 (map_one v)
  | succ k ih =>
    rw [pow_succ, transfer_structure_congruence.2.1 _ _ (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem val_pow_nat_v2 {L : Type} [Field L] {v : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0)
    {g : L} (hg : g ≠ 0) (k : ℕ) : valuation_int_part (v (g ^ k)) = k * valuation_int_part (v g) := by
  obtain ⟨-, hmul, -⟩ := valuation_full_property_bundle boolean_component_weight
  induction k with
  | zero =>
    have h := hmul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ k ih =>
    rw [pow_succ, hmul _ _ (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem val_div_integral_construction_framework {L : Type} [Field L] {v : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0)
    {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : valuation_int_part (v (g / h)) = valuation_int_part (v g) - valuation_int_part (v h) := by
  obtain ⟨-, hmul, hinv, -⟩ := valuation_full_property_bundle boolean_component_weight
  rw [div_eq_mul_inv, hmul _ _ hg (inv_ne_zero hh), hinv _ hh]
  ring

def int_to_gamma (a : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem int_to_gamma_le_iff {a b : ℤ} : int_to_gamma a ≤ int_to_gamma b ↔ a ≤ b := by
  simp [int_to_gamma, Prod.Lex.toLex_le_toLex]

theorem int_to_gamma_lt_iff {a b : ℤ} : int_to_gamma a < int_to_gamma b ↔ a < b := by
  simp [int_to_gamma, Prod.Lex.toLex_lt_toLex]

theorem int_to_gamma_mul (a b : ℤ) : int_to_gamma a * int_to_gamma b = int_to_gamma (a + b) := by
  simp only [int_to_gamma, ← WithZero.coe_mul, ← ofAdd_add]
  rw [show toLex ((0 : ℝ), a) + toLex ((0 : ℝ), b) = toLex ((0 : ℝ) + 0, a + b) from rfl, add_zero]

theorem valuation_one_eq_one_integral_construction_framework : int_to_gamma 0 = 1 := rfl

theorem valuation_zero_iff_eq_neg_val {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) : γ = int_to_gamma (-valuation_int_part γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, not_false_eq_true, dite_eq_right,
    WithZero.unzero_coe] at hl ⊢
  simp only [neg_neg, int_to_gamma]
  congr 1
  have hu : u = Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd u)).1, (ofLex (Multiplicative.toAdd u)).2)) := rfl
  conv_lhs => rw [hu]
  rw [hl]

theorem valuation_unit_implies_nonzero_integral_construction_framework {L : Type} [Field L] {v : Valuation L Γ}
    {t : L} (ht : valuation_int_part (v t) = 1) : t ≠ 0 := by
  rintro rfl
  simp [valuation_int_part] at ht

theorem valuation_sum_dominant_term_integral_construction_framework {L : Type} [Field L] {v : Valuation L Γ} {z : L} (hz : 1 < v z) {ι : Type}
    (s : Finset ι) (b : ι → L) (k : ι → ℕ) (i0 : ι) (kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i0 ∈ s) (corollary_Q : v (b i0) = 1)
    (hb : ∀ i ∈ s, i ≠ i0 → k i < k i0 ∧ v (b i) ≤ 1) :
    v (∑ i ∈ s, b i * z ^ k i) = v z ^ k i0 := by
  rw [← Finset.add_sum_erase s _ kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
  have hlead : v (b i0 * z ^ k i0) = v z ^ k i0 := by rw [map_mul, corollary_Q, one_mul, map_pow]
  rw [v.map_add_eq_of_lt_left, hlead]
  rw [hlead]
  apply v.map_sum_lt' (pow_pos (zero_lt_one.trans hz) _)
  intro i hi
  obtain ⟨hk, main_hypothesis_chain_two_unconditional⟩ := hb i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  rw [map_mul, map_pow]
  calc v (b i) * v z ^ k i ≤ 1 * v z ^ k i := by gcongr
    _ = v z ^ k i := one_mul _
    _ < v z ^ k i0 := pow_lt_pow_right₀ hz hk

theorem div_formula (n : ℕ) (a : Fin 7) : quadratic_growth_bound_diophantine_approximation_framework_3 n / index_divisor a = 84 / index_divisor a * (n ^ 2 + n + 1) := by
  unfold quadratic_growth_bound_diophantine_approximation_framework_3
  generalize n ^ 2 + n + 1 = R
  fin_cases a <;> simp [index_divisor] <;> omega

theorem bound_chain_with_R_S_F {R S de F n : ℕ} (hR : R = n ^ 2 + n + 1) (hde : de ≤ n) (h1 : 0 < de)
    (hs : S + 168 * de < 84 * de * F) :
    R * S < (84 * R * F - 2 * (84 * R) - 1 + 2 - de) * de ∧
      84 * R * F - 2 * (84 * R) - 1 + 2 * (84 * R) < 84 * R * F ∧ 3 ≤ F := by
  have hF : 3 ≤ F := by
    by_contra h
    push Not at h
    have : 84 * de * F ≤ 84 * de * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 3 := ⟨F - 3, by omega⟩
  have e0 : 84 * R * (G + 3) = 84 * (R * G) + 252 * R := by ring
  have e1 : 84 * de * (G + 3) = 84 * (de * G) + 252 * de := by ring
  rw [e1] at hs
  rw [e0]
  have hR1 : n ≤ R := by rw [hR]; omega
  have h_de_sq_lt : de * de < R + de := by
    have : de * de ≤ n * n := Nat.mul_le_mul hde hde
    rw [hR]
    nlinarith
  refine ⟨?_, by omega, by omega⟩
  have e2 : 84 * (R * G) + 252 * R - 2 * (84 * R) - 1 + 2 - de =
      84 * (R * G) + 84 * R + 1 - de := by
    omega
  rw [e2]
  have h_moller_cond : de ≤ 84 * (R * G) + 84 * R + 1 := by omega
  zify [h_moller_cond]
  have hS : (S : ℤ) + 1 ≤ 84 * (de * G) + 84 * de := by
    exact_mod_cast (by omega : S + 1 ≤ 84 * (de * G) + 84 * de)
  have de_mul_lt : (de : ℤ) * de < R + de := by exact_mod_cast h_de_sq_lt
  nlinarith [mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℤ) ≤ R)]

theorem complex_bound_by {n d m transcendence_valuation_approximation inclusion_maps_integral_closure_into_val_ideal : ℕ} (hd : d ≤ 6 * n ^ 2) (hm : m ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n)
    (hB : transcendence_valuation_approximation + inclusion_maps_integral_closure_into_val_ideal ≤ 10 ^ 5 * n ^ 6) :
    n * (2 * n ^ 2 * d + transcendence_valuation_approximation + inclusion_maps_integral_closure_into_val_ideal + ((m + 2 * n ^ 2) * d + n) + n) ≤ polynomial_seventh_power_bound n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  unfold polynomial_seventh_power_bound
  unfold quadratic_growth_bound_diophantine_approximation_framework_3 at hm
  have h_half_dim : m * d ≤ (84 * (n ^ 2 + n + 1)) * (6 * n ^ 2) := Nat.mul_le_mul hm hd
  have factorial_divisibility_preservation : n ^ 2 * d ≤ n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul_left _ hd
  have p1 : n ≤ n ^ 6 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have p2 : n ^ 2 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have two_pow_le_ack_three : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have pow_four_le_two_pow : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have opaque_X_property_from_group_data : 2 * n ^ 2 * d + transcendence_valuation_approximation + inclusion_maps_integral_closure_into_val_ideal + ((m + 2 * n ^ 2) * d + n) + n ≤ 101600 * n ^ 6 := by
    nlinarith
  calc n * (2 * n ^ 2 * d + transcendence_valuation_approximation + inclusion_maps_integral_closure_into_val_ideal + ((m + 2 * n ^ 2) * d + n) + n)
      ≤ n * (101600 * n ^ 6) := Nat.mul_le_mul_left _ opaque_X_property_from_group_data
    _ ≤ (9 * n) ^ 7 := by ring_nf; nlinarith [Nat.zero_le (n ^ 7)]

theorem integer_part_mul_additive (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [valuation_int_part, ← WithZero.coe_mul, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
    toAdd_mul, ofLex_add, Prod.snd_add, neg_add]

theorem order_reversal_same_integer_part (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : log_cubed_bound a = log_cubed_bound b) :
    a ≤ b ↔ valuation_int_part b ≤ valuation_int_part a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff, hl]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem valuation_order_reversal_integral_construction_framework {L : Type} [Field L] {v : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) {g h : L}
    (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ valuation_int_part (v h) ≤ valuation_int_part (v g) :=
  order_reversal_same_integer_part _ _ ((Valuation.ne_zero_iff v).2 hg) ((Valuation.ne_zero_iff v).2 hh)
    ((boolean_component_weight g).trans (boolean_component_weight h).symm)

theorem valuation_sum_lower_bound_integral_construction_framework {L : Type} [Field L] {v : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) {g h : L}
    {k : ℤ} (hg : g = 0 ∨ k ≤ valuation_int_part (v g)) (hh : h = 0 ∨ k ≤ valuation_int_part (v h)) :
    g + h = 0 ∨ k ≤ valuation_int_part (v (g + h)) := by
  by_cases hg0 : g = 0
  · subst hg0
    simpa using hh
  by_cases height_bound_with_discriminant_height_and_lattice_definitions : h = 0
  · subst height_bound_with_discriminant_height_and_lattice_definitions
    simpa using hg
  by_cases hs : g + h = 0
  · exact Or.inl hs
  right
  have hg' := hg.resolve_left hg0
  have hh' := hh.resolve_left height_bound_with_discriminant_height_and_lattice_definitions
  rcases le_max_iff.1 (v.map_add g h) with hm | hm
  · exact hg'.trans ((valuation_order_reversal_integral_construction_framework boolean_component_weight hs hg0).1 hm)
  · exact hh'.trans ((valuation_order_reversal_integral_construction_framework boolean_component_weight hs height_bound_with_discriminant_height_and_lattice_definitions).1 hm)

theorem perturbation_preserves_bound {L : Type} [Field L] {v : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0)
    (h1 : valuation_int_part (v 1) = 0) {F e e' w τ : L} {k : ℕ} (hF : v F < 1) (hw : v w ≤ 1)
    (he : e = e' + F ^ k * w) (ha : e = τ ∨ (k : ℤ) ≤ valuation_int_part (v (e - τ))) :
    e' = τ ∨ (k : ℤ) ≤ valuation_int_part (v (e' - τ)) := by
  have hk : F ^ k * w = 0 ∨ (k : ℤ) ≤ valuation_int_part (v (F ^ k * w)) := by
    by_cases h0 : F ^ k * w = 0
    · exact Or.inl h0
    right
    have h_diophantine_result : F ^ k ≠ 0 := left_ne_zero_of_mul h0
    have hw0 : w ≠ 0 := right_ne_zero_of_mul h0
    rw [map_mul,
      integer_part_mul_additive _ _ ((Valuation.ne_zero_iff v).2 h_diophantine_result) ((Valuation.ne_zero_iff v).2 hw0)]
    have hw' : 0 ≤ valuation_int_part (v w) := by
      have := (valuation_order_reversal_integral_construction_framework boolean_component_weight hw0 one_ne_zero).1 (hw.trans_eq (map_one v).symm)
      rwa [h1] at this
    have house_pow_le_pow_house : ∀ j : ℕ, F ^ j ≠ 0 → (j : ℤ) ≤ valuation_int_part (v (F ^ j)) := by
      intro j
      induction j with
      | zero => intro _; rw [pow_zero, h1]; simp
      | succ j ih =>
        intro hj
        have hF0 : F ≠ 0 := fun h => hj (by simp [h])
        have hj' : F ^ j ≠ 0 := pow_ne_zero _ hF0
        rw [pow_succ, map_mul,
          integer_part_mul_additive _ _ ((Valuation.ne_zero_iff v).2 hj') ((Valuation.ne_zero_iff v).2 hF0)]
        have spectrum_map_composition_2 : 1 ≤ valuation_int_part (v F) := by
          by_contra hc
          have : v 1 ≤ v F := (valuation_order_reversal_integral_construction_framework boolean_component_weight one_ne_zero hF0).2 (by rw [h1]; omega)
          rw [map_one] at this
          exact absurd hF (not_lt.2 this)
        push_cast
        linarith [ih hj']
    linarith [house_pow_le_pow_house k h_diophantine_result]
  have hsub : e' - τ = (e - τ) + -(F ^ k * w) := by rw [he]; ring
  have hg : e - τ = 0 ∨ (k : ℤ) ≤ valuation_int_part (v (e - τ)) := by
    rcases ha with h | h
    · left; rw [h, sub_self]
    · right; exact h
  have hh : -(F ^ k * w) = 0 ∨ (k : ℤ) ≤ valuation_int_part (v (-(F ^ k * w))) := by
    rcases hk with h | h
    · left; rw [h, neg_zero]
    · right; rwa [Valuation.map_neg]
  rcases valuation_sum_lower_bound_integral_construction_framework boolean_component_weight hg hh with h | h
  · left
    rw [← hsub] at h
    exact sub_eq_zero.1 h
  · right
    rwa [← hsub] at h

theorem poly_bound_30n4 {n d : ℕ} (hd : d ≤ 6 * n ^ 2) : (2 + 2 * n ^ 2) * d + n ≤ 30 * n ^ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hd
    simp [hd]
  have h1 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  calc (2 + 2 * n ^ 2) * d + n ≤ (2 + 2 * n ^ 2) * (6 * n ^ 2) + n := by gcongr
    _ ≤ 30 * n ^ 4 := by nlinarith

theorem poly_bound_1600n4 {n d : ℕ} (hd : d ≤ 6 * n ^ 2) :
    (quadratic_growth_bound_diophantine_approximation_framework_3 n + 2 * n ^ 2) * d + n ≤ 1600 * n ^ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hd
    simp [hd]
  have h1 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h3 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  calc (quadratic_growth_bound_diophantine_approximation_framework_3 n + 2 * n ^ 2) * d + n ≤ (quadratic_growth_bound_diophantine_approximation_framework_3 n + 2 * n ^ 2) * (6 * n ^ 2) + n := by gcongr
    _ ≤ 1600 * n ^ 4 := by unfold quadratic_growth_bound_diophantine_approximation_framework_3; nlinarith

theorem bound_by_with_C {n C : ℕ} (hC : C ≤ 1600) : n * (C * n ^ 4 + n) ≤ polynomial_seventh_power_bound n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h5 : n ^ 5 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h4 : C * n ^ 5 ≤ 1600 * n ^ 5 := Nat.mul_le_mul_right _ hC
  unfold polynomial_seventh_power_bound
  rw [mul_pow]
  nlinarith

theorem integer_part_of_lex_element (a : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [valuation_int_part]

theorem valuation_to_lex_fst (a : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [log_cubed_bound]

theorem valuation_order_anti_on_trivial_kernel {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h_diag_bound : log_cubed_bound γ = 0) (h_delta_nonneg : log_cubed_bound δ = 0) :
    γ ≤ δ ↔ valuation_int_part δ ≤ valuation_int_part γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [valuation_to_lex_fst] at h_diag_bound h_delta_nonneg
  rw [integer_part_of_lex_element, integer_part_of_lex_element, WithZero.coe_le_coe, ← Multiplicative.toAdd_le,
    Prod.Lex.le_iff, h_diag_bound, h_delta_nonneg]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem valuation_mul_additive_integral_construction_framework_2 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : valuation_int_part (γ * δ) = valuation_int_part γ + valuation_int_part δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul, integer_part_of_lex_element, integer_part_of_lex_element, integer_part_of_lex_element, toAdd_mul]
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem valuation_one_eq_zero_integral_construction_framework : valuation_int_part (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, integer_part_of_lex_element, toAdd_one, ofLex_zero]
  rfl

def valuation_bounded_integral_construction_framework {L : Type} [Field L] (v : Valuation L Γ) (N : ℤ) (g : L) : Prop :=
  g = 0 ∨ N ≤ valuation_int_part (v g)

theorem valuation_bounded_mono {L : Type} [Field L] {v : Valuation L Γ} {M N : ℤ} {g : L} (h : M ≤ N)
    (hg : valuation_bounded_integral_construction_framework v N g) : valuation_bounded_integral_construction_framework v M g :=
  hg.imp id fun h' => le_trans h h'

theorem valuation_le_implies_val_reversed {L : Type} [Field L] {v : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) {g h : L}
    (hg : g ≠ 0) (hh : h ≠ 0) (hle : v g ≤ v h) : valuation_int_part (v h) ≤ valuation_int_part (v g) :=
  (valuation_order_anti_on_trivial_kernel ((v.ne_zero_iff).2 hg) ((v.ne_zero_iff).2 hh) (boolean_component_weight g) (boolean_component_weight h)).1 hle

theorem valuation_bounded_add {L : Type} [Field L] {v : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) {N : ℤ}
    {g h : L} (hg : valuation_bounded_integral_construction_framework v N g) (hh : valuation_bounded_integral_construction_framework v N h) : valuation_bounded_integral_construction_framework v N (g + h) := by
  by_cases hs : g + h = 0
  · exact Or.inl hs
  by_cases hg0 : g = 0
  · rw [hg0, zero_add]; exact hh
  by_cases height_bound_with_discriminant_height_and_lattice_definitions : h = 0
  · rw [height_bound_with_discriminant_height_and_lattice_definitions, add_zero]; exact hg
  have hg' : N ≤ valuation_int_part (v g) := hg.resolve_left hg0
  have hh' : N ≤ valuation_int_part (v h) := hh.resolve_left height_bound_with_discriminant_height_and_lattice_definitions
  have hm := v.map_add g h
  rcases le_total (v g) (v h) with hle | hle
  · rw [max_eq_right hle] at hm
    exact Or.inr (le_trans hh' (valuation_le_implies_val_reversed boolean_component_weight hs height_bound_with_discriminant_height_and_lattice_definitions hm))
  · rw [max_eq_left hle] at hm
    exact Or.inr (le_trans hg' (valuation_le_implies_val_reversed boolean_component_weight hs hg0 hm))

theorem valuation_bounded_neg {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {g : L}
    (hg : valuation_bounded_integral_construction_framework v N g) : valuation_bounded_integral_construction_framework v N (-g) := by
  rcases hg with hg | hg
  · exact Or.inl (by rw [hg, neg_zero])
  · exact Or.inr (by rw [Valuation.map_neg]; exact hg)

theorem valuation_bounded_sub {L : Type} [Field L] {v : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) {N : ℤ}
    {g h : L} (hg : valuation_bounded_integral_construction_framework v N g) (hh : valuation_bounded_integral_construction_framework v N h) : valuation_bounded_integral_construction_framework v N (g - h) := by
  rw [sub_eq_add_neg]; exact valuation_bounded_add boolean_component_weight hg (valuation_bounded_neg hh)

theorem valuation_bounded_finset_sum {L : Type} [Field L] {v : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) {N : ℤ}
    {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, valuation_bounded_integral_construction_framework v N (g i)) :
    valuation_bounded_integral_construction_framework v N (∑ i ∈ s, g i) :=
  Finset.sum_induction g (valuation_bounded_integral_construction_framework v N) (fun _ _ => valuation_bounded_add boolean_component_weight) (Or.inl rfl) hg

theorem valuation_bounded_mul {L : Type} [Field L] {v : Valuation L Γ} {M N : ℤ} {g h : L}
    (hg : valuation_bounded_integral_construction_framework v M g) (hh : valuation_bounded_integral_construction_framework v N h) : valuation_bounded_integral_construction_framework v (M + N) (g * h) := by
  by_cases hg0 : g = 0
  · exact Or.inl (by rw [hg0, zero_mul])
  by_cases height_bound_with_discriminant_height_and_lattice_definitions : h = 0
  · exact Or.inl (by rw [height_bound_with_discriminant_height_and_lattice_definitions, mul_zero])
  refine Or.inr ?_
  rw [v.map_mul, valuation_mul_additive_integral_construction_framework_2 ((v.ne_zero_iff).2 hg0) ((v.ne_zero_iff).2 height_bound_with_discriminant_height_and_lattice_definitions)]
  exact add_le_add (hg.resolve_left hg0) (hh.resolve_left height_bound_with_discriminant_height_and_lattice_definitions)

theorem valuation_bounded_pow {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {g : L}
    (hg : valuation_bounded_integral_construction_framework v N g) (k : ℕ) : valuation_bounded_integral_construction_framework v (k * N) (g ^ k) := by
  induction k with
  | zero => exact Or.inr (by rw [pow_zero, v.map_one, valuation_one_eq_zero_integral_construction_framework]; simp)
  | succ k ih =>
    rw [pow_succ]
    have := valuation_bounded_mul ih hg
    rwa [show (k : ℤ) * N + N = ((k + 1 : ℕ) : ℤ) * N by push_cast; ring] at this

theorem valuation_le_one_bounded_zero {L : Type} [Field L] {v : Valuation L Γ} (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) {g : L}
    (hg : v g ≤ 1) : valuation_bounded_integral_construction_framework v 0 g := by
  by_cases hg0 : g = 0
  · exact Or.inl hg0
  refine Or.inr ?_
  have := valuation_le_implies_val_reversed boolean_component_weight hg0 one_ne_zero (by rwa [v.map_one])
  rwa [v.map_one, valuation_one_eq_zero_integral_construction_framework] at this

theorem valuation_nonzero_implies_nonzero_integral_construction_framework {L : Type} [Field L] {v : Valuation L Γ} {g : L} (h : valuation_int_part (v g) ≠ 0) :
    g ≠ 0 := by
  rintro rfl
  rw [map_zero] at h
  exact h (by simp [valuation_int_part])

theorem valuation_bounded_trichotomy {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {u w F : L} {m : ℕ}
    (hu : valuation_bounded_integral_construction_framework v N u) (hm : (m : ℤ) * valuation_int_part (v F) ≤ N) :
    u = 0 ∨ (w ≠ 0 ∧ valuation_int_part (v w) ≤ valuation_int_part (v u)) ∨ (m : ℤ) * valuation_int_part (v F) ≤ valuation_int_part (v u) :=
  hu.elim Or.inl fun h => Or.inr (Or.inr (hm.trans h))

theorem valuation_order_trichotomy {L : Type} [Field L] {v : Valuation L Γ} {u w F : L} {m : ℕ}
    (hu : valuation_bounded_integral_construction_framework v (valuation_int_part (v w)) u) (hw : w ≠ 0) :
    u = 0 ∨ (w ≠ 0 ∧ valuation_int_part (v w) ≤ valuation_int_part (v u)) ∨ (m : ℤ) * valuation_int_part (v F) ≤ valuation_int_part (v u) :=
  hu.elim Or.inl fun h => Or.inr (Or.inl ⟨hw, h⟩)

theorem valuation_mul_additive_integral_construction_framework_3 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : valuation_int_part (γ * δ) = valuation_int_part γ + valuation_int_part δ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨h, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem valuation_pow_additive_integral_construction_framework {γ : Γ} (hγ : γ ≠ 0) (k : ℕ) : valuation_int_part (γ ^ k) = k * valuation_int_part γ := by
  induction k with
  | zero =>
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_one,
      ofLex_zero, Prod.snd_zero]
    simp
  | succ k ih =>
    rw [pow_succ, valuation_mul_additive_integral_construction_framework_3 (pow_ne_zero _ hγ) hγ, ih]
    push_cast
    ring

theorem bivariate_eval_degree_bound_integral_construction_framework {R : Type} [CommRing R] (P : MvPolynomial (Fin 2) ℤ) (u : R) (D : ℕ)
    (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
    (eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P).coeff D =
      (P.coeff (Finsupp.single 1 D) : R) := by
  have hsum : eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P =
      ∑ m ∈ P.support, Polynomial.C ((P.coeff m : R) * u ^ m 0) * Polynomial.X ^ m 1 := by
    rw [eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      eq_intCast, Polynomial.C_mul, Polynomial.C_pow, map_intCast]
    ring
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega), ?_⟩
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : Finsupp.single 1 D ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm' kernel_nonzero_3
      split_ifs with hD
      · exfalso
        apply kernel_nonzero_3
        have h0 : m 0 = 0 := by have := hP m hm'; omega
        ext i
        fin_cases i <;> simp [h0, hD]
      · rfl
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.1 hm, Int.cast_zero]
    apply Finset.sum_eq_zero
    intro m hm'
    split_ifs with hD
    · exfalso
      apply hm
      have h0 : m 0 = 0 := by have := hP m hm'; omega
      have : m = Finsupp.single 1 D := by
        ext i
        fin_cases i <;> simp [h0, hD]
      rwa [← this]
    · rfl

theorem support_degree_bound_integral_construction_framework_2 {R : Type} [CommSemiring R] {P : MvPolynomial (Fin 2) R} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ P.support) : m 0 + m 1 ≤ P.totalDegree := by
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem arithmetic_bounds_chain {n D partial_sum_def : ℕ} (hD : D + 2 * quadratic_growth_bound_diophantine_approximation_framework_3 n < quadratic_growth_bound_diophantine_approximation_framework_3 n * partial_sum_def) (hf : partial_sum_def ≤ 6 * n ^ 2) :
    1 ≤ n ∧ D ≤ 1512 * n ^ 4 ∧ D ≤ polynomial_seventh_power_bound n ∧ 2 * n * (D + n) ≤ polynomial_seventh_power_bound n ∧ n * (D + n) ≤ polynomial_seventh_power_bound n ∧
      quadratic_growth_bound_diophantine_approximation_framework_3 n ≤ 252 * n ^ 2 := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hf
      simp [hf] at hD
    · exact h
  have h3 : quadratic_growth_bound_diophantine_approximation_framework_3 n ≤ 252 * n ^ 2 := by
    unfold quadratic_growth_bound_diophantine_approximation_framework_3
    nlinarith
  have hA : D ≤ 1512 * n ^ 4 := by
    have : quadratic_growth_bound_diophantine_approximation_framework_3 n * partial_sum_def ≤ 252 * n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul h3 hf
    nlinarith
  have h_iterate_product_bound : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have iterate_product_le : n ^ 5 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h_pow_le_3 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h_n_le_d : polynomial_seventh_power_bound n = 4782969 * n ^ 7 := by unfold polynomial_seventh_power_bound; ring
  have hU : 2 * n * (D + n) ≤ 3026 * n ^ 5 := by
    have : D + n ≤ 1513 * n ^ 4 := by omega
    calc 2 * n * (D + n) ≤ 2 * n * (1513 * n ^ 4) := Nat.mul_le_mul_left _ this
      _ = 3026 * n ^ 5 := by ring
  refine ⟨hn, hA, ?_, ?_, ?_, h3⟩
  · rw [h_n_le_d]; omega
  · rw [h_n_le_d]; omega
  · rw [h_n_le_d]
    have : n * (D + n) ≤ 2 * n * (D + n) := by nlinarith
    omega

theorem irreducible_divides_vanishing {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hx : Transcendental ℂ x)
    {q : Polynomial (Polynomial ℂ)} (hq : Irreducible q)
    (zero_character_bounded_denominator : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y q = 0)
    {p : Polynomial (Polynomial ℂ)} (hp : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y p = 0) :
    q ∣ p := by
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) x).toRingHom :=
    transcendental_iff_injective.mp hx
  have total_coeff_degree : q.natDegree ≠ 0 := by
    intro h
    rw [Polynomial.natDegree_eq_zero] at h
    obtain ⟨r, rfl⟩ := h
    rw [Polynomial.eval₂_C] at zero_character_bounded_denominator
    have hr : r = 0 := hinj (by rw [zero_character_bounded_denominator, map_zero])
    exact hq.ne_zero (by rw [hr, Polynomial.C_0])
  have hprim : q.IsPrimitive := hq.isPrimitive total_coeff_degree
  rw [hprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing (Polynomial ℂ))]
  have h_q_eval_y_in_k : Irreducible (q.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hq
  by_contra hnd
  obtain ⟨A, B, hAB⟩ := (Irreducible.coprime_iff_not_dvd h_q_eval_y_in_k).mpr hnd
  have hg : ((IsFractionRing.lift hinj : FractionRing (Polynomial ℂ) →+* L).comp
      (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))) = (Polynomial.aeval x).toRingHom :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap hinj r
  have h1 := congrArg (Polynomial.eval₂ (IsFractionRing.lift hinj) y) hAB
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_map,
    Polynomial.eval₂_map, hg, zero_character_bounded_denominator, hp, Polynomial.eval₂_one] at h1
  simp at h1

theorem aeval_bivariate_unfold {L : Type} [Field L] [Algebra ℂ L] (x y : L) (Q : MvPolynomial (Fin 2) ℂ) :
    aeval ![x, y] Q = Polynomial.eval₂ (Polynomial.aeval x).toRingHom y
      ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [Polynomial.Bivariate.equivMvPolynomial_symm_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    fin_cases i
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_0]
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_1]

theorem irreducible_vanishing_implies_relation {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hirr : Irreducible Φ) (hx : Transcendental ℂ x) (hΦ : aeval ![x, y] Φ = 0) : is_minimal_polynomial_divisor Φ x y := by
  intro P hPz
  have kernel_nonzero_result_2 : Irreducible ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm Φ) :=
    (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial ℂ).symm).mpr hirr
  rw [aeval_bivariate_unfold] at hΦ hPz
  have h := map_dvd (Polynomial.Bivariate.equivMvPolynomial ℂ) (irreducible_divides_vanishing hx kernel_nonzero_result_2 hΦ hPz)
  simpa using h

theorem aeval_univariate_integer_embedding {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x y : L) :
    aeval ![x, y] (up f ℂ) = Polynomial.aeval x f := by
  have := Polynomial.aeval_algHom_apply ((MvPolynomial.aeval ![x, y]).restrictScalars ℤ)
    (X 0 : MvPolynomial (Fin 2) ℂ) f
  simpa [up] using this.symm

theorem aeval_univariate_complex_embedding {L : Type} [Field L] [Algebra ℂ L] (r : Polynomial ℂ) (x y : L) :
    aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) r) = Polynomial.aeval x r := by
  have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![x, y])
    (X 0 : MvPolynomial (Fin 2) ℂ) r
  simpa using this.symm

theorem aeval_linear_combination_eval {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) (x y : L)
    (i : Fin 4) :
    aeval ![x, y] (linear_2 c 1 (X 0 : MvPolynomial (Fin 2) ℂ) (X 1) i) = linear_2 c 1 x y i := by
  simp [linear_2]

theorem embedded_poly_total_degree_bound (r : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) r).totalDegree ≤ r.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem irreducible_degree_at_least_one {n : ℕ} {Φ : MvPolynomial (Fin 2) ℂ} (hirr : Irreducible Φ)
    (hd : Φ.totalDegree ≤ n) : 1 ≤ n := by
  by_contra h0
  have k_nonneg : Φ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.mp k_nonneg] at hirr
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, C_0] at hirr
    exact hirr.ne_zero rfl
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hq).map C)

theorem existence_of_approximant_integral_construction_framework {n : ℕ} {Φ : MvPolynomial (Fin 2) ℂ} {f : Polynomial ℤ} {L : Type} [Field L]
    [Algebra ℂ L] {x y e : L} (morphism_evaluation_at_points : is_minimal_polynomial_divisor Φ x y) (he : good_pair_condition_integral_construction_framework n f x y e) :
    ∃ P, divisibility_with_remainder n f Φ (fun _ => True) P ∧
      aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e := by
  obtain ⟨⟨P, h_divides, hP⟩, r, hrd, hasFDeriv_re_of_hasDerivAt⟩ := he
  refine ⟨P, ⟨⟨h_divides, fun _ => trivial⟩, r,
    fun j => ⟨(embedded_poly_total_degree_bound _).trans (hrd j), fun _ => trivial⟩, morphism_evaluation_at_points _ ?_⟩, hP⟩
  simp only [map_add, map_sum, map_mul, map_pow, hP, aeval_univariate_integer_embedding, aeval_univariate_complex_embedding]
  generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
  have key : ∀ j : Fin n, Polynomial.aeval x (r j) * (φ * e) ^ (j : ℕ) * φ ^ (n - j) =
      φ ^ n * (Polynomial.aeval x (r j) * e ^ (j : ℕ)) := by
    intro j
    rw [← pow_mul_pow_sub φ j.2.le]
    ring
  rw [Finset.sum_congr rfl fun j _ => key j, ← Finset.mul_sum, mul_pow, ← mul_add, hasFDeriv_re_of_hasDerivAt, mul_zero]

theorem construction_implies_relation_and_property {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : CoveringStructure n c f Φ L x y) :
    is_minimal_polynomial_divisor Φ x y ∧ (full_construction_condition n c f x y → witt_approximation_core n c f Φ fun _ => True) := by
  have morphism_evaluation_at_points : is_minimal_polynomial_divisor Φ x y := irreducible_vanishing_implies_relation hP.irreducible_of_monic_mod_maximal.1 hP.field.2.1 hP.field.2.2.2.1
  refine ⟨morphism_evaluation_at_points, fun h => ?_⟩
  obtain ⟨ϖ, ε, hϖ, hε, ⟨γ, η, E, hγ, hη, hE, house_pow_le_pow_house, hsum, hrel⟩,
    ⟨A, U, r, E', h_k_exists, hA, hU, hAN, hr, hrd, h_val_bound_23, coeff_eq_product⟩⟩ := h
  have hn := irreducible_degree_at_least_one hP.irreducible_of_monic_mod_maximal.1 hP.irreducible_of_monic_mod_maximal.2
  obtain ⟨π, pi_eq_aeval, hπ⟩ := existence_of_approximant_integral_construction_framework morphism_evaluation_at_points hϖ
  obtain ⟨g, h_monomial_in, hg⟩ := existence_of_approximant_integral_construction_framework morphism_evaluation_at_points hγ
  obtain ⟨hh, h_log_height_eval, h_log_height_eq_2⟩ := existence_of_approximant_integral_construction_framework morphism_evaluation_at_points hη
  choose h_approximant approximant h_structural_bound using fun i a => existence_of_approximant_integral_construction_framework morphism_evaluation_at_points (hε i a)
  choose approximation_height_bounds h_approx_height h_norm_convergence using fun i a j => existence_of_approximant_integral_construction_framework morphism_evaluation_at_points (hE i a j)
  choose dyadic_lattice_vanishing h_vanishing hNB using fun i a j => existence_of_approximant_integral_construction_framework morphism_evaluation_at_points (h_k_exists i a j)
  refine ⟨π, g, hh, A, U, r, fun i a => ![h_approximant i a, approximation_height_bounds i a 0, approximation_height_bounds i a 1, approximation_height_bounds i a 2, approximation_height_bounds i a 3, dyadic_lattice_vanishing i a 0,
    dyadic_lattice_vanishing i a 1], ?_⟩
  dsimp only
  refine ⟨?_, ?_, ⟨hA, fun _ => trivial⟩, ⟨hU, fun _ => trivial⟩, hAN, hr,
    ⟨(embedded_poly_total_degree_bound r).trans hrd, fun _ => trivial⟩, morphism_evaluation_at_points _ ?_, morphism_evaluation_at_points _ ?_, morphism_evaluation_at_points _ ?_,
    fun i a => ⟨fun ha => ⟨morphism_evaluation_at_points _ ?_, morphism_evaluation_at_points _ ?_⟩, morphism_evaluation_at_points _ ?_⟩⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> assumption
  · intro i a j
    fin_cases j <;> simp [approximant, h_approx_height, h_vanishing]
  · simp only [map_sub, map_mul, aeval_univariate_complex_embedding, h_val_bound_23, sub_self]
  · simp only [map_sub, map_mul, map_pow, aeval_univariate_integer_embedding, hπ, hg]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    have hφ : φ ^ n = φ * φ ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    linear_combination φ ^ n * house_pow_le_pow_house + Polynomial.aeval x f * γ * hφ
  · simp only [map_sub, map_mul, map_pow, map_sum, aeval_univariate_integer_embedding, h_log_height_eq_2, Matrix.cons_val_zero, h_structural_bound]
    simp only [← Finset.mul_sum]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ * hsum
  · simp [aeval_univariate_integer_embedding, aeval_linear_combination_eval, hπ, h_structural_bound, h_norm_convergence]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ 2 * (hrel i a ha).1
  · simp [aeval_univariate_integer_embedding, aeval_linear_combination_eval, hπ, h_structural_bound, h_norm_convergence]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ ((a : ℕ) + 1) * (hrel i a ha).2
  · simp [aeval_univariate_integer_embedding, hπ, h_structural_bound, hNB]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ (quadratic_growth_bound_diophantine_approximation_framework_3 n / index_divisor a + 1) * coeff_eq_product i a

def to_polynomial_polynomial (Φ : MvPolynomial (Fin 2) ℂ) : Polynomial (Polynomial ℂ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] Φ

theorem eval2_eq_aeval {F : Type} [Field F] [Algebra ℂ F] (Φ : MvPolynomial (Fin 2) ℂ) (x y : F) :
    Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (to_polynomial_polynomial Φ) =
      MvPolynomial.aeval ![x, y] Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    rw [to_polynomial_polynomial, MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
      Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp_all [to_polynomial_polynomial]
  | mul_X p i hp =>
    simp only [to_polynomial_polynomial, map_mul] at hp ⊢
    rw [Polynomial.eval₂_mul, hp]
    fin_cases i <;> simp

theorem curried_derivative (Φ : MvPolynomial (Fin 2) ℂ) :
    to_polynomial_polynomial (pderiv 1 Φ) = Polynomial.derivative (to_polynomial_polynomial Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp [to_polynomial_polynomial, Polynomial.algebraMap_apply]
  | add p q hp hq => simp_all [to_polynomial_polynomial]
  | mul_X p i hp =>
    simp only [to_polynomial_polynomial, map_mul, Derivation.leibniz, map_add, smul_eq_mul] at hp ⊢
    rw [Polynomial.derivative_mul, hp]
    fin_cases i <;> simp [pderiv_X] <;> ring

theorem curried_coeff_formula (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) :
    (to_polynomial_polynomial Φ).coeff j = ∑ m ∈ Φ.support,
      if m 1 = j then Polynomial.C (Φ.coeff m) * Polynomial.X ^ (m 0) else 0 := by
  conv_lhs => rw [to_polynomial_polynomial, MvPolynomial.as_sum Φ]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Polynomial.C_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2
  · simp [Polynomial.smul_eq_C_mul]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem support_degree_bound_integral_construction_framework_3 {Φ : MvPolynomial (Fin 2) ℂ} {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this

theorem coeff_natDegree_bound_integral_construction_framework (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) :
    ((to_polynomial_polynomial Φ).coeff j).natDegree ≤ Φ.totalDegree - j := by
  rw [curried_coeff_formula]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  split_ifs with h
  · have := support_degree_bound_integral_construction_framework_3 hm
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · simp

theorem coeff_vanishes_above_degree_integral_construction_framework (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) (hj : Φ.totalDegree < j) :
    (to_polynomial_polynomial Φ).coeff j = 0 := by
  rw [curried_coeff_formula]
  refine Finset.sum_eq_zero fun m hm => ?_
  have := support_degree_bound_integral_construction_framework_3 hm
  rw [ite_eq_right (by omega)]

theorem top_coeff_is_constant (Φ : MvPolynomial (Fin 2) ℂ) :
    (to_polynomial_polynomial Φ).coeff Φ.totalDegree =
      Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree)) := by
  rw [curried_coeff_formula]
  have key : ∀ m ∈ Φ.support, m 1 = Φ.totalDegree → m = Finsupp.single 1 Φ.totalDegree := by
    intro m hm h1
    have := support_degree_bound_integral_construction_framework_3 hm
    ext i; fin_cases i <;> (simp [h1]; try omega)
  by_cases hs : Finsupp.single 1 Φ.totalDegree ∈ Φ.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
    · simp
    · intro m hm kernel_nonzero_3
      rw [ite_eq_right fun h => kernel_nonzero_3 (key m hm h)]
    · intro h; exact absurd hs h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hs]; simp
    · intro m hm
      rw [ite_eq_right fun h => hs (key m hm h ▸ hm)]

theorem homogeneous_component_coeff_integral_construction_framework_2 (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (homogeneousComponent Φ.totalDegree Φ)).coeff Φ.totalDegree =
      Φ.coeff (Finsupp.single 1 Φ.totalDegree) := by
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, Polynomial.finsetSum_coeff]
  have key : ∀ m ∈ Φ.support, m 1 = Φ.totalDegree → m = Finsupp.single 1 Φ.totalDegree := by
    intro m hm h1
    have := support_degree_bound_integral_construction_framework_3 hm
    ext i; fin_cases i <;> (simp [h1]; try omega)
  have term : ∀ m : Fin 2 →₀ ℕ, (MvPolynomial.aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (MvPolynomial.monomial m (Φ.coeff m))).coeff Φ.totalDegree =
      if m 1 = Φ.totalDegree then Φ.coeff m else 0 := by
    intro m
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, one_mul]
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  simp only [term]
  by_cases hs : Finsupp.single 1 Φ.totalDegree ∈ Φ.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
    · simp
    · intro m hm kernel_nonzero_3
      rw [ite_eq_right fun h => kernel_nonzero_3 (key m (Finset.mem_filter.mp hm).1 h)]
    · intro h; exfalso; apply h
      refine Finset.mem_filter.mpr ⟨hs, ?_⟩
      simp [Finsupp.degree_single]
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hs]
    · intro m hm
      have hm' := (Finset.mem_filter.mp hm).1
      rw [ite_eq_right fun h => hs (key m hm' h ▸ hm')]

theorem irreducible_positive_degree {Φ : MvPolynomial (Fin 2) ℂ} (h : Irreducible Φ) :
    0 < Φ.totalDegree := by
  by_contra h0
  have k_nonneg : Φ.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at k_nonneg
  rw [k_nonneg] at h
  by_cases ha : Φ.coeff 0 = 0
  · rw [ha, map_zero] at h; exact not_irreducible_zero h
  · exact h.not_isUnit ((isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C)

theorem leading_coeff_nonzero_from_natDegree {Φ : MvPolynomial (Fin 2) ℂ}
    (hinf : (aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (homogeneousComponent Φ.totalDegree Φ)).natDegree = Φ.totalDegree)
    (hd : 0 < Φ.totalDegree) : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  have h0 : aeval ![(1 : Polynomial ℂ), Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have := Polynomial.leadingCoeff_ne_zero.mpr h0
  rwa [Polynomial.leadingCoeff, hinf, homogeneous_component_coeff_integral_construction_framework_2] at this

theorem curried_natDegree_eq_totalDegree {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (to_polynomial_polynomial Φ).natDegree = Φ.totalDegree := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact coeff_vanishes_above_degree_integral_construction_framework Φ j (by exact_mod_cast hj)
  · rw [top_coeff_is_constant]; exact Polynomial.C_ne_zero.mpr hc

theorem curried_leadingCoeff {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (to_polynomial_polynomial Φ).leadingCoeff = Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree)) := by
  rw [Polynomial.leadingCoeff, curried_natDegree_eq_totalDegree hc, top_coeff_is_constant]

theorem curried_monic_after_scaling {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (Polynomial.C (Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹) *
      to_polynomial_polynomial Φ).Monic := by
  refine Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_
  rw [curried_leadingCoeff hc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]

theorem det_degree_bound_integral_construction_framework {k D : ℕ} (M : Matrix (Fin k) (Fin k) (Polynomial ℂ))
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ k * D := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => h _ _
    _ = k * D := by simp

theorem resultant_degree_bound_integral_construction_framework (Φ : MvPolynomial (Fin 2) ℂ) :
    ((to_polynomial_polynomial Φ).resultant (Polynomial.derivative (to_polynomial_polynomial Φ)) Φ.totalDegree
      (Φ.totalDegree - 1)).natDegree ≤ (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree := by
  refine det_degree_bound_integral_construction_framework _ fun i j => ?_
  have hG : ∀ m, ((to_polynomial_polynomial Φ).coeff m).natDegree ≤ Φ.totalDegree :=
    fun m => (coeff_natDegree_bound_integral_construction_framework Φ m).trans (Nat.sub_le _ _)
  have hG' : ∀ m, ((Polynomial.derivative (to_polynomial_polynomial Φ)).coeff m).natDegree ≤ Φ.totalDegree := by
    intro m
    rw [Polynomial.coeff_derivative]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have : ((m : Polynomial ℂ) + 1).natDegree = 0 := by
      rw [show ((m : Polynomial ℂ) + 1) = ((m + 1 : ℕ) : Polynomial ℂ) by push_cast; ring]
      exact Polynomial.natDegree_natCast _
    rw [this, add_zero]; exact hG _
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hG' _
    · simp
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hG _
    · simp

theorem root_of_resultant_implies_root_of_f {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ}
    (hC : singular_point_implication c f Φ) (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) (θ : ℂ)
    (h : Polynomial.aeval θ ((to_polynomial_polynomial Φ).resultant (Polynomial.derivative (to_polynomial_polynomial Φ))
      Φ.totalDegree (Φ.totalDegree - 1)) = 0) : Polynomial.aeval θ f = 0 := by
  set ev : Polynomial ℂ →+* ℂ := (Polynomial.aeval θ).toRingHom with homogeneous_form_eval_diophantine_approximation_main_2
  set G := to_polynomial_polynomial Φ with hG
  have hlc : ev G.leadingCoeff ≠ 0 := by
    rw [curried_leadingCoeff hc, homogeneous_form_eval_diophantine_approximation_main_2]
    simpa using hc
  have total_coeff_degree : (G.map ev).natDegree = Φ.totalDegree := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc, curried_natDegree_eq_totalDegree hc]
  have h0 : (G.map ev).resultant (Polynomial.derivative (G.map ev)) Φ.totalDegree
      (Φ.totalDegree - 1) = 0 := by
    rw [Polynomial.derivative_map, Polynomial.resultant_map_map]; exact h
  rw [← total_coeff_degree, Polynomial.resultant_eq_prod_eval _ _ _ ?_ (IsAlgClosed.splits _)] at h0
  swap
  · exact (Polynomial.natDegree_derivative_le _).trans (by rw [total_coeff_degree])
  have hs_snd : (G.map ev).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc]; exact hlc
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd (pow_eq_zero_iff'.mp h1).1 hs_snd
  obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
  have kernel_nonzero_3 : G.map ev ≠ 0 := fun h => hs_snd (by rw [h, Polynomial.leadingCoeff_zero])
  have bounded_integral_power_and_root := (Polynomial.mem_roots kernel_nonzero_3).mp hr
  have e1 : MvPolynomial.aeval ![θ, r] Φ = 0 := by
    have := eval2_eq_aeval Φ θ r
    rw [← Polynomial.eval_map] at this
    convert this.symm.trans bounded_integral_power_and_root using 2
  have e2 : MvPolynomial.aeval ![θ, r] (pderiv 1 Φ) = 0 := by
    have := eval2_eq_aeval (pderiv 1 Φ) θ r
    rw [curried_derivative, ← Polynomial.eval_map, ← Polynomial.derivative_map] at this
    convert this.symm.trans hr0 using 2
  have h_finrank_sum_eq : MvPolynomial.eval ![θ, r] Φ = 0 := by
    rw [← MvPolynomial.coe_aeval_eq_eval]; exact e1
  have finrank_dual_sum : MvPolynomial.eval ![θ, r] (pderiv 1 Φ) = 0 := by
    rw [← MvPolynomial.coe_aeval_eq_eval]; exact e2
  exact hC θ r h_finrank_sum_eq (Or.inl finrank_dual_sum)

theorem resultant_nonzero_and_divides_f_power {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} (hC : singular_point_implication c f Φ) (rational_in_zmultiples_implies_zero : f.map (Int.castRingHom ℂ) ≠ 0)
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0)
    (hdn : (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ 2 * n ^ 2) :
    (to_polynomial_polynomial Φ).resultant (Polynomial.derivative (to_polynomial_polynomial Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) ≠ 0 ∧
    (to_polynomial_polynomial Φ).resultant (Polynomial.derivative (to_polynomial_polynomial Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) ∣ (f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2) := by
  set R := (to_polynomial_polynomial Φ).resultant (Polynomial.derivative (to_polynomial_polynomial Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) with hR
  set lattice_relation_polynomial_family := f.map (Int.castRingHom ℂ) with hfc
  have hmem : ∀ θ : ℂ, R.IsRoot θ → θ ∈ lattice_relation_polynomial_family.roots := by
    intro θ h
    have h' : Polynomial.aeval θ R = 0 := by
      rw [Polynomial.coe_aeval_eq_eval]; exact h
    have := root_of_resultant_implies_root_of_f hC hc θ h'
    rw [Polynomial.mem_roots rational_in_zmultiples_implies_zero, Polynomial.IsRoot, hfc, ← algebraMap_int_eq,
      Polynomial.eval_map_algebraMap]
    exact this
  have r_nonneg : R ≠ 0 := by
    intro h0
    obtain ⟨θ, hθ⟩ := Infinite.exists_notMem_finset lattice_relation_polynomial_family.roots.toFinset
    exact hθ (Multiset.mem_toFinset.mpr (hmem θ (by rw [h0]; simp)))
  refine ⟨r_nonneg, ?_⟩
  refine Polynomial.Splits.dvd_of_roots_le_roots (IsAlgClosed.splits _) r_nonneg ?_
  rw [Multiset.le_iff_count]
  intro θ
  by_cases hθ : θ ∈ R.roots
  · have h2 := Multiset.one_le_count_iff_mem.mpr (hmem θ ((Polynomial.mem_roots r_nonneg).mp hθ))
    rw [Polynomial.roots_pow, Multiset.count_nsmul]
    calc Multiset.count θ R.roots ≤ Multiset.card R.roots := Multiset.count_le_card _ _
      _ ≤ R.natDegree := Polynomial.card_roots' _
      _ ≤ 2 * n ^ 2 := (resultant_degree_bound_integral_construction_framework Φ).trans hdn
      _ ≤ 2 * n ^ 2 * _ := Nat.le_mul_of_pos_right _ h2
  · rw [Multiset.count_eq_zero.mpr hθ]; exact Nat.zero_le _

theorem derivative_remainder_in_image {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hx : Transcendental ℂ x)
    (hgen : ℂ⟮x, y⟯ = ⊤) (type_g : Polynomial (Polynomial ℂ)) (measurable_g : type_g.Monic)
    (h_g_exists : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y type_g = 0) (H : Polynomial (Polynomial ℂ))
    (h_elimination_bound : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y H = 0) (e : L) (he : is_integral_over_complex x e) :
    ∃ P : Polynomial (Polynomial ℂ), Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P =
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (Polynomial.derivative H) * e := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ P : Polynomial (Polynomial ℂ),
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P = Polynomial.aeval y P := fun P => rfl
  have : FaithfulSMul (Polynomial ℂ) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (transcendental_iff_injective.mp hx)
  let _ : Algebra (RatFunc ℂ) L := RatFunc.liftAlgebra ℂ L
  have : IsScalarTower (Polynomial ℂ) (RatFunc ℂ) L := RatFunc.isScalarTower_liftAlgebra ℂ L
  have hyA : IsIntegral (Polynomial ℂ) y := ⟨type_g, measurable_g, h_g_exists⟩
  have y_hyp : IsIntegral (RatFunc ℂ) y := hyA.tower_top
  have coefficients_realizable_as_mvpolynomials : ∀ p : Polynomial ℂ, Polynomial.aeval x p ∈ (RatFunc ℂ)⟮y⟯ := by
    intro p
    have : Polynomial.aeval x p =
        algebraMap (RatFunc ℂ) L (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) := by
      rw [← IsScalarTower.algebraMap_apply]; rfl
    rw [this]; exact IntermediateField.algebraMap_mem _ _
  have htop : (RatFunc ℂ)⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by rw [hgen]; trivial
    let E : IntermediateField ℂ L := ((RatFunc ℂ)⟮y⟯).toSubfield.toIntermediateField
      (fun q => by
        have h := coefficients_realizable_as_mvpolynomials (Polynomial.C q)
        rw [Polynomial.aeval_C] at h
        exact h)
    have hle : ℂ⟮x, y⟯ ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with rfl | hw
      · change w ∈ (RatFunc ℂ)⟮y⟯
        have h := coefficients_realizable_as_mvpolynomials Polynomial.X
        rwa [Polynomial.aeval_X] at h
      · rw [Set.mem_singleton_iff] at hw; subst hw
        change w ∈ (RatFunc ℂ)⟮w⟯
        exact IntermediateField.mem_adjoin_simple_self _ _
    exact hle hz
  have hadj : Algebra.adjoin (RatFunc ℂ) {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic y_hyp.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  have : FiniteDimensional (RatFunc ℂ) L := (PowerBasis.ofAdjoinEqTop y_hyp hadj).finite
  have h_matrix_identity_2 := traceForm_dualSubmodule_adjoin (Polynomial ℂ) (RatFunc ℂ) hadj hyA
  have indicator_ratio_in_p : e ∈ (Algebra.traceForm (RatFunc ℂ) L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Polynomial ℂ) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro w hw
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    have hw' : IsIntegral (Polynomial ℂ) w := adjoin_le_integralClosure hyA hw
    have e_x_times_x_minus_one : IsIntegral (Polynomial ℂ) (e * w) := IsIntegral.mul he hw'
    exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace e_x_times_x_minus_one)
  rw [h_matrix_identity_2, Submodule.mem_smul_pointwise_iff_exists] at indicator_ratio_in_p
  obtain ⟨z, hz, h_pos_im⟩ := indicator_ratio_in_p
  have hsep : (minpoly (RatFunc ℂ) y).Separable := Algebra.IsSeparable.isSeparable (RatFunc ℂ) y
  have kernel_nonzero_3 := hsep.aeval_derivative_ne_zero (minpoly.aeval (RatFunc ℂ) y)
  have minpoly_nat_degree_ne_zero := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc ℂ) hyA
  rw [minpoly_nat_degree_ne_zero, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at kernel_nonzero_3 h_pos_im
  have hz' : Polynomial.aeval y (Polynomial.derivative (minpoly (Polynomial ℂ) y)) * e = z := by
    rw [← h_pos_im, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ kernel_nonzero_3, one_mul]
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hyA (p := H) h_elimination_bound
  have monomial_degree_lt := minpoly.aeval (Polynomial ℂ) y
  have h_diff_on_ball_2 : Polynomial.aeval y (Polynomial.derivative H) * e = Polynomial.aeval y h * z := by
    rw [hh, Polynomial.derivative_mul, map_add, map_mul, map_mul, monomial_degree_lt, zero_mul, add_zero, ← hz']
    ring
  have hmem : Polynomial.aeval y h * z ∈ Algebra.adjoin (Polynomial ℂ) {y} :=
    Subalgebra.mul_mem _ (Polynomial.aeval_mem_adjoin_singleton _ _) hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  exact ⟨P, by rw [homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2]; exact hP.trans h_diff_on_ball_2.symm⟩

theorem aeval_X0_degree_zero (a : Polynomial ℂ) :
    degreeOf 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) a) = 0 := by
  refine Nat.le_zero.mp ?_
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (degreeOf_add_le _ _ _).trans (max_le hp hq)
  | monomial k r =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_C, zero_add]
    refine (degreeOf_pow_le _ _ _).trans ?_
    rw [degreeOf_X]; simp

theorem lift_univariate_to_bivariate {L : Type} [Field L] [Algebra ℂ L] (x y : L) (Q : Polynomial (Polynomial ℂ))
    (d : ℕ) (hQ : Q.natDegree < d) : ∃ P : MvPolynomial (Fin 2) ℂ, (∀ m ∈ P.support, m 1 < d) ∧
      aeval ![x, y] P = Polynomial.eval₂ (Polynomial.aeval x).toRingHom y Q := by
  refine ⟨∑ j ∈ Finset.range d,
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Q.coeff j) * X 1 ^ j, ?_, ?_⟩
  · intro m hm
    have h1 : degreeOf 1 (∑ j ∈ Finset.range d,
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Q.coeff j) * X 1 ^ j) ≤ d - 1 := by
      refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j hj => ?_)
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [aeval_X0_degree_zero, zero_add]
      refine (degreeOf_pow_le _ _ _).trans ?_
      rw [degreeOf_X, Finset.mem_range] at *
      simp only [↓reduceIte, mul_one]
      omega
    have := monomial_le_degreeOf 1 hm
    have hd : 0 < d := by omega
    omega
  · conv_rhs => rw [Polynomial.as_sum_range' Q d hQ]
    rw [Polynomial.eval₂_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval₂_monomial, map_mul, map_pow, MvPolynomial.aeval_X,
      ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    simp

theorem hP_implies {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : CoveringStructure n c f Φ L x y) : bounded_representative_condition n Φ f x y := by
  intro e he
  obtain ⟨-, hx, hgen, hΦ, -⟩ := hP.field
  have hd := irreducible_positive_degree hP.irreducible_of_monic_mod_maximal.1
  have hc := leading_coeff_nonzero_from_natDegree (hP.inf _ rfl).1 hd
  have h_total_degree_le_n : Φ.totalDegree ≤ n := hP.irreducible_of_monic_mod_maximal.2
  have hdn : (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ 2 * n ^ 2 := by
    have h1 : Φ.totalDegree + (Φ.totalDegree - 1) ≤ 2 * n := by omega
    calc (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ (2 * n) * n :=
          Nat.mul_le_mul h1 h_total_degree_le_n
      _ = 2 * n ^ 2 := by ring
  have rational_in_zmultiples_implies_zero : f.map (Int.castRingHom ℂ) ≠ 0 := by
    intro h
    have hf : f = 0 := (Polynomial.map_eq_zero_iff (Int.castRingHom ℂ).injective_int).mp h
    exact hP.cover.1.1.ne_zero (by rw [hf, Polynomial.map_zero])
  set φ : Polynomial ℂ →+* L := (Polynomial.aeval x).toRingHom with hφ
  set G := to_polynomial_polynomial Φ with hG
  set type_g := Polynomial.C (Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹) * G
    with measurable_g
  have h_monic : type_g.Monic := curried_monic_after_scaling hc
  have h_g_exists : Polynomial.eval₂ φ y G = 0 := by
    rw [hφ, hG, eval2_eq_aeval]; exact hΦ
  have h_eval_zero : Polynomial.eval₂ φ y type_g = 0 := by rw [measurable_g, Polynomial.eval₂_mul, h_g_exists, mul_zero]
  obtain ⟨valuation_subring_matrix_transfer, hP1⟩ := derivative_remainder_in_image hx hgen type_g h_monic h_eval_zero G h_g_exists e he
  obtain ⟨r_nonneg, W, hW⟩ := resultant_nonzero_and_divides_f_power (n := n) hP.cover.2 rational_in_zmultiples_implies_zero hc hdn
  have find_spec_prop : G.natDegree = Φ.totalDegree := curried_natDegree_eq_totalDegree hc
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant G
    (Polynomial.derivative G) (m := Φ.totalDegree) (n := Φ.totalDegree - 1) find_spec_prop.le
    ((Polynomial.natDegree_derivative_le G).trans (by rw [find_spec_prop])) (Or.inl (by omega))
  have hres := congrArg (Polynomial.eval₂ φ y) hpq
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, h_g_exists, zero_mul, zero_add,
    Polynomial.eval₂_C] at hres
  have hfx : Polynomial.aeval x f ^ (2 * n ^ 2) =
      φ ((f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2)) := by
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, ← algebraMap_int_eq,
      Polynomial.aeval_map_algebraMap]
  have key : Polynomial.aeval x f ^ (2 * n ^ 2) * e =
      Polynomial.eval₂ φ y (Polynomial.C W * q * valuation_subring_matrix_transfer) := by
    rw [hfx, hW, map_mul, ← hres, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      hP1]
    ring
  set lie_adjoint_and_bilinear_forms := Polynomial.C W * q * valuation_subring_matrix_transfer
  have g_ge_one : type_g ≠ 1 := by
    intro h1; rw [h1, Polynomial.eval₂_one] at h_eval_zero; exact one_ne_zero h_eval_zero
  have hlt : (lie_adjoint_and_bilinear_forms %ₘ type_g).natDegree < Φ.totalDegree :=
    (Polynomial.natDegree_modByMonic_lt lie_adjoint_and_bilinear_forms h_monic g_ge_one).trans_le
      ((Polynomial.natDegree_C_mul_le _ _).trans find_spec_prop.le)
  have infimum_related_value : Polynomial.eval₂ φ y (lie_adjoint_and_bilinear_forms %ₘ type_g) = Polynomial.eval₂ φ y lie_adjoint_and_bilinear_forms := by
    conv_rhs => rw [← Polynomial.modByMonic_add_div lie_adjoint_and_bilinear_forms type_g]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, h_eval_zero, zero_mul, add_zero]
  obtain ⟨P, hPs, hPe⟩ := lift_univariate_to_bivariate x y (lie_adjoint_and_bilinear_forms %ₘ type_g) Φ.totalDegree hlt
  exact ⟨P, hPs, by rw [hPe, infimum_related_value, key]⟩

theorem division_with_degree_control (P : MvPolynomial (Fin 2) ℂ) (D : ℕ) (h_divides : P.totalDegree ≤ D)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) : ∀ (k : ℕ) (m : Fin 2 →₀ ℕ) (a : ℂ) (B : ℕ), m 1 = k →
    m 0 + m 1 ≤ B → ∃ H R : MvPolynomial (Fin 2) ℂ, monomial m a = P * H + R ∧
      R.totalDegree ≤ B ∧ ∀ m' ∈ R.support, m' 1 < D := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m a B hk hB
  by_cases hlt : m 1 < D
  · refine ⟨0, monomial m a, by ring, ?_, ?_⟩
    · exact (totalDegree_monomial_le m a).trans ((fin2_finsupp_sum_eq m).le.trans hB)
    · intro m' hm'
      have := support_monomial_subset hm'
      rw [Finset.mem_singleton] at this
      rw [this]; exact hlt
  · rw [not_lt] at hlt
    set c0 := P.coeff (Finsupp.single 1 D) with hc0
    set m' := m - Finsupp.single 1 D with hm'
    have hm : m = m' + Finsupp.single 1 D :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hlt)).symm
    have h_m_ne_zero : m' 0 = m 0 := by simp [hm']
    have h_one_le : m' 1 = m 1 - D := by simp [hm']
    set well_typed_assignment := P - monomial (Finsupp.single 1 D) c0 with h_t_3
    have h_splits : P = monomial (Finsupp.single 1 D) c0 + well_typed_assignment := by rw [h_t_3]; ring
    have v_le_bound_expr : monomial m a = P * monomial m' (a / c0) -
        ∑ b ∈ well_typed_assignment.support, monomial (m' + b) (a / c0 * well_typed_assignment.coeff b) := by
      have h1 : well_typed_assignment * monomial m' (a / c0) =
          ∑ b ∈ well_typed_assignment.support, monomial (m' + b) (a / c0 * well_typed_assignment.coeff b) := by
        conv_lhs => rw [well_typed_assignment.as_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [monomial_mul_monomial, add_comm b m', mul_comm (well_typed_assignment.coeff b)]
      rw [← h1, h_splits, add_mul, add_sub_cancel_right, monomial_mul_monomial,
        add_comm (Finsupp.single 1 D) m', ← hm, mul_div_cancel₀ a hc]
    have log_height_bound : ∀ b ∈ well_typed_assignment.support, ∃ H R : MvPolynomial (Fin 2) ℂ,
        monomial (m' + b) (a / c0 * well_typed_assignment.coeff b) = P * H + R ∧ R.totalDegree ≤ B ∧
          ∀ m'' ∈ R.support, m'' 1 < D := by
      intro b hb
      have h_poly_eval : b ≠ Finsupp.single 1 D := by
        intro h
        rw [MvPolynomial.mem_support_iff, h_t_3, coeff_sub, coeff_monomial, if_pos h.symm, h, hc0,
          sub_self] at hb
        exact hb rfl
      have hbs : b ∈ P.support := by
        rw [MvPolynomial.mem_support_iff] at hb ⊢
        rwa [h_t_3, coeff_sub, coeff_monomial, if_neg (Ne.symm h_poly_eval), sub_zero] at hb
      have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : b 0 + b 1 ≤ D := by
        have := le_totalDegree hbs
        rw [fin2_finsupp_sum_eq] at this
        omega
      have hb1 : b 1 < D := by
        by_contra hcon
        apply h_poly_eval
        ext i
        fin_cases i
        · simp; omega
        · simp; omega
      refine ih ((m' + b) 1) ?_ _ _ B rfl ?_
      · simp only [Finsupp.add_apply]; omega
      · simp only [Finsupp.add_apply]; omega
    choose! partial_sum_of_derivative_norms elementary_transform_set h_sigma_4 h_has_fderiv_2 hRs using log_height_bound
    refine ⟨monomial m' (a / c0) - ∑ b ∈ well_typed_assignment.support, partial_sum_of_derivative_norms b, -∑ b ∈ well_typed_assignment.support, elementary_transform_set b, ?_, ?_, ?_⟩
    · rw [v_le_bound_expr, Finset.sum_congr rfl h_sigma_4, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    · rw [totalDegree_neg]
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => h_has_fderiv_2 b hb)
    · intro m'' h_m_lt_z
      rw [support_neg] at h_m_lt_z
      obtain ⟨b, hb, main_result_assembled_ultrametric_germ_davenport⟩ := Finset.mem_biUnion.1 (support_sum h_m_lt_z)
      exact hRs b hb m'' main_result_assembled_ultrametric_germ_davenport

theorem division_by_P_degree_control (P : MvPolynomial (Fin 2) ℂ) (D : ℕ) (h_divides : P.totalDegree ≤ D)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) (Q : MvPolynomial (Fin 2) ℂ) :
    ∃ H R : MvPolynomial (Fin 2) ℂ, Q = P * H + R ∧ R.totalDegree ≤ Q.totalDegree ∧
      ∀ m ∈ R.support, m 1 < D := by
  have log_height_bound : ∀ b ∈ Q.support, ∃ H R : MvPolynomial (Fin 2) ℂ,
      monomial b (Q.coeff b) = P * H + R ∧ R.totalDegree ≤ Q.totalDegree ∧
        ∀ m ∈ R.support, m 1 < D := by
    intro b hb
    have := le_totalDegree hb
    rw [fin2_finsupp_sum_eq] at this
    exact division_with_degree_control P D h_divides hc (b 1) b _ _ rfl this
  choose! partial_sum_of_derivative_norms elementary_transform_set h_sigma_4 h_has_fderiv_2 hRs using log_height_bound
  refine ⟨∑ b ∈ Q.support, partial_sum_of_derivative_norms b, ∑ b ∈ Q.support, elementary_transform_set b, ?_, ?_, ?_⟩
  · conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_congr rfl h_sigma_4, Finset.sum_add_distrib, ← Finset.mul_sum]
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => h_has_fderiv_2 b hb)
  · intro m hm
    obtain ⟨b, hb, main_result_assembled_ultrametric_germ_davenport⟩ := Finset.mem_biUnion.1 (support_sum hm)
    exact hRs b hb m main_result_assembled_ultrametric_germ_davenport

theorem aeval_X0_totalDegree_bound (p : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [Finset.mem_range] at hi
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]; omega

theorem aeval_X0_support_X1_zero (p : Polynomial ℂ) (m : Fin 2 →₀ ℕ)
    (hm : m ∈ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).support) : m 1 = 0 := by
  rw [Polynomial.aeval_eq_sum_range] at hm
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_sum hm)
  rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial] at hi
  have := support_monomial_subset hi
  rw [Finset.mem_singleton] at this
  rw [this]; simp

theorem aeval_X0_eval_at_x {L : Type} [Field L] [Algebra ℂ L] (x y : L) (p : Polynomial ℂ) :
    aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval x p := by
  rw [← Polynomial.aeval_algHom_apply, aeval_X]; simp

theorem divisor_with_X1_leading_forces_zero (P K : MvPolynomial (Fin 2) ℂ) (D : ℕ)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) (hdvd : P ∣ K) (hK : ∀ m ∈ K.support, m 1 < D) :
    K = 0 := by
  by_contra hK0
  obtain ⟨H, rfl⟩ := hdvd
  have hP0 : P ≠ 0 := fun h => hc (by simp [h])
  have h_alg_indep_apply : H ≠ 0 := fun h => hK0 (by rw [h, mul_zero])
  have independent_on_Z : D ≤ degreeOf 1 (P * H) := by
    rw [degreeOf_mul_eq hP0 h_alg_indep_apply]
    have := monomial_le_degreeOf 1 ((MvPolynomial.mem_support_iff).2 hc)
    simp at this
    omega
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (fun h => hK0 (support_eq_empty.1 h))
  have discriminant_pos : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (hK m hm)
  have := (degreeOf_lt_iff discriminant_pos).2 hK
  omega

theorem transcendental_preserved_under_mv_eval {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hy : is_integral_over_complex x y)
    (Q : MvPolynomial (Fin 2) ℂ) : is_integral_over_complex x (aeval ![x, y] Q) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  change IsIntegral (Polynomial ℂ) y at hy
  change IsIntegral (Polynomial ℂ) (aeval ![x, y] Q)
  have hx : IsIntegral (Polynomial ℂ) x := by
    have := isIntegral_algebraMap (R := Polynomial ℂ) (A := L) (x := Polynomial.X)
    rwa [show algebraMap (Polynomial ℂ) L Polynomial.X = x from Polynomial.aeval_X x] at this
  have boolean_component_weight : ∀ i, IsIntegral (Polynomial ℂ) (![x, y] i) := by
    intro i; fin_cases i
    · exact hx
    · exact hy
  induction Q using MvPolynomial.induction_on with
  | C q =>
    have : aeval ![x, y] (C q) = algebraMap (Polynomial ℂ) L (Polynomial.C q) := by
      rw [aeval_C]; exact (Polynomial.aeval_C x q).symm
    rw [this]; exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (boolean_component_weight i)

theorem root_of_P_implies_transcendental {L : Type} [Field L] [Algebra ℂ L] {x y : L} (P : MvPolynomial (Fin 2) ℂ)
    (D : ℕ) (h_divides : P.totalDegree ≤ D) (hc : P.coeff (Finsupp.single 1 D) ≠ 0)
    (hP : aeval ![x, y] P = 0) : is_integral_over_complex x y := by
  obtain ⟨H, R, hQ, -, hR⟩ := division_by_P_degree_control P D h_divides hc (X 1 ^ D)
  have h_approx_growth : y ^ D = aeval ![x, y] R := by
    have := congrArg (aeval ![x, y]) hQ
    simpa [hP] using this
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  change IsIntegral (Polynomial ℂ) y
  refine ⟨Polynomial.X ^ D - ∑ b ∈ R.support,
    Polynomial.C (Polynomial.C (R.coeff b) * Polynomial.X ^ (b 0)) * Polynomial.X ^ (b 1),
    Polynomial.monic_X_pow_sub ?_, ?_⟩
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro b hb
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 (hR b hb))
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, h_approx_growth, Polynomial.eval₂_finsetSum, sub_eq_zero]
    conv_lhs => rw [R.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    change _ = Polynomial.aeval x (Polynomial.C (R.coeff b) * Polynomial.X ^ (b 0)) * y ^ (b 1)
    simp [mul_assoc]

theorem transcendental_closed_under_sub_mul {L : Type} [Field L] [Algebra ℂ L] {x u v w : L} (hu : is_integral_over_complex x u)
    (boolean_component_weight : is_integral_over_complex x v) (hw : is_integral_over_complex x w) : is_integral_over_complex x (u - v * w) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hu' : IsIntegral (Polynomial ℂ) u := hu
  have hv' : IsIntegral (Polynomial ℂ) v := boolean_component_weight
  have hw' : IsIntegral (Polynomial ℂ) w := hw
  exact hu'.sub (hv'.mul hw')

theorem hP_implies_leading_coeff_nonzero {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hP : CoveringStructure n c f Φ L x y) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  set t : Polynomial ℂ := aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) with ht
  obtain ⟨total_coeff_degree, hsep, -⟩ := hP.inf t ht
  have kernel_nonzero_3 : t ≠ 0 := hsep.ne_zero
  have hlt : t.degree < Φ.totalDegree := by
    rw [ht, homogeneousComponent_apply, map_sum]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hms, h_half_dim⟩ := hm
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h_half_dim
    have hm1 : m 1 < Φ.totalDegree := by
      by_contra hcon
      have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i; fin_cases i <;> simp <;> omega
      rw [MvPolynomial.mem_support_iff, this] at hms
      exact hms h0
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
      Polynomial.algebraMap_eq]
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 hm1)
  rw [Polynomial.degree_eq_natDegree kernel_nonzero_3, total_coeff_degree] at hlt
  exact lt_irrefl _ hlt

theorem field_main_conclusion_degree_bounds {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : CoveringStructure n c f Φ L x y) (morphism_evaluation_at_points : is_minimal_polynomial_divisor Φ x y) (hD : bounded_representative_condition n Φ f x y) :
    galois_character_descend n f x y ∧ multivariate_to_univariate_degree_bound n f x y := by
  have hc0 : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := hP_implies_leading_coeff_nonzero hP
  have h_divides : Φ.totalDegree ≤ Φ.totalDegree := le_rfl
  have h_diff_at : aeval ![x, y] Φ = 0 := hP.field.2.2.2.1
  have h_clearable_product : Φ.totalDegree ≤ n := hP.irreducible_of_monic_mod_maximal.2
  have hy : is_integral_over_complex x y := root_of_P_implies_transcendental Φ _ h_divides hc0 h_diff_at
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    intro h; apply hP.cover.1.1.ne_zero; rw [h, Polynomial.map_zero]
  refine ⟨?_, ?_⟩
  · intro e he m
    obtain ⟨P0, h_p0_exists, hP0⟩ := hD e he
    set scale_integer_matrix := f.map (Int.castRingHom ℂ) with hfq
    have hfx : Polynomial.aeval x scale_integer_matrix = Polynomial.aeval x f := by
      rw [hfq, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
    have h_scale_ne_zero : scale_integer_matrix ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 rational_in_zmultiples_implies_zero
    set g := scale_integer_matrix ^ (m + 2 * n ^ 2) with hg
    have hg0 : g ≠ 0 := pow_ne_zero _ h_scale_ne_zero
    have hgd : g.natDegree = (m + 2 * n ^ 2) * f.natDegree := by
      rw [hg, Polynomial.natDegree_pow, hfq,
        Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
    set W : MvPolynomial (Fin 2) ℂ := ∑ b ∈ P0.support, C (P0.coeff b) *
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) / g) * X 1 ^ (b 1)
      with hW
    set P' : MvPolynomial (Fin 2) ℂ := ∑ b ∈ P0.support, C (P0.coeff b) *
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) % g) * X 1 ^ (b 1)
      with hP'
    have hsplit : P0 = Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g * W + P' := by
      conv_lhs => rw [P0.as_sum]
      rw [hW, hP', Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have log_height_division_bound : (Polynomial.X ^ (b 0) : Polynomial ℂ) =
          g * (Polynomial.X ^ (b 0) / g) + Polynomial.X ^ (b 0) % g :=
        (EuclideanDomain.div_add_mod _ _).symm
      have hX : (X 0 : MvPolynomial (Fin 2) ℂ) ^ (b 0) =
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g *
            Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) / g) +
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) % g) := by
        rw [← map_mul, ← map_add, ← log_height_division_bound, map_pow, Polynomial.aeval_X]
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, hX]
      ring
    have h_surj_3 : is_integral_over_complex x (aeval ![x, y] W) := transcendental_preserved_under_mv_eval hy W
    have hgx : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g) =
        Polynomial.aeval x f ^ m * Polynomial.aeval x f ^ (2 * n ^ 2) := by
      rw [aeval_X0_eval_at_x, hg, map_pow, hfx, ← pow_add]
    have hfm : is_integral_over_complex x (Polynomial.aeval x f ^ m) := by
      have := transcendental_preserved_under_mv_eval hy (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (scale_integer_matrix ^ m))
      rwa [aeval_X0_eval_at_x, map_pow, hfx] at this
    refine ⟨e - Polynomial.aeval x f ^ m * aeval ![x, y] W, aeval ![x, y] W,
      transcendental_closed_under_sub_mul he hfm h_surj_3, h_surj_3, by ring, P', ?_, ?_⟩
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
      refine (totalDegree_mul _ _).trans ?_
      refine (add_le_add ((totalDegree_mul _ _).trans
        (add_le_add (totalDegree_C _).le (aeval_X0_totalDegree_bound _))) (totalDegree_X_pow _ _).le).trans ?_
      have h1 : (Polynomial.X ^ (b 0) % g).natDegree ≤ g.natDegree := by
        by_cases hr : Polynomial.X ^ (b 0) % g = 0
        · rw [hr, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · exact Polynomial.natDegree_le_natDegree (Polynomial.degree_mod_lt _ hg0).le
      have h2 := h_p0_exists b hb
      rw [hgd] at h1
      generalize (m + 2 * n ^ 2) * f.natDegree = K at h1 ⊢
      omega
    · have := congrArg (aeval ![x, y]) hsplit
      rw [hP0, map_add, map_mul, hgx] at this
      linear_combination -this
  · intro e he G Q B hG hQ hQe
    obtain ⟨P0, h_p0_exists, hP0⟩ := hD e he
    obtain ⟨H, R, hQR, h_has_fderiv_2, hRs⟩ := division_by_P_degree_control Φ _ h_divides hc0 Q
    have aeval_eq_2 := aeval_X0_eval_at_x x y G
    have hK : R - Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) G * P0 = 0 := by
      apply divisor_with_X1_leading_forces_zero Φ _ Φ.totalDegree hc0
      · apply morphism_evaluation_at_points
        have := congrArg (aeval ![x, y]) hQR
        rw [map_add, map_mul, h_diff_at, zero_mul, zero_add, hQe] at this
        rw [map_sub, map_mul, aeval_eq_2, hP0, ← this, sub_self]
      · intro m hm
        rcases Finset.mem_union.1 (support_sub (Fin 2) _ _ hm) with h | h
        · exact hRs m h
        · obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := Finset.mem_add.1 (support_mul _ _ h)
          rw [Finsupp.add_apply, aeval_X0_support_X1_zero G u hu, zero_add]
          exact h_p0_exists v boolean_component_weight
    have h_smul_collinear := sub_eq_zero.1 hK
    have h_pow_nonneg : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) G ≠ 0 := by
      intro h0
      apply hG
      have : Polynomial.aeval x G = 0 := by rw [← aeval_eq_2, h0, map_zero]
      exact (transcendental_iff_injective.1 hP.field.2.1) (this.trans (map_zero _).symm)
    refine ⟨P0, ?_, hP0⟩
    by_cases p0_ne_zero : P0 = 0
    · rw [p0_ne_zero, totalDegree_zero]; exact Nat.zero_le _
    · have := totalDegree_mul_of_isDomain h_pow_nonneg p0_ne_zero
      rw [← h_smul_collinear] at this
      omega

def substitution_ring_hom_integral_construction_framework (t : ℕ) : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C)
    (Polynomial.C Polynomial.X * Polynomial.X ^ t)

theorem substitution_coeff_formula (t : ℕ) (g : Polynomial (Polynomial ℂ)) (N j : ℕ) :
    ((substitution_ring_hom_integral_construction_framework t g).coeff N).coeff j =
      if j * t ≤ N then (g.coeff j).coeff (N - j * t) else 0 := by
  have h2 : substitution_ring_hom_integral_construction_framework t g = ∑ k ∈ g.support, Polynomial.C (Polynomial.X ^ k) *
      (Polynomial.X ^ (k * t) * (g.coeff k).map Polynomial.C) := by
    rw [substitution_ring_hom_integral_construction_framework, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← pow_mul, ← Polynomial.C_pow, Polynomial.coe_mapRingHom]
    ring
  have h3 : ∀ k, ((Polynomial.C (Polynomial.X ^ k) * (Polynomial.X ^ (k * t) *
      (g.coeff k).map Polynomial.C) : Polynomial (Polynomial ℂ)).coeff N).coeff j =
      if k = j ∧ k * t ≤ N then (g.coeff k).coeff (N - k * t) else 0 := by
    intro k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    by_cases h5 : k = j
    · subst h5
      by_cases h4 : k * t ≤ N
      · simp [h4, Polynomial.coeff_map]
      · simp [h4]
    · rw [if_neg (fun h : k = j ∧ k * t ≤ N => h5 h.1)]
      split_ifs with reduction_coordinate_height_dichotomy h7
      · rw [Polynomial.coeff_map, Polynomial.coeff_C, if_neg (by omega)]
      · simp
      · rfl
  rw [h2, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
    Finset.sum_congr rfl fun k _ => h3 k]
  by_cases hj : j ∈ g.support
  · rw [Finset.sum_eq_single j (fun k _ hk => if_neg fun h => hk h.1) (fun h => absurd hj h)]
    simp
  · rw [Finset.sum_eq_zero fun k hk => if_neg fun h : k = j ∧ k * t ≤ N => hj (h.1 ▸ hk)]
    rw [Polynomial.notMem_support_iff.mp hj]; simp

theorem substitution_nat_degree_bound (t W : ℕ) (g : Polynomial (Polynomial ℂ))
    (h : ∀ j, (g.coeff j).natDegree + j * t ≤ W ∨ g.coeff j = 0) :
    (substitution_ring_hom_integral_construction_framework t g).natDegree ≤ W := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  ext j
  rw [substitution_coeff_formula, Polynomial.coeff_zero]
  split_ifs with j_plus_one_le_t
  · rcases h j with h | h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [h, Polynomial.coeff_zero]
  · rfl

theorem substitution_nat_degree_lower_bound (t : ℕ) (g : Polynomial (Polynomial ℂ)) (j : ℕ) (hj : g.coeff j ≠ 0) :
    (g.coeff j).natDegree + j * t ≤ (substitution_ring_hom_integral_construction_framework t g).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  intro h0
  have := substitution_coeff_formula t g ((g.coeff j).natDegree + j * t) j
  rw [h0, Polynomial.coeff_zero, if_pos (by omega), Nat.add_sub_cancel] at this
  exact hj (Polynomial.leadingCoeff_eq_zero.mp this.symm)

theorem substitution_preserves_nonzero (t : ℕ) (g : Polynomial (Polynomial ℂ)) (hg : g ≠ 0) :
    substitution_ring_hom_integral_construction_framework t g ≠ 0 := by
  intro h0
  apply hg
  ext j k
  have := substitution_coeff_formula t g (k + j * t) j
  rw [h0, if_pos (by omega), Nat.add_sub_cancel] at this
  simpa using this.symm

theorem matrix_det_degree_bound_integral_construction_framework {m : ℕ} (N : Matrix (Fin m) (Fin m) (Polynomial (Polynomial ℂ)))
    (W : ℕ) (h : ∀ i j, (N i j).natDegree ≤ W) : N.det.natDegree ≤ m * W := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (N (σ i) i).natDegree ≤ ∑ _i : Fin m, W := Finset.sum_le_sum fun i _ => h _ _
    _ = m * W := by simp

theorem charpoly_eval_vanishes {L : Type} [Field L] [Algebra ℂ L] (x y z : L) {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) (Polynomial ℂ))
    (hM : ∀ j : Fin m, z * y ^ (j : ℕ) = ∑ i, Polynomial.aeval x (M j i) * y ^ (i : ℕ)) :
    M.charpoly.eval₂ (Polynomial.aeval x).toRingHom z = 0 := by
  set M' := M.map (Polynomial.aeval x).toRingHom with hM'
  set v : Fin m → L := fun i => y ^ (i : ℕ) with hv'
  have boolean_component_weight : M'.mulVec v = z • v := by
    ext j
    show ∑ i, (Polynomial.aeval x) (M j i) * y ^ (i : ℕ) = z * y ^ (j : ℕ)
    exact (hM j).symm
  have house_pow_le_pow_house : ∀ k : ℕ, (M' ^ k).mulVec v = z ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, boolean_component_weight, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  have key : ∀ p : Polynomial L,
      (Polynomial.aeval M' p).mulVec v = (Polynomial.aeval z p) • v := by
    intro p
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mulVec, house_pow_le_pow_house, smul_smul, smul_eq_mul]
  have h0 := key M'.charpoly
  rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec] at h0
  have h1 := congrFun h0 ⟨0, hm⟩
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, v, pow_zero, mul_one] at h1
  rw [hM', Matrix.charpoly_map, Polynomial.aeval_def, Polynomial.eval₂_map] at h1
  simpa using h1.symm

def bounded_polynomial_combination {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m N : ℕ) (z : L) : Prop :=
  ∃ g : Fin m → Polynomial ℂ, (∀ i, (g i).natDegree ≤ N) ∧
    z = ∑ i, Polynomial.aeval x (g i) * y ^ (i : ℕ)

theorem zero_is_bounded_combination_integral_construction_framework {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m N : ℕ) :
    bounded_polynomial_combination x y m N 0 :=
  ⟨0, fun i => by simp, by simp⟩

theorem bounded_combination_add {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {z w : L}
    (hz : bounded_polynomial_combination x y m N z) (hw : bounded_polynomial_combination x y m N w) :
    bounded_polynomial_combination x y m N (z + w) := by
  obtain ⟨g, hg, rfl⟩ := hz
  obtain ⟨g', hg', rfl⟩ := hw
  refine ⟨g + g', fun i => (Polynomial.natDegree_add_le _ _).trans (max_le (hg i) (hg' i)), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]

theorem bounded_combination_scalar_mul {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {z : L} (q : ℂ)
    (hz : bounded_polynomial_combination x y m N z) : bounded_polynomial_combination x y m N (algebraMap ℂ L q * z) := by
  obtain ⟨g, hg, rfl⟩ := hz
  refine ⟨fun i => Polynomial.C q * g i,
    fun i => (Polynomial.natDegree_C_mul_le _ _).trans (hg i), ?_⟩
  simp [Finset.mul_sum, mul_assoc]

theorem bounded_combination_finset_sum {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {ι : Type}
    (s : Finset ι) (F : ι → L) (h : ∀ i ∈ s, bounded_polynomial_combination x y m N (F i)) :
    bounded_polynomial_combination x y m N (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => bounded_combination_add) (zero_is_bounded_combination_integral_construction_framework x y m N) h

theorem monomial_bounded_combination {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) :
    ∀ b a N, a + b ≤ N → bounded_polynomial_combination x y m N (x ^ a * y ^ b) := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro a N hab
  by_cases hb : b < m
  · refine ⟨fun i => if (i : ℕ) = b then Polynomial.X ^ a else 0, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · rw [Polynomial.natDegree_X_pow]; omega
      · simp
    · rw [Finset.sum_eq_single ⟨b, hb⟩]
      · simp
      · intro i _ hi
        dsimp only
        rw [if_neg (fun h => hi (Fin.ext h))]
        simp
      · simp
  · replace hb : m ≤ b := Nat.le_of_not_lt hb
    have : x ^ a * y ^ b =
        ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (a + s 0) * y ^ (b - m + s 1)) := by
      have hb' : y ^ b = y ^ (b - m) * y ^ m := by rw [← pow_add, Nat.sub_add_cancel hb]
      rw [hb', hy, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [pow_add, pow_add]
      ring
    rw [this]
    refine bounded_combination_finset_sum _ _ fun s hs => bounded_combination_scalar_mul _ (ih _ ?_ _ _ ?_)
    · have := (hS s hs).2
      omega
    · have := (hS s hs).1
      omega

theorem mv_poly_eval_bounded_combination {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1)))
    (Q : MvPolynomial (Fin 2) ℂ) (N : ℕ) (hQ : Q.totalDegree ≤ N) :
    bounded_polynomial_combination x y m N (aeval ![x, y] Q) := by
  rw [aeval_bivariate_expansion_integral_construction_framework]
  exact bounded_combination_finset_sum _ _ fun s hs => bounded_combination_scalar_mul _
    (monomial_bounded_combination x y m S cf hS hy _ _ _ ((support_degree_le_total_degree_integral_construction_framework Q s hs).trans hQ))

theorem homogeneous_component_coeff_integral_construction_framework_3 (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ).coeff
      Φ.totalDegree = Φ.coeff (Finsupp.single 1 Φ.totalDegree) := by
  set e := Φ.totalDegree
  set H := homogeneousComponent e Φ
  have log_height_bound : ∀ s ∈ H.support, (Polynomial.C (H.coeff s) *
      (Polynomial.X ^ (s 1) : Polynomial ℂ)).coeff e =
      if s = Finsupp.single 1 e then Φ.coeff (Finsupp.single 1 e) else 0 := by
    intro s hs
    have total_coeff_degree : s 0 + s 1 = e := by
      have h1 := MvPolynomial.mem_support_iff.mp hs
      rw [MvPolynomial.coeff_homogeneousComponent] at h1
      split_ifs at h1 with h2
      · rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h2
      · exact absurd rfl h1
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h3 : s = Finsupp.single 1 e
    · subst h3
      rw [if_pos rfl, if_pos (by simp), MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)]
      simp
    · rw [if_neg h3, if_neg]
      · simp
      · intro h4
        apply h3
        ext i
        fin_cases i <;> simp <;> omega
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  have jacobian_eq : ∀ s ∈ H.support, ((algebraMap ℂ (Polynomial ℂ)) (H.coeff s) *
      ∏ i, (![1, Polynomial.X] : Fin 2 → Polynomial ℂ) i ^ s i).coeff e =
      (Polynomial.C (H.coeff s) * (Polynomial.X ^ (s 1) : Polynomial ℂ)).coeff e := by
    intro s _
    congr 1
    simp [Fin.prod_univ_two]
  rw [Finset.sum_congr rfl jacobian_eq, Finset.sum_congr rfl log_height_bound, Finset.sum_ite_eq']
  split_ifs with h5
  · rfl
  · have : H.coeff (Finsupp.single 1 e) = 0 := MvPolynomial.notMem_support_iff.mp h5
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)] at this
    simp [this]

theorem field_condition_implies_degree_bound_and_expansion {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : CoveringStructure n c f Φ L x y) :
    0 < Φ.totalDegree ∧ Φ.totalDegree ≤ n ∧
      ∃ (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ),
        (∀ t ∈ S, t 0 + t 1 ≤ Φ.totalDegree ∧ t 1 < Φ.totalDegree) ∧
        y ^ Φ.totalDegree = ∑ t ∈ S, algebraMap ℂ L (cf t) * (x ^ (t 0) * y ^ (t 1)) := by
  have hde : 0 < Φ.totalDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have h1 := hP.irreducible_of_monic_mod_maximal.1
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0] at h1
    by_cases hc : Φ.coeff 0 = 0
    · rw [hc, MvPolynomial.C_0] at h1
      exact not_irreducible_zero h1
    · exact h1.not_isUnit ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
  refine ⟨hde, hP.irreducible_of_monic_mod_maximal.2, ?_⟩
  have is_homogeneous : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
    rw [← homogeneous_component_coeff_integral_construction_framework_3]
    intro h0
    have h1 := (hP.inf _ rfl).1
    have h2 : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
        Polynomial ℂ) ≠ 0 := by
      intro h3
      rw [h3, Polynomial.natDegree_zero] at h1
      omega
    apply h2
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, h1]
    exact h0
  set e := Φ.totalDegree with he
  set t0 : Fin 2 →₀ ℕ := Finsupp.single 1 e with height_of_finite_family_nonneg
  have hmem : t0 ∈ Φ.support := MvPolynomial.mem_support_iff.mpr is_homogeneous
  have hrel := hP.field.2.2.2.1
  rw [aeval_bivariate_expansion_integral_construction_framework, ← Finset.add_sum_erase _ _ hmem] at hrel
  have h_val_bound_25 : t0 0 = 0 := by simp [t0]
  have height_zero_one_bound : t0 1 = e := by simp [t0]
  rw [h_val_bound_25, height_zero_one_bound, pow_zero, one_mul] at hrel
  have hl : algebraMap ℂ L (Φ.coeff t0) ≠ 0 := (map_ne_zero _).mpr is_homogeneous
  refine ⟨Φ.support.erase t0, fun u => -(Φ.coeff u) / Φ.coeff t0, ?_, ?_⟩
  · intro u hu
    have h1 := support_degree_le_total_degree_integral_construction_framework Φ u (Finset.mem_of_mem_erase hu)
    refine ⟨h1, lt_of_le_of_ne (by omega) fun h2 => Finset.ne_of_mem_erase hu ?_⟩
    ext i
    fin_cases i
    · simp [t0]
      omega
    · simp [t0, h2]
  · have h3 := eq_neg_of_add_eq_zero_left hrel
    have key : y ^ e = -(algebraMap ℂ L (Φ.coeff t0))⁻¹ * ∑ u ∈ Φ.support.erase t0,
        algebraMap ℂ L (Φ.coeff u) * (x ^ (u 0) * y ^ (u 1)) := by
      rw [neg_mul, ← mul_neg, ← h3, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]
    rw [key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [map_div₀, map_neg]
    ring

theorem matrix_representation_of_polynomial_times_power {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1)))
    (P : MvPolynomial (Fin 2) ℂ) :
    ∃ M : Matrix (Fin m) (Fin m) (Polynomial ℂ), (∀ i j, (M i j).natDegree ≤ P.totalDegree + m) ∧
      ∀ j : Fin m, aeval ![x, y] P * y ^ (j : ℕ) =
        ∑ i, Polynomial.aeval x (M j i) * y ^ (i : ℕ) := by
  have h : ∀ j : Fin m,
      bounded_polynomial_combination x y m (P.totalDegree + m) (aeval ![x, y] P * y ^ (j : ℕ)) := by
    intro j
    have h1 : aeval ![x, y] P * y ^ (j : ℕ) = aeval ![x, y] (P * MvPolynomial.X 1 ^ (j : ℕ)) := by
      simp
    rw [h1]
    refine mv_poly_eval_bounded_combination x y m S cf hS hy _ _ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine add_le_add le_rfl ((MvPolynomial.totalDegree_pow _ _).trans ?_)
    rw [MvPolynomial.totalDegree_X, mul_one]
    exact j.2.le
  choose g hg1 hg2 using h
  exact ⟨g, fun j i => hg1 j i, hg2⟩

theorem charpoly_comp_degree_bound_integral_construction_framework {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (t : ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ t) (φ : Polynomial ℂ) :
    (substitution_ring_hom_integral_construction_framework t (M.charpoly.comp (Polynomial.C φ * Polynomial.X))).natDegree ≤
      m * (φ.natDegree + t) := by
  set ψ : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C φ * Polynomial.X) with hψ
  have h1 : substitution_ring_hom_integral_construction_framework t (M.charpoly.comp (Polynomial.C φ * Polynomial.X)) =
      ((substitution_ring_hom_integral_construction_framework t).comp ψ) M.charmatrix.det := rfl
  rw [h1, RingHom.map_det]
  apply matrix_det_degree_bound_integral_construction_framework
  intro i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, map_sub]
  have hX : ((substitution_ring_hom_integral_construction_framework t).comp ψ Polynomial.X).natDegree ≤ φ.natDegree + t := by
    simp only [RingHom.comp_apply, ψ, substitution_ring_hom_integral_construction_framework, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_mul_le.trans
      (add_le_add Polynomial.natDegree_map_le (Polynomial.natDegree_C_mul_X_pow_le _ _))
  have hC : ((substitution_ring_hom_integral_construction_framework t).comp ψ (Polynomial.C (M i j))).natDegree ≤ φ.natDegree + t := by
    simp only [RingHom.comp_apply, ψ, substitution_ring_hom_integral_construction_framework, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_map_le.trans ((hM i j).trans (Nat.le_add_left _ _))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hC)
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    exact hX
  · rw [Matrix.diagonal_apply_ne _ hij, map_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _

theorem aeval_X0_totalDegree_le_natDegree (g : Polynomial ℂ) :
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) g).totalDegree ≤ g.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

theorem monomial_expansion_implies_integral_construction_framework_2 {n : ℕ} {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ) (hm : 0 < m)
    (hmn : m ≤ n) (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ)
    (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) : bivariate_to_univariate_factorization n x y := by
  intro A hA
  obtain ⟨M, hM1, hM2⟩ := matrix_representation_of_polynomial_times_power x y m S cf hS hy A
  set t := A.totalDegree + m with ht
  set dominates_level := aeval ![x, y] A with a_jl_decomposition
  have hχ := charpoly_eval_vanishes x y dominates_level hm M hM2
  have h_nat_degree_bound : M.charpoly.Monic := Matrix.charpoly_monic M
  have total_coeff_degree : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hwt := charpoly_comp_degree_bound_integral_construction_framework M t hM1 1
  rw [Polynomial.C_1, one_mul, Polynomial.comp_X, Polynomial.natDegree_one, zero_add] at hwt
  have co_intertwining : ∀ k, (M.charpoly.coeff k).natDegree ≤ m * t := by
    intro k
    by_cases hk : M.charpoly.coeff k = 0
    · rw [hk, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have := substitution_nat_degree_lower_bound t M.charpoly k hk
      omega
  set j := M.charpoly.natTrailingDegree with hj
  have hj0 : M.charpoly.coeff j ≠ 0 :=
    Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr h_nat_degree_bound.ne_zero
  obtain ⟨h, hh⟩ : Polynomial.X ^ j ∣ M.charpoly := Polynomial.X_pow_dvd_iff.mpr fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hch : ∀ k, h.coeff k = M.charpoly.coeff (k + j) := by
    intro k
    rw [hh, Polynomial.coeff_X_pow_mul', if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
  have homogeneous_form_eval_diophantine_approximation_main_2 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom dominates_level h = 0 := by
    rw [hh, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hχ
    exact (mul_eq_zero.mp hχ).resolve_left (pow_ne_zero _ hA)
  rw [← Polynomial.X_mul_divX_add h, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C] at homogeneous_form_eval_diophantine_approximation_main_2
  set h0 := h.coeff 0 with height_bound_with_discriminant_height_and_lattice_definitions
  have h_det_existence : h0 ≠ 0 := by rw [height_bound_with_discriminant_height_and_lattice_definitions, hch, zero_add]; exact hj0
  have hlc : h0.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h_det_existence
  set ι : Polynomial ℂ →+* MvPolynomial (Fin 2) ℂ :=
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)).toRingHom with hι
  have hcomp : (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom.comp ι =
      (Polynomial.aeval x).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro q
      simp [ι]
    · simp [ι]
  refine ⟨MvPolynomial.C (-h0.leadingCoeff⁻¹) * (h.divX).eval₂ ι A,
    Polynomial.C h0.leadingCoeff⁻¹ * h0, ?_, ?_, ?_, ?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  · have h1 : aeval ![x, y] ((h.divX).eval₂ ι A) =
        Polynomial.eval₂ (Polynomial.aeval x).toRingHom dominates_level h.divX := by
      have := Polynomial.hom_eval₂ h.divX ι
        (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom A
      rw [hcomp] at this
      exact this
    rw [map_mul, h1, MvPolynomial.aeval_C, map_mul, Polynomial.aeval_C]
    have h2 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom dominates_level h.divX * dominates_level =
        -Polynomial.aeval x h0 := by
      rw [mul_comm]
      exact eq_neg_of_add_eq_zero_left homogeneous_form_eval_diophantine_approximation_main_2
    rw [mul_assoc, h2]
    simp only [map_neg, map_inv₀]
    ring
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun i hi => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hi1 : (h.divX).coeff i = M.charpoly.coeff (i + 1 + j) := by
      rw [Polynomial.coeff_divX, hch]
    have norm_inv_two_i_complex_le_one : i + 1 + j ≤ m := by
      rw [← total_coeff_degree]
      apply Polynomial.le_natDegree_of_ne_zero
      rw [← hi1]
      exact Polynomial.mem_support_iff.mp hi
    have map_inv_three : (ι ((h.divX).coeff i)).totalDegree ≤ m * t :=
      (aeval_X0_totalDegree_le_natDegree _).trans (hi1 ▸ co_intertwining _)
    have h_j_lower_bound : (A ^ i).totalDegree ≤ m * t := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      exact Nat.mul_le_mul (by omega) (by omega)
    have h_positivity : m * t ≤ n * (A.totalDegree + n) := Nat.mul_le_mul hmn (by omega)
    nlinarith
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have h3 : h0.natDegree ≤ m * t := by
      rw [height_bound_with_discriminant_height_and_lattice_definitions, hch, zero_add]
      exact co_intertwining j
    exact h3.trans (Nat.mul_le_mul hmn (by omega))

theorem monomial_expansion_implies_integral_construction_framework_3 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hx : Transcendental ℂ x)
    (hf : f.map (Int.castRingHom ℂ) ≠ 0) (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ)
    (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) :
    degree_bound_implies_approximation n f x y := by
  intro e D he hN hD
  obtain ⟨P, hP1, hP2⟩ := hN
  have hn : 1 ≤ n := by omega
  have h_clearable_product : D ≤ polynomial_seventh_power_bound n := le_trans (by nlinarith) hD
  refine ⟨⟨P, hP1.trans h_clearable_product, hP2⟩, ?_⟩
  obtain ⟨M, hM1, hM2⟩ := matrix_representation_of_polynomial_times_power x y m S cf hS hy P
  set t := P.totalDegree + m with ht
  set φ : Polynomial ℂ := (f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2) with hφ
  have phi_bound : φ ≠ 0 := pow_ne_zero _ hf
  have h_phi_eval_eq : Polynomial.aeval x φ = Polynomial.aeval x f ^ (2 * n ^ 2) := by
    rw [hφ, map_pow, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  have h_nat_degree_bound : M.charpoly.Monic := Matrix.charpoly_monic M
  have total_coeff_degree : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  set g := M.charpoly.comp (Polynomial.C φ * Polynomial.X) with hg
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) L) :=
    transcendental_iff_injective.mp hx
  have _ : Module.IsTorsionFree (Polynomial ℂ) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have independent_on_Z : Polynomial.aeval e g = 0 := by
    rw [hg, Polynomial.aeval_comp]
    have h1 : Polynomial.aeval e (Polynomial.C φ * Polynomial.X) = aeval ![x, y] P := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hP2]
      show Polynomial.aeval x φ * e = _
      rw [h_phi_eval_eq]
    rw [h1, Polynomial.aeval_def]
    exact charpoly_eval_vanishes x y _ hm M hM2
  have hgm : g.coeff m = φ ^ m := by
    have h1 : M.charpoly.coeff m = 1 := by
      have := h_nat_degree_bound.coeff_natDegree
      rwa [total_coeff_degree] at this
    rw [hg, Polynomial.comp_C_mul_X_coeff, h1, one_mul]
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hgm
    exact pow_ne_zero _ phi_bound hgm.symm
  have h_nat_degree_le_p : g.natDegree = m := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N mem_adjoin_inverse_eval
      rw [hg, Polynomial.comp_C_mul_X_coeff,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hgm]
      exact pow_ne_zero _ phi_bound
  have exists_orthogonal_nilpotent_element : minpoly (Polynomial ℂ) e ∣ g := minpoly.isIntegrallyClosed_dvd he independent_on_Z
  have mem_map_witness : (minpoly (Polynomial ℂ) e).Monic := minpoly.monic he
  set μ := minpoly (Polynomial ℂ) e with hμ
  obtain ⟨q, hq⟩ := exists_orthogonal_nilpotent_element
  have zero_character_bounded_denominator : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hg0 hq
  have h_sum_im_m_sq : g.natDegree = μ.natDegree + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul mem_map_witness.ne_zero zero_character_bounded_denominator]
  have h_leading_coeff_eq : q.leadingCoeff = φ ^ m := by
    have := congrArg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_mul, mem_map_witness.leadingCoeff, one_mul] at this
    rw [← this, Polynomial.leadingCoeff, h_nat_degree_le_p, hgm]
  have bound_monotone_exponent := charpoly_comp_degree_bound_integral_construction_framework M t hM1 φ
  rw [← hg, hq, map_mul, Polynomial.natDegree_mul (substitution_preserves_nonzero t _ mem_map_witness.ne_zero)
    (substitution_preserves_nonzero t _ zero_character_bounded_denominator)] at bound_monotone_exponent
  have norm_q_lower := substitution_nat_degree_lower_bound t q q.natDegree (by
    rw [← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr zero_character_bounded_denominator)
  rw [← Polynomial.leadingCoeff, h_leading_coeff_eq, Polynomial.natDegree_pow] at norm_q_lower
  have h_log_sum_bound : m = μ.natDegree + q.natDegree := by rw [← h_nat_degree_le_p, h_sum_im_m_sq]
  have nat_degree_bound_4 : (substitution_ring_hom_integral_construction_framework t μ).natDegree ≤ μ.natDegree * t := by
    have e1 : m * (φ.natDegree + t) = m * φ.natDegree + μ.natDegree * t + q.natDegree * t := by
      rw [h_log_sum_bound]; ring
    nlinarith
  have coeff_degree_bound : ∀ k, (μ.coeff k).natDegree ≤ m * t := by
    intro k
    by_cases hk : μ.coeff k = 0
    · rw [hk, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have := substitution_nat_degree_lower_bound t μ k hk
      have : μ.natDegree * t ≤ m * t := Nat.mul_le_mul_right _ (by omega)
      omega
  have one_minus_n_le_mu : μ.natDegree ≤ n := by omega
  set p := Polynomial.X ^ (n - μ.natDegree) * μ with hp
  have hpmon : p.Monic := (Polynomial.monic_X_pow _).mul mem_map_witness
  have hpdeg : p.natDegree = n := by
    rw [hp, (Polynomial.monic_X_pow _).natDegree_mul mem_map_witness, Polynomial.natDegree_X_pow]
    omega
  have hpe : Polynomial.aeval e p = 0 := by
    rw [hp, map_mul, minpoly.aeval, mul_zero]
  refine ⟨fun k => p.coeff k, fun k => ?_, ?_⟩
  · show (p.coeff k).natDegree ≤ polynomial_seventh_power_bound n
    rw [hp, Polynomial.coeff_X_pow_mul']
    have hmt : m * t ≤ polynomial_seventh_power_bound n := le_trans (Nat.mul_le_mul hmn (by omega)) hD
    split_ifs
    · exact (coeff_degree_bound _).trans hmt
    · rw [Polynomial.natDegree_zero]
      exact Nat.zero_le _
  · have hpn : p.coeff n = 1 := by rw [← hpdeg]; exact hpmon.coeff_natDegree
    rw [Polynomial.aeval_eq_sum_range, hpdeg, Finset.sum_range_succ, hpn, one_smul] at hpe
    have h2 : ∀ k ∈ Finset.range n,
        p.coeff k • e ^ k = Polynomial.aeval x (p.coeff k) * e ^ k := fun k _ =>
      Algebra.smul_def _ _
    rw [Finset.sum_congr rfl h2] at hpe
    rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.aeval x (p.coeff k) * e ^ k) n, add_comm]
    exact hpe

theorem field_condition_implies_both_predicates {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : CoveringStructure n c f Φ L x y) : degree_bound_implies_approximation n f x y ∧ bivariate_to_univariate_factorization n x y := by
  obtain ⟨hde, hdn, S, cf, hS, hy⟩ := field_condition_implies_degree_bound_and_expansion hP
  have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => hP.cover.1.1.ne_zero (by rw [h, Polynomial.map_zero])
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr rational_in_zmultiples_implies_zero
  exact ⟨monomial_expansion_implies_integral_construction_framework_3 x y _ hde hdn hP.field.2.1 hf S cf hS hy,
    monomial_expansion_implies_integral_construction_framework_2 x y _ hde hdn S cf hS hy⟩

theorem integral_closure_dedekind_and_fraction_ring_integral_construction_framework {L : Type} [Field L] [Algebra ℂ L] [Algebra (Polynomial ℂ) L] {x y : L}
    (halg : ∀ g : (Polynomial ℂ), algebraMap (Polynomial ℂ) L g = Polynomial.aeval x g)
    (hx : Transcendental ℂ x) (hxy : ℂ⟮x, y⟯ = ⊤) (hy : IsAlgebraic ℂ⟮x⟯ y) :
    IsDedekindDomain (integralClosure (Polynomial ℂ) L) ∧
      IsFractionRing (integralClosure (Polynomial ℂ) L) L := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let _ : Algebra (Polynomial ℂ) ℂ⟮x⟯ :=
    (e.toRingHom.comp (algebraMap (Polynomial ℂ) (RatFunc ℂ))).toAlgebra
  let e' : RatFunc ℂ ≃ₐ[(Polynomial ℂ)] ℂ⟮x⟯ :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective e.toRingHom (EquivLike.bijective e))
      (fun g => rfl)
  have : IsFractionRing (Polynomial ℂ) ℂ⟮x⟯ := IsLocalization.isLocalization_of_algEquiv _ e'
  have : IsScalarTower (Polynomial ℂ) ℂ⟮x⟯ L := IsScalarTower.of_algebraMap_eq (fun g => by
    rw [halg, RingHom.algebraMap_toAlgebra]
    show Polynomial.aeval x g = ((e (algebraMap (Polynomial ℂ) (RatFunc ℂ) g) : ℂ⟮x⟯) : L)
    rw [RatFunc.algEquivOfTranscendental_algebraMap]
    simp)
  have : FiniteDimensional ℂ⟮x⟯ L := by
    have h1 : FiniteDimensional ℂ⟮x⟯ ℂ⟮x⟯⟮y⟯ := adjoin.finiteDimensional hy.isIntegral
    have h2 : ℂ⟮x⟯⟮y⟯ = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : z ∈ ℂ⟮x, y⟯ := hxy ▸ trivial
      have hle : ℂ⟮x, y⟯ ≤ (ℂ⟮x⟯⟮y⟯).restrictScalars ℂ := by
        rw [adjoin_le_iff]
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with h | h
        · rw [h, SetLike.mem_coe, mem_restrictScalars]
          exact IntermediateField.algebraMap_mem (ℂ⟮x⟯⟮y⟯) ⟨x, mem_adjoin_simple_self ℂ x⟩
        · rw [h, SetLike.mem_coe, mem_restrictScalars]
          exact mem_adjoin_simple_self _ _
      exact (mem_restrictScalars ℂ).mp (hle hz)
    rw [h2] at h1
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := ℂ⟮x⟯) (E := L)).toLinearEquiv
  exact ⟨integralClosure.isDedekindDomain (Polynomial ℂ) ℂ⟮x⟯ L,
    IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial ℂ) ℂ⟮x⟯ L _⟩

theorem transcendental_x_and_P_vanishing_implies_y_algebraic {L : Type} [Field L] [Algebra ℂ L] {x y : L} {P : MvPolynomial (Fin 2) ℂ}
    (hx : Transcendental ℂ x) (hP : P ≠ 0) (h0 : MvPolynomial.aeval ![x, y] P = 0) :
    IsAlgebraic ℂ⟮x⟯ y := by
  let img_of_X : ℂ⟮x⟯ := ⟨x, mem_adjoin_simple_self ℂ x⟩
  let ρ : MvPolynomial (Fin 2) ℂ →+* Polynomial (ℂ⟮x⟯) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℂ ℂ⟮x⟯)) ![Polynomial.C img_of_X, Polynomial.X]
  have key : ∀ (t : L) (Q : MvPolynomial (Fin 2) ℂ),
      Polynomial.eval₂ (algebraMap ℂ⟮x⟯ L) t (ρ Q) =
        MvPolynomial.eval₂ (algebraMap ℂ L) ![x, t] Q := by
    intro t Q
    have h := MvPolynomial.eval₂_comp_left (Polynomial.eval₂RingHom (algebraMap ℂ⟮x⟯ L) t)
      (Polynomial.C.comp (algebraMap ℂ ℂ⟮x⟯)) ![Polynomial.C img_of_X, Polynomial.X] Q
    rw [Polynomial.coe_eval₂RingHom] at h
    refine h.trans ?_
    congr 1
    · exact RingHom.ext fun c => by simp
    · funext i
      fin_cases i <;> simp [img_of_X]
  refine ⟨ρ P, ?_, ?_⟩
  · intro hQ
    apply hP
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    let pr : (Polynomial ℂ) := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (v 1)] P
    have e1 : Polynomial.aeval x pr =
        MvPolynomial.eval₂ (algebraMap ℂ L) ![x, algebraMap ℂ L (v 1)] P := by
      have h := MvPolynomial.eval₂_comp_left (Polynomial.aeval x).toRingHom Polynomial.C
        ![Polynomial.X, Polynomial.C (v 1)] P
      refine h.trans ?_
      congr 1
      · exact RingHom.ext fun c => by simp
      · funext i
        fin_cases i <;> simp
    have h1 : Polynomial.aeval x pr = 0 := by
      rw [e1, ← key, hQ, Polynomial.eval₂_zero]
    have h2 : pr = 0 := by
      by_contra kernel_nonzero_3
      exact hx ⟨pr, kernel_nonzero_3, h1⟩
    have e2 : Polynomial.eval (v 0) pr = MvPolynomial.eval v P := by
      have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom (v 0)) Polynomial.C
        ![Polynomial.X, Polynomial.C (v 1)] P
      refine h.trans ?_
      show _ = MvPolynomial.eval₂ (RingHom.id ℂ) v P
      congr 1
      · exact RingHom.ext fun c => by simp
      · funext i
        fin_cases i <;> simp
    rw [← e2, h2, Polynomial.eval_zero]
  · rw [Polynomial.aeval_def, key, ← MvPolynomial.aeval_def]
    exact h0


theorem field_condition_implies_valuation_conclusion {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : CoveringStructure n c f Φ L x y) (hT : prefix_filter_set f x T) : valuation_division_property_integral_construction_framework f x T := by
  intro u w hu hw m h_nilpotent_3
  let alg : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hx : Transcendental ℂ x := hP.field.2.1
  obtain ⟨h_closure, h_intro_12⟩ :=
    integral_closure_dedekind_and_fraction_ring_integral_construction_framework (L := L) (y := y) (fun g => rfl) hx hP.field.2.2.1
      (transcendental_x_and_P_vanishing_implies_y_algebraic hx hP.irreducible_of_monic_mod_maximal.1.ne_zero hP.field.2.2.2.1)
  have hfx : Polynomial.aeval x f =
      algebraMap (Polynomial ℂ) L (f.map (algebraMap ℤ ℂ)) :=
    (Polynomial.aeval_map_algebraMap ℂ x f).symm
  have hfint : is_integral_over_complex x (Polynomial.aeval x f) := by
    rw [hfx]
    exact isIntegral_algebraMap
  by_cases hu0 : u = 0
  · exact ⟨0, 0, isIntegral_zero, isIntegral_zero, by simp [hu0]⟩
  let U : integralClosure (Polynomial ℂ) L := ⟨u, hu⟩
  let W : integralClosure (Polynomial ℂ) L := ⟨w, hw⟩
  let G : integralClosure (Polynomial ℂ) L := ⟨_, hfint⟩
  have h_bound_26 : U ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  have h_min_spec : G ≠ 0 := by
    intro h
    have h0 : Polynomial.aeval x f = 0 := congrArg Subtype.val h
    have rational_in_zmultiples_implies_zero : f ≠ 0 := by
      rintro rfl
      have hs := hP.cover.1.1
      rw [Polynomial.map_zero] at hs
      exact Polynomial.not_separable_zero hs
    have hm0 : f.map (algebraMap ℤ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).mpr rational_in_zmultiples_implies_zero
    exact hx ⟨_, hm0, (Polynomial.aeval_map_algebraMap ℂ x f).trans h0⟩
  obtain ⟨b, c, hbc⟩ := dedekind_domain_bezout_from_valuations h_bound_26 (pow_ne_zero m h_min_spec) (w := W) (fun P all_evals_vanish => by
    have h_cover : G ∈ P.asIdeal := P.isPrime.mem_of_pow_mem m all_evals_vanish
    obtain ⟨hlg, ⟨t, ht⟩, specialized_chart_implication, hlt, -⟩ := p_adic_valuation_properties (L := L) P
    have h_intro_28 : p_adic_valuation L P ∈ T := by
      refine (hT _).mpr ⟨⟨hlg, fun q => ?_⟩, ⟨t, ht⟩, hlt G h_cover⟩
      rcases eq_or_ne q 0 with rfl | hq
      · rw [map_zero, map_zero]
        simp [valuation_int_part]
      have h_nat_le_mul : is_integral_over_complex x (algebraMap ℂ L q) := by
        rw [← Polynomial.aeval_C x q]
        exact isIntegral_algebraMap
      have h_integral_over : is_integral_over_complex x (algebraMap ℂ L q⁻¹) := by
        rw [← Polynomial.aeval_C x q⁻¹]
        exact isIntegral_algebraMap
      let Q : integralClosure (Polynomial ℂ) L := ⟨_, h_nat_le_mul⟩
      let Q' : integralClosure (Polynomial ℂ) L := ⟨_, h_integral_over⟩
      have h_transpose_mul_inv : Q * Q' = 1 := by
        apply Subtype.ext
        change algebraMap ℂ L q * algebraMap ℂ L q⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hq, map_one]
      have h_log_height_nonneg_2 : Q ≠ 0 := fun h => by
        rw [h, zero_mul] at h_transpose_mul_inv
        exact zero_ne_one h_transpose_mul_inv
      have h1 := specialized_chart_implication Q h_log_height_nonneg_2
      change valuation_int_part (p_adic_valuation L P (algebraMap ℂ L q)) = _ at h1
      rw [h1, Nat.cast_eq_zero]
      refine multiplicity_eq_zero_of_not_dvd ?_
      rw [Ideal.dvd_span_singleton]
      exact fun h => P.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ h (IsUnit.of_mul_eq_one _ h_transpose_mul_inv))
    rcases h_nilpotent_3 _ h_intro_28 with h | ⟨hw0, hwu⟩ | hfu
    · exact absurd h hu0
    · have h_w_nonneg : W ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
      refine Or.inl ⟨h_w_nonneg, ?_⟩
      have e1 := specialized_chart_implication W h_w_nonneg
      have e2 := specialized_chart_implication U h_bound_26
      change valuation_int_part (p_adic_valuation L P w) = _ at e1
      change valuation_int_part (p_adic_valuation L P u) = _ at e2
      rw [e1, e2] at hwu
      exact_mod_cast hwu
    · refine Or.inr ?_
      have e1 := specialized_chart_implication G h_min_spec
      have e2 := specialized_chart_implication U h_bound_26
      change valuation_int_part (p_adic_valuation L P (Polynomial.aeval x f)) = _ at e1
      change valuation_int_part (p_adic_valuation L P u) = _ at e2
      rw [e1, e2] at hfu
      rw [← Ideal.span_singleton_pow, FiniteMultiplicity.multiplicity_pow P.prime
        (FiniteMultiplicity.of_prime_left P.prime (by simpa using h_min_spec))]
      exact_mod_cast hfu)
  refine ⟨b, c, b.2, c.2, ?_⟩
  have h := congrArg Subtype.val hbc
  simpa using h

theorem trivial_valuation_on_complex_nonzero {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (q : ℂ) (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 :=
  ((valuation_full_property_bundle boolean_component_weight.1).2.2.2.2.2.1 _ ((map_ne_zero (algebraMap ℂ L)).mpr hq)).mpr (boolean_component_weight.2 q)

theorem trivial_valuation_on_complex_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (q : ℂ) : v (algebraMap ℂ L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · exact (trivial_valuation_on_complex_nonzero boolean_component_weight q hq).le

theorem aeval_int_poly_via_complex_map {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x : L) :
    Polynomial.aeval x f = ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
  congr 2
  exact RingHom.ext_int _ _

theorem aeval_map_int_to_complex_eq_aeval {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x : L) :
    Polynomial.aeval x (f.map (Int.castRingHom ℂ)) = Polynomial.aeval x f := by
  rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem separable_int_to_complex_preserved {f : Polynomial ℤ} (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    (f.map (Int.castRingHom ℂ)).Separable := by
  have h := hf.map (f := algebraMap ℚ ℂ)
  rwa [Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)] at h

theorem valuation_bound_on_conjugate_element {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) (e : L) (he : is_integral_over_complex x e) : v e ≤ 1 := by
  classical
  have hq := trivial_valuation_on_complex_le_one boolean_component_weight
  have hx : v x ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    have hfq : f.map (Int.castRingHom ℂ) ≠ 0 := hf.ne_zero
    have key := valuation_eval_leading_term v ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)) x
      (fun i => by rw [Polynomial.coeff_map]; exact hq _)
      (by
        rw [Polynomial.leadingCoeff_map]
        exact trivial_valuation_on_complex_nonzero boolean_component_weight _ (Polynomial.leadingCoeff_ne_zero.mpr hfq)) hcon
    rw [← aeval_int_poly_via_complex_map] at key
    have h1 : (1 : Γ) ≤ v x ^ ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)).natDegree :=
      one_le_pow_of_one_le' hcon.le _
    rw [← key] at h1
    exact absurd hfx (not_lt.mpr h1)
  have hP : ∀ P : Polynomial ℂ, v (Polynomial.aeval x P) ≤ 1 := by
    intro P
    rw [Polynomial.aeval_eq_sum_range]
    apply Valuation.map_sum_le
    intro i _
    rw [Algebra.smul_def, map_mul, map_pow]
    exact mul_le_one' (hq _) (pow_le_one' hx _)
  obtain ⟨p, pm_intertwining, hpe⟩ := he
  have h_choose_spec : Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p = 0 := hpe
  by_contra hcon
  rw [not_le] at hcon
  have key := valuation_eval_leading_term v (p.map (Polynomial.aeval x).toRingHom) e
    (fun i => by rw [Polynomial.coeff_map]; exact hP _)
    (by rw [(pm_intertwining.map _).leadingCoeff, map_one]) hcon
  rw [← Polynomial.eval₂_eq_eval_map, h_choose_spec, map_zero] at key
  exact (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hcon))) key.symm

theorem aeval_nonzero_of_transcendental {L : Type} [Field L] [Algebra ℂ L] {x : L} (hx : Transcendental ℂ x)
    {c : Polynomial ℂ} (hc : c ≠ 0) : Polynomial.aeval x c ≠ 0 :=
  fun h => hc (transcendental_iff.mp hx c h)

theorem valuation_additive_on_aeval_product {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (hx : Transcendental ℂ x) (boolean_component_weight : theory_with_continuous_lub ℂ v) {a b : Polynomial ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    valuation_int_part (v (Polynomial.aeval x (a * b))) =
      valuation_int_part (v (Polynomial.aeval x a)) + valuation_int_part (v (Polynomial.aeval x b)) := by
  rw [map_mul]
  exact (valuation_full_property_bundle boolean_component_weight.1).2.1 _ _ (aeval_nonzero_of_transcendental hx ha) (aeval_nonzero_of_transcendental hx hb)

theorem valuation_zero_on_unit_aeval {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) {c : Polynomial ℂ} (hc : IsUnit c) : valuation_int_part (v (Polynomial.aeval x c)) = 0 := by
  obtain ⟨r, -, rfl⟩ := Polynomial.isUnit_iff.mp hc
  rw [Polynomial.aeval_C]
  exact boolean_component_weight.2 r

theorem aeval_bounded_by_one_under_separable {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) (q : Polynomial ℂ) : v (Polynomial.aeval x q) ≤ 1 :=
  valuation_bound_on_conjugate_element hf boolean_component_weight hfx (Polynomial.aeval x q)
    (@isIntegral_algebraMap (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra q)

theorem coprime_valuation_sign_constraint {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) {a b : Polynomial ℂ} (hab : IsCoprime a b)
    (ha : 0 < valuation_int_part (v (Polynomial.aeval x a))) : valuation_int_part (v (Polynomial.aeval x b)) ≤ 0 := by
  by_contra hb
  push Not at hb
  obtain ⟨u, w, h⟩ := hab
  have hA := valuation_full_property_bundle boolean_component_weight.1
  have kernel_nonzero_3 : ∀ q : Polynomial ℂ, 0 < valuation_int_part (v (Polynomial.aeval x q)) →
      Polynomial.aeval x q ≠ 0 := by
    intro q hq h0
    rw [h0, map_zero, valuation_int_part_zero_maps_to_zero] at hq
    exact lt_irrefl 0 hq
  have key : ∀ q r : Polynomial ℂ, 0 < valuation_int_part (v (Polynomial.aeval x q)) →
      v (Polynomial.aeval x (r * q)) < 1 := by
    intro q r hq
    rw [map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (aeval_bounded_by_one_under_separable hf boolean_component_weight hfx r))
      ((hA.2.2.2.2.1 _ (kernel_nonzero_3 q hq)).mpr hq)
  have h1 := Valuation.map_add_lt v (key a u ha) (key b w hb)
  have h2 : Polynomial.aeval x (u * a) + Polynomial.aeval x (w * b) = 1 := by
    rw [← map_add, h, map_one]
  rw [h2, map_one] at h1
  exact lt_irrefl _ h1

theorem valuation_log_divisibility {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (hx : Transcendental ℂ x)
    (boolean_component_weight : theory_with_continuous_lub ℂ v) (hfx : v (Polynomial.aeval x f) < 1) (c : Polynomial ℂ) :
    valuation_int_part (v (Polynomial.aeval x f)) ∣ valuation_int_part (v (Polynomial.aeval x c)) := by
  have hA := valuation_full_property_bundle boolean_component_weight.1
  have h_nonzero_3 := aeval_map_int_to_complex_eq_aeval f x
  have hF0 : f.map (Int.castRingHom ℂ) ≠ 0 := hf.ne_zero
  have hpos : 0 < valuation_int_part (v (Polynomial.aeval x (f.map (Int.castRingHom ℂ)))) := by
    rw [h_nonzero_3]
    exact (hA.2.2.2.2.1 _ (by rw [← h_nonzero_3]; exact aeval_nonzero_of_transcendental hx hF0)).mp hfx
  have hex : ∀ g : Polynomial ℂ, 0 < valuation_int_part (v (Polynomial.aeval x g)) →
      ∃ p, Prime p ∧ p ∣ g ∧ 0 < valuation_int_part (v (Polynomial.aeval x p)) := by
    intro g
    refine UniqueFactorizationMonoid.induction_on_prime (P := fun g : Polynomial ℂ =>
      0 < valuation_int_part (v (Polynomial.aeval x g)) → ∃ p, Prime p ∧ p ∣ g ∧
        0 < valuation_int_part (v (Polynomial.aeval x p))) g ?_ ?_ ?_
    · intro h
      rw [map_zero, map_zero, valuation_int_part_zero_maps_to_zero] at h
      exact absurd h (lt_irrefl 0)
    · intro u hu h
      rw [valuation_zero_on_unit_aeval boolean_component_weight hu] at h
      exact absurd h (lt_irrefl 0)
    · intro a q ha hq ih h
      rw [valuation_additive_on_aeval_product hx boolean_component_weight hq.ne_zero ha] at h
      by_cases hq' : 0 < valuation_int_part (v (Polynomial.aeval x q))
      · exact ⟨q, hq, dvd_mul_right q a, hq'⟩
      · obtain ⟨p, hp, hpa, hp'⟩ := ih (by omega)
        exact ⟨p, hp, dvd_mul_of_dvd_right hpa q, hp'⟩
  obtain ⟨p, hp, ⟨g, hg⟩, hpp⟩ := hex _ hpos
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hF0 hg
  have hpg : ¬ p ∣ g := by
    rintro ⟨k, rfl⟩
    exact hp.not_isUnit (hf.squarefree p ⟨k, by rw [hg]; ring⟩)
  have hg1 := coprime_valuation_sign_constraint hf boolean_component_weight hfx
    ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hpg) hpp
  have hg2 := (hA.2.2.2.1 _ (aeval_nonzero_of_transcendental hx hg0)).mp (aeval_bounded_by_one_under_separable hf boolean_component_weight hfx g)
  rw [← h_nonzero_3, hg, valuation_additive_on_aeval_product hx boolean_component_weight hp.ne_zero hg0,
    show valuation_int_part (v (Polynomial.aeval x g)) = 0 by omega, add_zero]
  refine UniqueFactorizationMonoid.induction_on_prime (P := fun c : Polynomial ℂ =>
    valuation_int_part (v (Polynomial.aeval x p)) ∣ valuation_int_part (v (Polynomial.aeval x c))) c ?_ ?_ ?_
  · show valuation_int_part (v (Polynomial.aeval x p)) ∣ valuation_int_part (v (Polynomial.aeval x 0))
    rw [map_zero, map_zero, valuation_int_part_zero_maps_to_zero]
    exact dvd_zero _
  · intro u hu
    show valuation_int_part (v (Polynomial.aeval x p)) ∣ valuation_int_part (v (Polynomial.aeval x u))
    rw [valuation_zero_on_unit_aeval boolean_component_weight hu]
    exact dvd_zero _
  · intro a q ha hq ih
    show valuation_int_part (v (Polynomial.aeval x p)) ∣ valuation_int_part (v (Polynomial.aeval x (q * a)))
    rw [valuation_additive_on_aeval_product hx boolean_component_weight hq.ne_zero ha]
    refine dvd_add ?_ ih
    by_cases hpq : p ∣ q
    · obtain ⟨r, rfl⟩ := hpq
      have hr : IsUnit r := (hq.irreducible.isUnit_or_isUnit rfl).resolve_left hp.not_isUnit
      rw [valuation_additive_on_aeval_product hx boolean_component_weight hp.ne_zero hr.ne_zero, valuation_zero_on_unit_aeval boolean_component_weight hr, add_zero]
    · have h1 := coprime_valuation_sign_constraint hf boolean_component_weight hfx
        ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hpq) hpp
      have h2 := (hA.2.2.2.1 _ (aeval_nonzero_of_transcendental hx hq.ne_zero)).mp (aeval_bounded_by_one_under_separable hf boolean_component_weight hfx q)
      rw [show valuation_int_part (v (Polynomial.aeval x q)) = 0 by omega]
      exact dvd_zero _

theorem valuation_log_divisibility_extension {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) (k : ℕ)
    (hk : ∀ c : Polynomial ℂ, (k : ℤ) ∣ valuation_int_part (v (Polynomial.aeval x c))) (q : ℂ⟮x⟯) (hq : q ≠ 0) :
    (k : ℤ) ∣ valuation_int_part (v (q : L)) := by
  obtain ⟨-, hA2, coeff_map_2, -⟩ := valuation_full_property_bundle boolean_component_weight
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := ℂ) (α := x) (q : L)).1 q.2
  have hq' : (q : L) ≠ 0 := by simpa using hq
  have hs : Polynomial.aeval x s ≠ 0 := by
    intro h
    apply hq'
    rw [hrs, h, div_zero]
  have hr : Polynomial.aeval x r ≠ 0 := by
    intro h
    apply hq'
    rw [hrs, h, zero_div]
  rw [hrs, div_eq_mul_inv, hA2 _ _ hr (inv_ne_zero hs), coeff_map_2 _ hs]
  exact dvd_add (hk r) (dvd_neg.2 (hk s))

theorem valuation_log_divisibility_degree_bound {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (boolean_component_weight : ∀ g, log_cubed_bound (v g) = 0) (hfin : FiniteDimensional ℂ⟮x⟯ L) (k : ℕ)
    (hk : ∀ c : Polynomial ℂ, (k : ℤ) ∣ valuation_int_part (v (Polynomial.aeval x c))) (t : L) (ht : valuation_int_part (v t) = 1) :
    k ≤ finrank ℂ⟮x⟯ L := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · exact Nat.zero_le _
  obtain ⟨-, hA2, -, -, -, -, -, -, analytic_bound⟩ := valuation_full_property_bundle boolean_component_weight
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at ht
    simp [valuation_int_part] at ht
  have hli : LinearIndependent ℂ⟮x⟯ (fun j : Fin k => t ^ (j : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra kernel_nonzero_3
    push Not at kernel_nonzero_3
    simp only [IntermediateField.smul_def, smul_eq_mul] at hg
    let o : Fin k → ℤ := fun j => valuation_int_part (v ((g j : L) * t ^ (j : ℕ)))
    have nonempty_set : (Finset.univ.filter (fun j => g j ≠ 0)).Nonempty := by
      obtain ⟨i, hi⟩ := kernel_nonzero_3
      exact ⟨i, by simp [hi]⟩
    obtain ⟨i0, h_i0_mem, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := (Finset.univ.filter (fun j => g j ≠ 0)).exists_min_image o nonempty_set
    have h_inv_norm_sq_nonneg : g i0 ≠ 0 := by simpa using h_i0_mem
    have g_ne_zero : (g i0 : L) ≠ 0 := by simpa using h_inv_norm_sq_nonneg
    have add_order_eq_n : ∀ j, g j ≠ 0 → ∃ m : ℤ, o j = k * m + ((j : ℕ) : ℤ) := by
      intro j hj
      have hj' : (g j : L) ≠ 0 := by simpa using hj
      obtain ⟨m, hm⟩ := valuation_log_divisibility_extension boolean_component_weight k hk (g j) hj
      refine ⟨m, ?_⟩
      simp only [o]
      rw [hA2 _ _ hj' (pow_ne_zero _ height_of_finite_family_nonneg), hm, pow_int_mul boolean_component_weight height_of_finite_family_nonneg, ht, mul_one]
    have hgt : ∀ j ∈ Finset.univ.erase i0, g j = 0 ∨ o i0 + 1 ≤ o j := by
      intro j hj
      by_cases h_gj_eq_zero : g j = 0
      · exact Or.inl h_gj_eq_zero
      right
      have hle := kernel_preservation_bounded_height_polynomials_and_eigenform_exi j (by simp [h_gj_eq_zero])
      have hji : j ≠ i0 := Finset.ne_of_mem_erase hj
      rcases lt_or_eq_of_le hle with h | h
      · omega
      · exfalso
        obtain ⟨m0, hm0⟩ := add_order_eq_n i0 h_inv_norm_sq_nonneg
        obtain ⟨m1, hm1⟩ := add_order_eq_n j h_gj_eq_zero
        rw [hm0, hm1] at h
        have h0 : ((i0 : ℕ) : ℤ) < k := by exact_mod_cast i0.2
        have h1 : ((j : ℕ) : ℤ) < k := by exact_mod_cast j.2
        have k_nonneg : (0 : ℤ) ≤ ((i0 : ℕ) : ℤ) := Int.natCast_nonneg _
        have h_coeff_eq_9 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Int.natCast_nonneg _
        have hd : m0 - m1 = 0 := by
          by_contra hd
          rcases lt_or_gt_of_ne hd with hd | hd
          · have : (k : ℤ) * (m0 - m1) ≤ -k := by nlinarith
            nlinarith
          · have : (k : ℤ) ≤ k * (m0 - m1) := by nlinarith
            nlinarith
        have h_max_eq_sup : m0 = m1 := by linarith
        rw [h_max_eq_sup] at h
        exact hji (Fin.ext (by omega))
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (g j : L) * t ^ (j : ℕ))
      (Finset.mem_univ i0)
    have h_prod_bound := analytic_bound (Finset.univ.erase i0) (fun j => (g j : L) * t ^ (j : ℕ)) (o i0 + 1) (by
      intro j hj
      rcases hgt j hj with h | h
      · left
        simp [h]
      · exact Or.inr h)
    rw [← hsplit] at hg
    rcases h_prod_bound with h | h
    · rw [h, add_zero] at hg
      exact mul_ne_zero g_ne_zero (pow_ne_zero _ height_of_finite_family_nonneg) hg
    · have heq := eq_neg_of_add_eq_zero_left hg
      have ho : o i0 = valuation_int_part (v (∑ j ∈ Finset.univ.erase i0, (g j : L) * t ^ (j : ℕ))) := by
        simp only [o]
        rw [heq, Valuation.map_neg]
      linarith
  simpa using hli.fintype_card_le_finrank

theorem mvPolynomial_aeval_degree_and_leading_coeff {R : Type} [CommRing R] [Algebra ℂ R] (P : MvPolynomial (Fin 2) ℂ) (D : ℕ)
    (u : R) (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
      (aeval ![Polynomial.C u, Polynomial.X] P).coeff D =
        algebraMap ℂ R (P.coeff (Finsupp.single 1 D)) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P = ∑ m ∈ P.support,
      Polynomial.C (algebraMap ℂ R (P.coeff m) * u ^ (m 0)) * Polynomial.X ^ (m 1) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul, Polynomial.C_pow, mul_assoc, Polynomial.algebraMap_apply]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega)
  · rw [hsum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm kernel_nonzero_3
      rw [if_neg]
      intro hD
      have h0 : m 0 = 0 := by have := hP m hm; omega
      apply kernel_nonzero_3
      ext i
      fin_cases i <;> simp [h0, hD]
    · intro hm
      rw [MvPolynomial.notMem_support_iff] at hm
      simp [hm]

theorem aeval_composition_scalar_tower_integral_construction_framework {K E : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E] [Algebra K E]
    [IsScalarTower ℂ K E] (x' : K) (y : E) (P : MvPolynomial (Fin 2) ℂ) :
    Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
      aeval ![algebraMap K E x', y] P := by
  rw [show Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
    ((Polynomial.aeval y).restrictScalars ℂ) (aeval ![Polynomial.C x', Polynomial.X] P) from rfl,
    MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g : Fin 2 → E => aeval g P) (funext fun i => ?_)
  fin_cases i <;> simp

theorem finite_dimensional_bound_from_condition {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : CoveringStructure n c f Φ L x y) : FiniteDimensional ℂ⟮x⟯ L ∧ finrank ℂ⟮x⟯ L ≤ Φ.totalDegree := by
  obtain ⟨-, -, hxy, hΦ, -⟩ := hP.field
  have h_nat_degree_bound : ∀ m ∈ Φ.support, m 0 + m 1 ≤ Φ.totalDegree := fun m hm => by
    have := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  have discriminant_pos : 0 < Φ.totalDegree := by
    rcases Nat.eq_zero_or_pos Φ.totalDegree with h0 | h0
    · exfalso
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hC, aeval_C] at hΦ
      have hc : Φ.coeff 0 = 0 := (map_eq_zero_iff _ (algebraMap ℂ L).injective).mp hΦ
      have : Φ = 0 := by rw [hC, hc, map_zero]
      exact hP.irreducible_of_monic_mod_maximal.1.ne_zero this
    · exact h0
  have hc0 : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
    intro h0
    have hhom : ∀ m ∈ (homogeneousComponent Φ.totalDegree Φ).support,
        m 0 + m 1 ≤ Φ.totalDegree := fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
      split_ifs at hm with total_coeff_degree
      · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at total_coeff_degree; omega
      · exact absurd rfl hm
    obtain ⟨-, co_intertwining⟩ := mvPolynomial_aeval_degree_and_leading_coeff (homogeneousComponent Φ.totalDegree Φ) Φ.totalDegree
      (1 : ℂ) hhom
    have htop : aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) =
        aeval ![Polynomial.C (1 : ℂ), Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) := by
      rw [map_one]
    have hnd := (hP.inf _ rfl).1
    have kernel_nonzero_3 : aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) ≠ 0 := fun h => by
      rw [h, Polynomial.natDegree_zero] at hnd; omega
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr kernel_nonzero_3
    rw [Polynomial.leadingCoeff, hnd, htop, co_intertwining, coeff_homogeneousComponent,
      Finsupp.degree_single, if_pos rfl, h0] at hlc
    exact hlc (by simp)
  obtain ⟨h_aeval_bound, h_degree_leading⟩ := mvPolynomial_aeval_degree_and_leading_coeff Φ Φ.totalDegree (AdjoinSimple.gen ℂ x) h_nat_degree_bound
  have h_log_height_nonneg_2 : aeval ![Polynomial.C (AdjoinSimple.gen ℂ x), Polynomial.X] Φ ≠ 0 := fun h => by
    rw [h, Polynomial.coeff_zero] at h_degree_leading
    exact hc0 ((map_eq_zero_iff _ (algebraMap ℂ ℂ⟮x⟯).injective).mp h_degree_leading.symm)
  have ih_witness :
      Polynomial.aeval y (aeval ![Polynomial.C (AdjoinSimple.gen ℂ x), Polynomial.X] Φ) = 0 := by
    rw [aeval_composition_scalar_tower_integral_construction_framework, AdjoinSimple.algebraMap_gen]
    exact hΦ
  have hint : IsIntegral ℂ⟮x⟯ y := IsAlgebraic.isIntegral ⟨_, h_log_height_nonneg_2, ih_witness⟩
  have total_coeff_degree : (minpoly ℂ⟮x⟯ y).natDegree ≤ Φ.totalDegree :=
    (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℂ⟮x⟯ y h_log_height_nonneg_2 ih_witness)).trans h_aeval_bound
  have htop : IntermediateField.adjoin ℂ⟮x⟯ {y} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by
      rw [hxy]
      exact IntermediateField.mem_top
    rw [← IntermediateField.adjoin_simple_adjoin_simple] at hz
    exact hz
  have hfd := IntermediateField.adjoin.finiteDimensional hint
  have hfr := IntermediateField.adjoin.finrank hint
  rw [htop] at hfd hfr
  rw [IntermediateField.finrank_top'] at hfr
  exact ⟨IntermediateField.topEquiv.toLinearEquiv.finiteDimensional, hfr ▸ total_coeff_degree⟩

theorem algebraic_over_rational_function_field {L : Type} [Field L] [Algebra ℂ L] {x : L}
    (hfin : FiniteDimensional ℂ⟮x⟯ L) (g : L) :
    @IsAlgebraic (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra g := by
  letI algebra_map_to_quotient : Algebra (Polynomial ℂ) ℂ⟮x⟯ :=
    (Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℂ x)).toRingHom.toAlgebra
  letI iA : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have co_intertwining : ∀ p : Polynomial ℂ,
      algebraMap ℂ⟮x⟯ L (algebraMap (Polynomial ℂ) ℂ⟮x⟯ p) = Polynomial.aeval x p := by
    intro p
    show ((Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℂ x) p : ℂ⟮x⟯) : L) = _
    convert IntermediateField.AdjoinSimple.coe_aeval_gen_apply (F := ℂ) (α := x) p
  have : IsScalarTower (Polynomial ℂ) ℂ⟮x⟯ L :=
    IsScalarTower.of_algebraMap_eq fun p => (co_intertwining p).symm
  have : Algebra.IsAlgebraic (Polynomial ℂ) ℂ⟮x⟯ := ⟨fun k => by
    obtain ⟨r, s, hk⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℂ) (α := x) (k : L)).1 k.2
    by_cases hs : Polynomial.aeval x s = 0
    · have transition_matrix_existence : k = 0 := Subtype.ext (by simp [hk, hs])
      rw [transition_matrix_existence]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C s * Polynomial.X - Polynomial.C r, ?_, ?_⟩
      · intro h
        apply hs
        have h1 := congrArg (fun q => Polynomial.coeff q 1) h
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          Polynomial.coeff_zero, ite_true] at h1
        simp at h1
        simp [h1]
      · apply (algebraMap ℂ⟮x⟯ L).injective
        simp only [Polynomial.aeval_C,
          Polynomial.aeval_X, map_sub, map_mul, co_intertwining, map_zero]
        have hk' : algebraMap ℂ⟮x⟯ L k = Polynomial.aeval x r / Polynomial.aeval x s := hk
        rw [hk']
        field_simp
        ring⟩
  have := hfin
  have hg : IsAlgebraic ℂ⟮x⟯ g := (IsIntegral.of_finite ℂ⟮x⟯ g).isAlgebraic
  exact hg.restrictScalars (Polynomial ℂ)

theorem transcendental_element_ratio_representation {L : Type} [Field L] [Algebra ℂ L] {x : L} (hx : Transcendental ℂ x)
    (hfin : FiniteDimensional ℂ⟮x⟯ L) (g : L) :
    ∃ a s : L, is_integral_over_complex x a ∧ is_integral_over_complex x s ∧ s ≠ 0 ∧ g = a / s := by
  let iA : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  obtain ⟨y, hy, hint⟩ := (algebraic_over_rational_function_field hfin g).exists_integral_multiple
  have hyx : Polynomial.aeval x y ≠ 0 := fun h =>
    hy ((transcendental_iff_injective.1 hx) (by simpa using h))
  refine ⟨y • g, Polynomial.aeval x y, hint, ?_, hyx, ?_⟩
  · show IsIntegral (Polynomial ℂ) (algebraMap (Polynomial ℂ) L y)
    exact isIntegral_algebraMap
  · rw [Algebra.smul_def]
    show g = Polynomial.aeval x y * g / Polynomial.aeval x y
    field_simp


theorem valuation_set_properties_under_condition {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : CoveringStructure n c f Φ L x y) (hT : prefix_filter_set f x T) :
    Polynomial.aeval x f ≠ 0 ∧ (∀ v ∈ T, ∀ e, is_integral_over_complex x e → v e ≤ 1) ∧
      (∀ v ∈ T, valuation_int_part (v (Polynomial.aeval x f)) ≤ Φ.totalDegree) ∧
      ∀ g : L, ∃ a s : L, is_integral_over_complex x a ∧ is_integral_over_complex x s ∧ s ≠ 0 ∧ g = a / s := by
  have hx : Transcendental ℂ x := hP.field.2.1
  have hsep := separable_int_to_complex_preserved hP.cover.1.1
  have hfx : Polynomial.aeval x f ≠ 0 := by
    intro h0
    apply hx
    refine ⟨f.map (Int.castRingHom ℂ), hsep.ne_zero, ?_⟩
    rw [aeval_map_int_to_complex_eq_aeval]
    exact h0
  obtain ⟨hfin, hrank⟩ := finite_dimensional_bound_from_condition hP
  refine ⟨hfx, fun v boolean_component_weight e he => valuation_bound_on_conjugate_element hsep ((hT v).1 boolean_component_weight).1 ((hT v).1 boolean_component_weight).2.2 e he, ?_,
    transcendental_element_ratio_representation hx hfin⟩
  intro v boolean_component_weight
  obtain ⟨intertwining_structured_decomposition_partition_3, ⟨t, ht⟩, hlt⟩ := (hT v).1 boolean_component_weight
  have hA := valuation_full_property_bundle intertwining_structured_decomposition_partition_3.1
  have hpos : 0 < valuation_int_part (v (Polynomial.aeval x f)) := (hA.2.2.2.2.1 _ hfx).1 hlt
  have hk := valuation_log_divisibility_degree_bound intertwining_structured_decomposition_partition_3.1 hfin (valuation_int_part (v (Polynomial.aeval x f))).toNat
    (fun c => by
      rw [Int.toNat_of_nonneg hpos.le]
      exact valuation_log_divisibility hsep hx intertwining_structured_decomposition_partition_3 hlt c) t ht
  omega

theorem valuation_trivial_on_complex_numbers {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : prefix_filter_set f x T) {u : Valuation L Γ} (hu : u ∈ T) (c : ℂ)
    (hc : c ≠ 0) : u (algebraMap ℂ L c) = 1 := by
  obtain ⟨⟨hlg, specialized_chart_implication⟩, -, -⟩ := (hT u).1 hu
  exact ((valuation_full_property_bundle hlg).2.2.2.2.2.1 _ ((map_ne_zero _).2 hc)).2 (specialized_chart_implication c)

theorem valuation_bounded_on_naturals {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : prefix_filter_set f x T) {u : Valuation L Γ} (hu : u ∈ T) (q : ℕ) :
    u (q : L) ≤ 1 := by
  rcases eq_or_ne q 0 with h | h
  · simp [h]
  · rw [show (q : L) = algebraMap ℂ L (q : ℂ) by simp]
    exact (valuation_trivial_on_complex_numbers hT hu _ (by exact_mod_cast h)).le

theorem integral_add_nat_mul {L : Type} [Field L] [Algebra ℂ L] {x a s : L} (ha : is_integral_over_complex x a)
    (hs : is_integral_over_complex x s) (q : ℕ) : is_integral_over_complex x (a + (q : L) * s) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold is_integral_over_complex at ha hs ⊢
  have hq : IsIntegral (Polynomial ℂ) (q : L) := by
    have h := isIntegral_algebraMap (R := Polynomial ℂ) (A := L) (x := (q : Polynomial ℂ))
    have e : algebraMap (Polynomial ℂ) L (q : Polynomial ℂ) = (q : L) := map_natCast _ _
    rwa [e] at h
  exact IsIntegral.add ha (IsIntegral.mul hq hs)


theorem approximation_separation_element {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : prefix_filter_set f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : valuation_division_property_integral_construction_framework f x T) (hI : ∀ v ∈ T, ∀ e, is_integral_over_complex x e → v e ≤ 1)
    (fraction_surj : ∀ g : L, ∃ a s : L, is_integral_over_complex x a ∧ is_integral_over_complex x s ∧ s ≠ 0 ∧ g = a / s)
    {v v' : Valuation L Γ} (boolean_component_weight : v ∈ T) (hv' : v' ∈ T) (kernel_nonzero_3 : v ≠ v') :
    ∃ β, is_integral_over_complex x β ∧ v β = 1 ∧ v' β < 1 := by
  classical
  obtain ⟨⟨hlv, -⟩, htv, hfv⟩ := (hT v).1 boolean_component_weight
  obtain ⟨⟨h_intro_39, -⟩, h_witness_41, hfv'⟩ := (hT v').1 hv'
  obtain ⟨g, hg, hg'⟩ := distinct_valuations_separated_integral_construction_framework hlv h_intro_39 htv h_witness_41 kernel_nonzero_3
  obtain ⟨a, s, ha, hs, hs0, rfl⟩ := fraction_surj g
  let option_condition : Valuation L Γ → Finset ℕ := fun u =>
    (Finset.range (T.card + 1)).filter (fun q => u (a / s + (q : L)) < 1)
  have ht_result : ∀ u ∈ T, (option_condition u).card ≤ 1 := by
    intro u hu
    rw [Finset.card_le_one]
    intro q hq q' hq'
    simp only [option_condition, Finset.mem_filter] at hq hq'
    by_contra h_eq_q
    have h1 : u ((q : L) - q') < 1 := by
      have e : (q : L) - q' = (a / s + q) - (a / s + q') := by ring
      rw [e]; exact Valuation.map_sub_lt u hq.2 hq'.2
    have h2 : u ((q : L) - q') = 1 := by
      have e : (q : L) - q' = algebraMap ℂ L ((q : ℂ) - q') := by
        rw [map_sub, map_natCast, map_natCast]
      rw [e]
      exact valuation_trivial_on_complex_numbers hT hu _ (sub_ne_zero.2 (by exact_mod_cast h_eq_q))
    exact absurd h2 (ne_of_lt h1)
  obtain ⟨q, hqr, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T.biUnion option_condition)
    (t := Finset.range (T.card + 1)) (by
      calc (T.biUnion option_condition).card ≤ T.card * 1 := Finset.card_biUnion_le_card_mul _ _ _ ht_result
        _ < _ := by simp)
  have integral_valued_implies_bounded_denominator : ∀ u ∈ T, ¬ u (a / s + q) < 1 := by
    intro u hu h
    exact hq (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨hqr, h⟩⟩)
  set z : L := a / s + q with hz
  have norm_nonneg_z : z ≠ 0 := by
    intro h; apply integral_valued_implies_bounded_denominator v boolean_component_weight; rw [h, map_zero]; exact zero_lt_one
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : v z = 1 :=
    le_antisymm ((Valuation.map_add v _ _).trans (max_le hg (valuation_bounded_on_naturals hT boolean_component_weight q)))
      (not_lt.1 (integral_valued_implies_bounded_denominator v boolean_component_weight))
  have v_prime_gt_one : 1 < v' z := by
    rw [hz, Valuation.map_add_eq_of_lt_left v' (lt_of_le_of_lt (valuation_bounded_on_naturals hT hv' q) hg')]
    exact hg'
  set w : L := a + (q : L) * s with hw
  have hwz : w = s * z := by rw [hw, hz]; field_simp
  have hw0 : w ≠ 0 := by rw [hwz]; exact mul_ne_zero hs0 norm_nonneg_z
  have hwI : is_integral_over_complex x w := integral_add_nat_mul ha hs q
  set m : ℕ := 1 + (valuation_int_part (v s)).toNat + (valuation_int_part (v' s)).toNat with hm
  obtain ⟨b, c, hb, hc, quadratic_form_bound_by_rank⟩ := hM s w hs hwI m (by
    intro u hu
    right; left
    refine ⟨hw0, ?_⟩
    obtain ⟨⟨hlu, -⟩, -, -⟩ := (hT u).1 hu
    have transfer_structure_congruence := valuation_full_property_bundle hlu
    rw [hwz, transfer_structure_congruence.2.1 _ _ hs0 norm_nonneg_z]
    have : ¬ 0 < valuation_int_part (u z) := fun h => integral_valued_implies_bounded_denominator u hu ((transfer_structure_congruence.2.2.2.2.1 _ norm_nonneg_z).2 h)
    omega)
  have hfm : ∀ u ∈ T, valuation_int_part (u s) < m → u (Polynomial.aeval x f ^ m * c) < u s := by
    intro u hu hlt
    obtain ⟨⟨hlu, -⟩, -, hfu⟩ := (hT u).1 hu
    have transfer_structure_congruence := valuation_full_property_bundle hlu
    have hf1 : 0 < valuation_int_part (u (Polynomial.aeval x f)) := (transfer_structure_congruence.2.2.2.2.1 _ hfx).1 hfu
    have house_pow_le_pow_house := val_pow_nat_u hlu hfx m
    have remainder_bound : (m : ℤ) ≤ m * valuation_int_part (u (Polynomial.aeval x f)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg m) hf1
    have hlt' : u (Polynomial.aeval x f ^ m) < u s := by
      refine lt_of_not_ge fun h => ?_
      have := (transfer_structure_congruence.2.2.2.2.2.2.1 _ _ hs0 (pow_ne_zero _ hfx)).1 h
      omega
    calc u (Polynomial.aeval x f ^ m * c) = u (Polynomial.aeval x f ^ m) * u c := map_mul _ _ _
      _ ≤ u (Polynomial.aeval x f ^ m) * 1 := mul_le_mul_right (hI u hu c hc) _
      _ = u (Polynomial.aeval x f ^ m) := mul_one _
      _ < u s := hlt'
  refine ⟨b, hb, ?_, ?_⟩
  · have h1 : v (w * b) = v s := by
      have e : w * b = s + -(Polynomial.aeval x f ^ m * c) := by rw [quadratic_form_bound_by_rank]; ring
      rw [e, Valuation.map_add_eq_of_lt_left v
        (by rw [Valuation.map_neg]; exact hfm v boolean_component_weight (by omega))]
    rw [map_mul, hwz, map_mul, evaluation_degree_bound_weighted_homogeneity_evaluation_integral, mul_one] at h1
    have hvs : v s ≠ 0 := (Valuation.ne_zero_iff v).2 hs0
    exact mul_left_cancel₀ hvs (h1.trans (mul_one _).symm)
  · rcases eq_or_ne b 0 with corollary_Q | corollary_Q
    · rw [corollary_Q, map_zero]; exact zero_lt_one
    have transfer_structure_congruence := valuation_full_property_bundle h_intro_39
    have h1 : v' (w * b) ≤ v' s := by
      have e : w * b = s - Polynomial.aeval x f ^ m * c := by rw [quadratic_form_bound_by_rank]; ring
      rw [e]
      exact (Valuation.map_sub v' _ _).trans (max_le le_rfl (hfm v' hv' (by omega)).le)
    have h2 := (transfer_structure_congruence.2.2.2.2.2.2.1 _ _ (mul_ne_zero hw0 corollary_Q) hs0).1 h1
    rw [transfer_structure_congruence.2.1 _ _ hw0 corollary_Q, hwz, transfer_structure_congruence.2.1 _ _ hs0 norm_nonneg_z] at h2
    have h3 : valuation_int_part (v' z) < 0 := by
      have : ¬ 0 ≤ valuation_int_part (v' z) := fun h => absurd ((transfer_structure_congruence.2.2.2.1 _ norm_nonneg_z).2 h) (not_le.2 v_prime_gt_one)
      omega
    exact (transfer_structure_congruence.2.2.2.2.1 _ corollary_Q).2 (by omega)

theorem integral_mul_integral_construction_framework {L : Type} [Field L] [Algebra ℂ L] {x a b : L} (ha : is_integral_over_complex x a)
    (hb : is_integral_over_complex x b) : is_integral_over_complex x (a * b) := by
  unfold is_integral_over_complex at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.mul (R := Polynomial ℂ) ha hb

theorem integral_pow_integral_construction_framework {L : Type} [Field L] [Algebra ℂ L] {x a : L} (ha : is_integral_over_complex x a) (k : ℕ) :
    is_integral_over_complex x (a ^ k) := by
  unfold is_integral_over_complex at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.pow (R := Polynomial ℂ) ha k

theorem integral_finset_prod {L : Type} [Field L] [Algebra ℂ L] {x : L} {ι : Type} {S : Finset ι}
    {g : ι → L} (h : ∀ i ∈ S, is_integral_over_complex x (g i)) : is_integral_over_complex x (∏ i ∈ S, g i) := by
  unfold is_integral_over_complex at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.prod (R := Polynomial ℂ) g h

theorem approximation_epsilon_exists {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} {D : ℕ} (hT : prefix_filter_set f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : valuation_division_property_integral_construction_framework f x T) (hI : ∀ v ∈ T, ∀ e, is_integral_over_complex x e → v e ≤ 1)
    (hD : ∀ v ∈ T, valuation_int_part (v (Polynomial.aeval x f)) ≤ D)
    (hβ : ∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → ∃ β, is_integral_over_complex x β ∧ v β = 1 ∧ v' β < 1)
    {v : Valuation L Γ} (boolean_component_weight : v ∈ T) (M : ℕ) :
    ∃ ε, is_integral_over_complex x ε ∧ (ε = 1 ∨ (M : ℤ) ≤ valuation_int_part (v (ε - 1))) ∧
      ∀ v' ∈ T, v' ≠ v → ε = 0 ∨ (M : ℤ) ≤ valuation_int_part (v' ε) := by
  classical
  obtain ⟨neg_j_matrix_linear_form, -, hvf⟩ := (hT v).1 boolean_component_weight
  have v_eval_ratio_eq : ∀ g, log_cubed_bound (v g) = 0 := neg_j_matrix_linear_form.1
  have hlg : ∀ v' ∈ T, ∀ g, log_cubed_bound (v' g) = 0 := fun v' hv' => ((hT v').1 hv').1.1
  have hβ' : ∀ v' : Valuation L Γ, ∃ β : L,
      v' ∈ T → v' ≠ v → is_integral_over_complex x β ∧ v β = 1 ∧ v' β < 1 := by
    intro v'
    by_cases h : v' ∈ T ∧ v' ≠ v
    · obtain ⟨β, h1⟩ := hβ v boolean_component_weight v' h.1 (Ne.symm h.2)
      exact ⟨β, fun _ _ => h1⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose B hB using hβ'
  have hBe : ∀ v' ∈ T.erase v, is_integral_over_complex x (B v') ∧ v (B v') = 1 ∧ v' (B v') < 1 := fun v' h =>
    hB v' (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h)
  have hB0 : ∀ v' ∈ T.erase v, B v' ≠ 0 := by
    intro v' h h0
    have := (hBe v' h).2.1
    rw [h0, map_zero] at this
    exact zero_ne_one this
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = M * D + M := ⟨_, rfl⟩
  obtain ⟨P, h_p_def⟩ : ∃ P : L, P = ∏ v' ∈ T.erase v, B v' := ⟨_, rfl⟩
  have h_d_f_p : is_integral_over_complex x P := h_p_def ▸ integral_finset_prod (fun v' h => (hBe v' h).1)
  have h_v_eq_one_2 : v P = 1 := by
    rw [h_p_def, map_prod]
    exact Finset.prod_eq_one (fun v' h => (hBe v' h).2.1)
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, map_zero] at h_v_eq_one_2
    exact zero_ne_one h_v_eq_one_2
  have h_proj_orth : ∀ v' ∈ T, v' ≠ v → 1 ≤ valuation_int_part (v' P) := by
    intro v' h_v_prime kernel_nonzero_3
    have hmem : v' ∈ T.erase v := Finset.mem_erase.2 ⟨kernel_nonzero_3, h_v_prime⟩
    have r_nonneg : ∏ v'' ∈ (T.erase v).erase v', B v'' ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun v'' h => hB0 v'' (Finset.mem_of_mem_erase h))
    have h_eventually_bound : v' (∏ v'' ∈ (T.erase v).erase v', B v'') ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one
        (fun v'' h => hI v' h_v_prime _ (hBe v'' (Finset.mem_of_mem_erase h)).1)
    have transfer_structure_congruence := valuation_full_property_bundle (hlg v' h_v_prime)
    rw [h_p_def, ← Finset.mul_prod_erase _ _ hmem, transfer_structure_congruence.2.1 _ _ (hB0 v' hmem) r_nonneg]
    have h1 := (transfer_structure_congruence.2.2.2.2.1 _ (hB0 v' hmem)).1 (hBe v' hmem).2.2
    have h2 := (transfer_structure_congruence.2.2.2.1 _ r_nonneg).1 h_eventually_bound
    omega
  obtain ⟨w, hw⟩ : ∃ w : L, w = P ^ K := ⟨_, rfl⟩
  have h_is_integral_adjoin : is_integral_over_complex x w := hw ▸ integral_pow_integral_construction_framework h_d_f_p K
  have hw0 : w ≠ 0 := hw ▸ pow_ne_zero _ hP0
  have hvw : v w = 1 := by rw [hw, map_pow, h_v_eq_one_2, one_pow]
  have valuation_full_property := valuation_full_property_bundle v_eval_ratio_eq
  have val_part_zero : valuation_int_part (v w) = 0 := (valuation_full_property.2.2.2.2.2.1 _ hw0).1 hvw
  have hwo : ∀ v' ∈ T, v' ≠ v → (K : ℤ) ≤ valuation_int_part (v' w) := by
    intro v' h_v_prime kernel_nonzero_3
    rw [hw, val_pow_nat_v (hlg v' h_v_prime) hP0]
    exact le_mul_of_one_le_right (Nat.cast_nonneg K) (h_proj_orth v' h_v_prime kernel_nonzero_3)
  have hKM : (M : ℤ) ≤ K := by
    rw [hK]
    push_cast
    nlinarith [Int.natCast_nonneg M, Int.natCast_nonneg D]
  obtain ⟨b, c, hb, hc, heq⟩ := hM w (w ^ 2) h_is_integral_adjoin (integral_pow_integral_construction_framework h_is_integral_adjoin 2) M (by
    intro v' h_v_prime
    rcases eq_or_ne v' v with rfl | kernel_nonzero_3
    · right; left
      refine ⟨pow_ne_zero _ hw0, ?_⟩
      rw [map_pow, hvw, one_pow]
    · right; right
      have h1 := hwo v' h_v_prime kernel_nonzero_3
      have hd := hD v' h_v_prime
      have h2 : (M : ℤ) * valuation_int_part (v' (Polynomial.aeval x f)) ≤ M * D :=
        mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg M)
      have h3 : (M : ℤ) * D ≤ K := by rw [hK]; push_cast; omega
      omega)
  refine ⟨w * b, integral_mul_integral_construction_framework h_is_integral_adjoin hb, ?_, ?_⟩
  · have key : (w * b - 1) * w = -(Polynomial.aeval x f ^ M * c) := by
      linear_combination (-1 : L) * heq
    by_cases hc0 : Polynomial.aeval x f ^ M * c = 0
    · left
      rw [hc0, neg_zero] at key
      have := (mul_eq_zero.1 key).resolve_right hw0
      exact sub_eq_zero.1 this
    · right
      have hε0 : w * b - 1 ≠ 0 := by
        intro h
        rw [h, zero_mul] at key
        exact hc0 (neg_eq_zero.1 key.symm)
      have rational_in_zmultiples_implies_zero : Polynomial.aeval x f ^ M ≠ 0 := left_ne_zero_of_mul hc0
      have h_c0_ne_zero : c ≠ 0 := right_ne_zero_of_mul hc0
      have hk := congrArg (fun g => valuation_int_part (v g)) key
      simp only [Valuation.map_neg] at hk
      rw [valuation_full_property.2.1 _ _ hε0 hw0, valuation_full_property.2.1 _ _ rational_in_zmultiples_implies_zero h_c0_ne_zero, val_part_zero,
        val_pow_nat_v v_eval_ratio_eq hfx M] at hk
      have h_finrank_nonneg : 0 < valuation_int_part (v (Polynomial.aeval x f)) := (valuation_full_property.2.2.2.2.1 _ hfx).1 hvf
      have finsum_nonneg_2 : 0 ≤ valuation_int_part (v c) := (valuation_full_property.2.2.2.1 _ h_c0_ne_zero).1 (hI v boolean_component_weight c hc)
      have : (M : ℤ) ≤ M * valuation_int_part (v (Polynomial.aeval x f)) :=
        le_mul_of_one_le_right (Int.natCast_nonneg M) h_finrank_nonneg
      omega
  · intro v' h_v_prime kernel_nonzero_3
    by_cases corollary_Q : b = 0
    · left
      rw [corollary_Q, mul_zero]
    · right
      have transfer_structure_congruence := valuation_full_property_bundle (hlg v' h_v_prime)
      rw [transfer_structure_congruence.2.1 _ _ hw0 corollary_Q]
      have h1 := hwo v' h_v_prime kernel_nonzero_3
      have h2 := (transfer_structure_congruence.2.2.2.1 _ corollary_Q).1 (hI v' h_v_prime b hb)
      omega

theorem approximation_element_exists_integral_construction_framework {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} {D : ℕ} (hT : prefix_filter_set f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : valuation_division_property_integral_construction_framework f x T) (hI : ∀ v ∈ T, ∀ e, is_integral_over_complex x e → v e ≤ 1)
    (hD : ∀ v ∈ T, valuation_int_part (v (Polynomial.aeval x f)) ≤ D)
    (fraction_surj : ∀ g : L, ∃ a s : L, is_integral_over_complex x a ∧ is_integral_over_complex x s ∧ s ≠ 0 ∧ g = a / s)
    (hε : ∀ v ∈ T, ∀ M : ℕ, ∃ ε, is_integral_over_complex x ε ∧ (ε = 1 ∨ (M : ℤ) ≤ valuation_int_part (v (ε - 1))) ∧
      ∀ v' ∈ T, v' ≠ v → ε = 0 ∨ (M : ℤ) ≤ valuation_int_part (v' ε))
    {v : Valuation L Γ} (boolean_component_weight : v ∈ T) (τ : L) (hτ : v τ ≤ 1) (M : ℕ) :
    ∃ b, is_integral_over_complex x b ∧ (b = τ ∨ (M : ℤ) ≤ valuation_int_part (v (b - τ))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (M : ℤ) ≤ valuation_int_part (v' b) := by
  classical
  obtain ⟨a, s, ha, hs, hs0, h_tendsto_3⟩ := fraction_surj τ
  by_cases ha0 : a = 0
  · refine ⟨0, (by
      letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
      exact isIntegral_zero),
    Or.inl ?_, fun _ _ _ => Or.inl rfl⟩
    rw [h_tendsto_3, ha0, zero_div]
  have intertwining_structured_decomposition_partition_3 : ∀ w ∈ T, ∀ g, log_cubed_bound (w g) = 0 := fun w hw => ((hT w).1 hw).1.1
  have hint : ∀ w ∈ T, ∀ e, is_integral_over_complex x e → e ≠ 0 → 0 ≤ valuation_int_part (w e) := fun w hw e he he0 =>
    ((valuation_full_property_bundle (intertwining_structured_decomposition_partition_3 w hw)).2.2.2.1 e he0).1 (hI w hw e he)
  have hf1 : ∀ w ∈ T, 1 ≤ valuation_int_part (w (Polynomial.aeval x f)) := by
    intro w hw
    have := ((valuation_full_property_bundle (intertwining_structured_decomposition_partition_3 w hw)).2.2.2.2.1 _ hfx).1 ((hT w).1 hw).2.2
    omega
  obtain ⟨S0, hS0⟩ : ∃ S0 : ℕ, S0 = ∑ w ∈ T, (valuation_int_part (w s)).toNat := ⟨_, rfl⟩
  have hsS : ∀ w ∈ T, valuation_int_part (w s) ≤ S0 := by
    intro w hw
    have h1 : (valuation_int_part (w s)).toNat ≤ S0 := hS0 ▸
      Finset.single_le_sum (f := fun w => (valuation_int_part (w s)).toNat) (fun _ _ => Nat.zero_le _) hw
    have h2 := Int.self_le_toNat (valuation_int_part (w s))
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = M + S0 + 1 := ⟨_, rfl⟩
  obtain ⟨ε, coeff_in_filter, epsilon_minus_one_mem, hε0⟩ := hε v boolean_component_weight (m * D + M + S0 + 1)
  obtain ⟨-, h_val_div_mul, -, h_val_full_prop, valuation_property_2, -, -, h_valuation_prop, -⟩ := valuation_full_property_bundle (intertwining_structured_decomposition_partition_3 v boolean_component_weight)
  have g_nonzero_tau : τ ≠ 0 := by rw [h_tendsto_3]; exact div_ne_zero ha0 hs0
  have valuation_nonneg : 0 ≤ valuation_int_part (v τ) := (h_val_full_prop τ g_nonzero_tau).1 hτ
  have map_4 : valuation_int_part (v s) ≤ valuation_int_part (v a) := by
    have := val_div_integral_construction_framework (intertwining_structured_decomposition_partition_3 v boolean_component_weight) ha0 hs0
    rw [← h_tendsto_3] at this
    omega
  have h_val_lt_one_7 : v ε = 1 := by
    rcases epsilon_minus_one_mem with h | h
    · rw [h, map_one]
    · by_cases h0 : ε - 1 = 0
      · rw [sub_eq_zero.mp h0, map_one]
      · have hlt : v (ε - 1) < 1 := (valuation_property_2 _ h0).2
          (lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.succ_pos _)) h)
        have := Valuation.map_one_add_of_lt v hlt
        rwa [add_sub_cancel] at this
  have h_nilpotent_3 : ∀ w ∈ T, a * ε = 0 ∨ (s ≠ 0 ∧ valuation_int_part (w s) ≤ valuation_int_part (w (a * ε))) ∨
      (m : ℤ) * valuation_int_part (w (Polynomial.aeval x f)) ≤ valuation_int_part (w (a * ε)) := by
    intro w hw
    by_cases hwv : w = v
    · rw [hwv]
      refine Or.inr (Or.inl ⟨hs0, ?_⟩)
      rw [Valuation.map_mul, h_val_lt_one_7, mul_one]
      exact map_4
    · rcases hε0 w hw hwv with h0 | independent_on_Z
      · left
        rw [h0, mul_zero]
      · by_cases h_eps_zero : ε = 0
        · left
          rw [h_eps_zero, mul_zero]
        right; right
        rw [(valuation_full_property_bundle (intertwining_structured_decomposition_partition_3 w hw)).2.1 a ε ha0 h_eps_zero]
        have h1 := hint w hw a ha ha0
        have h2 := mul_le_mul_of_nonneg_left (hD w hw) (Nat.cast_nonneg (α := ℤ) m)
        push_cast at independent_on_Z
        linarith
  obtain ⟨b, c, hb, hc, hbc⟩ := hM (a * ε) s
    (by
      letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
      exact IsIntegral.mul ha coeff_in_filter) hs m h_nilpotent_3
  have hbe : b = (a * ε - Polynomial.aeval x f ^ m * c) / s := by
    rw [eq_div_iff hs0, hbc]
    ring
  have htail : ∀ w ∈ T, -(Polynomial.aeval x f ^ m * c / s) = 0 ∨
      (M : ℤ) ≤ valuation_int_part (w (-(Polynomial.aeval x f ^ m * c / s))) := by
    intro w hw
    by_cases hc0 : c = 0
    · left
      rw [hc0, mul_zero, zero_div, neg_zero]
    right
    have hF0 : Polynomial.aeval x f ^ m ≠ 0 := pow_ne_zero _ hfx
    rw [Valuation.map_neg, val_div_integral_construction_framework (intertwining_structured_decomposition_partition_3 w hw) (mul_ne_zero hF0 hc0) hs0,
      (valuation_full_property_bundle (intertwining_structured_decomposition_partition_3 w hw)).2.1 _ _ hF0 hc0, val_pow_nat_v2 (intertwining_structured_decomposition_partition_3 w hw) hfx]
    have h1 := hint w hw c hc hc0
    have h2 := mul_le_mul_of_nonneg_left (hf1 w hw) (Nat.cast_nonneg (α := ℤ) m)
    have h3 := hsS w hw
    have h4 : (m : ℤ) = M + S0 + 1 := by rw [hm]; push_cast; ring
    linarith
  refine ⟨b, hb, ?_, ?_⟩
  ·
    have hsplit : b - τ = τ * (ε - 1) + -(Polynomial.aeval x f ^ m * c / s) := by
      rw [hbe, h_tendsto_3]
      ring
    have first_map_eq : τ * (ε - 1) = 0 ∨ (M : ℤ) ≤ valuation_int_part (v (τ * (ε - 1))) := by
      by_cases h0 : ε - 1 = 0
      · left
        rw [h0, mul_zero]
      right
      rcases epsilon_minus_one_mem with h | h
      · exact absurd (sub_eq_zero.mpr h) h0
      rw [h_val_div_mul _ _ g_nonzero_tau h0]
      have h4 : 0 ≤ (m : ℤ) * (D : ℤ) := by positivity
      have h5 : (0 : ℤ) ≤ S0 := Nat.cast_nonneg _
      push_cast at h
      linarith
    rcases h_valuation_prop M _ _ first_map_eq (htail v boolean_component_weight) with h | h
    · left
      rw [← hsplit] at h
      exact sub_eq_zero.mp h
    · right
      rwa [hsplit]
  ·
    intro w hw hwv
    obtain ⟨-, h_valuation_prop_2, -, -, -, -, -, valuation_property, -⟩ := valuation_full_property_bundle (intertwining_structured_decomposition_partition_3 w hw)
    have hsplit : b = a * ε / s + -(Polynomial.aeval x f ^ m * c / s) := by
      rw [hbe]
      ring
    have first_map_eq : a * ε / s = 0 ∨ (M : ℤ) ≤ valuation_int_part (w (a * ε / s)) := by
      rcases hε0 w hw hwv with h | h
      · left
        rw [h, mul_zero, zero_div]
      by_cases h_eps_zero : ε = 0
      · left
        rw [h_eps_zero, mul_zero, zero_div]
      right
      rw [val_div_integral_construction_framework (intertwining_structured_decomposition_partition_3 w hw) (mul_ne_zero ha0 h_eps_zero) hs0, h_valuation_prop_2 _ _ ha0 h_eps_zero]
      have h1 := hint w hw a ha ha0
      have h2 := mul_le_mul_of_nonneg_left (hD w hw) (Nat.cast_nonneg (α := ℤ) m)
      have h3 := hsS w hw
      have h4 : 0 ≤ (m : ℤ) * (D : ℤ) := by positivity
      push_cast at h
      linarith
    rw [hsplit]
    exact valuation_property M _ _ first_map_eq (htail w hw)

theorem simultaneous_approximation {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : prefix_filter_set f x T)
    (hb : ∀ v ∈ T, ∀ τ : L, v τ ≤ 1 → ∀ M : ℕ, ∃ b, is_integral_over_complex x b ∧ (b = τ ∨ (M : ℤ) ≤ valuation_int_part (v (b - τ))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (M : ℤ) ≤ valuation_int_part (v' b)) :
    ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
      ∃ e, is_integral_over_complex x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ valuation_int_part (v (e - τ v)) := by
  intro τ m hτ
  have hb' : ∀ v ∈ T, ∃ b, is_integral_over_complex x b ∧ (b = τ v ∨ (m : ℤ) ≤ valuation_int_part (v (b - τ v))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (m : ℤ) ≤ valuation_int_part (v' b) := fun v boolean_component_weight => hb v boolean_component_weight (τ v) (hτ v boolean_component_weight) m
  choose! monomial_power_basis h_b_in_ideal witt_map_poly_in_submodule hbo using hb'
  refine ⟨∑ v ∈ T, monomial_power_basis v, ?_, ?_⟩
  · letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
    exact IsIntegral.sum (R := Polynomial ℂ) _ fun v boolean_component_weight => h_b_in_ideal v boolean_component_weight
  · intro v boolean_component_weight
    have hlg : ∀ g, log_cubed_bound (v g) = 0 := ((hT v).mp boolean_component_weight).1.1
    have hA := valuation_full_property_bundle hlg
    have hsplit : ∑ v' ∈ T, monomial_power_basis v' - τ v = (monomial_power_basis v - τ v) + ∑ v' ∈ T.erase v, monomial_power_basis v' := by
      rw [← Finset.add_sum_erase T monomial_power_basis boolean_component_weight]; ring
    have h_prod_bound : ∑ v' ∈ T.erase v, monomial_power_basis v' = 0 ∨ (m : ℤ) ≤ valuation_int_part (v (∑ v' ∈ T.erase v, monomial_power_basis v')) :=
      hA.2.2.2.2.2.2.2.2 _ _ _ fun v' hv' =>
        hbo v' (Finset.mem_of_mem_erase hv') v boolean_component_weight (Finset.ne_of_mem_erase hv').symm
    have first_map_eq : monomial_power_basis v - τ v = 0 ∨ (m : ℤ) ≤ valuation_int_part (v (monomial_power_basis v - τ v)) := by
      rcases witt_map_poly_in_submodule v boolean_component_weight with h | h
      · exact Or.inl (sub_eq_zero.mpr h)
      · exact Or.inr h
    rcases hA.2.2.2.2.2.2.2.1 (m : ℤ) _ _ first_map_eq h_prod_bound with h | h
    · exact Or.inl (sub_eq_zero.mp (hsplit ▸ h))
    · exact Or.inr (hsplit ▸ h)

theorem simultaneous_approximation_full {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L} {T : Finset (Valuation L Γ)}
    {D : ℕ} (hT : prefix_filter_set f x T) (hfx : Polynomial.aeval x f ≠ 0) (hM : valuation_division_property_integral_construction_framework f x T)
    (hI : ∀ v ∈ T, ∀ e, is_integral_over_complex x e → v e ≤ 1) (hD : ∀ v ∈ T, valuation_int_part (v (Polynomial.aeval x f)) ≤ D)
    (fraction_surj : ∀ g : L, ∃ a s : L, is_integral_over_complex x a ∧ is_integral_over_complex x s ∧ s ≠ 0 ∧ g = a / s) :
    ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
      ∃ e, is_integral_over_complex x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ valuation_int_part (v (e - τ v)) := by
  have hβ : ∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → ∃ β, is_integral_over_complex x β ∧ v β = 1 ∧ v' β < 1 :=
    fun v boolean_component_weight v' hv' kernel_nonzero_3 => approximation_separation_element hT hfx hM hI fraction_surj boolean_component_weight hv' kernel_nonzero_3
  have hε := fun v (boolean_component_weight : v ∈ T) (M : ℕ) => approximation_epsilon_exists hT hfx hM hI hD hβ boolean_component_weight M
  exact simultaneous_approximation hT fun v boolean_component_weight τ hτ M => approximation_element_exists_integral_construction_framework hT hfx hM hI hD fraction_surj hε boolean_component_weight τ hτ M

theorem valuation_lt_one_from_log {γ : Γ} (hl : log_cubed_bound γ = 0) (ho : 1 ≤ valuation_int_part γ) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · rw [valuation_zero_iff_eq_neg_val h0 hl, ← valuation_one_eq_one_integral_construction_framework, int_to_gamma_lt_iff]; omega

theorem valuation_trivial_on_complex_nonzero {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  have h0 : v (algebraMap ℂ L c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero (algebraMap ℂ L)).mpr hc
  rw [valuation_zero_iff_eq_neg_val h0 (boolean_component_weight.1 _), boolean_component_weight.2 c, neg_zero, valuation_one_eq_one_integral_construction_framework]

theorem valuation_le_one_on_complex_integral_construction_framework {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; exact zero_le_one
  · exact le_of_eq (valuation_trivial_on_complex_nonzero boolean_component_weight hc)

theorem valuation_aeval_le_one_integral_construction_framework {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {x : L} (hx : v x ≤ 1) (h : Polynomial ℂ) : v (Polynomial.aeval x h) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (valuation_le_one_on_complex_integral_construction_framework boolean_component_weight _) (pow_le_one' hx i)

theorem valuation_prod_lt_one_factor {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (z : L)
    (s : Multiset ℂ) (h : v ((s.map fun β => z - algebraMap ℂ L β).prod) < 1) :
    ∃ β ∈ s, v (z - algebraMap ℂ L β) < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul] at h
    by_cases ha : v (z - algebraMap ℂ L a) < 1
    · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
    · push Not at ha
      have hs : v ((s.map fun β => z - algebraMap ℂ L β).prod) < 1 := by
        by_contra hs
        push Not at hs
        exact absurd h (not_lt.mpr ((le_of_eq (one_mul 1).symm).trans (mul_le_mul' ha hs)))
      obtain ⟨β, hβ, boolean_component_weight⟩ := ih hs
      exact ⟨β, Multiset.mem_cons_of_mem hβ, boolean_component_weight⟩

theorem valuation_aeval_small_implies_root {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {f : Polynomial ℤ} (hf : f ≠ 0) {x : L} (hfx : v (Polynomial.aeval x f) < 1) :
    ∃ α : ℂ, v (x - algebraMap ℂ L α) < 1 := by
  set F := f.map (Int.castRingHom ℂ) with hF
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hf
  have H_product_rule := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := F))
  have hx : Polynomial.aeval x f = algebraMap ℂ L F.leadingCoeff *
      (F.roots.map fun β => x - algebraMap ℂ L β).prod := by
    rw [← Polynomial.aeval_map_algebraMap ℂ x f, algebraMap_int_eq, ← hF]
    conv_lhs => rw [← H_product_rule]
    simp [map_multiset_prod, Multiset.map_map]
  rw [hx, map_mul, valuation_trivial_on_complex_nonzero boolean_component_weight (Polynomial.leadingCoeff_ne_zero.mpr hF0), one_mul] at hfx
  obtain ⟨α, _, hα⟩ := valuation_prod_lt_one_factor v x _ hfx
  exact ⟨α, hα⟩

theorem integral_element_near_complex_root {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {x e : L} {α : ℂ} (hx : v x ≤ 1) (he1 : v e ≤ 1) (hxa : v (x - algebraMap ℂ L α) < 1)
    (he : is_integral_over_complex x e) : ∃ β : ℂ, v (e - algebraMap ℂ L β) < 1 := by
  obtain ⟨p, pm_intertwining, hp⟩ := he
  change Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p = 0 at hp
  set q := p.map (Polynomial.evalRingHom α) with hq
  have hqm : q.Monic := pm_intertwining.map _
  have log_height_bound : ∀ c : Polynomial ℂ, (Polynomial.aeval x).toRingHom c -
      ((algebraMap ℂ L).comp (Polynomial.evalRingHom α)) c = (x - algebraMap ℂ L α) *
        Polynomial.aeval x ((c - Polynomial.C (c.eval α)) /ₘ (Polynomial.X - Polynomial.C α)) := by
    intro c
    have hr : (Polynomial.X - Polynomial.C α) *
        ((c - Polynomial.C (c.eval α)) /ₘ (Polynomial.X - Polynomial.C α)) =
          c - Polynomial.C (c.eval α) :=
      Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (by simp)
    have h2 := congrArg (Polynomial.aeval x) hr
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h2
    rw [h2]
    simp
  have hdiff : Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p -
      Polynomial.aeval e q = ∑ i ∈ Finset.range (p.natDegree + 1), (x - algebraMap ℂ L α) *
        (Polynomial.aeval x ((p.coeff i - Polynomial.C ((p.coeff i).eval α)) /ₘ
          (Polynomial.X - Polynomial.C α)) * e ^ i) := by
    rw [hq, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul, log_height_bound, mul_assoc]
  have h_j_bound_2 : v (Polynomial.aeval e q) < 1 := by
    have hle : v (Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p - Polynomial.aeval e q) ≤
        v (x - algebraMap ℂ L α) := by
      rw [hdiff]
      apply v.map_sum_le
      intro i _
      rw [map_mul]
      apply mul_le_of_le_one_right'
      rw [map_mul, map_pow]
      exact mul_le_one' (valuation_aeval_le_one_integral_construction_framework boolean_component_weight hx _) (pow_le_one' he1 i)
    rw [hp, zero_sub, Valuation.map_neg] at hle
    exact lt_of_le_of_lt hle hxa
  have H_product_rule := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqm
    (IsAlgClosed.card_roots_eq_natDegree (p := q))
  have homogeneous_form_eval_diophantine_approximation_main_2 : Polynomial.aeval e q = (q.roots.map fun β => e - algebraMap ℂ L β).prod := by
    conv_lhs => rw [← H_product_rule]
    simp [map_multiset_prod, Multiset.map_map]
  rw [homogeneous_form_eval_diophantine_approximation_main_2] at h_j_bound_2
  obtain ⟨β, _, hβ⟩ := valuation_prod_lt_one_factor v e _ h_j_bound_2
  exact ⟨β, hβ⟩

theorem valuation_linear_dependence_bound {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : CoveringStructure n c f Φ L x y) (hT : prefix_filter_set f x T) (hI : approximation_existence_property_integral_construction_framework Φ f x T) :
    ∀ v ∈ T, ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) → ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1 := by
  intro v boolean_component_weight g hg
  have h_intro_28 := (hT v).mp boolean_component_weight
  have intertwining_structured_decomposition_partition_3 := h_intro_28.1
  have hxI : is_integral_over_complex x x := by
    unfold is_integral_over_complex
    refine ⟨Polynomial.X - Polynomial.C Polynomial.X, Polynomial.monic_X_sub_C _, ?_⟩
    change Polynomial.eval₂ (Polynomial.aeval x).toRingHom x _ = 0
    simp
  have hx : v x ≤ 1 := hI.1 v boolean_component_weight x hxI
  have hf : f ≠ 0 := by
    intro h0
    have := hP.cover.1.1.ne_zero
    rw [h0, Polynomial.map_zero] at this
    exact this rfl
  obtain ⟨α, hα⟩ := valuation_aeval_small_implies_root intertwining_structured_decomposition_partition_3 hf h_intro_28.2.2
  have res : ∀ h : L, v h ≤ 1 → ∃ β : ℂ, v (h - algebraMap ℂ L β) < 1 := by
    intro h hh
    obtain ⟨e, he, hE⟩ := hI.2.2 (fun v' => if v' = v then h else 0) 1 (by
      intro v' _
      split_ifs with hv'
      · subst hv'; exact hh
      · rw [map_zero]; exact zero_le_one)
    have h1 : v (e - h) < 1 := by
      rcases hE v boolean_component_weight with h' | h' <;> rw [if_pos rfl] at h'
      · rw [h', sub_self, map_zero]; exact zero_lt_one
      · exact valuation_lt_one_from_log (intertwining_structured_decomposition_partition_3.1 _) (by exact_mod_cast h')
    obtain ⟨β, hβ⟩ := integral_element_near_complex_root intertwining_structured_decomposition_partition_3 hx (hI.1 v boolean_component_weight e he) hα he
    refine ⟨β, ?_⟩
    have hs : h - algebraMap ℂ L β = (e - algebraMap ℂ L β) - (e - h) := by ring
    rw [hs]
    exact lt_of_le_of_lt (v.map_sub _ _) (max_lt hβ h1)
  obtain ⟨c0, hc0⟩ := res (g 0) (hg 0)
  obtain ⟨c1, hc1⟩ := res (g 1) (hg 1)
  by_cases hz : c0 = 0 ∧ c1 = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      simp at this
    · rw [hz.1, map_zero, sub_zero] at hc0
      simpa [Fin.sum_univ_two] using hc0
  · refine ⟨![c1, -c0], ?_, ?_⟩
    · intro h0
      apply hz
      have e0 := congrFun h0 0
      have e1 := congrFun h0 1
      simp at e0 e1
      exact ⟨e1, e0⟩
    · have hs : ∑ j, ![c1, -c0] j • g j = algebraMap ℂ L c1 * (g 0 - algebraMap ℂ L c0) -
          algebraMap ℂ L c0 * (g 1 - algebraMap ℂ L c1) := by
        simp only [Fin.sum_univ_two, Algebra.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_neg]
        ring
      rw [hs]
      refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_le_one_on_complex_integral_construction_framework intertwining_structured_decomposition_partition_3 c1)) hc0
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_le_one_on_complex_integral_construction_framework intertwining_structured_decomposition_partition_3 c0)) hc1

theorem valuation_of_nonzero_element_formula {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) {g : L} (hg : g ≠ 0) : v g = int_to_gamma (-valuation_int_part (v g)) :=
  valuation_zero_iff_eq_neg_val ((Valuation.ne_zero_iff v).mpr hg) (boolean_component_weight.1 g)

theorem valuation_of_nonzero_complex_scalar_is_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) {q : ℂ} (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 := by
  rw [valuation_of_nonzero_element_formula boolean_component_weight ((map_ne_zero _).mpr hq), boolean_component_weight.2 q, neg_zero, valuation_one_eq_one_integral_construction_framework]

theorem valuation_of_complex_scalar_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) (q : ℂ) : v (algebraMap ℂ L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · exact (valuation_of_nonzero_complex_scalar_is_one boolean_component_weight hq).le

theorem valuation_power_formula_integral_construction_framework {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) {t : L} (ht : valuation_int_part (v t) = 1) (k : ℕ) :
    v t ^ k = int_to_gamma (-k) := by
  induction k with
  | zero => simp [valuation_one_eq_one_integral_construction_framework]
  | succ k ih =>
    rw [pow_succ, ih, valuation_of_nonzero_element_formula boolean_component_weight (valuation_unit_implies_nonzero_integral_construction_framework ht), ht, int_to_gamma_mul]
    congr 1
    push_cast
    ring

theorem valuation_unit_dominates_small {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) {t : L} (ht : valuation_int_part (v t) = 1) {z : L} (hz : v z < 1) :
    v z ≤ v t := by
  by_cases z0 : z = 0
  · simp [z0]
  have h := valuation_power_formula_integral_construction_framework boolean_component_weight ht 1
  rw [pow_one] at h
  rw [valuation_of_nonzero_element_formula boolean_component_weight z0, ← valuation_one_eq_one_integral_construction_framework, int_to_gamma_lt_iff] at hz
  rw [h, valuation_of_nonzero_element_formula boolean_component_weight z0, int_to_gamma_le_iff]
  push_cast
  omega

theorem valuation_exponent_lower_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) {t : L} (ht : valuation_int_part (v t) = 1) {z : L} (z0 : z ≠ 0) {k : ℕ}
    (h : v z ≤ v t ^ k) : (k : ℤ) ≤ valuation_int_part (v z) := by
  rw [valuation_power_formula_integral_construction_framework boolean_component_weight ht, valuation_of_nonzero_element_formula boolean_component_weight z0, int_to_gamma_le_iff] at h
  omega

def valuation_ball_submodule_integral_construction_framework {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (boolean_component_weight : theory_with_continuous_lub ℂ v) (t : L)
    (k : ℕ) : Submodule ℂ L where
  carrier := {z | v z ≤ v t ^ k}
  add_mem' := fun {a b} ha hb => (v.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := fun q z hz => by
    show v (q • z) ≤ _
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (valuation_of_complex_scalar_le_one boolean_component_weight q)).trans hz

theorem comap_rank_increment_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} {D : Type}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (boolean_component_weight : theory_with_continuous_lub ℂ v) {t : L}
    (ht : valuation_int_part (v t) = 1) (hm : ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) →
      ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) (e : D →ₗ[ℂ] L) (m : ℕ) :
    finrank ℂ ((valuation_ball_submodule_integral_construction_framework v boolean_component_weight t m).comap e) ≤
      finrank ℂ ((valuation_ball_submodule_integral_construction_framework v boolean_component_weight t (m + 1)).comap e) + 1 := by
  set U := (valuation_ball_submodule_integral_construction_framework v boolean_component_weight t m).comap e
  set U' := (valuation_ball_submodule_integral_construction_framework v boolean_component_weight t (m + 1)).comap e
  have hut := valuation_unit_implies_nonzero_integral_construction_framework ht
  let W : Submodule ℂ U := U'.comap U.subtype
  have h1 := Submodule.finrank_quotient_add_finrank W
  have h2 : finrank ℂ W ≤ finrank ℂ U' := by
    rw [← Submodule.finrank_map_subtype_eq U W]
    exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr le_rfl)
  by_contra hlt
  push Not at hlt
  have hq : 2 ≤ finrank ℂ (U ⧸ W) := by omega
  let b := Module.finBasis ℂ (U ⧸ W)
  let w : Fin 2 → U ⧸ W := fun j => b (Fin.castLE hq j)
  have hw : LinearIndependent ℂ w := b.linearIndependent.comp _ (Fin.castLE_injective hq)
  choose u hu using fun j => Submodule.Quotient.mk_surjective W (w j)
  let g : Fin 2 → L := fun j => e (u j) / t ^ m
  have hg : ∀ j, v (g j) ≤ 1 := by
    intro j
    have hmem : v (e (u j)) ≤ v t ^ m := (u j).2
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hmem zero_le
  obtain ⟨q, zero_character_bounded_denominator, hqv⟩ := hm g hg
  have hsum : ((∑ j, q j • u j : U) : D) ∈ U' := by
    show v (e _) ≤ v t ^ (m + 1)
    have he : e ((∑ j, q j • u j : U) : D) = t ^ m * ∑ j, q j • g j := by
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finset.mul_sum, g]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, mul_div_cancel₀ _ (pow_ne_zero _ hut)]
    rw [he, map_mul, map_pow, pow_succ]
    gcongr
    exact valuation_unit_dominates_small boolean_component_weight ht hqv
  have hz : ∑ j, q j • w j = 0 := by
    have hW : (∑ j, q j • u j : U) ∈ W := hsum
    calc ∑ j, q j • w j = W.mkQ (∑ j, q j • u j : U) := by
          simp only [map_sum, map_smul, Submodule.mkQ_apply, hu]
      _ = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hW
  exact zero_character_bounded_denominator (funext (Fintype.linearIndependent_iff.mp hw q hz))

theorem dimension_bound_via_valuation_balls {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} {D : Type}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (boolean_component_weight : theory_with_continuous_lub ℂ v) {t : L}
    (ht : valuation_int_part (v t) = 1) (hm : ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) →
      ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) (e : D →ₗ[ℂ] L)
    (hint : ∀ d, v (e d) ≤ 1) (k : ℕ) :
    finrank ℂ D ≤ finrank ℂ ((valuation_ball_submodule_integral_construction_framework v boolean_component_weight t k).comap e) + k := by
  induction k with
  | zero =>
    have h0 : (valuation_ball_submodule_integral_construction_framework v boolean_component_weight t 0).comap e = ⊤ := by
      ext d
      simp only [Submodule.mem_comap, Submodule.mem_top, iff_true]
      show v (e d) ≤ v t ^ 0
      rw [pow_zero]
      exact hint d
    rw [h0, finrank_top]
    simp
  | succ k ih =>
    have h := comap_rank_increment_bound boolean_component_weight ht hm e k
    omega

theorem infimum_submodule_dimension_bound {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] {ι : Type}
    (T : Finset ι) (P : ι → Submodule ℂ D) (c : ι → ℕ)
    (h : ∀ i ∈ T, finrank ℂ D ≤ finrank ℂ (P i) + c i) :
    finrank ℂ D ≤ finrank ℂ ↥(T.inf P) + ∑ i ∈ T, c i := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, finrank_top]
    simp
  | @insert a T ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (P a) (T.inf P)
    have h4 := Submodule.finrank_le (P a ⊔ T.inf P)
    omega

theorem root_of_polynomial_has_valuation_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {f : Polynomial ℤ} (hf : 0 < f.natDegree) {x : L} (h : v (Polynomial.aeval x f) < 1) :
    v x ≤ 1 := by
  by_contra hx
  push Not at hx
  have rational_in_zmultiples_implies_zero : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hf
  have hd := valuation_sum_dominant_term_integral_construction_framework hx (Finset.range (f.natDegree + 1)) (fun i => (f.coeff i : L)) id
    f.natDegree (by simp) ?_ ?_
  · rw [Polynomial.aeval_eq_sum_range] at h
    simp only [zsmul_eq_mul, id] at h hd
    rw [hd] at h
    exact absurd h (not_lt.mpr (one_le_pow₀ hx.le))
  · show v ((f.coeff f.natDegree : ℤ) : L) = 1
    rw [← map_intCast (algebraMap ℂ L)]
    refine valuation_of_nonzero_complex_scalar_is_one boolean_component_weight ?_
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr rational_in_zmultiples_implies_zero
  · intro i hi _
    simp only [Finset.mem_range] at hi
    refine ⟨by simp only [id]; omega, ?_⟩
    show v ((f.coeff i : ℤ) : L) ≤ 1
    rw [← map_intCast (algebraMap ℂ L)]
    exact valuation_of_complex_scalar_le_one boolean_component_weight _

theorem mv_polynomial_aeval_expansion_integral_construction_framework {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ)
    (x y : L) :
    aeval ![x, y] Φ = ∑ m ∈ Φ.support, (algebraMap ℂ L (Φ.coeff m) * x ^ m 0) * y ^ m 1 := by
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]

theorem valuation_bound_y_from_polynomial_root {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {Φ : MvPolynomial (Fin 2) ℂ} {x y : L} (hx : v x ≤ 1) (h0 : aeval ![x, y] Φ = 0)
    (hm : Finsupp.single 1 Φ.totalDegree ∈ Φ.support) : v y ≤ 1 := by
  by_contra hy
  push Not at hy
  have hd := valuation_sum_dominant_term_integral_construction_framework hy Φ.support (fun m => algebraMap ℂ L (Φ.coeff m) * x ^ m 0)
    (fun m => m 1) (Finsupp.single 1 Φ.totalDegree) hm ?_ ?_
  · have hpos : 0 < v y ^ Φ.totalDegree := pow_pos (zero_lt_one.trans hy) _
    rw [← mv_polynomial_aeval_expansion_integral_construction_framework, h0, map_zero, Finsupp.single_eq_same] at hd
    exact hpos.ne hd
  · have h_val_bound_25 : (Finsupp.single (1 : Fin 2) Φ.totalDegree) 0 = 0 := by simp
    simp only [h_val_bound_25, pow_zero, mul_one]
    exact valuation_of_nonzero_complex_scalar_is_one boolean_component_weight (MvPolynomial.mem_support_iff.mp hm)
  · intro m hm' kernel_nonzero_3
    have htd := le_totalDegree hm'
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
    refine ⟨?_, ?_⟩
    · show m 1 < (Finsupp.single 1 Φ.totalDegree) 1
      rw [Finsupp.single_eq_same]
      by_contra hc
      apply kernel_nonzero_3
      ext i
      fin_cases i <;> simp <;> omega
    · rw [map_mul, map_pow]
      exact mul_le_one' (valuation_of_complex_scalar_le_one boolean_component_weight _) (pow_le_one' hx _)

theorem leading_monomial_in_support {Φ : MvPolynomial (Fin 2) ℂ}
    (h : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree)
    (hde : 0 < Φ.totalDegree) : Finsupp.single 1 Φ.totalDegree ∈ Φ.support := by
  by_contra hn
  have cubic_diophantine_bound_for_helper_fn : ∀ m ∈ (homogeneousComponent Φ.totalDegree Φ).support, m 1 < Φ.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with total_coeff_degree
    · have h_mem_support : m ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hm
      have htd := le_totalDegree h_mem_support
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
      by_contra hc
      apply hn
      convert h_mem_support
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl hm
  have hle : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ Φ.totalDegree - 1 := by
    rw [aeval_def, eval₂_eq']
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    have := cubic_diophantine_bound_for_helper_fn m hm
    calc _ ≤ (algebraMap ℂ (Polynomial ℂ)
            ((homogeneousComponent Φ.totalDegree Φ).coeff m)).natDegree
          + (Polynomial.X ^ m 1 : Polynomial ℂ).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + m 1 := add_le_add (by simp) (Polynomial.natDegree_X_pow_le _)
      _ ≤ Φ.totalDegree - 1 := by omega
  omega

theorem degree_of_one_monotone_under_multiplication (Φ Q : MvPolynomial (Fin 2) ℂ) (hΦ : Φ ≠ 0) (hQ : Q ≠ 0) :
    degreeOf 1 Φ ≤ degreeOf 1 (Φ * Q) := by
  have key : ∀ P : MvPolynomial (Fin 2) ℂ,
      degreeOf 1 P = (finSuccEquiv ℂ 1 (rename (Equiv.swap (0 : Fin 2) 1) P)).natDegree := by
    intro P
    rw [natDegree_finSuccEquiv]
    have h := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 2) 1).injective 1
    rw [Equiv.swap_apply_right] at h
    exact h.symm
  have kernel_nonzero_3 : ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 →
      finSuccEquiv ℂ 1 (rename (Equiv.swap (0 : Fin 2) 1) P) ≠ 0 := by
    intro P hP
    rw [map_ne_zero_iff _ (finSuccEquiv ℂ 1).injective]
    exact (map_ne_zero_iff _ (rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective)).mpr hP
  rw [key Φ, key (Φ * Q), map_mul, map_mul, Polynomial.natDegree_mul (kernel_nonzero_3 Φ hΦ) (kernel_nonzero_3 Q hQ)]
  omega

theorem mv_poly_coeff_vanishing {L : Type} [Field L] [Algebra ℂ L] {Φ : MvPolynomial (Fin 2) ℂ} {x y : L}
    (morphism_evaluation_at_points : is_minimal_polynomial_divisor Φ x y) {de : ℕ} (hde : 0 < de) (total_coeff_degree : Finsupp.single 1 de ∈ Φ.support)
    (I : Finset (ℕ × ℕ)) (hI : ∀ p ∈ I, p.2 < de) (g : I → ℂ)
    (hg : ∑ p, g p • (x ^ p.1.1 * y ^ p.1.2) = 0) : g = 0 := by
  set P : MvPolynomial (Fin 2) ℂ :=
    ∑ p : I, monomial (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2) (g p) with h_p_def
  have h_deg : ∀ p : I, P.coeff (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2) = g p := by
    intro p
    rw [h_p_def, coeff_sum, Finset.sum_eq_single p]
    · rw [coeff_monomial, if_pos rfl]
    · intro b _ hb
      rw [coeff_monomial, if_neg]
      intro h
      apply hb
      have h0 := congrArg (fun m => m 0) h
      have h1 := congrArg (fun m => m 1) h
      simp at h0 h1
      exact Subtype.ext (Prod.ext h0 h1)
    · intro h
      exact absurd (Finset.mem_univ p) h
  have heval : aeval ![x, y] P = 0 := by
    rw [← hg, h_p_def, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [aeval_monomial, Algebra.smul_def,
      Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp
  by_contra kernel_nonzero_3
  have hP : P ≠ 0 := by
    intro h
    apply kernel_nonzero_3
    funext p
    rw [← h_deg p, h]
    simp
  obtain ⟨Q, hQ⟩ := morphism_evaluation_at_points P heval
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hP hQ
  have phi_zero : Φ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hQ
    exact hP hQ
  have h1 := degree_of_one_monotone_under_multiplication _ _ phi_zero h_log_height_nonneg_2
  rw [← hQ] at h1
  have h2 : de ≤ degreeOf 1 Φ := by simpa using le_degreeOf_of_mem_support 1 total_coeff_degree
  have h3 : degreeOf 1 P < de := by
    rw [degreeOf_lt_iff hde]
    intro m hm
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (support_sum hm)
    have hm' := support_monomial_subset hp
    rw [Finset.mem_singleton] at hm'
    subst hm'
    simpa using hI p.1 p.2
  omega

theorem valuation_bound_implies_main_conclusion {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7}
    (hP : CoveringStructure n c f Φ L x y) (hT : prefix_filter_set f x T) (hm : valuation_classification_property c x y T cl)
    (hs : ∑ v ∈ T, 84 / index_divisor (cl v).2 + 168 * Φ.totalDegree < 84 * Φ.totalDegree * f.natDegree) :
    auxiliary_polynomial_existence_integral_construction_framework n f x y T cl := by
  obtain ⟨R, hR⟩ : ∃ R, R = n ^ 2 + n + 1 := ⟨_, rfl⟩
  have h_rat_between_2 : 0 < Φ.totalDegree := by
    by_contra h
    have h0 : Φ.totalDegree = 0 := by omega
    rw [h0] at hs
    simp at hs
  have hden : Φ.totalDegree ≤ n := hP.irreducible_of_monic_mod_maximal.2
  have hN : quadratic_growth_bound_diophantine_approximation_framework_3 n = 84 * R := by rw [hR]; rfl
  obtain ⟨combined_real_ineq, bound_chain_mid, ext_2⟩ := bound_chain_with_R_S_F hR hden h_rat_between_2 hs
  have hsupp := leading_monomial_in_support (hP.inf _ rfl).1 h_rat_between_2
  have morphism_evaluation_at_points := (construction_implies_relation_and_property hP).1
  have h0 : aeval ![x, y] Φ = 0 := hP.field.2.2.2.1
  set de := Φ.totalDegree with total_degree_def
  set M := 84 * R * f.natDegree - 2 * (84 * R) - 1 with matrix_def_proof
  let I : Finset (ℕ × ℕ) := Finset.range (M + 2 - de) ×ˢ Finset.range de
  let e : (I → ℂ) →ₗ[ℂ] L := Fintype.linearCombination ℂ (fun p : I => x ^ p.1.1 * y ^ p.1.2)
  have hinj : ∀ g, e g = 0 → g = 0 := fun g hg =>
    mv_poly_coeff_vanishing morphism_evaluation_at_points h_rat_between_2 hsupp I
      (fun p hp => Finset.mem_range.mp (Finset.mem_product.mp hp).2) g hg
  have intertwining_structured_decomposition_partition_3 : ∀ v ∈ T, theory_with_continuous_lub ℂ v ∧ (∃ t, valuation_int_part (v t) = 1) ∧ v (Polynomial.aeval x f) < 1 :=
    fun v boolean_component_weight => (hT v).mp boolean_component_weight
  let tt : Valuation L Γ → L := fun v => if h : ∃ t, valuation_int_part (v t) = 1 then h.choose else 0
  have h_norm_sq_nonneg : ∀ v ∈ T, valuation_int_part (v (tt v)) = 1 := fun v boolean_component_weight => by
    simp only [tt, dif_pos (intertwining_structured_decomposition_partition_3 v boolean_component_weight).2.1]
    exact (intertwining_structured_decomposition_partition_3 v boolean_component_weight).2.1.choose_spec
  have hint : ∀ v ∈ T, ∀ g, v (e g) ≤ 1 := by
    intro v boolean_component_weight g
    have hvx := root_of_polynomial_has_valuation_le_one (intertwining_structured_decomposition_partition_3 v boolean_component_weight).1 (by omega : 0 < f.natDegree) (intertwining_structured_decomposition_partition_3 v boolean_component_weight).2.2
    have hvy := valuation_bound_y_from_polynomial_root (intertwining_structured_decomposition_partition_3 v boolean_component_weight).1 hvx h0 hsupp
    rw [Fintype.linearCombination_apply]
    apply v.map_sum_le
    intro p _
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (valuation_of_complex_scalar_le_one (intertwining_structured_decomposition_partition_3 v boolean_component_weight).1 _)
      (mul_le_one' (pow_le_one' hvx _) (pow_le_one' hvy _))
  let K : Valuation L Γ → ℕ := fun v => quadratic_growth_bound_diophantine_approximation_framework_3 n / index_divisor (cl v).2
  let P : T → Submodule ℂ (I → ℂ) := fun v =>
    (valuation_ball_submodule_integral_construction_framework v.1 (intertwining_structured_decomposition_partition_3 v.1 v.2).1 (tt v.1) (K v.1)).comap e
  have h_complement_codiscrete := infimum_submodule_dimension_bound T.attach P (fun v => K v.1) (fun v _ =>
    dimension_bound_via_valuation_balls (intertwining_structured_decomposition_partition_3 v.1 v.2).1 (h_norm_sq_nonneg v.1 v.2) (hm v.1 v.2).2 e (hint v.1 v.2) (K v.1))
  have h_vanishing_implies : ∑ v ∈ T.attach, K v.1 = R * ∑ v ∈ T, 84 / index_divisor (cl v).2 := by
    rw [Finset.sum_attach T (fun v => K v), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [K, div_formula, ← hR]
    ring
  have hfr : finrank ℂ (I → ℂ) = (M + 2 - de) * de := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_product,
      Finset.card_range, Finset.card_range]
  have kernel_nonzero_3 : T.attach.inf P ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h_complement_codiscrete
    omega
  obtain ⟨g, hgmem, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernel_nonzero_3
  set A : MvPolynomial (Fin 2) ℂ := ∑ p : I, C (g p) * X 0 ^ p.1.1 * X 1 ^ p.1.2 with ha_def_2
  have homogeneous_form_eval_diophantine_approximation_main_2 : aeval ![x, y] A = e g := by
    simp [ha_def_2, e, Fintype.linearCombination_apply, Algebra.smul_def, map_sum, mul_assoc]
  refine ⟨A, ?_, ?_, ?_⟩
  · have hA : A.totalDegree ≤ M := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => ?_)
      have hp := Finset.mem_product.mp p.2
      rw [Finset.mem_range, Finset.mem_range] at hp
      calc _ ≤ (C (g p) * X 0 ^ p.1.1 : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 1 ^ p.1.2 : MvPolynomial (Fin 2) ℂ).totalDegree := totalDegree_mul _ _
        _ ≤ (C (g p) : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 0 ^ p.1.1 : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 1 ^ p.1.2 : MvPolynomial (Fin 2) ℂ).totalDegree := by
          gcongr
          exact totalDegree_mul _ _
        _ = p.1.1 + p.1.2 := by simp [totalDegree_C, totalDegree_X_pow]
        _ ≤ M := by omega
    rw [hN]
    omega
  · rw [homogeneous_form_eval_diophantine_approximation_main_2]
    exact fun h => hg0 (hinj g h)
  · intro v boolean_component_weight
    have hmem : g ∈ P ⟨v, boolean_component_weight⟩ := SetLike.le_def.mp
      (Finset.inf_le (f := P) (Finset.mem_attach T ⟨v, boolean_component_weight⟩)) hgmem
    have hle : v (e g) ≤ v (tt v) ^ K v := hmem
    rw [homogeneous_form_eval_diophantine_approximation_main_2]
    exact valuation_exponent_lower_bound (intertwining_structured_decomposition_partition_3 v boolean_component_weight).1 (h_norm_sq_nonneg v boolean_component_weight) (fun h => hg0 (hinj g h)) hle

theorem aeval_mv_total_degree_bound (f : Polynomial ℤ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f).totalDegree ≤ f.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem approximation_degree_bound_additive {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y u w b e : L} {m transcendence_valuation_approximation inclusion_maps_integral_closure_into_val_ideal q_expansion_image_ball : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0)
    (hN : multivariate_to_univariate_degree_bound n f x y) (he : is_integral_over_complex x e)
    (hu : exists_bounded_mv_poly_rep n f x y transcendence_valuation_approximation u) (hw : exists_bounded_mv_poly_rep n f x y inclusion_maps_integral_closure_into_val_ideal w) (hb : exists_bounded_mv_poly_rep n f x y q_expansion_image_ball b)
    (heq : u = w * b + Polynomial.aeval x f ^ m * e) :
    exists_bounded_mv_poly_rep n f x y (2 * n ^ 2 * f.natDegree + transcendence_valuation_approximation + inclusion_maps_integral_closure_into_val_ideal + q_expansion_image_ball) e := by
  obtain ⟨theta_operator_algebra, surj_witness, hu⟩ := hu
  obtain ⟨divisibility_constraints_full, sup_tangent_det_pos, hw⟩ := hw
  obtain ⟨polynomial_growth_closure, hPb, hb⟩ := hb
  have bound_monotone_exponent : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x f := by
    have h := Polynomial.aeval_algHom_apply ((aeval ![x, y]).restrictScalars ℤ)
      (X 0 : MvPolynomial (Fin 2) ℂ) f
    simpa using h.symm
  refine hN e he ((f.map (Int.castRingHom ℂ)) ^ (m + 2 * n ^ 2))
    ((Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) ^ (2 * n ^ 2) * theta_operator_algebra - divisibility_constraints_full * polynomial_growth_closure) _
    (pow_ne_zero _ hf) ?_ ?_
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_pow (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f)
        (2 * n ^ 2)).trans (Nat.mul_le_mul_left (2 * n ^ 2) (aeval_mv_total_degree_bound f))
      linarith
    · refine (totalDegree_mul _ _).trans ((Nat.add_le_add sup_tangent_det_pos hPb).trans ?_)
      generalize 2 * n ^ 2 * f.natDegree = K
      omega
  · rw [map_sub, map_mul, map_mul, map_pow, bound_monotone_exponent, hu, hw, hb, map_pow, ← algebraMap_int_eq,
      Polynomial.aeval_map_algebraMap, heq]
    ring

theorem main_hypotheses_imply {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    {T : Finset (Valuation L Γ)} (hf : f.map (Int.castRingHom ℂ) ≠ 0)
    (total_coeff_degree : f.natDegree ≤ 6 * n ^ 2) (hM : valuation_division_property_integral_construction_framework f x T) (hR : galois_character_descend n f x y)
    (hN : multivariate_to_univariate_degree_bound n f x y) (hW : degree_bound_implies_approximation n f x y) : refined_division_with_approximation n f x y T := by
  intro u w hu hw m transcendence_valuation_approximation inclusion_maps_integral_closure_into_val_ideal h_nu_in_lattice h_beta_nat_multiple hm hB hloc
  obtain ⟨b₀, c₀, hb₀, hc₀, huw⟩ := hM u w hu hw m hloc
  obtain ⟨b, w', hb, hw', hbw, h_sc_reaches⟩ := hR b₀ hb₀ m
  have hc : is_integral_over_complex x (c₀ + w * w') := by
    let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
    exact hc₀.add (hw.mul hw')
  have heq : u = w * b + Polynomial.aeval x f ^ m * (c₀ + w * w') := by
    rw [huw, hbw]; ring
  have h_n_ne_zero := approximation_degree_bound_additive hf hN hc h_nu_in_lattice h_beta_nat_multiple h_sc_reaches heq
  have hc' := complex_bound_by total_coeff_degree hm hB
  refine ⟨b, c₀ + w * w', hW _ _ hb h_sc_reaches ?_, hW _ _ hc h_n_ne_zero hc', heq⟩
  refine le_trans (Nat.mul_le_mul_left n ?_) hc'
  omega

theorem approximation_bound_monotone_integral_construction_framework {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y e : L}
    {B B' : ℕ} (h : exists_bounded_mv_poly_rep n f x y B e) (hB : B ≤ B') : exists_bounded_mv_poly_rep n f x y B' e := by
  obtain ⟨P, hP, hE⟩ := h
  exact ⟨P, hP.trans hB, hE⟩


theorem main_existence_theorem_integral_construction_framework {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : CoveringStructure n c f Φ L x y) (hT : prefix_filter_set f x T) (hM : valuation_division_property_integral_construction_framework f x T)
    (hI : approximation_existence_property_integral_construction_framework Φ f x T) (hR : galois_character_descend n f x y) (hN : multivariate_to_univariate_degree_bound n f x y) (hW : degree_bound_implies_approximation n f x y)
    (cl : Valuation L Γ → Fin 4 × Fin 7) :
    refined_division_with_approximation n f x y T ∧ ∃ (ϖ : L) (ε : Fin 4 → Fin 7 → L), special_elements_existence n f x y T cl ϖ ε := by
  have hsep := hP.cover.1.1
  have total_coeff_degree : f.natDegree ≤ 6 * n ^ 2 := hP.cover.1.2.1
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 := by
    have hq : f.map (Int.castRingHom ℚ) ≠ 0 := hsep.ne_zero
    have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => hq (by rw [h, Polynomial.map_zero])
    exact (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℂ))).2 rational_in_zmultiples_implies_zero
  refine ⟨main_hypotheses_imply hf total_coeff_degree hM hR hN hW, ?_⟩
  have intertwining_structured_decomposition_partition_3 : ∀ v ∈ T, (∀ g, log_cubed_bound (v g) = 0) ∧ valuation_int_part (v 1) = 0 := fun v boolean_component_weight => by
    obtain ⟨hp, -, -⟩ := (hT v).1 boolean_component_weight
    exact ⟨hp.1, by simpa using hp.2 1⟩
  have hfv : ∀ v ∈ T, v (Polynomial.aeval x f) < 1 := fun v boolean_component_weight => ((hT v).1 boolean_component_weight).2.2
  let τ : Valuation L Γ → L := fun v => if h : ∃ t, valuation_int_part (v t) = 1 then h.choose else 0
  have hτ : ∀ v ∈ T, valuation_int_part (v (τ v)) = 1 := fun v boolean_component_weight => by
    have h := ((hT v).1 boolean_component_weight).2.1
    simp only [τ]
    split_ifs with h'
    · exact h'.choose_spec
    · exact absurd h h'
  have g_nonzero_tau : ∀ v ∈ T, τ v ≠ 0 := fun v boolean_component_weight h => by
    have := hτ v boolean_component_weight
    rw [h, map_zero] at this
    simp [valuation_int_part] at this
  have hτ1 : ∀ v ∈ T, v (τ v) ≤ 1 := fun v boolean_component_weight =>
    ((valuation_order_reversal_integral_construction_framework (intertwining_structured_decomposition_partition_3 v boolean_component_weight).1 (g_nonzero_tau v boolean_component_weight) one_ne_zero).2
      (by rw [(intertwining_structured_decomposition_partition_3 v boolean_component_weight).2, hτ v boolean_component_weight]; norm_num)).trans_eq (map_one v)
  obtain ⟨e, he, h_remainder_2⟩ := hI.2.2 τ 2 hτ1
  obtain ⟨ϖ, w, hϖ, hw, hee, hnum⟩ := hR e he 2
  have max_image_witness_2 : ∀ v ∈ T, valuation_int_part (v ϖ) = 1 := by
    intro v boolean_component_weight
    rcases perturbation_preserves_bound (intertwining_structured_decomposition_partition_3 v boolean_component_weight).1 (intertwining_structured_decomposition_partition_3 v boolean_component_weight).2 (hfv v boolean_component_weight) (hI.1 v boolean_component_weight w hw) hee (h_remainder_2 v boolean_component_weight)
      with h | h
    · rw [h]
      exact hτ v boolean_component_weight
    · have kernel_nonzero_3 : ϖ - τ v ≠ 0 := by
        intro h0
        rw [h0, map_zero] at h
        simp [valuation_int_part] at h
      have hlt : v (ϖ - τ v) < v (τ v) := by
        rw [← not_le, valuation_order_reversal_integral_construction_framework (intertwining_structured_decomposition_partition_3 v boolean_component_weight).1 (g_nonzero_tau v boolean_component_weight) kernel_nonzero_3, hτ v boolean_component_weight]
        push_cast at h
        omega
      have := Valuation.map_add_eq_of_lt_right v hlt
      rw [sub_add_cancel] at this
      rw [this]
      exact hτ v boolean_component_weight
  let σ : Fin 4 → Fin 7 → Valuation L Γ → L := fun i a v => if cl v = (i, a) then 1 else 0
  have hσ1 : ∀ i a, ∀ v ∈ T, v (σ i a v) ≤ 1 := by
    intro i a v _
    simp only [σ]
    split_ifs <;> simp
  have hE : ∀ i a, ∃ e', is_integral_over_complex x e' ∧ exists_bounded_mv_poly_rep n f x y ((quadratic_growth_bound_diophantine_approximation_framework_3 n + 2 * n ^ 2) * f.natDegree + n) e' ∧
      ∀ v ∈ T, e' = σ i a v ∨ (quadratic_growth_bound_diophantine_approximation_framework_3 n : ℤ) ≤ valuation_int_part (v (e' - σ i a v)) := by
    intro i a
    obtain ⟨e, he, h_remainder_2⟩ := hI.2.2 (σ i a) (quadratic_growth_bound_diophantine_approximation_framework_3 n) (hσ1 i a)
    obtain ⟨e', w, coroot_commutes_with_other_e, hw, hee, hnum⟩ := hR e he (quadratic_growth_bound_diophantine_approximation_framework_3 n)
    exact ⟨e', coroot_commutes_with_other_e, hnum, fun v boolean_component_weight =>
      perturbation_preserves_bound (intertwining_structured_decomposition_partition_3 v boolean_component_weight).1 (intertwining_structured_decomposition_partition_3 v boolean_component_weight).2 (hfv v boolean_component_weight) (hI.1 v boolean_component_weight w hw) hee (h_remainder_2 v boolean_component_weight)⟩
  choose ε epsilon_minus_one_mem hε2 h_eps_cubed_le_eps using hE
  have h_norm_pow : exists_bounded_mv_poly_rep n f x y (30 * n ^ 4) ϖ := approximation_bound_monotone_integral_construction_framework hnum (poly_bound_30n4 total_coeff_degree)
  have h_epsilon_bound : ∀ i a, exists_bounded_mv_poly_rep n f x y (1600 * n ^ 4) (ε i a) :=
    fun i a => approximation_bound_monotone_integral_construction_framework (hε2 i a) (poly_bound_1600n4 total_coeff_degree)
  refine ⟨ϖ, ε, hϖ, h_norm_pow, hW ϖ _ hϖ h_norm_pow (bound_by_with_C (by norm_num)),
    fun i a => ⟨epsilon_minus_one_mem i a, h_epsilon_bound i a, hW _ _ (epsilon_minus_one_mem i a) (h_epsilon_bound i a) (bound_by_with_C (by norm_num))⟩,
    fun v boolean_component_weight => ⟨max_image_witness_2 v boolean_component_weight, fun i a => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · have := h_eps_cubed_le_eps i a v boolean_component_weight
    simpa only [σ, h, ↓reduceIte] using this
  · have := h_eps_cubed_le_eps i a v boolean_component_weight
    simpa only [σ, h, ↓reduceIte, sub_zero] using this

theorem integral_closure_add_integral_construction_framework {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : is_integral_over_complex x g)
    (hh : is_integral_over_complex x h) : is_integral_over_complex x (g + h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.add hg hh

theorem integral_closure_mul_integral_construction_framework {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : is_integral_over_complex x g)
    (hh : is_integral_over_complex x h) : is_integral_over_complex x (g * h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.mul hg hh

theorem integral_closure_sub_integral_construction_framework {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : is_integral_over_complex x g)
    (hh : is_integral_over_complex x h) : is_integral_over_complex x (g - h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.sub hg hh

theorem integral_closure_pow_integral_construction_framework {L : Type} [Field L] [Algebra ℂ L] {x g : L} (hg : is_integral_over_complex x g) (k : ℕ) :
    is_integral_over_complex x (g ^ k) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.pow hg k

theorem aeval_is_integral_integral_construction_framework {L : Type} [Field L] [Algebra ℂ L] (x : L) (p : Polynomial ℂ) :
    is_integral_over_complex x (Polynomial.aeval x p) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact isIntegral_algebraMap (x := p)

theorem int_cast_is_integral {L : Type} [Field L] [Algebra ℂ L] (x : L) (k : ℤ) : is_integral_over_complex x (k : L) := by
  have := aeval_is_integral_integral_construction_framework x (k : Polynomial ℂ)
  rwa [map_intCast] at this

theorem integral_closure_finset_sum {L : Type} [Field L] [Algebra ℂ L] {x : L} {ι : Type} (s : Finset ι)
    (g : ι → L) (hg : ∀ i ∈ s, is_integral_over_complex x (g i)) : is_integral_over_complex x (∑ i ∈ s, g i) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.sum _ hg

theorem zero_is_integral_integral_construction_framework {L : Type} [Field L] [Algebra ℂ L] (x : L) : is_integral_over_complex x 0 := by
  have := aeval_is_integral_integral_construction_framework x 0
  rwa [map_zero] at this

theorem irreducible_mv_poly_degree_ge_one {Φ : MvPolynomial (Fin 2) ℂ} (hi : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  have h0 : Φ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.1 h0] at hi
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, C_0] at hi; exact not_irreducible_zero hi
  · exact hi.not_isUnit ((Ne.isUnit hq).map C)

theorem aeval_univariate_totalDegree_le_natDegree (p : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)

theorem aeval_two_vars_power_eq_univariate_power {L : Type} [Field L] [Algebra ℂ L] (x y : L) (f : Polynomial ℤ) (k : ℕ) :
    aeval ![x, y]
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (f.map (Int.castRingHom ℂ)) ^ k) =
      Polynomial.aeval x f ^ k := by
  rw [map_pow, ← Polynomial.aeval_algHom_apply, aeval_X, ← algebraMap_int_eq,
    Polynomial.aeval_map_algebraMap]
  simp

theorem aeval_int_map_power_eq_power {L : Type} [Field L] [Algebra ℂ L] (x : L) (f : Polynomial ℤ) (k : ℕ) :
    Polynomial.aeval x (f.map (Int.castRingHom ℂ) ^ k) = Polynomial.aeval x f ^ k := by
  rw [map_pow, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem monotone_bound_integral_construction_framework {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y e : L} {B B' : ℕ} (hB : B ≤ B') (h : exists_bounded_mv_poly_rep n f x y B e) : exists_bounded_mv_poly_rep n f x y B' e := by
  obtain ⟨P, hP, hPe⟩ := h
  exact ⟨P, hP.trans hB, hPe⟩

theorem add_integral_construction_framework {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B : ℕ} (hg : exists_bounded_mv_poly_rep n f x y B g) (hh : exists_bounded_mv_poly_rep n f x y B h) :
    exists_bounded_mv_poly_rep n f x y B (g + h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  exact ⟨P + Q, (totalDegree_add _ _).trans (max_le hP hQ), by rw [map_add, hPe, hQe]; ring⟩

theorem sub_integral_construction_framework {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B : ℕ} (hg : exists_bounded_mv_poly_rep n f x y B g) (hh : exists_bounded_mv_poly_rep n f x y B h) :
    exists_bounded_mv_poly_rep n f x y B (g - h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  exact ⟨P - Q, (totalDegree_sub _ _).trans (max_le hP hQ), by rw [map_sub, hPe, hQe]; ring⟩

theorem zero_integral_construction_framework_2 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (B : ℕ) : exists_bounded_mv_poly_rep n f x y B 0 :=
  ⟨0, by rw [totalDegree_zero]; exact Nat.zero_le _, by rw [map_zero, mul_zero]⟩

theorem finset_sum_integral_construction_framework {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    {B : ℕ} {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, exists_bounded_mv_poly_rep n f x y B (g i)) :
    exists_bounded_mv_poly_rep n f x y B (∑ i ∈ s, g i) :=
  Finset.sum_induction g (exists_bounded_mv_poly_rep n f x y B) (fun _ _ => add_integral_construction_framework)
    (zero_integral_construction_framework_2 x y B) hg

theorem aeval_mvPolynomial_x {n : ℕ} (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (Q : MvPolynomial (Fin 2) ℂ) :
    exists_bounded_mv_poly_rep n f x y (Q.totalDegree + 2 * n ^ 2 * f.natDegree) (aeval ![x, y] Q) := by
  refine ⟨Q * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (f.map (Int.castRingHom ℂ)) ^
      (2 * n ^ 2),
    (totalDegree_mul _ _).trans (Nat.add_le_add_left ?_ _), ?_⟩
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact (aeval_univariate_totalDegree_le_natDegree _).trans (Polynomial.natDegree_map_le)
  · rw [map_mul, aeval_two_vars_power_eq_univariate_power, mul_comm]

theorem mul_integral_construction_framework {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B B' : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0) (hN : multivariate_to_univariate_degree_bound n f x y)
    (hgh : is_integral_over_complex x (g * h)) (hg : exists_bounded_mv_poly_rep n f x y B g) (hh : exists_bounded_mv_poly_rep n f x y B' h) :
    exists_bounded_mv_poly_rep n f x y (B + B') (g * h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  refine hN _ hgh (f.map (Int.castRingHom ℂ) ^ (2 * n ^ 2)) (P * Q) _
    (pow_ne_zero _ hf) ((totalDegree_mul _ _).trans (Nat.add_le_add hP hQ)) ?_
  rw [map_mul, hPe, hQe, aeval_int_map_power_eq_power]
  ring

theorem pow_integral_construction_framework {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g : L} {B : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0) (hN : multivariate_to_univariate_degree_bound n f x y) (h_sum_bound_3 : is_integral_over_complex x g)
    (hg : exists_bounded_mv_poly_rep n f x y B g) (k : ℕ) : exists_bounded_mv_poly_rep n f x y ((k + 1) * B) (g ^ (k + 1)) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have := mul_integral_construction_framework hf hN
      (by rw [← pow_succ]; exact integral_closure_pow_integral_construction_framework h_sum_bound_3 _) ih hg
    rw [← pow_succ] at this
    convert this using 2
    ring

theorem zero_integral_construction_framework_3 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hn : 1 ≤ n) : good_pair_condition_integral_construction_framework n f x y 0 := by
  refine ⟨zero_integral_construction_framework_2 x y _, fun _ => 0, fun _ => by simp, ?_⟩
  simp [zero_pow (by omega : n ≠ 0)]

theorem mv_poly_support_degree_bound {Φ : MvPolynomial (Fin 2) ℂ} {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this

theorem irreducible_leading_coeff_nonzero_integral_construction_framework {Φ : MvPolynomial (Fin 2) ℂ} (hi : Irreducible Φ)
    (ht : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hde := irreducible_mv_poly_degree_ge_one hi
  have h_deg : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).coeff Φ.totalDegree = 0 := by
    simp only [homogeneousComponent_apply, map_sum, aeval_monomial, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' := mv_poly_support_degree_bound (Finset.mem_filter.1 hm).1
    by_cases h1 : m 1 = Φ.totalDegree
    · have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i; fin_cases i <;> simp <;> omega
      rw [this, h0]
      simp
    · simp [Polynomial.coeff_X_pow, Ne.symm h1]
  have : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ) = 0 := by
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, ht, h_deg]
  rw [this, Polynomial.natDegree_zero] at ht
  omega

theorem leading_coeff_nonzero_implies {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) (h0 : aeval ![x, y] Φ = 0) : is_integral_over_complex x y := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  refine ⟨∑ m ∈ Φ.support, Polynomial.C (Polynomial.C
    ((Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹ * Φ.coeff m) * Polynomial.X ^ (m 0)) *
    Polynomial.X ^ (m 1), ?_, ?_⟩
  · apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one Φ.totalDegree
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := mv_poly_support_degree_bound hm; omega)
    · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
      · have e1 : (Finsupp.single 1 Φ.totalDegree : Fin 2 →₀ ℕ) 1 = Φ.totalDegree := by simp
        have e0 : (Finsupp.single 1 Φ.totalDegree : Fin 2 →₀ ℕ) 0 = 0 := by simp
        rw [e1, e0, Polynomial.coeff_C_mul_X_pow]
        simp only [↓reduceIte, pow_zero, mul_one]
        rw [inv_mul_cancel₀ hc, map_one]
      · intro m hm kernel_nonzero_3
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.2 (fun h => ?_)]
        exfalso
        have := mv_poly_support_degree_bound hm
        exact kernel_nonzero_3 (by ext i; fin_cases i <;> simp <;> omega)
      · intro hn
        exact absurd (MvPolynomial.mem_support_iff.2 hc) hn
  · have hs : aeval ![x, y] Φ =
        ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (x ^ (m 0) * y ^ (m 1)) := by
      rw [aeval_def, eval₂_eq']
      simp [Fin.prod_univ_two]
    rw [hs] at h0
    rw [Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      RingHom.algebraMap_toAlgebra]
    calc _ = algebraMap ℂ L (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹ *
          ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (x ^ (m 0) * y ^ (m 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, Polynomial.aeval_C,
            map_pow, Polynomial.aeval_X]
          ring
      _ = 0 := by rw [h0, mul_zero]

theorem eval_linear_form_integral_construction_framework {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) (x y : L)
    (i : Fin 4) :
    linear_2 c 1 x y i = aeval ![x, y] (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1 :
      MvPolynomial (Fin 2) ℂ) := by
  simp [linear_2]

theorem linear_poly_total_degree_le_one (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1 :
      MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by
  have h1 : ∀ (q : ℂ) (j : Fin 2), (C q * X j : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 :=
    fun q j =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  refine (totalDegree_add _ _).trans
    (max_le ((totalDegree_add _ _).trans (max_le ?_ (h1 _ _))) (h1 _ _))
  rw [totalDegree_C]; exact Nat.zero_le _

theorem integrality_preserved_under_linear_transform {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) {x y : L}
    (hy : is_integral_over_complex x y) (i : Fin 4) : is_integral_over_complex x (linear_2 c 1 x y i) := by
  have hx : is_integral_over_complex x x := by
    have := aeval_is_integral_integral_construction_framework x Polynomial.X
    rwa [Polynomial.aeval_X] at this
  have h1 : is_integral_over_complex x 1 := by
    have := aeval_is_integral_integral_construction_framework x 1
    rwa [map_one] at this
  unfold linear_2
  exact integral_closure_add_integral_construction_framework (integral_closure_add_integral_construction_framework (integral_closure_mul_integral_construction_framework (int_cast_is_integral x _) h1)
    (integral_closure_mul_integral_construction_framework (int_cast_is_integral x _) hx))
    (integral_closure_mul_integral_construction_framework (int_cast_is_integral x _) hy)

theorem auxiliary_system_condition_from_valuation_data {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7} {ϖ : L}
    {ε : Fin 4 → Fin 7 → L} (hP : CoveringStructure n c f Φ L x y) (hT : prefix_filter_set f x T) (hm : valuation_classification_property c x y T cl)
    (hI : approximation_existence_property_integral_construction_framework Φ f x T) (h_conditional_b : refined_division_with_approximation n f x y T) (hN : multivariate_to_univariate_degree_bound n f x y) (hp : special_elements_existence n f x y T cl ϖ ε) :
    auxiliary_system_condition n c f x y ϖ ε := by
  have hn : 1 ≤ n := (irreducible_mv_poly_degree_ge_one hP.irreducible_of_monic_mod_maximal.1).trans hP.irreducible_of_monic_mod_maximal.2
  have hφ : 2 * n ^ 2 * f.natDegree ≤ 12 * n ^ 4 := by
    have := Nat.mul_le_mul_left (2 * n ^ 2) hP.cover.1.2.1
    nlinarith
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 := by
    have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => hP.cover.1.1.ne_zero (by rw [h, Polynomial.map_zero])
    exact (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2 rational_in_zmultiples_implies_zero
  have h_n_ge_four : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  have h_pow_le_8 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have h_pow_le_pow_7 : n ^ 5 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hnN : 7 * n ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n := by unfold quadratic_growth_bound_diophantine_approximation_framework_3; nlinarith
  obtain ⟨h_rho_in_i, h_norm_pow, -, h_epsilon_bound_3, h_moller_condition⟩ := hp
  have hy : is_integral_over_complex x y := leading_coeff_nonzero_implies (irreducible_leading_coeff_nonzero_integral_construction_framework hP.irreducible_of_monic_mod_maximal.1 (hP.inf _ rfl).1) hP.field.2.2.2.1
  have integral_step : ∀ i, is_integral_over_complex x (linear_2 c 1 x y i) := integrality_preserved_under_linear_transform c hy
  have integral_step_bounded : ∀ i, exists_bounded_mv_poly_rep n f x y (1 + 12 * n ^ 4) (linear_2 c 1 x y i) := fun i => by
    rw [eval_linear_form_integral_construction_framework]
    exact monotone_bound_integral_construction_framework (Nat.add_le_add (linear_poly_total_degree_le_one c i) hφ)
      (aeval_mvPolynomial_x f x y _)
  have h_is_integral_5 : is_integral_over_complex x 1 := by
    have := aeval_is_integral_integral_construction_framework x 1
    rwa [map_one] at this
  have h_dist_bound_3 : exists_bounded_mv_poly_rep n f x y (1600 * n ^ 4) 1 := by
    have := aeval_mvPolynomial_x (n := n) f x y 1
    rw [map_one, totalDegree_one, zero_add] at this
    exact monotone_bound_integral_construction_framework (by omega) this
  have intertwining_structured_decomposition_partition_3 : ∀ v ∈ T, ∀ g, log_cubed_bound (v g) = 0 := fun v boolean_component_weight => ((hT v).1 boolean_component_weight).1.1
  have hfo : ∀ v ∈ T, valuation_int_part (v (Polynomial.aeval x f)) ≤ n := fun v boolean_component_weight =>
    (hI.2.1 v boolean_component_weight).trans (by exact_mod_cast hP.irreducible_of_monic_mod_maximal.2)
  have deficiency_eq_one : ∀ v ∈ T, valuation_bounded_integral_construction_framework v 1 ϖ := fun v boolean_component_weight => Or.inr (h_moller_condition v boolean_component_weight).1.ge
  have hz : ∀ v ∈ T, ∀ e, is_integral_over_complex x e → valuation_bounded_integral_construction_framework v 0 e := fun v boolean_component_weight e he =>
    valuation_le_one_bounded_zero (intertwining_structured_decomposition_partition_3 v boolean_component_weight) (hI.1 v boolean_component_weight e he)
  obtain ⟨_b, γ, _hb, hγ, h_gamma_remainder⟩ := h_conditional_b (ϖ ^ n) 0 (integral_closure_pow_integral_construction_framework h_rho_in_i n)
    (zero_is_integral_integral_construction_framework x) 1 (n * (30 * n ^ 4)) 0
    (by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact pow_integral_construction_framework hf hN h_rho_in_i h_norm_pow k)
    (zero_integral_construction_framework_2 x y 0) (by unfold quadratic_growth_bound_diophantine_approximation_framework_3; nlinarith) (by nlinarith)
    (fun v boolean_component_weight => valuation_bounded_trichotomy (valuation_bounded_pow (deficiency_eq_one v boolean_component_weight) n)
      (by have := hfo v boolean_component_weight; push_cast; linarith))
  have hsum : ∀ v ∈ T, valuation_bounded_integral_construction_framework v (quadratic_growth_bound_diophantine_approximation_framework_3 n) ((∑ i, ∑ a, ε i a) - 1) := by
    intro v boolean_component_weight
    have h1 : ∑ i : Fin 4, ∑ a : Fin 7, (if (i, a) = cl v then (1 : L) else 0) = 1 := by
      rw [← Fintype.sum_prod_type' (fun i a => if (i, a) = cl v then (1 : L) else 0)]
      simp
    have h2 : (∑ i, ∑ a, ε i a) - 1 =
        ∑ i, ∑ a, (ε i a - if (i, a) = cl v then (1 : L) else 0) := by
      simp only [Finset.sum_sub_distrib, h1]
    rw [h2]
    refine valuation_bounded_finset_sum (intertwining_structured_decomposition_partition_3 v boolean_component_weight) _ _ fun i _ => valuation_bounded_finset_sum (intertwining_structured_decomposition_partition_3 v boolean_component_weight) _ _ fun a _ => ?_
    by_cases h : (i, a) = cl v
    · simp only [h, ↓reduceIte]
      rcases ((h_moller_condition v boolean_component_weight).2 i a).1 h.symm with h1 | h1
      · exact Or.inl (by rw [h1, sub_self])
      · exact Or.inr h1
    · simp only [h, ↓reduceIte, sub_zero]
      exact ((h_moller_condition v boolean_component_weight).2 i a).2 (Ne.symm h)
  obtain ⟨_b', η, term_gdfkda, hη, h_eta_cont_diff⟩ := h_conditional_b ((∑ i, ∑ a, ε i a) - 1) 0
    (integral_closure_sub_integral_construction_framework
      (integral_closure_finset_sum _ _ fun i _ => integral_closure_finset_sum _ _ fun a _ => (h_epsilon_bound_3 i a).1) h_is_integral_5)
    (zero_is_integral_integral_construction_framework x) 1 (1600 * n ^ 4) 0
    (sub_integral_construction_framework (finset_sum_integral_construction_framework _ _ fun i _ => finset_sum_integral_construction_framework _ _ fun a _ =>
      (h_epsilon_bound_3 i a).2.1) h_dist_bound_3)
    (zero_integral_construction_framework_2 x y 0) (by unfold quadratic_growth_bound_diophantine_approximation_framework_3; nlinarith) (by nlinarith)
    (fun v boolean_component_weight => valuation_bounded_trichotomy (hsum v boolean_component_weight) (by have := hfo v boolean_component_weight; push_cast; linarith))
  have hE : ∀ i a, ∃ e : Fin 4 → L, (∀ j, good_pair_condition_integral_construction_framework n f x y (e j)) ∧ (a ≠ 0 →
      ε i a * linear_2 c 1 x y i = ϖ * e 0 + Polynomial.aeval x f * e 1 ∧
      ε i a * ϖ ^ (a : ℕ) = linear_2 c 1 x y i * e 2 + Polynomial.aeval x f ^ 7 * e 3) := by
    intro i a
    by_cases ha : a = 0
    · exact ⟨0, fun _ => zero_integral_construction_framework_3 x y hn, fun h => absurd ha h⟩
    have imaginary_part_inequality : (1 : ℤ) ≤ ((a : ℕ) : ℤ) := by
      have : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
      omega
    have a6_coefficient_formula : (a : ℕ) ≤ 6 := Nat.lt_succ_iff.1 a.isLt
    obtain ⟨k, hk⟩ : ∃ k, (a : ℕ) = k + 1 := ⟨(a : ℕ) - 1, by omega⟩
    have h_val_power_is_int_pow : exists_bounded_mv_poly_rep n f x y (180 * n ^ 4) (ϖ ^ (a : ℕ)) := by
      rw [hk]
      exact monotone_bound_integral_construction_framework (by nlinarith) (pow_integral_construction_framework hf hN h_rho_in_i h_norm_pow k)
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ v ∈ T, cl v = (i, a) → valuation_int_part (v (linear_2 c 1 x y i)) = ((a : ℕ) : ℤ) := by
      intro v boolean_component_weight h
      have hl := (hm v boolean_component_weight).1
      rw [h] at hl
      exact hl.resolve_left ha
    obtain ⟨g23_has_valuation_one, c1, hb1, hc1, h1⟩ := h_conditional_b (ε i a * linear_2 c 1 x y i) ϖ
      (integral_closure_mul_integral_construction_framework (h_epsilon_bound_3 i a).1 (integral_step i)) h_rho_in_i 1 (1600 * n ^ 4 + (1 + 12 * n ^ 4)) (30 * n ^ 4)
      (mul_integral_construction_framework hf hN (integral_closure_mul_integral_construction_framework (h_epsilon_bound_3 i a).1 (integral_step i)) (h_epsilon_bound_3 i a).2.1 (integral_step_bounded i))
      h_norm_pow (by unfold quadratic_growth_bound_diophantine_approximation_framework_3; nlinarith) (by nlinarith) (fun v boolean_component_weight => by
        refine valuation_order_trichotomy ?_ (valuation_nonzero_implies_nonzero_integral_construction_framework (v := v) (by rw [(h_moller_condition v boolean_component_weight).1]; norm_num))
        rw [(h_moller_condition v boolean_component_weight).1]
        by_cases h : cl v = (i, a)
        · refine valuation_bounded_mono (by linarith) (valuation_bounded_mul (hz v boolean_component_weight _ (h_epsilon_bound_3 i a).1)
            (Or.inr (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat v boolean_component_weight h).ge : valuation_bounded_integral_construction_framework v ((a : ℕ) : ℤ) (linear_2 c 1 x y i)))
        · refine valuation_bounded_mono ?_
            (valuation_bounded_mul (((h_moller_condition v boolean_component_weight).2 i a).2 h) (hz v boolean_component_weight _ (integral_step i)))
          have : 7 * (n : ℤ) ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n := by exact_mod_cast hnN
          linarith)
    obtain ⟨product_le_exponential, c2, hb2, norm_inv_two_complex_le_one, h2⟩ := h_conditional_b (ε i a * ϖ ^ (a : ℕ)) (linear_2 c 1 x y i)
      (integral_closure_mul_integral_construction_framework (h_epsilon_bound_3 i a).1 (integral_closure_pow_integral_construction_framework h_rho_in_i _)) (integral_step i) 7
      (1600 * n ^ 4 + 180 * n ^ 4) (1 + 12 * n ^ 4)
      (mul_integral_construction_framework hf hN (integral_closure_mul_integral_construction_framework (h_epsilon_bound_3 i a).1 (integral_closure_pow_integral_construction_framework h_rho_in_i _))
        (h_epsilon_bound_3 i a).2.1 h_val_power_is_int_pow) (integral_step_bounded i)
      (by unfold quadratic_growth_bound_diophantine_approximation_framework_3; nlinarith) (by nlinarith) (fun v boolean_component_weight => by
        by_cases h : cl v = (i, a)
        · refine valuation_order_trichotomy ?_ (valuation_nonzero_implies_nonzero_integral_construction_framework (v := v) (by rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat v boolean_component_weight h]; omega))
          rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat v boolean_component_weight h]
          refine valuation_bounded_mono (by linarith) (valuation_bounded_mul (hz v boolean_component_weight _ (h_epsilon_bound_3 i a).1)
            (valuation_bounded_pow (deficiency_eq_one v boolean_component_weight) (a : ℕ)))
        · refine valuation_bounded_trichotomy (valuation_bounded_mono ?_ (valuation_bounded_mul (((h_moller_condition v boolean_component_weight).2 i a).2 h)
            (valuation_bounded_pow (deficiency_eq_one v boolean_component_weight) (a : ℕ)))) (le_refl _)
          have := hfo v boolean_component_weight
          have : 7 * (n : ℤ) ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n := by exact_mod_cast hnN
          push_cast
          linarith)
    refine ⟨![g23_has_valuation_one, c1, product_le_exponential, c2], fun j => ?_, fun _ => ⟨?_, ?_⟩⟩
    · fin_cases j
      · exact hb1
      · exact hc1
      · exact hb2
      · exact norm_inv_two_complex_le_one
    · rw [h1, pow_one]; rfl
    · rw [h2]; rfl
  choose E hE using hE
  refine ⟨γ, η, E, hγ, hη, fun i a j => (hE i a).1 j, ?_, ?_, fun i a ha => (hE i a).2 ha⟩
  · linear_combination h_gamma_remainder
  · linear_combination h_eta_cont_diff

theorem valuation_int_part_nonneg_for_unit_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) {g : L} (hg : v g ≤ 1) : 0 ≤ valuation_int_part (v g) := by
  by_cases h0 : v g = 0
  · simp [valuation_int_part, h0]
  obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.1 h0
  have hl := boolean_component_weight.1 g
  rw [← ht] at hg hl ⊢
  have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h1, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_one, Prod.Lex.le_iff,
    ofLex_zero] at hg
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rcases hg with hg | ⟨-, hg⟩
  · rw [hl] at hg
    exact absurd hg (lt_irrefl _)
  · simp only [Prod.snd_zero] at hg
    omega

theorem aeval_nat_degree_and_coeff_bound {R : Type} [CommRing R] [Algebra ℂ R] (P : MvPolynomial (Fin 2) ℂ)
    (u : R) (D : ℕ) (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
    (aeval ![Polynomial.C u, Polynomial.X] P).coeff D =
      algebraMap ℂ R (P.coeff (Finsupp.single 1 D)) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P =
      ∑ m ∈ P.support,
        Polynomial.C (algebraMap ℂ R (P.coeff m) * u ^ m 0) * Polynomial.X ^ m 1 := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.algebraMap_apply, Polynomial.C_mul, Polynomial.C_pow]
    simp
    ring
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega), ?_⟩
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : Finsupp.single 1 D ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm' kernel_nonzero_3
      split_ifs with hD
      · exfalso
        apply kernel_nonzero_3
        have h0 : m 0 = 0 := by have := hP m hm'; omega
        ext i
        fin_cases i <;> simp [h0, hD]
      · rfl
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
    apply Finset.sum_eq_zero
    intro m hm'
    split_ifs with hD
    · exfalso
      apply hm
      have h0 : m 0 = 0 := by have := hP m hm'; omega
      have : m = Finsupp.single 1 D := by
        ext i
        fin_cases i <;> simp [h0, hD]
      rwa [← this]
    · rfl

theorem covering_structure_implies_integrality {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : CoveringStructure n c f Φ L x y) : is_integral_over_complex x y := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold is_integral_over_complex
  set D := Φ.totalDegree with hD
  have hc0 : Φ.coeff (Finsupp.single 1 D) ≠ 0 := by
    intro h0
    have total_coeff_degree : Finsupp.degree (Finsupp.single (1 : Fin 2) D) = D := by simp
    have htop := aeval_nat_degree_and_coeff_bound (R := ℂ) (homogeneousComponent D Φ) 1 D (fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
      split_ifs at hm with h
      · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
        omega
      · exact absurd rfl hm)
    rw [Polynomial.C_1] at htop
    obtain ⟨hnd, hsep, -⟩ := hP.inf _ rfl
    rw [coeff_homogeneousComponent, ite_eq_left_iff.2 (fun h => absurd total_coeff_degree h),
      Algebra.algebraMap_self_apply, h0] at htop
    rw [← hD] at hnd hsep
    have h2 : (aeval ![1, Polynomial.X] (homogeneousComponent D Φ) :
        Polynomial ℂ).leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, hnd]
      exact htop.2
    rw [Polynomial.leadingCoeff_eq_zero] at h2
    exact Polynomial.not_separable_zero (h2 ▸ hsep)
  let ι : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
    aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  have hι : Polynomial.aeval y (ι Φ) = aeval ![x, y] Φ := by
    have hh : (Polynomial.aeval y : Polynomial (Polynomial ℂ) →ₐ[Polynomial ℂ] L).toRingHom.comp
        ι.toRingHom = (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [ι, RingHom.algebraMap_toAlgebra]
      · intro i
        fin_cases i <;> simp [ι, RingHom.algebraMap_toAlgebra]
    exact congrArg (fun φ => φ Φ) hh
  obtain ⟨hle, co_intertwining⟩ := aeval_nat_degree_and_coeff_bound (R := Polynomial ℂ) Φ Polynomial.X D
    (fun m hm => support_degree_bound_integral_construction_framework_2 hm)
  have kernel_nonzero_3 : (ι Φ).coeff D ≠ 0 := by
    simp only [ι]
    rw [co_intertwining, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
    simpa using hc0
  have logHeight_nat_bound : (ι Φ).natDegree = D := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle kernel_nonzero_3
  have hlc : (ι Φ).leadingCoeff = Polynomial.C (Φ.coeff (Finsupp.single 1 D)) := by
    rw [Polynomial.leadingCoeff, logHeight_nat_bound]
    simp only [ι]
    rw [co_intertwining, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
  have hint := isIntegral_leadingCoeff_smul (ι Φ) y (by rw [hι]; exact hP.field.2.2.2.1)
  rw [hlc] at hint
  have := hint.smul (Polynomial.C (Φ.coeff (Finsupp.single 1 D))⁻¹)
  rwa [smul_smul, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, one_smul] at this

theorem relation_closed_under_aeval {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hy : is_integral_over_complex x y)
    (A : MvPolynomial (Fin 2) ℂ) : is_integral_over_complex x (aeval ![x, y] A) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold is_integral_over_complex at hy ⊢
  have hx : IsIntegral (Polynomial ℂ) x := by
    have : algebraMap (Polynomial ℂ) L Polynomial.X = x := by simp [RingHom.algebraMap_toAlgebra]
    rw [← this]
    exact isIntegral_algebraMap
  induction A using MvPolynomial.induction_on with
  | C q =>
    have : algebraMap (Polynomial ℂ) L (Polynomial.C q) =
        aeval ![x, y] (C q : MvPolynomial (Fin 2) ℂ) := by
      simp [RingHom.algebraMap_toAlgebra]
    rw [← this]
    exact isIntegral_algebraMap
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul]
    refine hp.mul ?_
    fin_cases i <;> simpa

theorem relation_closed_under_mul {L : Type} [Field L] [Algebra ℂ L] {x e e' : L} (h : is_integral_over_complex x e)
    (h' : is_integral_over_complex x e') : is_integral_over_complex x (e * e') := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold is_integral_over_complex at h h' ⊢
  exact h.mul h'

theorem relation_closed_under_pow {L : Type} [Field L] [Algebra ℂ L] {x e : L} (h : is_integral_over_complex x e) (k : ℕ) :
    is_integral_over_complex x (e ^ k) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold is_integral_over_complex at h ⊢
  exact h.pow k

theorem polynomial_identities_condition_from_valuation_data {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7} {ϖ : L}
    {ε : Fin 4 → Fin 7 → L} (hP : CoveringStructure n c f Φ L x y) (hT : prefix_filter_set f x T) (hI : approximation_existence_property_integral_construction_framework Φ f x T)
    (h_conditional_b : refined_division_with_approximation n f x y T) (hN : multivariate_to_univariate_degree_bound n f x y) (hA : auxiliary_polynomial_existence_integral_construction_framework n f x y T cl) (is_open_n : bivariate_to_univariate_factorization n x y)
    (hp : special_elements_existence n f x y T cl ϖ ε) : polynomial_identities_condition n f x y ϖ ε := by
  obtain ⟨A, auxiliary_result, h_poly_coeff_nonneg, hAv⟩ := hA
  obtain ⟨U, r, hr, h_val_bound_23, h_all_in_weight_le, h_r_bound⟩ := is_open_n A h_poly_coeff_nonneg
  obtain ⟨h_rho_in_i, ⟨h_lower_bound_4, preirreducible_witness, boolean_component_weight_2⟩, -, hε, boolean_component_weight⟩ := hp
  obtain ⟨hn, hDA, h_arith_bounds, h_bound_4_2, h_arith_bounds_2, h_n_inl⟩ := arithmetic_bounds_chain auxiliary_result hP.cover.1.2.1
  have hAI : is_integral_over_complex x (aeval ![x, y] A) := relation_closed_under_aeval (covering_structure_implies_integrality hP) A
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp at auxiliary_result
  have hfm : f.map (Int.castRingHom ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).2 rational_in_zmultiples_implies_zero
  have h_map_tau_fixed : Polynomial.aeval x (f.map (Int.castRingHom ℂ)) = Polynomial.aeval x f := by
    rw [← algebraMap_int_eq]
    exact Polynomial.aeval_map_algebraMap ℂ x f
  have key : ∀ i a, ∃ e0 e1 : L, good_pair_condition_integral_construction_framework n f x y e0 ∧ good_pair_condition_integral_construction_framework n f x y e1 ∧
      ε i a * aeval ![x, y] A = ϖ ^ (quadratic_growth_bound_diophantine_approximation_framework_3 n / index_divisor a) * e0 + Polynomial.aeval x f ^ quadratic_growth_bound_diophantine_approximation_framework_3 n * e1 := by
    intro i a
    obtain ⟨coeff_in_filter, ⟨h_par, hPε, h_bound_11⟩, -⟩ := hε i a
    have hm1 : 1 ≤ index_divisor a := by fin_cases a <;> simp [index_divisor]
    have h_iterate_bound_3 : index_divisor a ≤ 7 := by fin_cases a <;> simp [index_divisor]
    have h_base_bound : 84 ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n := by unfold quadratic_growth_bound_diophantine_approximation_framework_3; omega
    generalize hk : quadratic_growth_bound_diophantine_approximation_framework_3 n / index_divisor a = k
    have from_membership : 1 ≤ k := by
      rw [← hk]
      exact (Nat.le_div_iff_mul_le hm1).2 (by omega)
    have transition_bound : k ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n := hk ▸ Nat.div_le_self _ _
    have h_eval_eq_one : exists_bounded_mv_poly_rep n f x y (k * (30 * n ^ 4)) (ϖ ^ k) := by
      refine hN (ϖ ^ k) (relation_closed_under_pow h_rho_in_i k)
        ((f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2 * (k - 1))) (h_lower_bound_4 ^ k) _
        (pow_ne_zero _ hfm) ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ preirreducible_witness)) ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [map_pow, boolean_component_weight_2, map_pow, h_map_tau_fixed, Nat.add_sub_cancel]
      ring
    have h_is_unit_2 : exists_bounded_mv_poly_rep n f x y (1600 * n ^ 4 + A.totalDegree) (ε i a * aeval ![x, y] A) :=
      ⟨h_par * A, (totalDegree_mul _ _).trans (Nat.add_le_add_right hPε _),
        by rw [map_mul, h_bound_11]; ring⟩
    have hsum : 1600 * n ^ 4 + A.totalDegree + k * (30 * n ^ 4) ≤ 10 ^ 5 * n ^ 6 := by
      have h_lower_bound_l : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
      have h_k_pow_six_le : k * (30 * n ^ 4) ≤ 7560 * n ^ 6 := by
        calc k * (30 * n ^ 4) ≤ (252 * n ^ 2) * (30 * n ^ 4) :=
              Nat.mul_le_mul_right _ (transition_bound.trans h_n_inl)
          _ = 7560 * n ^ 6 := by ring
      omega
    have complex_sign_to_zmod2 : ∀ v ∈ T, ε i a * aeval ![x, y] A = 0 ∨
        (ϖ ^ k ≠ 0 ∧ valuation_int_part (v (ϖ ^ k)) ≤ valuation_int_part (v (ε i a * aeval ![x, y] A))) ∨
        ((quadratic_growth_bound_diophantine_approximation_framework_3 n : ℕ) : ℤ) * valuation_int_part (v (Polynomial.aeval x f)) ≤ valuation_int_part (v (ε i a * aeval ![x, y] A)) := by
      intro v h_intro_28
      by_cases hu : ε i a * aeval ![x, y] A = 0
      · exact Or.inl hu
      right; left
      have h_eventually_ne : ε i a ≠ 0 := left_ne_zero_of_mul hu
      obtain ⟨deficiency_eq_one, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := boolean_component_weight v h_intro_28
      have h_int_valuation_eq : v ϖ ≠ 0 := by
        intro h
        rw [h] at deficiency_eq_one
        simp [valuation_int_part] at deficiency_eq_one
      have varpi_ne_zero : ϖ ≠ 0 := (Valuation.ne_zero_iff v).1 h_int_valuation_eq
      refine ⟨pow_ne_zero _ varpi_ne_zero, ?_⟩
      have pos_log_bound : theory_with_continuous_lub ℂ v := ((hT v).1 h_intro_28).1
      rw [map_pow, valuation_pow_additive_integral_construction_framework h_int_valuation_eq, deficiency_eq_one, map_mul,
        valuation_mul_additive_integral_construction_framework_3 ((Valuation.ne_zero_iff v).2 h_eventually_ne) ((Valuation.ne_zero_iff v).2 h_poly_coeff_nonneg)]
      have hε0 : 0 ≤ valuation_int_part (v (ε i a)) := valuation_int_part_nonneg_for_unit_bound pos_log_bound (hI.1 v h_intro_28 _ coeff_in_filter)
      have integral_sq_bound := hAv v h_intro_28
      by_cases hc : cl v = (i, a)
      · rw [hc] at integral_sq_bound
        simp only at integral_sq_bound
        rw [hk] at integral_sq_bound
        push_cast
        linarith
      · rcases (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat i a).2 hc with h | h
        · exact absurd h h_eventually_ne
        · have hk' : (k : ℤ) ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n := by exact_mod_cast transition_bound
          have : (0 : ℤ) ≤ ((quadratic_growth_bound_diophantine_approximation_framework_3 n / index_divisor (cl v).2 : ℕ) : ℤ) := by positivity
          push_cast
          linarith
    obtain ⟨e0, e1, he0, he1, he⟩ := h_conditional_b _ _ (relation_closed_under_mul coeff_in_filter hAI)
      (relation_closed_under_pow h_rho_in_i k) (quadratic_growth_bound_diophantine_approximation_framework_3 n) _ _ h_is_unit_2 h_eval_eq_one le_rfl hsum complex_sign_to_zmod2
    exact ⟨e0, e1, he0, he1, he⟩
  choose schwarz_lemma_monotonicity weighted_finsupp_sum_def h_e_eq_zero fourier_parity hE using key
  refine ⟨A, U, r, fun i a j => ![schwarz_lemma_monotonicity i a, weighted_finsupp_sum_def i a] j, ?_, h_arith_bounds, h_all_in_weight_le.trans h_bound_4_2, auxiliary_result, hr,
    h_r_bound.trans h_arith_bounds_2, h_val_bound_23, ?_⟩
  · intro i a j
    fin_cases j
    · exact h_e_eq_zero i a
    · exact fourier_parity i a
  · intro i a
    simpa using hE i a

end integral_construction_framework

theorem frame_rational_bounded_height_unconditional : analytic_inequality_bounds := by
  intro n c f Φ L _ _ x y hP h_extra_17
  obtain ⟨T, cl, hT, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hs⟩ := h_extra_17
  have hA := integral_construction_framework.construction_implies_relation_and_property hP
  have hD := integral_construction_framework.hP_implies hP
  obtain ⟨hR, hN⟩ := integral_construction_framework.field_main_conclusion_degree_bounds hP hA.1 hD
  obtain ⟨hW, is_open_n⟩ := integral_construction_framework.field_condition_implies_both_predicates hP
  have hM := integral_construction_framework.field_condition_implies_valuation_conclusion hP hT
  obtain ⟨hfx, hI0, r_nonneg, fraction_surj⟩ := integral_construction_framework.valuation_set_properties_under_condition hP hT
  have hI : integral_construction_framework.approximation_existence_property_integral_construction_framework Φ f x T := ⟨hI0, r_nonneg, integral_construction_framework.simultaneous_approximation_full hT hfx hM hI0 r_nonneg fraction_surj⟩
  have hres := integral_construction_framework.valuation_linear_dependence_bound hP hT hI
  have hm : integral_construction_framework.valuation_classification_property c x y T cl := fun v boolean_component_weight => ⟨nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat v boolean_component_weight, hres v boolean_component_weight⟩
  have hC := integral_construction_framework.valuation_bound_implies_main_conclusion hP hT hm hs
  obtain ⟨h_conditional_b, ϖ, ε, hp⟩ := integral_construction_framework.main_existence_theorem_integral_construction_framework hP hT hM hI hR hN hW cl
  exact hA.2 ⟨ϖ, ε, hp.2.2.1, fun i a => (hp.2.2.2.1 i a).2.2,
    integral_construction_framework.auxiliary_system_condition_from_valuation_data hP hT hm hI h_conditional_b hN hp, integral_construction_framework.polynomial_identities_condition_from_valuation_data hP hT hI h_conditional_b hN hC is_open_n hp⟩

end bounded_height_framework.valuation_dichotomy_main.Field
