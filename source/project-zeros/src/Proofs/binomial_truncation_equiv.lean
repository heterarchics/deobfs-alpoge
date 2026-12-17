module
public import Proofs.weighted_sum_construction_3
public import Proofs.cone_construction_equidistribution
import Proofs.independence_factorization
import Proofs.equidistribution_density
import Proofs.independent_family_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.truncated_construction
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

theorem binomial_coprime_to_prime_power {P a k : ℕ} (hP : P.Prime) (hk : k ≤ a) (ha : a < P) (n : ℕ) :
    Nat.Coprime (a.choose k) (P ^ n) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hP.coprime_iff_not_dvd]
  intro h
  have hfac : a.choose k ∣ a.factorial :=
    Dvd.intro (k.factorial * (a - k).factorial) (by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk])
  have := (hP.dvd_factorial).1 (h.trans hfac)
  omega

def fin_shift_equiv (m k : ℕ) : Fin (m + 1) ≃ {a : Fin (m + k + 1) // k ≤ (a : ℕ)} where
  toFun l := ⟨⟨(l : ℕ) + k, by have := l.isLt; omega⟩, by simp⟩
  invFun a := ⟨(a.1 : ℕ) - k, by have := a.1.isLt; omega⟩
  left_inv l := by ext; simp
  right_inv a := by
    apply Subtype.ext
    apply Fin.ext
    have := a.2
    simp only
    omega

theorem preservation_of_under_truncation {P : Nat.Primes} {n m k : ℕ} (hP : m + k < (P : ℕ))
    {E : product_finite_type → Unit × Fin (m + k + 1) → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) : uniform_random_variable (restrict_fin_range k m E) := by
  have h1 := cone_construction_equidistribution.equidistribution_preserved_under_inclusion hE
  have h2 := split_preserves_property (e := fun (a : Fin (m + k + 1)) ω => E ω ((), a)) h1 fun a => k ≤ (a : ℕ)
  have h3 := independent_family_measure.indep_fst h2
  let u : Fin (m + 1) → (ZMod ((P : ℕ) ^ n))ˣ := fun l =>
    ZMod.unitOfCoprime (((l : ℕ) + k).choose k)
      (binomial_coprime_to_prime_power P.2 (by omega) (by have := l.isLt; omega) n)
  let e : ({a : Fin (m + k + 1) // k ≤ (a : ℕ)} → ZMod ((P : ℕ) ^ n)) ≃
      (Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) :=
    ((fin_shift_equiv m k).symm.arrowCongr (Equiv.refl _)).trans
      ((Equiv.piCongrRight fun l : Fin (m + 1) => Units.mulLeft (u l)).trans
        ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl _)))
  have h4 := entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties.indep_equiv_map h3 e
  convert h4 using 1
  funext o α
  obtain ⟨⟨⟩, l⟩ := α
  have hl : (l : ℕ) + k ≤ m + k := by have := l.isLt; omega
  simp [restrict_fin_range, truncation_cone_approximation.comp_2, hl, e, u, fin_shift_equiv, Equiv.uniqueProd]

theorem equivalence_of_truncated_construction {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (n : ℕ) (ϖ : ℝ≥0) {r m k : ℕ} (main_conjunction_third_group_holds : m + k = r) (g : Parameters) {f : ℕ → ℕ}
    (bilinear_form_neg_left : ∀ i, f i ≤ n) (P : Nat.Primes) (hP : r < (P : ℕ)) :
    Eqv (fun E : product_finite_type → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n) => build_W_prime_M_F_from_E (w := w) n ϖ m k g f P (restrict_fin_range k m E)) := by
  subst main_conjunction_third_group_holds
  intro γ E hE
  exact cone_construction_equidistribution.eqv_of_cone_construction_equidistribution_3 (w := w) n ϖ m k g bilinear_form_neg_left P γ (restrict_fin_range k m E) (preservation_of_under_truncation hP hE)

end spectral_character_approximation.normalization_structure.truncated_construction
