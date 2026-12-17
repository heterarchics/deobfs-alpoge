import Proofs.flat_derivation_extension

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.exponential_series_and_frame_derivations

open PowerSeries Finset

variable {R : Type} [CommRing R] [Algebra ℚ R]

noncomputable def exponential_power_series_exponential_series_and_frame_derivations (T : R →+ R) (f : R) : PowerSeries R :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • T^[n] f

theorem exponential_series_coeff (T : R →+ R) (f : R) (n : ℕ) :
    coeff n (exponential_power_series_exponential_series_and_frame_derivations T f) = ((n.factorial : ℚ)⁻¹) • T^[n] f :=
  coeff_mk _ _

theorem exponential_series_constant_term (T : R →+ R) (f : R) : constantCoeff (exponential_power_series_exponential_series_and_frame_derivations T f) = f := by
  rw [← coeff_zero_eq_constantCoeff_apply, exponential_series_coeff]
  simp

omit [Algebra ℚ R] in
theorem iterate_leibniz_rule (A T : R →+ R) (h : ∀ f g, T (f * g) = A f * g + f * T g) (n : ℕ) (f g : R) :
    T^[n] (f * g) = ∑ p ∈ antidiagonal n, n.choose p.1 • (A^[p.1] f * T^[p.2] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum, sum_antidiagonal_choose_succ_nsmul
      (fun i j => A^[i] f * T^[j] g)]
    simp only [map_nsmul, h, Function.iterate_succ_apply', smul_add, sum_add_distrib]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hp).symm]

theorem exponential_series_product_rule (A T : R →+ R) (h : ∀ f g, T (f * g) = A f * g + f * T g) (f g : R) :
    exponential_power_series_exponential_series_and_frame_derivations T (f * g) = exponential_power_series_exponential_series_and_frame_derivations A f * exponential_power_series_exponential_series_and_frame_derivations T g := by
  ext n
  rw [coeff_mul, exponential_series_coeff, iterate_leibniz_rule A T h, smul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨i, j⟩ := p
  have hij : i + j = n := mem_antidiagonal.mp hp
  subst hij
  rw [exponential_series_coeff, exponential_series_coeff, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  have h1 : (i + j).choose i * i.factorial * j.factorial = (i + j).factorial := by
    rw [Nat.choose_symm_add]; exact Nat.add_choose_mul_factorial_mul_factorial i j
  have hi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  have hn : ((i + j).factorial : ℚ) ≠ 0 := by positivity
  field_simp
  exact_mod_cast h1

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.exponential_series_and_frame_derivations
