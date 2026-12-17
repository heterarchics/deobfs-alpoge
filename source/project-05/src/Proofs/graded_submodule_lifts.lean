module
public import Proofs.covering_data_structure

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace covering_data_structure_derivation_height_main
variable (F : covering_data_structure_derivation_height_main ρ)

def modular_form_existence_from_growth (n : ℕ) : Submodule k (MvPolynomial (Fin (r + 1)) k) where
  carrier := {q | ∃ p : MvPolynomial (Fin (F.r₁ + 1)) k, p.IsHomogeneous n ∧
    aeval F.Φ p - q ∈ Ideal.span (Set.range ρ)}
  add_mem' := by
    rintro q q' ⟨p, hp, h⟩ ⟨p', hp', h'⟩
    refine ⟨p + p', hp.add hp', ?_⟩
    rw [map_add]
    convert (Ideal.span (Set.range ρ)).add_mem h h' using 1
    ring
  zero_mem' := ⟨0, isHomogeneous_zero _ _ _, by simp⟩
  smul_mem' := by
    rintro c q ⟨p, hp, h⟩
    refine ⟨c • p, (homogeneousSubmodule _ k n).smul_mem c hp, ?_⟩
    rw [map_smul, ← smul_sub, smul_eq_C_mul]
    exact (Ideal.span (Set.range ρ)).mul_mem_left _ h

theorem graded_piece_mul_bound (a b : ℕ) : F.modular_form_existence_from_growth a * F.modular_form_existence_from_growth b ≤ F.modular_form_existence_from_growth (a + b) := by
  rw [Submodule.mul_le]
  rintro q ⟨p, hp, h⟩ q' ⟨p', hp', h'⟩
  refine ⟨p * p', hp.mul hp', ?_⟩
  rw [map_mul]
  have : aeval F.Φ p * aeval F.Φ p' - q * q' =
      (aeval F.Φ p - q) * aeval F.Φ p' + q * (aeval F.Φ p' - q') := by ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h) (Ideal.mul_mem_left _ _ h')

theorem homogeneous_submodule_in_graded_piece_one : homogeneousSubmodule (Fin (r + 1)) k F.D ≤ F.modular_form_existence_from_growth 1 := by
  intro q hq
  rw [mem_homogeneousSubmodule] at hq
  rw [q.as_sum]
  refine Submodule.sum_mem _ fun ν hν => ?_
  have total_coeff_degree : ν.degree = F.D := by
    rw [Finsupp.degree_eq_weight_one]
    exact hq (mem_support_iff.mp hν)
  obtain ⟨p, hp, h⟩ := F.y_bound_implies_integral ν total_coeff_degree
  have hm : monomial ν (q.coeff ν) = q.coeff ν • monomial ν (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm]
  exact Submodule.smul_mem _ _ ⟨p, hp, h⟩

theorem fib_one_pow_le_fib_n (n : ℕ) : F.modular_form_existence_from_growth 1 ^ n ≤ F.modular_form_existence_from_growth n := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact ⟨1, isHomogeneous_one _ _, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    exact (mul_le_mul' ih le_rfl).trans (F.graded_piece_mul_bound n 1)

theorem homogeneous_preimage_modulo_ideal (n : ℕ) {q : MvPolynomial (Fin (r + 1)) k}
    (hq : q.IsHomogeneous (n * F.D)) : ∃ p : MvPolynomial (Fin (F.r₁ + 1)) k, p.IsHomogeneous n ∧
      aeval F.Φ p - q ∈ Ideal.span (Set.range ρ) := by
  have hle : homogeneousSubmodule (Fin (r + 1)) k (n * F.D) ≤ F.modular_form_existence_from_growth n := by
    rw [← homogeneousSubmodule_one_pow, mul_comm, pow_mul, homogeneousSubmodule_one_pow]
    have house_pow_le_pow_house : ∀ m : ℕ, homogeneousSubmodule (Fin (r + 1)) k F.D ^ m ≤ F.modular_form_existence_from_growth 1 ^ m := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul' ih F.homogeneous_submodule_in_graded_piece_one
    exact (house_pow_le_pow_house n).trans (F.fib_one_pow_le_fib_n n)
  exact hle hq

end covering_data_structure_derivation_height_main
end valuation_height_bounds_4.derivation_height_main
