module
public import Proofs.weierstrass_p_duplication
public import Proofs.valuation_torsion_bounds

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private theorem torsion_point_lattice_membership_j_invariant_torsion {M : PeriodPair} {m : ℕ} {a : lattice_comap_mul M m} :
    a ∈ lattice_as_add_subgroup_of_mdivision M m ↔ (a : ℂ) ∈ M.lattice :=
  Iff.rfl

private theorem scalar_mult_torsion_in_subgroup (M : PeriodPair) (m : ℕ) (a : lattice_comap_mul M m) :
    m • a ∈ lattice_as_add_subgroup_of_mdivision M m := by
  rw [torsion_point_lattice_membership_j_invariant_torsion]
  have h := a.2
  simp only [lattice_comap_mul, AddSubgroup.mem_comap, AddMonoidHom.coe_mulLeft] at h
  simpa [nsmul_eq_mul] using h

private theorem discriminant_valuation_unit (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hΔ : weierstrass_discriminant_valuation_height_bounds_5 M = 1) :
    v ((⟨M.g₂, hg₂⟩ : K) ^ 3 - 27 * ⟨M.g₃, hg₃⟩ ^ 2) = 1 := by
  have : ((⟨M.g₂, hg₂⟩ : K) ^ 3 - 27 * ⟨M.g₃, hg₃⟩ ^ 2) = 1 := by
    apply Subtype.ext
    have h_exp_lower_bound : ((27 : K) : ℂ) = 27 := by norm_cast
    simpa [weierstrass_discriminant_valuation_height_bounds_5, h_exp_lower_bound] using hΔ
  rw [this, map_one]

theorem division_polynomial_valuation_bound_j_invariant_torsion (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (v_le_one : v ⟨M.g₃, hg₃⟩ ≤ 1)
    {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : lattice_comap_mul M m} (ha : (a : ℂ) ∉ M.lattice) :
    v (weierstrass_p_into_subfield M K m a) ≤ 1 := by
  exact (weierstrass_p_torsion_rationality M K hK hg₂ hg₃).valuation_bound_on_smul v h2 hv₂ v_le_one hm
    (torsion_point_lattice_membership_j_invariant_torsion.not.2 ha) (scalar_mult_torsion_in_subgroup M m a)

theorem division_polynomial_difference_valuation (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (v_le_one : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : weierstrass_discriminant_valuation_height_bounds_5 M = 1) {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a b : lattice_comap_mul M m}
    (ha : (a : ℂ) ∉ M.lattice) (hb : (b : ℂ) ∉ M.lattice) (hab : (a : ℂ) - b ∉ M.lattice)
    (hab' : (a : ℂ) + b ∉ M.lattice) : v (weierstrass_p_into_subfield M K m a - weierstrass_p_into_subfield M K m b) = 1 := by
  refine (weierstrass_p_torsion_rationality M K hK hg₂ hg₃).valuation_j_minus_1728 v h2 hv₂ v_le_one
    (discriminant_valuation_unit M K v hg₂ hg₃ hΔ) hm (torsion_point_lattice_membership_j_invariant_torsion.not.2 ha)
    (torsion_point_lattice_membership_j_invariant_torsion.not.2 hb) (scalar_mult_torsion_in_subgroup M m a) (scalar_mult_torsion_in_subgroup M m b) ?_ ?_
  · rw [torsion_point_lattice_membership_j_invariant_torsion]; simpa using hab
  · rw [torsion_point_lattice_membership_j_invariant_torsion]; simpa using hab'

theorem division_polynomial_double_valuation (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (v_le_one : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : weierstrass_discriminant_valuation_height_bounds_5 M = 1) {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : lattice_comap_mul M m} (ha : (a : ℂ) ∉ M.lattice)
    (h_abs_bound_2 : 2 * (a : ℂ) ∉ M.lattice) : v (deriv_weierstrass_p_into_subfield M K m a) = 1 := by
  refine (weierstrass_p_torsion_rationality M K hK hg₂ hg₃).valuation_Y_eq_one v h2 hv₂ v_le_one
    (discriminant_valuation_unit M K v hg₂ hg₃ hΔ) hm (torsion_point_lattice_membership_j_invariant_torsion.not.2 ha)
    (scalar_mult_torsion_in_subgroup M m a) ?_
  rw [torsion_point_lattice_membership_j_invariant_torsion]; simpa [two_mul] using h_abs_bound_2

theorem division_polynomial_half_lattice_valuation (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (v_le_one : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : weierstrass_discriminant_valuation_height_bounds_5 M = 1) {m : ℕ}
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : lattice_comap_mul M m}
    (ha : (a : ℂ) ∉ M.lattice) (h_abs_bound_2 : 2 * (a : ℂ) ∈ M.lattice) :
    v (12 * weierstrass_p_into_subfield M K m a ^ 2 - ⟨M.g₂, hg₂⟩) = 1 := by
  refine (weierstrass_p_torsion_rationality M K hK hg₂ hg₃).valuation_X_sq_eq_one v h2 hv₂ v_le_one
    (discriminant_valuation_unit M K v hg₂ hg₃ hΔ) (torsion_point_lattice_membership_j_invariant_torsion.not.2 ha) ?_
  rw [torsion_point_lattice_membership_j_invariant_torsion]; simpa [two_mul] using h_abs_bound_2

end valuation_height_bounds_4.entropy_structure
