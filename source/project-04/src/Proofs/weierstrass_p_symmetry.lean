module
public import Proofs.weierstrass_p_addition

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {L L' : PeriodPair} {s : Finset ℂ}

private lemma lattice_symmetry_existence (hs : lattice_coset_representatives L L' s) {t : ℂ} (ht : t ∈ s) :
    ∃ u ∈ s, -t - u ∈ L.lattice := by
  rcases hs.2.2.2 (-t) (neg_mem (hs.2.1 t ht).1) with h | h
  · exact absurd (by simpa using neg_mem h) (hs.2.1 t ht).2
  · exact h

private lemma weierstrass_p_negation_symmetry {t u : ℂ} (h : -t - u ∈ L.lattice) :
    L.weierstrassP u = L.weierstrassP t ∧ L.derivWeierstrassP u = -L.derivWeierstrassP t := by
  have e : u = -t - (-t - u) := by ring
  constructor
  · calc L.weierstrassP u = L.weierstrassP (-t - (-t - u)) := congrArg _ e
      _ = L.weierstrassP (-t) := L.weierstrassP_sub_coe (-t) ⟨-t - u, h⟩
      _ = L.weierstrassP t := L.weierstrassP_neg t
  · calc L.derivWeierstrassP u = L.derivWeierstrassP (-t - (-t - u)) := congrArg _ e
      _ = L.derivWeierstrassP (-t) := L.derivWeierstrassP_sub_coe (-t) ⟨-t - u, h⟩
      _ = -L.derivWeierstrassP t := L.derivWeierstrassP_neg t

private lemma weierstrass_p_deriv_sum_zero (hs : lattice_coset_representatives L L' s) (x : ℂ) :
    ∑ t ∈ s, L.derivWeierstrassP t / (2 * (x - L.weierstrassP t) ^ 2) = 0 := by
  have hodd : ∀ t u : ℂ, -t - u ∈ L.lattice →
      L.derivWeierstrassP u / (2 * (x - L.weierstrassP u) ^ 2) =
        -(L.derivWeierstrassP t / (2 * (x - L.weierstrassP t) ^ 2)) := by
    intro t u h
    obtain ⟨h₁, h₂⟩ := weierstrass_p_negation_symmetry h
    rw [h₁, h₂, neg_div]
  refine Finset.sum_involution (fun t ht ↦ (lattice_symmetry_existence hs ht).choose) ?_ ?_ ?_ ?_
  · intro t ht
    rw [hodd t _ (lattice_symmetry_existence hs ht).choose_spec.2, add_neg_cancel]
  · intro t ht kernel_nonzero heq
    have h := hodd t _ (lattice_symmetry_existence hs ht).choose_spec.2
    rw [heq] at h
    exact kernel_nonzero (by linear_combination h / 2)
  · intro t ht
    exact (lattice_symmetry_existence hs ht).choose_spec.1
  · intro t ht
    have hu := (lattice_symmetry_existence hs ht).choose_spec
    have fatou_component := (lattice_symmetry_existence hs hu.1).choose_spec
    refine hs.2.2.1 _ fatou_component.1 t ht ?_
    have e : (lattice_symmetry_existence hs hu.1).choose - t =
        (-(lattice_symmetry_existence hs ht).choose - t) -
          (-(lattice_symmetry_existence hs ht).choose - (lattice_symmetry_existence hs hu.1).choose) := by
      ring
    rw [e]
    refine L.lattice.sub_mem ?_ fatou_component.2
    convert hu.2 using 1
    ring

theorem weierstrass_p_substitution_formula (hs : lattice_coset_representatives L L' s)
    {z : ℂ} (hz : z ∉ L.lattice) (kernel_nonzero : ∀ t ∈ s, L.weierstrassP z ≠ L.weierstrassP t) :
    L'.weierstrassP z = partial_fraction_sum_j_invariant_torsion L.weierstrassP
      (fun t ↦ (4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) / 2)
      (fun t ↦ (12 * L.weierstrassP t ^ 2 - L.g₂) / 4) s (L.weierstrassP z) := by
  have log_height_bound : ∀ t ∈ s, L.weierstrassP (z - t) - L.weierstrassP t =
      ((4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) / 2 /
          (L.weierstrassP z - L.weierstrassP t) ^ 2 +
        (12 * L.weierstrassP t ^ 2 - L.g₂) / 4 / (L.weierstrassP z - L.weierstrassP t)) +
      L.derivWeierstrassP z *
        (L.derivWeierstrassP t / (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2)) := by
    intro t ht
    have h := sub_ne_zero.mpr (kernel_nonzero t ht)
    rw [weierstrass_p_addition_formula L hz (hs.2.1 t ht).2 (kernel_nonzero t ht)]
    field_simp
  rw [weierstrass_p_coset_decomposition hs, partial_fraction_sum_j_invariant_torsion, Finset.sum_congr rfl log_height_bound, Finset.sum_add_distrib,
    ← Finset.mul_sum, weierstrass_p_deriv_sum_zero hs, mul_zero, add_zero]

end valuation_height_bounds_4.entropy_structure
