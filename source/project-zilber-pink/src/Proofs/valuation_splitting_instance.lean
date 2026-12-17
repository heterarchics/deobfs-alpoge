import Proofs.valuation_proximity_bound
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
open Polynomial
section section_start_23
variable {K : Type} [Field K] (v : Val K)
variable {n : ℕ} (L : structure_alt_jac n)
variable [CharZero K]
end section_start_23
theorem valuation_splitting_from_sc_instance [fast_growing_bounds_algebraic.T.Sc] : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.axiom_set_for_main_theorem := by
  intro c
  refine ⟨4 * c, fun n L K _ _ v b ok h hz hb S => ?_⟩
  classical
  obtain ⟨bound_iterated, hinv⟩ := implies_bound_weight_decomposition_proximity v L ok
  have index_three : (0 : ℝ) ≤ b := by linarith
  have hA : lifting_condition_integrality_embedding_bounded v b (ad L K h) := ad_preserves v L index_three hb
  refine ⟨aeval (ad L K h) (lagrange_basis_polynomial_weight_decomposition_proximity (Finset.Icc (-(c : ℤ)) c) ((Finset.Icc (-(c : ℤ)) c).filter (· ∈ S))),
    Polynomial.aeval_mem_adjoin_singleton ℚ _, ?_, ?_⟩
  · rw [lagrange_basis_polynomial_weight_decomposition_proximity, map_sum]
    refine Finset.sum_induction _ (lifting_condition_integrality_embedding_bounded v (b ^ (4 * c))) (fun _ _ p q => p.add q) (fun _ _ => by simp [pow_nonneg index_three])
      fun i hi => ?_
    have h_upper_bound_12 : i ∈ Finset.Icc (-(c : ℤ)) c := (Finset.mem_filter.1 hi).1
    have card : ((Finset.Icc (-(c : ℤ)) c).erase i).card = 2 * c := by
      rw [Finset.card_erase_of_mem h_upper_bound_12, Int.card_Icc]; omega
    have := product_bound_weight_decomposition_proximity v (mul_nonneg index_three index_three) (ad L K h) ((Finset.Icc (-(c : ℤ)) c).erase i) _ fun j hj => by
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      have radical_mem := Finset.mem_Icc.1 (Finset.mem_erase.1 hj).2
      have mem_icc := Finset.mem_Icc.1 h_upper_bound_12
      exact lagrange_factor v bound_iterated hA (hinv (i - j) (sub_ne_zero.2 (Ne.symm hji)) (by omega))
    rwa [card, ← sq, ← pow_mul, show 2 * (2 * c) = 4 * c by ring] at this
  · intro i y hy
    by_cases hI : i ∈ Finset.Icc (-(c : ℤ)) c
    · have hy' : ad L K h *ᵥ y = ((i : ℤ) : K) • y := by simpa using Module.End.mem_eigenspace_iff.1 hy
      rw [eigenvector_aeval_weight_decomposition_proximity hy', lagrange_basis_eval_kronecker _ _ (Finset.filter_subset  _ _) hI]
      constructor
      · intro hs; rw [if_pos (Finset.mem_filter.2 ⟨hI, hs⟩), one_smul]
      · intro hs; rw [if_neg (fun m => hs (Finset.mem_filter.1 m).2), zero_smul]
    · have : y = 0 := wt_vanishes_outside_range L hz (by simpa using hI) hy
      subst this; simp
end almost_complex_lattice_automorphic.weight_decomposition_proximity
