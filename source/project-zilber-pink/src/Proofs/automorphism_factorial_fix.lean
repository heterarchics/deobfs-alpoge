import Mathlib
import Proofs.galois_fixed_integrality

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework.main_hypotheses_bundle_automorphic_transfer_framework_2
open Polynomial

theorem ring_aut_factorial_fixes_algebraic (R : ℕ) (a : ℂ) (ha : vanishing_ideal_cone_geometry R a) (σ : ℂ ≃+* ℂ) : (σ ^ R.factorial) a = a := by
  classical
  obtain ⟨P, p0, d, -, e⟩ := ha
  let S : Finset ℂ := (P.aroots ℂ).toFinset
  have mem : ∀ z, z ∈ S ↔ aeval z P = 0 := fun z => by
    simp only [S, Multiset.mem_toFinset, mem_aroots', ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℤ ℂ).injective_int, p0,
      not_false_eq_true, true_and]
  have card : S.card ≤ R := by
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((natDegree_map_le).trans d))
  refine almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit.affine_transform card (fun z m => ?_) ((mem a).2 e)
  rw [mem] at m ⊢
  have : σ (aeval z P) = aeval (σ z) P := (aeval_algHom_apply ((σ : ℂ →+* ℂ).toIntAlgHom) z P).symm
  rw [← this, m, map_zero]

theorem adjoin_power_automorphism_fixes : adjoin_power_automorphism_condition := by
  intro R a ha σ x hx
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℚ) x).1 hx
  rw [map_div₀, almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit.aeval_eigenvalue_map, almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit.aeval_eigenvalue_map, ring_aut_factorial_fixes_algebraic R a ha σ]

end fast_growing_bounds_algebraic.bounded_field_degree_framework.main_hypotheses_bundle_automorphic_transfer_framework_2
