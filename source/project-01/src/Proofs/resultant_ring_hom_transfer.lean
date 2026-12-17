import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.lattice_fourier_sums
import Proofs.algebraic_independence_grid

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K

variable {k k' : Type} [Field k] [Field k'] {g r D : ℕ} {N : ℕ∞} {ζ : k}
namespace ring_hom_row_transfer

theorem row_ring_hom_commute (φ : k →+* k') {l : ℕ} (m : Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) (M) :
    row m (φ ζ) M = φ (row m ζ M) := by
  simp only [row, map_sum, map_zpow₀]

theorem linear_independence_transfer_ring_hom_row_transfer {κ I : Type} [Fintype κ] (φ : k →+* k') (P : I → Prop) (R : κ → I → k) (w : κ → k') :
    (∀ x : κ → k', (∀ i, P i → ∑ m, x m * φ (R m i) = 0) → ∑ m, x m * w m = 0) ↔
      ∀ x : κ → k, (∀ i, P i → ∑ m, x m * R m i = 0) → ∑ m, φ (x m) * w m = 0 := by
  classical
  refine ⟨fun h x a => h _ fun i p => ?_, fun h x a => ?_⟩
  · simpa only [map_sum, map_mul, map_zero] using congrArg φ (a i p)
  let _ := φ.toAlgebra
  let b := Basis.ofVectorSpace k k'
  let s := Finset.univ.biUnion fun m => (b.repr (x m)).support
  have e (m) : x m = ∑ j ∈ s, φ (b.repr (x m) j) * b j := by
    conv_lhs => rw [← b.linearCombination_repr (x m), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (s := s)
        (Finset.subset_biUnion_of_mem (fun m => (b.repr (x m)).support) (Finset.mem_univ m))
        (fun i a => a • b i)
        (fun _ _ => zero_smul _ _)]
    rfl
  have z (j) : ∑ m, φ (b.repr (x m) j) * w m = 0 := h _ fun i p => by
    have := congrArg (fun u => b.repr u j) (a i p)
    simp only [map_sum, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero,
      Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm (x m), show φ (R m i) * x m = R m i • x m from rfl, map_smul, Finsupp.smul_apply,
      smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl fun m _ => by rw [e m, Finset.sum_mul], Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← mul_zero (b j), ← z j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

end ring_hom_row_transfer

open ring_hom_row_transfer

theorem resultant_characterization (φ : k →+* k') {y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → k'} : bezout_coprime_data (φ ζ) D N y ↔
    ∀ l ≤ D, ∀ x : (Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) → k,
      (∀ M, ((∑ i, M i i).toNat : ℕ∞) ≤ N → ∑ m, x m * row m ζ M = 0) →
        ∑ m, φ (x m) * ∏ j, y (m j) = 0 := by
  simp only [bezout_coprime_data, row_ring_hom_commute φ]
  exact forall₂_congr fun l _ => linear_independence_transfer_ring_hom_row_transfer φ _ (fun m M => row m ζ M) _

theorem dynamical_system_structure.homogeneous_ideal_generation {e : k →+* ℂ} (h : e ζ = ex (1 / r ^ 2)) (d : 8 ∣ r) (z : r ≠ 0)
    {y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → k} (u : dynamical_system_structure e y) (D : ℕ) : bounded_matrix_structure (y · ≠ 0) ∧ bezout_coprime_data ζ D ⊤ y := by
  obtain ⟨c, Ω, c0, s, u⟩ := u
  refine ⟨?_, fun l _ x a => ?_⟩
  · exact fun b => (dual_basis_structure_galois_valuation_descent.nonvanishing_of_matrix_transformed_vector d z s b).imp fun b' k => ⟨k.1, fun o => k.2 (by rw [u, o, map_zero, mul_zero])⟩
  · have := (row_at_label z fun m => e (x m)).2 (fun M => by
      simpa only [map_sum, map_mul, map_zero, ← row_ring_hom_commute e, h] using congrArg e (a M le_top)) Ω s
    simp only [u, Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm _ (c ^ _),
      ← Finset.mul_sum, ← map_prod, ← map_mul, ← map_sum] at this
    exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c0))

theorem computable_degree_bound_for_algebraic_independence : ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = ex (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → k, bounded_matrix_structure (y · ≠ 0) →
      bezout_coprime_data ζ (D (g + r)) ⊤ y → dynamical_system_structure e y := dual_basis_structure_galois_valuation_descent.computable_degree_bound_for_algebraic_independence

end lattice_reindexing_linear_maps.K

end
