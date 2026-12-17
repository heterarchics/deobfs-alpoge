module
public import Proofs.additive_combinatorics_sieve_6
public import Proofs.galois_element_prescribed_degree
public import Proofs.upper_bound_existence
public import Proofs.galois_field_data_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

structure field_arithmetic_degree_condition : Prop where
  arith : ∃ A : matroid_structure_entropy_decomposition_determinant_3, sup_preservation_prop A ∧ frobenius_compatible A
  degree : ∀ A : matroid_structure_entropy_decomposition_determinant_3, Nonempty (entropy_structure A)
  f_prime_additive : ∀ (A : matroid_structure_entropy_decomposition_determinant_3) (d : entropy_structure A), d.good_curve_structure 2000
  implies_cohomological_bound_hypotheses_3 : prime_interval_and_condition_prop
  baseChange : galois_lattice_correspondence_property

def unbounded_heights_exist (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∀ c₀ : ℝ, ∃ w : main_construction_data_additive_combinatorics_sieve L, c₀ ≤ w.supported_by_K_only

theorem field_condition_implies_unbounded_heights (h : field_arithmetic_degree_condition) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : unbounded_heights_exist L := by
  classical
  intro c₀
  obtain ⟨A, hA, hF⟩ := h.arith
  obtain ⟨d⟩ := h.degree A
  obtain ⟨H, -, -⟩ := galois_field_element_existence_with_prescribed_degree L A d (h.f_prime_additive A d) hA hF h.baseChange
  obtain ⟨supported_by_K_only, m0, hle, h_closed_bound⟩ := H.exists_upper_bound_for_c0 c₀
  have hK : ∀ P : Nat.Primes, ∃ α : algebraic_closure_zmod P, α ≠ 0 ∧ α ≠ 1 := fun P => by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algebraic_closure_zmod P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    exact ⟨α, hα⟩
  let core : ∀ P : Nat.Primes, Core (H.A.res P) := fun P => (core_nonempty_probabilistic_independence_bounds_3 (hK P) (H.A.res P)).some
  let digits : ∀ P : Nat.Primes, dense_data_structure (p := (P : ℕ)) (core P).W' := fun P =>
    (dirichlet_data_nonempty (W := (core P).W')).some
  have hE : ∀ P : Nat.Primes, P ∉ (∅ : Set Nat.Primes) := fun P hP => hP
  refine ⟨
    { tomasking_structure := H
      supported_by_K_only := supported_by_K_only
      m0 := m0
      entropy_admissible := h_closed_bound
      implies_cohomological_bound_hypotheses_3 := h.implies_cohomological_bound_hypotheses_3
      core := core
      digits := digits
      sys := fun P hP => (entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_existence (digits P) hP).some
      multiplicative_submultiplicative := ∅
      good_func_indep := fun P hP => absurd hP (hE P)
      ι := fun P hP => absurd hP (hE P)
      ring_hom_map := fun P hP => absurd hP (hE P)
      galois_approximation_bound := fun P hP => absurd hP (hE P)
      iota_def := fun P hP => absurd hP (hE P) }, hle⟩

end additive_combinatorics_sieve.Field.field_galois_approximation
