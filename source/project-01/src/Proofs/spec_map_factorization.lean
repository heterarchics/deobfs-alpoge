module
public import Proofs.polynomial_eval_divisibility
public import Proofs.bounded_coeff_finiteness

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.spec_map_vanishing
open Polynomial bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.height_bound_conjectures.uniform_filtration_lift_structure.bounded_coefficient_finiteness spec_evaluation_divisibility

variable {π S : Type} [Field S] {s : ℕ}

theorem spec_eq_map_aeval_split (p : π → S) (H : MvPolynomial (π ⊕ Fin s) ℤ) :
    spec p H = MvPolynomial.map (MvPolynomial.aeval p).toRingHom (split H) := by
  have h : (spec (s := s) p) = (MvPolynomial.map (MvPolynomial.aeval p).toRingHom).comp
      ((MvPolynomial.sumAlgEquiv ℤ (Fin s) π).toRingHom.comp (MvPolynomial.rename Sum.swap).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [spec]
    · intro v
      cases v <;> simp [spec]
  exact RingHom.congr_fun h H

theorem spec_map_zero_iff_coeff_vanishes (p : π → S) (F : (MvPolynomial (π ⊕ Fin s) ℤ)[X]) :
    F.map (spec p) = 0 ↔ ∀ k μ, MvPolynomial.aeval p ((split (F.coeff k)).coeff μ) = 0 := by
  constructor
  · intro h k μ
    have h1 := congrArg (fun q => (q.coeff k).coeff μ) h
    simpa [spec_eq_map_aeval_split, MvPolynomial.coeff_map] using h1
  · intro h
    ext k μ
    simpa [spec_eq_map_aeval_split, MvPolynomial.coeff_map] using h k μ

theorem spec_map_zero_factorization (F : (MvPolynomial (π ⊕ Fin s) ℤ)[X]) (r : ℕ) (hF : ∀ k, bounded_height_number_field_conditions r (F.coeff k)) :
    ∃ (κ : Type) (_ : Fintype κ) (E : κ → MvPolynomial π ℤ), (∀ i, bounded_height_number_field_conditions r (E i)) ∧
      ∀ (S : Type) [Field S] (p : π → S), F.map (spec p) = 0 ↔ ∀ i, MvPolynomial.aeval p (E i) = 0 := by
  classical
  refine ⟨Σ k : Fin (F.natDegree + 1), (split (F.coeff k)).support, inferInstance,
    fun i => (split (F.coeff i.1)).coeff i.2, fun i => split_preserves_bounded_coeff (hF _) _, fun S _ p => ?_⟩
  rw [spec_map_zero_iff_coeff_vanishes]
  constructor
  · intro h i
    exact h _ _
  · intro h k μ
    by_cases hk : k ≤ F.natDegree
    · by_cases hμ : μ ∈ (split (F.coeff k)).support
      · exact h ⟨⟨k, Nat.lt_succ_of_le hk⟩, ⟨μ, hμ⟩⟩
      · rw [MvPolynomial.notMem_support_iff.mp hμ, map_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
      simp [split]

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.spec_map_vanishing
