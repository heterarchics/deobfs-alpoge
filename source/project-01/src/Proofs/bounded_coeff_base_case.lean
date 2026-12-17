import Proofs.bounded_coeff_dependence
import Proofs.bounded_monomial_decomposition

set_option autoImplicit false
namespace derivation_frame_existence.primcodable_structure
open MvPolynomial Filter zero_sum_existence

theorem base_case_finite_dimensional : bounded_coefficient_characterization := by
  intro ι _ P b
  have z : ∀ (b : ℕ) (a : (Fin b → Option ι) → ℤ), over_implies a = ∑ w, monomial (ex w) (a w) := fun b a =>
    Finset.sum_congr rfl fun w _ => product_eval (a w) w
  have one : ∀ b, P.totalDegree ≤ b → (∀ α, (P.coeff α).natAbs ≤ b) → galois_setting b P := fun b d c => by
    obtain ⟨a, h, e⟩ := small P d c
    exact ⟨a, h, e.trans (z b a).symm⟩
  refine ⟨one b, eventually_atTop.2 ⟨P.totalDegree + ∑ α ∈ P.support, (P.coeff α).natAbs, fun b' h =>
    one b' ((Nat.le_add_right _ _).trans h) fun α => ?_⟩, fun h => ⟨fun b' l => ?_, ?_⟩⟩
  · by_cases m : α ∈ P.support
    · exact (Finset.single_le_sum (f := fun α => (P.coeff α).natAbs) (fun _ _ => Nat.zero_le _) m).trans
        ((Nat.le_add_left _ _).trans h)
    · rw [notMem_support_iff.1 m]
      exact Nat.zero_le _
  · induction b', l using Nat.le_induction with
    | base => exact h
    | succ n _ ih =>
      obtain ⟨a, ha, e⟩ := ih
      obtain ⟨a', ha', e'⟩ := hensel_derivative_val_one_factorization a ha
      exact ⟨a', ha', e.trans ((z n a).trans (e'.trans (z _ a').symm))⟩
  · obtain ⟨a, ha, e⟩ := h
    rw [e, z]
    exact ⟨degree_2 a, edge_length a ha _⟩

end derivation_frame_existence.primcodable_structure
