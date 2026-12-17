import Proofs.diophantine_axiom_framework
import Proofs.finite_ideal_witness

set_option autoImplicit false

open MvPolynomial

namespace ideal_saturation_main_theorems

theorem uniform_boundedness_principle_holds : uniform_boundedness_principle := by
  intro ι _ Q mono h
  obtain ⟨S, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := derivation_frame_existence.finite_witness_polynomial_ideals.exp_linear_map (Φ := fun P u => ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (y : ι → F),
    (∀ R ∈ P, aeval y R = 0) → aeval y u ≠ 0 → Q c F y) fun K _ _ x t => (h K x t).imp fun u ⟨c, a, b⟩ => ⟨a, c, b⟩
  choose! c hc using s2
  obtain ⟨c', b⟩ := (s1.image c).bddAbove
  refine ⟨c', fun F _ _ y => ?_⟩
  obtain ⟨q, m, a, a'⟩ := main_theorem_chain_2_main_implication_chains F y
  exact mono _ _ (b ⟨q, m, rfl⟩) F y (hc q m F y a a')

end ideal_saturation_main_theorems
