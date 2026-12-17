import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open Module lattice_reduction_core
open scoped Classical NNReal

theorem wronskian_decay_from_box_twist_condition : wronskian_decay_from_lattice_axioms := by
  intro cl Ω F _ _ _ _ X r e li h0
  have ker : ∀ f, X.D f = 0 → ∃ c, f = algebraMap Ω F c := fun f hf => by
    by_contra! c
    obtain ⟨D', hD⟩ := cl.exists_derivation_unit Ω F f c
    have := X.hD
    rw [cl.derivation_scaling_value Ω F D' X.D f hD] at this
    simp [hf] at this
  have key : ∀ (s : Finset (Fin r)) (v : Fin r → F), (∀ i < s.card, ∑ j ∈ s, X.D^[i] (e j) * v j = 0) →
      ∀ j ∈ s, v j = 0 := fun s => by
    induction s using Finset.strongInduction with
    | _ s ih =>
    intro v frame_derivative_formula j hj
    by_contra v0
    have h1 : ∀ i < s.card, ∑ l ∈ s, X.D^[i] (e l) * (v l / v j) = 0 := fun i hi => by
      simp only [← mul_div_assoc, ← Finset.sum_div, frame_derivative_formula i hi, zero_div]
    have h2 := ih _ (Finset.erase_ssubset hj) (fun l => X.D (v l / v j)) fun i hi => by
      rw [Finset.card_erase_of_mem hj] at hi
      have := congrArg X.D (h1 i (by omega))
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, mul_comm (v _ / v j),
        ← Function.iterate_succ_apply' X.D, h1 (i + 1) (by omega), add_zero, map_zero] at this
      rwa [Finset.sum_erase _ (by simp [v0])]
    have h3 : ∀ l, ∃ c, l ∈ s → v l / v j = algebraMap Ω F c := fun l => by
      by_cases c : l ∈ s.erase j
      · exact (ker _ (h2 l c)).imp fun _ h _ => h
      · exact ⟨1, fun h => by simp [show l = j by simpa [h] using c, v0]⟩
    choose c hc using h3
    have h4 := linearIndependent_iff'.1 li s c ((Finset.sum_congr rfl fun l hl => by
      rw [Algebra.smul_def, ← hc l hl, mul_comm]; rfl).trans (h1 0 (Finset.card_pos.2 ⟨j, hj⟩))) j hj
    simpa [h4, v0] using hc j hj
  obtain ⟨v, v0, frame_derivative_formula⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact v0 (funext fun j => key .univ v (fun i hi => congrFun frame_derivative_formula ⟨i, by simpa using hi⟩) j (Finset.mem_univ j))

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
