import Proofs.galois_stabilizer_p_adic

namespace ring_automorphism_lifting.K

open Complex ComplexConjugate
open galois_stabilizer_arithmetic
variable {κ N : ℕ}
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)] {φ : ∀ j, ℂ → d j → ℂ}
namespace transfer_principle_families

theorem integral_element_in_tensor_image (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ y, ι y = x := by
  obtain ⟨p, p0, hp⟩ := h
  refine (IsAlgClosed.splits (p.map (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic))).mem_range_of_isRoot
    (Polynomial.map_ne_zero p0) ?_
  rwa [Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℚ ℂ), Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap]

end transfer_principle_families

open transfer_principle_families
end ring_automorphism_lifting.K
