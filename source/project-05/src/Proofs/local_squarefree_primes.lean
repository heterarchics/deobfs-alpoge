module
public import Proofs.squarefree_counting_conjecture

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

private theorem coprime_prime_not_dvd {a : ℤ} {l : ℕ} (hl : l.Prime) (h : IsCoprime a l) : ¬ (l : ℤ) ∣ a := by
  intro hdvd
  have hu : IsUnit (l : ℤ) := h.isUnit_of_dvd' hdvd dvd_rfl
  exact hl.ne_one (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))

theorem local_squarefree_mod_primes_from_imo1974 : local_condition_implies := by
  intro f h l hl
  obtain ⟨a, hcop, hsq⟩ := h l hl
  exact ⟨a, coprime_prime_not_dvd hl hcop, hsq⟩

end bounded_height_framework.squarefree_value_density_3
