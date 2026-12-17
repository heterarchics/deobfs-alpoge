import Proofs.galois_stabilizer_arithmetic

namespace null_theta_series_def

open Matrix Height
section
variable {g : ℕ} (Ω Ω' : Matrix (Fin g) (Fin g) ℂ)

noncomputable def null (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + (c.1 i : ℂ) / 8) ⬝ᵥ
    (Ω *ᵥ (fun i => n i + (c.1 i : ℂ) / 8) + fun i => (c.2 i : ℂ) / 4)))

end

end null_theta_series_def
