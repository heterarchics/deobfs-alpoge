import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Mathlib

set_option linter.unusedSectionVars false
namespace galois_stabilizer_arithmetic

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω]
namespace padic_norm_unit_ideal

omit [IsUltrametricDist Ω] in
theorem val_top_determinant_bound {p q : Ω} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (h : ‖p * q‖ = 1) : ‖p‖ = 1 := by
  rw [norm_mul] at h
  have := norm_nonneg p
  have := norm_nonneg q
  nlinarith

end padic_norm_unit_ideal

open padic_norm_unit_ideal
end galois_stabilizer_arithmetic
