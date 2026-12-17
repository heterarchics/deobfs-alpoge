import Proofs.diophantine_approx_bound_3
import Proofs.dependency_construction
import Proofs.diophantine_approximation_step
import Proofs.triangular_modular_transform
import Proofs.sieve_main_bounds
import Proofs.weight_sieve_bounds

namespace multivariate_polynomial_homogeneous.scale_params

theorem mod_pow_congruence_lift {N q k e : ℕ} {y y' : ℤ} (he : e ≤ k)
    (h : (q : ℤ) ^ e * y' ≡ y [ZMOD (N : ℤ)]) :
    (q : ZMod N) ^ k * ((y' : ℤ) : ZMod N) = ((y * (q : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
  have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
  push_cast at h₂ ⊢
  rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]

end multivariate_polynomial_homogeneous.scale_params
