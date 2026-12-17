import Proofs.bounded_coeff_dependence
import Proofs.abs_value_log_height

namespace derivation_frame_existence.primcodable_structure
open MvPolynomial

theorem bounded_coefficients_imply_log_height_bound : bounded_coefficient_characterization → log_height_bounds_2 := by
  intro _ b ι K _ _ _ τ u v ⟨R, ⟨a, ha, e⟩, z, n, _⟩
  obtain ⟨p, q⟩ := product_ideal_membership_ideal_membership_bounds.ev τ u R
  refine product_ideal_membership_ideal_membership_bounds.from_avg (aeval fun o : Option ι => o.elim Polynomial.X (Polynomial.C ∘ τ) : MvPolynomial (Option ι) ℤ →ₐ[ℤ] Polynomial K).toRingHom C (fun o => o.elim 1 X) τ u
    (map_one _) (aeval_X _ _) (fun i => aeval_X _ _) a ha e (fun r => n (q.symm.trans ?_)) (p.trans z)
  rw [show aeval (fun o : Option ι => o.elim Polynomial.X (Polynomial.C ∘ τ)) R = 0 from r, Polynomial.derivative_zero, Polynomial.eval_zero]

end derivation_frame_existence.primcodable_structure
