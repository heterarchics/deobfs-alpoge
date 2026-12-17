module

public import Proofs.lattice_norm_identity
public import Proofs.quadratic_form_sum_bounds

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace modular_forms_q_expansion

theorem sum_bound_modular_fundamental_domain {m : ℕ} (hm : 0 < m) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hτ2 : τ.im ≤ 2) :
    ∑ x ∈ divisors_antidiagonal_triple_set m, sup_im_sl2z_orbit (triple_to_upper_half_plane x τ) ≤
      10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) := by
  classical
  have key : ∀ x ∈ divisors_antidiagonal_triple_set m, ∃ w : ℤ × ℤ, w ≠ 0 ∧
      sup_im_sl2z_orbit (triple_to_upper_half_plane x τ) * ‖(w.1 : ℂ) * (x.1 * τ + x.2.1) + w.2 * x.2.2‖ ^ 2 =
        m * τ.im := by
    intro x hx
    obtain ⟨c, e, hce, h⟩ := lattice_norm_squared_identity hx τ
    exact ⟨(c, e), hce, h⟩
  choose! w hw0 hw using key
  have hpos : (0 : ℝ) < m * τ.im := mul_pos (by exact_mod_cast hm) τ.im_pos
  calc ∑ x ∈ divisors_antidiagonal_triple_set m, sup_im_sl2z_orbit (triple_to_upper_half_plane x τ)
      = ∑ x ∈ divisors_antidiagonal_triple_set m,
          m * τ.im / ‖((w x).1 : ℂ) * (x.1 * τ + x.2.1) + (w x).2 * x.2.2‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have kernel_nonzero : ‖((w x).1 : ℂ) * (x.1 * τ + x.2.1) + (w x).2 * x.2.2‖ ^ 2 ≠ 0 := by
          intro h0
          have := hw x hx
          rw [h0, mul_zero] at this
          exact hpos.ne' this.symm
        rw [eq_div_iff kernel_nonzero, hw x hx]
    _ ≤ 10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) :=
        sum_over_fundamental_domain_bound hm hτ hτ2 w hw0

end modular_forms_q_expansion
