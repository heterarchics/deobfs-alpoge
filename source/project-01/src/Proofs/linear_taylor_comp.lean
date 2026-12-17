module
public import Proofs.nonarchimedean_height_roots

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
namespace comp_linear_taylor
open Polynomial

variable {L : Type} [Field L]

theorem comp_linear_taylor_identity (g : L[X]) (a t : L) :
    g.comp (C a + C t * X) = (taylor a g).comp (C t * X) := by
  rw [taylor_apply, comp_assoc]
  congr 1
  simp only [add_comp, X_comp, C_comp]
  ring

theorem coeff_comp_linear_hasse_deriv (g : L[X]) (a t : L) (k : ℕ) :
    (g.comp (C a + C t * X)).coeff k = (hasseDeriv k g).eval a * t ^ k := by
  rw [comp_linear_taylor_identity, comp_C_mul_X_coeff, taylor_coeff]

theorem derivative_comp_linear_eval (g : L[X]) (a t b : L) :
    (derivative (g.comp (C a + C t * X))).eval b = t * (derivative g).eval (a + t * b) := by
  simp [derivative_comp, eval_comp]

theorem comp_linear_eval_one (g : L[X]) (x a : L) :
    (g.comp (C a + C (x - a) * X)).eval 1 = g.eval x := by
  simp [eval_comp]

end comp_linear_taylor

open Polynomial comp_linear_taylor in
theorem taylor_instance : comp_linear_taylor := by
  intro L _ w g x a hx hax box_extension_bound
  have ht : x - a ≠ 0 := sub_ne_zero.mpr hax.symm
  have hwt : 0 < w (x - a) := w.pos ht
  refine ⟨by rw [comp_linear_eval_one, hx], ?_, ?_, ?_, coeff_comp_linear_hasse_deriv g a (x - a)⟩
  · rw [derivative_comp_linear_eval]
    congr 2
    ring
  · intro h
    have := box_extension_bound x h
    rw [sub_self, map_zero] at this
    exact absurd this (not_le.mpr hwt)
  · intro b hb
    rw [derivative_comp_linear_eval] at hb
    have asymptotic_coefficient_limit : (derivative g).eval (a + (x - a) * b) = 0 := (mul_eq_zero.mp hb).resolve_left ht
    have h := box_extension_bound _ asymptotic_coefficient_limit
    have hx' : x - (a + (x - a) * b) = (x - a) * (1 - b) := by ring
    rw [hx', map_mul, w.map_sub 1 b] at h
    exact (le_mul_iff_one_le_right hwt).mp (by simpa using h)

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
