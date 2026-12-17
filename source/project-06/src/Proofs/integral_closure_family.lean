module

public import Proofs.factorization_triple_complex
public import Proofs.eta_product_ratio
public import Proofs.qexp_modular_form
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.Minpoly

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace modular_forms_q_expansion

theorem exists_integral_closure_family {m : ℕ} {x : ℕ × ℕ × ℕ}
    (hx : x ∈ divisors_antidiagonal_triple_set m) :
    ∃ c : ℕ → integralClosure ℤ ℂ,
      hasSum_qexp_modular_form m (m ^ 2) c fun τ ↦ e4_cubed_over_discriminant (triple_to_upper_half_plane x τ) := by
  obtain ⟨a, b, d⟩ := x
  obtain ⟨block_sign_matrix, hm, -⟩ := mem_factorization_set_iff.1 hx
  have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦ hm (by simp [← block_sign_matrix, h])
  have ha : 0 < a := Nat.pos_of_ne_zero fun h ↦ hm (by simp [← block_sign_matrix, h])
  have ham : a ≤ m := block_sign_matrix ▸ Nat.le_mul_of_pos_right a hd
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left ham 2)
  obtain ⟨c, -, -, hc⟩ := j_function_integer_coefficients
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d) with h_zeta_def
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  let z : integralClosure ℤ ℂ := ⟨ζ, hζ.isIntegral hd⟩
  let g : ℕ → ℕ := fun n ↦ a ^ 2 * n + r
  have hg : g.Injective := fun n k h ↦
    Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_right_cancel h)
  refine ⟨Function.extend g (fun n ↦ algebraMap ℤ _ (c n) * z ^ (b * (d - 1) + b * n)) 0,
    fun τ ↦ ?_⟩
  set T := Function.Periodic.qParam (m : ℝ) (τ : ℂ) with hT
  have hQ : Function.Periodic.qParam 1 (triple_to_upper_half_plane (a, b, d) τ : ℂ) = ζ ^ b * T ^ (a ^ 2) := by
    have unitary_inverse_product : (m : ℂ) = a * d := by exact_mod_cast block_sign_matrix.symm
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [factorization_triple_to_complex hx, h_zeta_def, hT]
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    rw [unitary_inverse_product]
    field_simp
    ring
  have h_transitive : ζ ^ (b * (d - 1)) * ζ ^ b = 1 := by
    rw [← pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd, pow_mul',
      hζ.pow_eq_one, one_pow]
  have hsum := (hc (triple_to_upper_half_plane (a, b, d) τ)).mul_left (ζ ^ (b * (d - 1)) * T ^ r)
  rw [← hg.hasSum_iff fun k hk ↦ by rw [Function.extend_apply' _ _ _ hk]; simp]
  convert hsum using 1
  · funext n
    simp only [Function.comp_apply, hg.extend_apply, hQ, g, z]
    simp [pow_add, pow_mul, mul_pow]
    ring
  · rw [hQ, hr, pow_add]
    linear_combination -(T ^ (a ^ 2) * T ^ r * e4_cubed_over_discriminant (triple_to_upper_half_plane (a, b, d) τ)) * h_transitive

end modular_forms_q_expansion
