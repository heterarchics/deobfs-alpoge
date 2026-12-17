module
public import Proofs.q_expansion_algebra
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

variable {A : Type*} [CommRing A] [Algebra A ℂ]

theorem hasSum_qexp_modular_form.bounded_nat_induction {N B : ℕ} {e : ℕ → A} {f : ℍ → ℂ} (hN : 0 < N)
    (hf : ∀ τ, f (ModularGroup.T • τ) = f τ) (he : hasSum_qexp_modular_form N B e f) :
    hasSum_qexp_modular_form 1 (B / N) (fun n ↦ e (N * n + B % N)) f := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = Complex.exp (2 * Real.pi * Complex.I / N) := ⟨_, rfl⟩
  have hprim : IsPrimitiveRoot ζ N := hζ ▸ Complex.isPrimitiveRoot_exp N hN.ne'
  have h_homogeneous_in_set : ∀ n, n % N ≠ B % N → algebraMap A ℂ (e n) = 0 := by
    intro n hn
    have hd := qparam_hassum_zero_implies_coeff_zero hN
      (d := fun n ↦ algebraMap A ℂ (e n) * (ζ ^ n - ζ ^ B)) (fun τ ↦ by
        have h1 := he (ModularGroup.T • τ)
        rw [qparam_T_action, ← hζ, hf] at h1
        have h2 := (he τ).mul_left (ζ ^ B)
        convert h1.sub h2 using 1
        · funext m
          rw [mul_pow]
          ring
        · rw [mul_pow]
          ring) n
    rcases mul_eq_zero.mp hd with h | h
    · exact h
    · have hx := (hprim.isOfFinOrder hN.ne').pow_inj_mod.mp (sub_eq_zero.mp h)
      rw [← hprim.eq_orderOf] at hx
      exact absurd hx hn
  intro τ
  have hT : qParam (N : ℝ) (τ : ℂ) ≠ 0 := qParam_ne_zero _
  have hinj : Function.Injective (fun m : ℕ ↦ N * m + B % N) := fun a b hab ↦ by
    simpa [hN.ne'] using hab
  have hout : ∀ n ∉ Set.range (fun m : ℕ ↦ N * m + B % N),
      algebraMap A ℂ (e n) * qParam (N : ℝ) (τ : ℂ) ^ n = 0 := by
    intro n hn
    have kernel_nonzero : n % N ≠ B % N := fun h ↦ hn ⟨n / N, by
      change N * (n / N) + B % N = n
      rw [← h]
      exact Nat.div_add_mod n N⟩
    rw [h_homogeneous_in_set n kernel_nonzero, zero_mul]
  have hsum := (hinj.hasSum_iff hout).mpr (he τ)
  rw [qparam_one_pow_p hN, ← hasSum_mul_left_iff (pow_ne_zero (B % N) hT)]
  convert hsum using 1
  · funext m
    simp only [Function.comp_apply]
    rw [pow_add, pow_mul]
    ring
  · conv_rhs => rw [← Nat.div_add_mod B N]
    rw [pow_add, pow_mul]
    ring

end ModularForm
