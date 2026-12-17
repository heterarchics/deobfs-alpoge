import Proofs.compatible_morphism_props

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace multivariate_polynomial_homogeneous.computable_height_bounds.height_bounded_by

open NumberField Matrix Complex

def computable_monotone_unbounded_fast_growing_functions (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ ∧ ∀ n, n < Φ n

end multivariate_polynomial_homogeneous.computable_height_bounds.height_bounded_by

end

namespace multivariate_polynomial_homogeneous.computable_height_bounds.computable_function_closure

open NumberField Polynomial Module IntermediateField

theorem computable_pow_computable_function_closure_3 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n := integer_primitive_recursive.primrec2_nat_pow_integer_primitive_recursive_2.to_comp.comp hf hg

theorem computable_add_computable_function_closure_3 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n := Primrec.nat_add.to_comp.comp hf hg

theorem computable_mul_computable_function_closure_3 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n := Primrec.nat_mul.to_comp.comp hf hg

end multivariate_polynomial_homogeneous.computable_height_bounds.computable_function_closure

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.computable_height_bounds.height_bounded_by

open NumberField Matrix Complex

def computable_monotone (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ

variable {f g : ℕ → ℕ}

theorem computable_monotone_unbounded_fast_growing_functions.unbounded_implies_monotone (h : computable_monotone_unbounded_fast_growing_functions f) : computable_monotone f := ⟨h.1, h.2.1⟩

theorem constant_function_computable_monotone (k : ℕ) : computable_monotone fun _ => k :=
  ⟨.const _, monotone_const⟩

theorem identity_is_fast_growing : computable_monotone fun n => n := ⟨.id, monotone_id⟩

theorem computable_monotone.add (h : computable_monotone f) (k : computable_monotone g) :
    computable_monotone fun n => f n + g n :=
    ⟨computable_function_closure.computable_add_computable_function_closure_3 h.1 k.1, h.2.add k.2⟩

theorem computable_monotone.mul (h : computable_monotone f) (k : computable_monotone g) :
    computable_monotone fun n => f n * g n :=
  ⟨computable_function_closure.computable_mul_computable_function_closure_3 h.1 k.1, fun _ _ e =>
    Nat.mul_le_mul (h.2 e) (k.2 e)⟩

theorem computable_monotone.pow (h : computable_monotone f) (k : computable_monotone g) :
    computable_monotone fun n => (f n + 1) ^ g n :=
  ⟨computable_function_closure.computable_pow_computable_function_closure_3 (computable_function_closure.computable_add_computable_function_closure_3 h.1
    (.const 1)) k.1, fun _ _ e =>
    (Nat.pow_le_pow_left (Nat.succ_le_succ (h.2 e)) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (k.2 e))⟩

end multivariate_polynomial_homogeneous.computable_height_bounds.height_bounded_by

end

namespace multivariate_polynomial_homogeneous.computable_height_bounds.height_bounded_by

open NumberField Matrix Complex

theorem computable_dominated_by_fast_growing {Φ : ℕ → ℕ} (h : Computable Φ) :
    ∃ Ψ, computable_monotone_unbounded_fast_growing_functions Ψ ∧ ∀ m n, m ≤ n → Φ m ≤ Ψ n := by
  let Ψ (n : ℕ) : ℕ := Nat.rec (Φ 0 + 1) (fun n x => x + Φ (n + 1) + 1) n
  have s (n) : Ψ (n + 1) = Ψ n + Φ (n + 1) + 1 := rfl
  have m : Monotone Ψ := monotone_nat_of_le_succ fun n => by rw [s]; omega
  refine ⟨Ψ, ⟨Computable.nat_rec .id (.const _) (h := fun _ x => x.2 + Φ (x.1 + 1) + 1)
    (show Computable fun y : ℕ × ℕ × ℕ => y.2.2 + Φ (y.2.1 + 1) + 1 by fun_prop), m, fun n => ?_⟩,
    fun a n e => le_trans ?_ (m e)⟩
  · induction n with
    | zero => exact Nat.succ_pos _
    | succ n ih => rw [s]; omega
  · cases a
    · exact Nat.le_succ _
    · rw [s]; omega

end multivariate_polynomial_homogeneous.computable_height_bounds.height_bounded_by
