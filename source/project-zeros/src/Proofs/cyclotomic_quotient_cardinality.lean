import Mathlib

namespace invariant_function_structure

namespace artin_l_frobenius

namespace shift_operator_exact_sequences

noncomputable section

variable {A : Type*} [AddCommGroup A]

def sum_of_iterated_endomorphism (σ : AddMonoid.End A) (n : ℕ) : AddMonoid.End A := ∑ i ∈ Finset.range n, σ ^ i

def quotient_ker_one_minus_sigma_mod_range (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (1 - σ).ker ⧸ (sum_of_iterated_endomorphism σ n).range.addSubgroupOf (1 - σ).ker

def quotient_ker_sum_mod_range_one_minus_sigma (σ : AddMonoid.End A) (n : ℕ) : Type _ :=
  (sum_of_iterated_endomorphism σ n).ker ⧸ (1 - σ).range.addSubgroupOf (sum_of_iterated_endomorphism σ n).ker

def rational_cardinality_ratio (σ : AddMonoid.End A) (n : ℕ) : ℚ := (Nat.card (quotient_ker_one_minus_sigma_mod_range σ n) : ℚ) / Nat.card (quotient_ker_sum_mod_range_one_minus_sigma σ n)

instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (quotient_ker_one_minus_sigma_mod_range σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

instance (σ : AddMonoid.End A) (n : ℕ) : AddCommGroup (quotient_ker_sum_mod_range_one_minus_sigma σ n) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

def shift_end_with_twist {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    AddMonoid.End (Fin d → B) where
  toFun f i := if h : i.val + 1 < d then f ⟨i.val + 1, h⟩ else τ (f ⟨0, Fin.pos i⟩)
  map_zero' := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]
  map_add' f g := by
    funext i
    by_cases h : i.val + 1 < d <;> simp [h]

def comm_group_hom_to_additive_end {G : Type*} [CommGroup G] (φ : G →* G) : AddMonoid.End (Additive G) :=
  MonoidHom.toAdditive φ

def finite_kernel_image_at_n (σ : AddMonoid.End A) (n : ℕ) : Prop := Finite (quotient_ker_one_minus_sigma_mod_range σ n) ∧ Finite (quotient_ker_sum_mod_range_one_minus_sigma σ n)

end

end shift_operator_exact_sequences

end artin_l_frobenius

end invariant_function_structure
