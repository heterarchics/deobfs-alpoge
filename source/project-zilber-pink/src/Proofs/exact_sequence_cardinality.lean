import Mathlib
import Proofs.cyclotomic_quotient_cardinality

namespace invariant_function_structure

namespace artin_l_frobenius

namespace shift_operator_exact_sequences

variable {A : Type*} [AddCommGroup A]

private lemma first_isomorphism_theorem_card {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) : Nat.card G = Nat.card f.ker * Nat.card f.range := by
  rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]

private lemma exact_kernel_eq_range {G₀ G₁ G₂ : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [AddCommGroup G₂] (f : G₀ →+ G₁) (g : G₁ →+ G₂) (h : Function.Exact f g) :
    g.ker = f.range := by
  ext y
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, h y, Set.mem_range]

theorem exact_cycle_cardinality_identity {G₀ G₁ G₂ G₃ h_comp_bound g_mid : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [AddCommGroup G₂] [AddCommGroup G₃] [AddCommGroup h_comp_bound] [AddCommGroup g_mid]
    [Finite G₀] [Finite G₁] [Finite G₂] [Finite G₃] [Finite h_comp_bound] [Finite g_mid]
    (f₀ : G₀ →+ G₁) (f₁ : G₁ →+ G₂) (f₂ : G₂ →+ G₃) (f₃ : G₃ →+ h_comp_bound) (f₄ : h_comp_bound →+ g_mid)
    (f₅ : g_mid →+ G₀) (h₀ : Function.Exact f₀ f₁) (h₁ : Function.Exact f₁ f₂)
    (h₂ : Function.Exact f₂ f₃) (h₃ : Function.Exact f₃ f₄) (h₄ : Function.Exact f₄ f₅)
    (h₅ : Function.Exact f₅ f₀) :
    Nat.card G₀ * Nat.card G₂ * Nat.card h_comp_bound = Nat.card G₁ * Nat.card G₃ * Nat.card g_mid := by
  rw [first_isomorphism_theorem_card f₀, first_isomorphism_theorem_card f₁,
    first_isomorphism_theorem_card f₂, first_isomorphism_theorem_card f₃,
    first_isomorphism_theorem_card f₄, first_isomorphism_theorem_card f₅,
    exact_kernel_eq_range f₅ f₀ h₅, exact_kernel_eq_range f₀ f₁ h₀,
    exact_kernel_eq_range f₁ f₂ h₁, exact_kernel_eq_range f₂ f₃ h₂,
    exact_kernel_eq_range f₃ f₄ h₃, exact_kernel_eq_range f₄ f₅ h₄]
  ring

theorem exact_middle_finite {G₀ G₁ G₂ : Type*} [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup G₂]
    [Finite G₀] [Finite G₂] (f : G₀ →+ G₁) (g : G₁ →+ G₂) (h : Function.Exact f g) :
    Finite G₁ := by
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have h1 : Nat.card g.ker ≠ 0 := by
    rw [exact_kernel_eq_range f g h]
    exact Nat.card_pos.ne'
  have h2 : Nat.card g.range ≠ 0 := Nat.card_pos.ne'
  apply Nat.finite_of_card_ne_zero
  rw [first_isomorphism_theorem_card g]
  exact mul_ne_zero h1 h2

end shift_operator_exact_sequences

end artin_l_frobenius

end invariant_function_structure
