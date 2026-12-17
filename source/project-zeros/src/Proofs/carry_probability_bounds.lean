module
public import Proofs.basis_repr_zmod_quotient
public import Proofs.modular_shift_approximation

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.family_update_independence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace shift_map_rank_additivity

theorem outer_measure_subadditivity_finite_independence_outer_measure {ι : Type} (s : Finset ι) (A : ι → product_finite_type → Prop) :
    probability_x (fun ω => ∃ j ∈ s, A j ω) ≤ ∑ j ∈ s, probability_x (A j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty]
    exact (modular_update_probability.prob_of_false fun ω ⟨j, hj, _⟩ => by simp at hj).le
  · intro a s ha ih
    rw [Finset.sum_insert ha]
    refine (modular_update_probability.measure_subadditivity_union (A := fun ω => ∃ j ∈ insert a s, A j ω) (B := A a)
      (C := fun ω => ∃ j ∈ s, A j ω) ?_).trans (add_le_add le_rfl ih)
    intro ω h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

theorem coordinate_projection_preserves_independence {q : ℕ} [NeZero q] {X : product_finite_type → vec_mod_q D q} (hX : uniform_random_variable X) (j : D) :
    uniform_random_variable (fun ω => X ω j) :=
  ((indep_pi_iff (E := fun (j : D) (ω : product_finite_type) => X ω j)).1 hX).1 j

theorem basis_repr_addition_mod_q (b : Module.Basis D ℤ O) {q : ℕ} (x : vec_mod_q D q) (t : O)
    (h : ∀ j, (((x j + ((b.repr t j : ℤ) : ZMod q)).val : ℕ) : ℤ) = (x j).val + b.repr t j) :
    lift_vec_to_O b (add_basis_repr_to_zmod b x t) = lift_vec_to_O b x + t := by
  have ht : t = ∑ j, b.repr t j • b j := (b.sum_repr t).symm
  conv_rhs => rw [ht]
  simp only [lift_vec_to_O, add_basis_repr_to_zmod, basis_repr_to_zmod, Pi.add_apply, h, add_smul, Finset.sum_add_distrib]

end shift_map_rank_additivity

open shift_map_rank_additivity in
theorem lift_carry_failure_bound (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] {X : product_finite_type → vec_mod_q D q} (hX : uniform_random_variable X)
    {t : product_finite_type → O} (hi : Indep X t) {B : ℝ} (hB : ∀ ω j, |((b.repr (t ω) j : ℤ) : ℝ)| ≤ B) :
    probability_x (fun ω => lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (t ω)) ≠ lift_vec_to_O b (X ω) + t ω) ≤ Fintype.card D * B / q := by
  have h_discrepancy_bound : ∀ j, probability_x (fun ω => (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠
      (X ω j).val + b.repr (t ω) j) ≤ B / q := fun j =>
    modular_update_probability.exceptional_set_degree_bound (X := fun ω => X ω j) (V := fun ω => b.repr (t ω) j) (coordinate_projection_preserves_independence hX j)
      (hi.mono (fun ω ω' h => congrFun h j) (fun ω ω' h => by rw [h]))
      (fun ω => hB ω j)
  calc probability_x _ ≤ probability_x (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) := by
        refine modular_update_probability.entropy_monotone_in_event fun ω hω => ?_
        by_contra hc
        push_neg at hc
        exact hω (basis_repr_addition_mod_q b (X ω) (t ω) fun j => hc j (Finset.mem_univ j))
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), probability_x (fun ω =>
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) :=
      outer_measure_subadditivity_finite_independence_outer_measure _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), (B / q) := Finset.sum_le_sum fun j _ => h_discrepancy_bound j
    _ = Fintype.card D * B / q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.family_update_independence
