module
public import Proofs.basis_repr_zmod_quotient
public import Proofs.modular_shift_approximation

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant probabilistic_independence_bounds

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace measure_basis_lift_bounds

theorem outer_measure_subadditivity_2 {ι : Type} (s : Finset ι) (A : ι → product_finite_type → Prop) :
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

theorem a_measurable {q : ℕ} [NeZero q] {X : product_finite_type → vec_mod_q D q} (hX : uniform_random_variable X) (j : D) :
    uniform_random_variable (fun ω => X ω j) :=
  ((indep_pi_iff (E := fun (j : D) (ω : product_finite_type) => X ω j)).1 hX).1 j

theorem basis_repr_coefficient_bound (b : Module.Basis D ℤ O) {t : O} {B : ℕ} (h : basis_repr_max_nat_abs b t ≤ B) (j : D) :
    |((b.repr t j : ℤ) : ℝ)| ≤ B := by
  have h1 : (b.repr t j).natAbs ≤ B :=
    (Finset.le_sup (f := fun j => (b.repr t j).natAbs) (Finset.mem_univ j)).trans h
  have h2 : |b.repr t j| ≤ (B : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  exact_mod_cast h2

theorem lift_additivity_no_carry (b : Module.Basis D ℤ O) {q : ℕ} (x : vec_mod_q D q) (t : O)
    (h : ∀ j, (((x j + ((b.repr t j : ℤ) : ZMod q)).val : ℕ) : ℤ) = (x j).val + b.repr t j) :
    lift_vec_to_O b (add_basis_repr_to_zmod b x t) = lift_vec_to_O b x + t := by
  have ht : t = ∑ j, b.repr t j • b j := (b.sum_repr t).symm
  conv_rhs => rw [ht]
  simp only [lift_vec_to_O, add_basis_repr_to_zmod, basis_repr_to_zmod, Pi.add_apply, h, add_smul, Finset.sum_add_distrib]

end measure_basis_lift_bounds

open measure_basis_lift_bounds in
theorem lift_carry_failure_bound (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] {X : product_finite_type → vec_mod_q D q} (hX : uniform_random_variable X)
    {t : product_finite_type → O} (ht : Indep X t) {B : ℕ} (hB : ∀ ω, basis_repr_max_nat_abs b (t ω) ≤ B) :
    probability_x (fun ω => lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (t ω)) ≠ lift_vec_to_O b (X ω) + t ω) ≤ Fintype.card D * B / q := by
  have h_discrepancy_bound : ∀ j, probability_x (fun ω => (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠
      (X ω j).val + b.repr (t ω) j) ≤ B / q := fun j =>
    modular_update_probability.exceptional_set_degree_bound (X := fun ω => X ω j) (V := fun ω => b.repr (t ω) j) (a_measurable hX j)
      (ht.mono (fun ω ω' h => congrFun h j) (fun ω ω' h => by rw [h]))
      (fun ω => basis_repr_coefficient_bound b (hB ω) j)
  calc probability_x _ ≤ probability_x (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) := by
        refine modular_update_probability.entropy_monotone_in_event fun ω hω => ?_
        by_contra hc
        push_neg at hc
        exact hω (lift_additivity_no_carry b (X ω) (t ω) fun j => hc j (Finset.mem_univ j))
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), probability_x (fun ω =>
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) :=
      outer_measure_subadditivity_2 _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), ((B : ℝ) / q) := Finset.sum_le_sum fun j _ => h_discrepancy_bound j
    _ = Fintype.card D * B / q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end additive_combinatorics_sieve.Field
