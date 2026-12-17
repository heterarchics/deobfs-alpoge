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

theorem union_bound_probability {ι : Type} (s : Finset ι) (A : ι → saturation_set → Prop) :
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

theorem coordinate_projection_preserves_independence {q : ℕ} [NeZero q] {X : saturation_set → uniform_ball D q} (hX : proper_analytic_action_data X) (j : D) :
    proper_analytic_action_data (fun ω => X ω j) :=
  ((indep_pi_iff (E := fun (j : D) (ω : saturation_set) => X ω j)).1 hX).1 j

theorem basis_repr_addition_mod_q (b : Module.Basis D ℤ O) {q : ℕ} (x : uniform_ball D q) (t : O)
    (h : ∀ j, (((x j + ((b.repr t j : ℤ) : ZMod q)).val : ℕ) : ℤ) = (x j).val + b.repr t j) :
    inv_apply_2 b (add_basis_repr_to_zmod b x t) = inv_apply_2 b x + t := by
  have ht : t = ∑ j, b.repr t j • b j := (b.sum_repr t).symm
  conv_rhs => rw [ht]
  simp only [inv_apply_2, add_basis_repr_to_zmod, basis_repr_to_zmod, Pi.add_apply, h, add_smul, Finset.sum_add_distrib]

end shift_map_rank_additivity

open shift_map_rank_additivity in
theorem lift_carry_failure_bound (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] {X : saturation_set → uniform_ball D q} (hX : proper_analytic_action_data X)
    {t : saturation_set → O} (hi : Indep X t) {B : ℝ} (hB : ∀ ω j, |((b.repr (t ω) j : ℤ) : ℝ)| ≤ B) :
    probability_x (fun ω => inv_apply_2 b (add_basis_repr_to_zmod b (X ω) (t ω)) ≠ inv_apply_2 b (X ω) + t ω) ≤ Fintype.card D * B / q := by
  have h_discrepancy_bound : ∀ j, probability_x (fun ω => (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠
      (X ω j).val + b.repr (t ω) j) ≤ B / q := fun j =>
    modular_update_probability.exceptional_set_degree_bound (X := fun ω => X ω j) (V := fun ω => b.repr (t ω) j) (coordinate_projection_preserves_independence hX j)
      (hi.mono (fun ω ω' h => congrFun h j) (fun ω ω' h => by rw [h]))
      (fun ω => hB ω j)
  calc probability_x _ ≤ probability_x (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) := by
        refine modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun ω hω => ?_
        by_contra hc
        push_neg at hc
        exact hω (basis_repr_addition_mod_q b (X ω) (t ω) fun j => hc j (Finset.mem_univ j))
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), probability_x (fun ω =>
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) :=
      union_bound_probability _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), (B / q) := Finset.sum_le_sum fun j _ => h_discrepancy_bound j
    _ = Fintype.card D * B / q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.family_update_independence
