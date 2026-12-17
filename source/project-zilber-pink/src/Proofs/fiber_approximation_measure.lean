module
public import Proofs.basis_evaluation_hom
public import Proofs.crt_decomposition_fibers

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field.measure_union_lattice_approximation
open entropy_decomposition_determinant probabilistic_independence_bounds

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem measure_union_le_sum_measure_union_lattice_approximation {ι : Type} (s : Finset ι) (A : ι → saturation_set → Prop) :
    probability_x (fun o => ∃ j ∈ s, A j o) ≤ ∑ j ∈ s, probability_x (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (modular_update_probability.prob_of_false fun _ ⟨_, hj, _⟩ => by simp at hj).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (modular_update_probability.measure_subadditivity_union (B := A a) (C := fun o => ∃ j ∈ s, A j o) ?_).trans (by linarith)
    intro o h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

theorem basis_coord_shift_by_multiple (b : Module.Basis D ℤ O) {q : ℕ} (x : uniform_ball D q) (y : uniform_ball D m) (c : D → ℕ)
    (h : ∀ j, ((x j).val : ℤ) = ((y j).val : ℤ) + (m : ℤ) * (c j : ℤ)) :
    inv_apply_2 b x = inv_apply_2 b y + (m : ℤ) • ∑ j, ((c j : ℕ) : ℤ) • b j := by
  simp only [additive_combinatorics_sieve.Field.inv_apply_2, h, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]

theorem approximation_by_small_fiber {σ : Type} [Fintype σ] [DecidableEq σ] [NeZero m] (b : σ → Module.Basis D ℤ O)
    {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → saturation_set → uniform_ball D (q α)} (hX : proper_analytic_action_data fun o α => X α o)
    {Δ : Type} {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (F : σ → saturation_set → uniform_ball D m) (Q : (α : σ) → saturation_set → (D → Fin (q α / m))),
      proper_analytic_action_data (fun o α => (F α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => F α o), (fun α => Q α o))) Z ∧
        ∀ α, probability_x (fun o => inv_apply_2 (b α) (X α o) ≠
          inv_apply_2 (b α) (F α o) + (m : ℤ) • ∑ j, ((Q α o j : ℕ) : ℤ) • b α j) ≤
            Fintype.card D * (m : ℝ) / q α := by
  classical
  haveI : ∀ p : σ × D, NeZero (q p.1) := fun p => inferInstance
  let X' : (p : σ × D) → saturation_set → ZMod (q p.1) := fun p o => X p.1 o p.2
  let e : ((α : σ) → uniform_ball D (q α)) ≃ ((p : σ × D) → ZMod (q p.1)) :=
    { toFun := fun f p => f p.1 p.2
      invFun := fun g α j => g (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hX' : proper_analytic_action_data fun o p => X' p o := independent_family_measure.equiv_preserves_valid_config hX e
  have indep_proof_2 : Indep (fun o p => X' p o) Z := by
    refine modular_update_probability.indep_of_measurable_right hXZ ?_
    intro o o' h
    funext p
    exact congrFun (congrFun h p.1) p.2
  obtain ⟨E, Q, hU, hI, hE⟩ := field_ext_pigeonhole_decoding (q := fun p : σ × D => q p.1) hX' one_point_weighted_sum_probabilistic_independence_bounds indep_proof_2 (m := m)
    (fun p => hm p.1)
  let e' : ((p : σ × D) → ZMod m × Fin (q p.1 / m)) ≃ ((α : σ) → uniform_ball D m × (D → Fin (q α / m))) :=
    { toFun := fun g α => (fun j => (g (α, j)).1, fun j => (g (α, j)).2)
      invFun := fun f p => ((f p.1).1 p.2, (f p.1).2 p.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨fun α o j => E (α, j) o, fun α o j => Q (α, j) o, ?_, ?_, ?_⟩
  · exact independent_family_measure.equiv_preserves_valid_config hU e'
  · refine modular_update_probability.indep_of_measurable_right hI ?_
    intro o o' h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · funext α j
      exact congrFun h1 (α, j)
    · funext α j
      exact congrFun h2 (α, j)
    · funext α j
      exact congrFun h3 (α, j)
  · intro α
    have hsub : ∀ o, inv_apply_2 (b α) (X α o) ≠
        inv_apply_2 (b α) (fun j => E (α, j) o) + (m : ℤ) • ∑ j, (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ) • b α j →
        ∃ j ∈ (Finset.univ : Finset D), entropy_decomposition_determinant.probabilistic_independence_bounds.inv_apply_2 (X' (α, j)) o ≠
          entropy_decomposition_determinant.probabilistic_independence_bounds.inv_apply_2 (E (α, j)) o + (m : ℤ) * (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ) := by
      intro o kernel_nonzero
      by_contra cubic_diophantine_bound_for_helper_fn
      push_neg at cubic_diophantine_bound_for_helper_fn
      exact kernel_nonzero (basis_coord_shift_by_multiple (b α) (X α o) (fun j => E (α, j) o) (fun j => (Q (α, j) o : ℕ))
        (fun j => cubic_diophantine_bound_for_helper_fn j (Finset.mem_univ j)))
    calc _ ≤ _ := modular_update_probability.density_monotone_equidistribution_zeta_properties_3 hsub
      _ ≤ ∑ j : D, probability_x (fun o => entropy_decomposition_determinant.probabilistic_independence_bounds.inv_apply_2 (X' (α, j)) o ≠
            entropy_decomposition_determinant.probabilistic_independence_bounds.inv_apply_2 (E (α, j)) o + (m : ℤ) * (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ)) :=
          measure_union_le_sum_measure_union_lattice_approximation _ _
      _ ≤ ∑ _j : D, (m : ℝ) / q α := Finset.sum_le_sum fun j _ => hE (α, j)
      _ = Fintype.card D * (m : ℝ) / q α := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end additive_combinatorics_sieve.Field.measure_union_lattice_approximation
