module

public import Proofs.domination_relation_lattice

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matroid_structure_entropy_decomposition_determinant_3
open submodule_reindex_membership
variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

variable (A) in
def valuation_algebraic_dependence_2 (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (U : ν → A.M.Sub Unit) (a₀ : ν → ℝ), (∀ j, U j ∈ A.step_family) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
      A.domination_data_structure (add_bounded_sub_properties S S') (Sum.elim 0 a') (add_bounded_sub_properties (matrix_step_filtration_foundations.singletons_iInf U) S') (Sum.elim a₀ a')
        (A.weighted_entropy_sum_submodule_elimination_and_entropy U a₀ - B)

namespace valuation_algebraic_dependence_2
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem nat_cast_shift {U : A.M.Sub Unit} (hU : U ∈ A.step_family) :
    A.valuation_algebraic_dependence_2 U (A.weighted_entropy_sum_submodule_elimination_and_entropy (fun _ : Unit => U) 0) :=
  ⟨Unit, inferInstance, fun _ => U, 0, fun _ => hU, fun _ _ => by
    rw [sub_self, submodule_reindex_membership.pi_unit_id]
    exact domination_data_structure.equiv_reindex (Equiv.refl _) submodule_reindex_membership.map_equiv_refl fun _ => rfl⟩

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.valuation_algebraic_dependence_2 S 0 :=
  ⟨ι, inferInstance, fun _ => ⊥, 0, fun _ => A.bot_in, fun _ _ => by
    rw [empty_zero_submodule_elimination_and_entropy, sub_zero, submodule_reindex_membership.sub_eq_of_isEmpty (matrix_step_filtration_foundations.singletons_iInf _) S]
    exact domination_data_structure.equiv_reindex (Equiv.refl _) submodule_reindex_membership.map_equiv_refl fun _ => rfl⟩

theorem sub_additivity_monotone (h : A.valuation_algebraic_dependence_2 S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.domination_data_structure (add_bounded_sub_properties T S') (Sum.elim 0 a') (add_bounded_sub_properties S S') (Sum.elim 0 a') 0) : A.valuation_algebraic_dependence_2 T B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' =>
    ((hT S' a').trans (hL S' a')).mono (zero_add _).ge⟩

theorem equiv_index (h : A.valuation_algebraic_dependence_2 S B) (e : ι ≃ κ) : A.valuation_algebraic_dependence_2 (equiv_index e S) B :=
  h.sub_additivity_monotone fun _ _ => domination_data_structure.left e.symm (submodule_reindex_membership.map_equiv_symm_inv rfl) fun _ => rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.valuation_algebraic_dependence_2 Q B) : A.valuation_algebraic_dependence_2 (flat Q) B :=
  h.sub_additivity_monotone fun _ _ => domination_data_structure.flat Q

theorem submodule_map_sum_elim_zero {Q : A.M.Sub (ι ⊕ κ)} (h : A.valuation_algebraic_dependence_2 Q B) : A.valuation_algebraic_dependence_2 (submodule_map_sum_elim_zero Q) B :=
  h.sub_additivity_monotone fun _ _ => domination_data_structure.submodule_map_sum_elim_zero Q

theorem add_bounded_sub_properties (h : A.valuation_algebraic_dependence_2 S B) (h' : A.valuation_algebraic_dependence_2 T B') : A.valuation_algebraic_dependence_2 (add_bounded_sub_properties S T) (B + B') := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨ν', _, U', h_cond_p0_prime, hU', hL'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim h_cond_p0_prime a₀, ?_, fun S' a' => ?_⟩
  · rintro (j | j)
    exacts [hU' j, hU j]
  · rw [submodule_reindex_membership.pi_sum_elim_submodule_reindex_membership, additive_submodule_elimination_and_entropy, ← Sum.elim_zero_zero]
    refine ((((domination_data_structure.associativity_x.trans (hL _ _)).trans domination_data_structure.swap).trans (hL' _ _)).trans
      domination_data_structure.assoc_left_domination_relation_algebraic_3).mono ?_
    linarith

theorem nsmul_2 (h : A.valuation_algebraic_dependence_2 S B) (n : ℕ) : A.valuation_algebraic_dependence_2 (nsmul_2 n S) (n * B) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact empty _
  | succ n ih =>
    rw [← submodule_reindex_membership.equiv_succ_step, Nat.cast_succ, add_one_mul, add_comm (_ * B)]
    exact (h.add_bounded_sub_properties ih).equiv_index _

theorem g_S_bound (h : A.valuation_algebraic_dependence_2 S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ B', A.valuation_algebraic_dependence_2 (g_S_bound g S) B' := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι => Real.log |(g p.1 p.2 : ℝ)|
  refine ⟨A.weighted_entropy_sum_submodule_elimination_and_entropy (Sum.elim U fun _ : κ => ⊥) (Sum.elim (fun j => a₀ j + r) 0) -
      (-row_support_log_sum g - r * finite_strict_complete_distance.is_pow_of_succ S + (A.weighted_entropy_sum_submodule_elimination_and_entropy U a₀ - B) + r * finite_strict_complete_distance.is_pow_of_succ (matrix_step_filtration_foundations.singletons_iInf U)),
    ν ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, Sum.elim (fun j => a₀ j + r) 0, ?_,
    fun S' a' => ?_⟩
  · rintro (j | j)
    exacts [hU j, A.bot_in]
  rw [sub_sub_cancel, submodule_reindex_membership.pi_sum_elim_submodule_reindex_membership, submodule_reindex_membership.pi_bot_x]
  refine ((((((domination_data_structure.matrix_row_entry (a := fun _ => r) hg fun k i _ => by simpa using hr (k, i)).trans
    domination_data_structure.associativity_x).trans
    (domination_data_structure.shift (-r) (a' := Sum.elim 0 (Sum.elim (fun _ => -r) fun m => a' m - r)) ?_)).trans
    (hL _ _)).trans (domination_data_structure.shift r ?_)).trans domination_data_structure.assoc_left_domination_relation_algebraic_3).mono (le_of_eq ?_)
  iterate 2 rintro (_ | _ | _) <;> simp [sub_eq_add_neg]
  simp only [finite_strict_complete_distance.rank_direct_sum_additive]
  ring

theorem bound (h : A.valuation_algebraic_dependence_2 S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.step_family) {c : μ → ℝ} {X y}
    (hc : A.mordell_weil_lattice_step (ι ⊕ μ) (matroid_structure_entropy_decomposition_determinant_3.add_bounded_sub_properties S (matrix_step_filtration_foundations.singletons_iInf V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.weighted_entropy_sum_submodule_elimination_and_entropy V c ≤ B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := hL (matrix_step_filtration_foundations.singletons_iInf V) c X y hc
  rw [← submodule_reindex_membership.pi_sum_elim_submodule_reindex_membership] at hc'
  obtain ⟨kernel_nonzero_2, hle⟩ := hc'.unit_submodule_bound (by rintro (j | j); exacts [hU j, hV j])
  rw [additive_submodule_elimination_and_entropy] at hle
  have := ENNReal.toReal_mono kernel_nonzero_2 hX
  exact ⟨ne_top_of_le_ne_top kernel_nonzero_2 hX, by linarith⟩

theorem ne_infty {Q : A.M.Sub (ι ⊕ κ)} (h : A.valuation_algebraic_dependence_2 Q B) : A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ) Q ≠ ∞ := by
  obtain ⟨X₁, h₁⟩ := mordell_weil_lattice_step.sub_additive_bound_linear (matroid_structure_entropy_decomposition_determinant_3.flat Q) 0
  obtain ⟨X₂, h₂⟩ := mordell_weil_lattice_step.sub_additive_bound_linear (matroid_structure_entropy_decomposition_determinant_3.submodule_map_sum_elim_zero Q) 0
  obtain ⟨X, hX, hQ⟩ := h₁.box_extend h₂
  rw [Sum.elim_zero_zero] at hQ
  have hc := hQ.equiv_reindex (Equiv.sumEmpty (ι ⊕ κ) Empty).symm
    (submodule_reindex_membership.map_equiv_symm_inv (submodule_reindex_membership.map_equiv_sum_empty (S := Q) (T := matrix_step_filtration_foundations.singletons_iInf fun _ : Empty => ⊥)))
    (b := Sum.elim 0 0) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound (fun j : Empty => j.elim) hc).1
    ((le_add_self.trans le_self_add).trans hX)

end valuation_algebraic_dependence_2

theorem implies_submodule_elimination_and_entropy {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : ∃ B, A.valuation_algebraic_dependence_2 S B :=
  good_predicate_induction_principle (P := fun _ _ S => ∃ B, A.valuation_algebraic_dependence_2 S B) (fun _ hU => ⟨_, valuation_algebraic_dependence_2.nat_cast_shift hU⟩)
    (fun _ _ _ _ ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.add_bounded_sub_properties h'⟩) (fun e _ _ ⟨B, h⟩ => ⟨B, h.equiv_index e⟩)
    (fun _ _ _ hg ⟨_, h⟩ => h.g_S_bound hg) (fun _ _ ⟨B, h⟩ => ⟨⟨B, h.flat⟩, ⟨B, h.submodule_map_sum_elim_zero⟩⟩) h

theorem matrix_inequality [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.total_log_prime_weighted_measure t S ≤ A.total_log_prime_weighted_measure (left_inclusion_matrix κ ι) (g_S_bound (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S) := by
  have hs : Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      Matrix.fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  gcongr
  have := A.measure_mul_le_add ℓ (left_inclusion_matrix κ ι) (Matrix.fromRows t 1) S
  rwa [submodule_reindex_membership.fromRows_mul_one_eq_self, A.measure_right_inverse_eq_zero ℓ hs, add_zero] at this

end matroid_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
