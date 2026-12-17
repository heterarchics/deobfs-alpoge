module

public import Proofs.domination_relation_bounds

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace adelic_structure
open submodule_reindex_membership
variable {A : adelic_structure} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

variable (A) in
def valuation_algebraic_dependence_2 (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (U : ν → A.M.Sub Unit) (a₀ : ν → ℝ), (∀ j, U j ∈ A.step_family) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
      A.schanuel_constants (sub_equiv_congr S S') (Sum.elim 0 a') (sub_equiv_congr (matrix_step_filtration_foundations.singletons_iInf U) S') (Sum.elim a₀ a') (A.weighted_entropy_sum_submodule_elimination_and_entropy U a₀ - B)

namespace valuation_algebraic_dependence_2
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem hensel_derivative_val_one_factorization {U : A.M.Sub Unit} (hU : U ∈ A.step_family) : A.valuation_algebraic_dependence_2 U (A.weighted_entropy_sum_submodule_elimination_and_entropy (fun _ : Unit => U) 0) := by
  refine ⟨Unit, inferInstance, fun _ => U, 0, fun _ => hU, fun S' a' => ?_⟩
  rw [pi_unit_const, sub_self]
  exact schanuel_constants.sum_option_equiv (Equiv.refl _) equiv_refl_map fun _ => rfl

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.valuation_algebraic_dependence_2 S 0 := by
  refine ⟨ι, inferInstance, isEmptyElim, 0, isEmptyElim, fun S' a' => ?_⟩
  rw [empty_zero_submodule_elimination_and_entropy, sub_self, submodule_eq_of_isEmpty (matrix_step_filtration_foundations.singletons_iInf _) S]
  exact schanuel_constants.sum_option_equiv (Equiv.refl _) equiv_refl_map fun _ => rfl

theorem bounded_of_injection (h : A.valuation_algebraic_dependence_2 S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.schanuel_constants (sub_equiv_congr T S') (Sum.elim 0 a') (sub_equiv_congr S S') (Sum.elim 0 a') 0) : A.valuation_algebraic_dependence_2 T B := by
  obtain ⟨ν, _, U, a₀, hU, h⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' => ((hT S' a').trans (h S' a')).mono (by simp)⟩

theorem bounded_equiv (h : A.valuation_algebraic_dependence_2 S B) (e : ι ≃ κ) : A.valuation_algebraic_dependence_2 (bounded_equiv e S) B :=
  h.bounded_of_injection fun _ _ => schanuel_constants.left e.symm (equiv_submodule_symm rfl) fun _ => rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.valuation_algebraic_dependence_2 Q B) : A.valuation_algebraic_dependence_2 (flat Q) B := h.bounded_of_injection fun _ _ => schanuel_constants.flat Q

theorem invariant_2 {Q : A.M.Sub (ι ⊕ κ)} (h : A.valuation_algebraic_dependence_2 Q B) : A.valuation_algebraic_dependence_2 (invariant_2 Q) B := h.bounded_of_injection fun _ _ => schanuel_constants.invariant_2 Q

theorem sub_equiv_congr (h : A.valuation_algebraic_dependence_2 S B) (h' : A.valuation_algebraic_dependence_2 T B') : A.valuation_algebraic_dependence_2 (sub_equiv_congr S T) (B + B') := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨ν', _, U', a', hU', h'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim a' a, Sum.forall.2 ⟨hU', hU⟩, fun V c => ?_⟩
  rw [map_sum_elim_distributes, additive_submodule_elimination_and_entropy, ← Sum.elim_zero_zero]
  refine ((((schanuel_constants.shift_assoc.trans (h _ _)).trans schanuel_constants.swap).trans (h' _ _)).trans schanuel_constants.assoc_right_domination_relation_algebraic_2).mono ?_
  linarith

theorem power_two_le_n (h : A.valuation_algebraic_dependence_2 S B) (n : ℕ) : A.valuation_algebraic_dependence_2 (power_two_le_n n S) (n * B) := by
  induction n with
  | zero => simpa using empty (adelic_structure.power_two_le_n 0 S)
  | succ n ih =>
    rw [← map_fin_succ_decomposition, Nat.cast_succ, add_mul, one_mul, add_comm _ B]
    exact (h.sub_equiv_congr ih).bounded_equiv _

theorem mapped_sub (h : A.valuation_algebraic_dependence_2 S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) : ∃ B', A.valuation_algebraic_dependence_2 (mapped_sub g S) B' := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι => Real.log |(g p.1 p.2 : ℝ)|
  let U' : ν ⊕ κ → A.M.Sub Unit := Sum.elim U fun _ => ⊥
  let a' : ν ⊕ κ → ℝ := Sum.elim (fun j => a j + r) 0
  let d : ℝ := -row_support_log_sum g - r * finite_strict_complete_distance.log_cubed_bound S + (A.weighted_entropy_sum_submodule_elimination_and_entropy U a - B) + r * finite_strict_complete_distance.log_cubed_bound (matrix_step_filtration_foundations.singletons_iInf U)
  refine ⟨A.weighted_entropy_sum_submodule_elimination_and_entropy U' a' - d, ν ⊕ κ, inferInstance, U', a', Sum.forall.2 ⟨hU, fun _ => A.bot_in_step_set⟩,
    fun V c => ?_⟩
  have gate : A.schanuel_constants (adelic_structure.sub_equiv_congr (adelic_structure.mapped_sub g S) V) (Sum.elim 0 c) (adelic_structure.sub_equiv_congr S (adelic_structure.sub_equiv_congr ⊥ V))
      (Sum.elim (fun _ => r) (Sum.elim 0 c)) (-row_support_log_sum g + 0) :=
    (schanuel_constants.encoding_to hg fun k i _ => by simpa using hr (k, i)).trans schanuel_constants.shift_assoc
  have down : A.schanuel_constants (adelic_structure.sub_equiv_congr S (adelic_structure.sub_equiv_congr (⊥ : A.M.Sub κ) V)) (Sum.elim (fun _ => r) (Sum.elim 0 c)) _
      (Sum.elim 0 (Sum.elim (fun _ => -r) fun j => c j - r)) _ :=
    schanuel_constants.shift (-r) (by rintro (i | i | i) <;> simp [sub_eq_add_neg])
  have up : A.schanuel_constants (adelic_structure.sub_equiv_congr (matrix_step_filtration_foundations.singletons_iInf U) (adelic_structure.sub_equiv_congr (⊥ : A.M.Sub κ) V))
      (Sum.elim a (Sum.elim (fun _ => -r) fun j => c j - r)) _ (Sum.elim (fun j => a j + r) (Sum.elim 0 c)) _ :=
    schanuel_constants.shift r (by rintro (i | i | i) <;> simp)
  rw [map_sum_elim_distributes, map_bot_family_eq_bot]
  refine ((((gate.trans down).trans (h _ _)).trans up).trans schanuel_constants.assoc_right_domination_relation_algebraic_2).mono (le_of_eq ?_)
  simp only [d, finite_strict_complete_distance.entropy_of_sum_add]
  ring

theorem bound (h : A.valuation_algebraic_dependence_2 S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.step_family) {c : μ → ℝ} {X y}
    (hc : A.sub_elimination_relation (ι ⊕ μ) (adelic_structure.sub_equiv_congr S (matrix_step_filtration_foundations.singletons_iInf V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.weighted_entropy_sum_submodule_elimination_and_entropy V c ≤ B := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := h _ _ X y hc
  rw [← map_sum_elim_distributes] at hc'
  obtain ⟨hX', hle⟩ := hc'.sub_elimination_bound (Sum.forall.2 ⟨hU, hV⟩)
  rw [additive_submodule_elimination_and_entropy] at hle
  have := ENNReal.toReal_mono hX' hX
  exact ⟨ne_top_of_le_ne_top hX' hX, by linarith⟩

theorem bounded_finite_value {Q : A.M.Sub (ι ⊕ κ)} (h : A.valuation_algebraic_dependence_2 Q B) : A.total_log_prime_weighted_measure (left_inclusion_matrix ι κ) Q ≠ ∞ := by
  obtain ⟨X', h'⟩ := sub_elimination_relation.constant_coefficient (adelic_structure.flat Q) 0
  obtain ⟨X, h₀⟩ := sub_elimination_relation.constant_coefficient (adelic_structure.invariant_2 Q) 0
  obtain ⟨X'', hX, hc⟩ := h'.Box_extend h₀
  rw [Sum.elim_zero_zero] at hc
  have hc' := hc.sum_option_equiv (T := adelic_structure.sub_equiv_congr Q (matrix_step_filtration_foundations.singletons_iInf (isEmptyElim : Empty → A.M.Sub Unit)))
    (b := Sum.elim 0 0) (Equiv.sumEmpty _ Empty).symm (equiv_submodule_symm map_sum_empty_eq_id) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound isEmptyElim hc').1 ((le_add_self.trans le_self_add).trans hX)

end valuation_algebraic_dependence_2

theorem well_founded_implies_bounded {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : ∃ B, A.valuation_algebraic_dependence_2 S B := by
  refine induction_principle_submodule_elimination_and_entropy (P := fun ι _ S => ∃ B, A.valuation_algebraic_dependence_2 S B) ?_ ?_ ?_ ?_ ?_ h
  · exact fun U hU => ⟨_, valuation_algebraic_dependence_2.hensel_derivative_val_one_factorization hU⟩
  · rintro ι κ _ _ S S' - - ⟨B, h⟩ ⟨B', h'⟩
    exact ⟨_, h.sub_equiv_congr h'⟩
  · rintro ι κ _ _ e S - ⟨B, h⟩
    exact ⟨_, h.bounded_equiv e⟩
  · rintro ι κ _ _ g S - hg ⟨B, h⟩
    exact h.mapped_sub hg
  · rintro ι κ _ _ S - ⟨B, h⟩
    exact ⟨⟨_, h.flat⟩, _, h.invariant_2⟩

theorem matrix_map_bound_inequality [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.total_log_prime_weighted_measure t S ≤ A.total_log_prime_weighted_measure (left_inclusion_matrix κ ι) (mapped_sub (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S) := by
  refine ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  have split : Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      Matrix.fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  have := smith_normal_form_subadditive_mul ℓ (left_inclusion_matrix κ ι) (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S
  rwa [indicator_mul_from_rows, valuation_of_inverse_zero ℓ split, add_zero] at this

end adelic_structure
end entropy_decomposition_determinant
