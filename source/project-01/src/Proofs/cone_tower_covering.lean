module

public import Proofs.matroid_realization_struct
import Proofs.subspace_correspondence_preserved
import Proofs.bounded_antitone_seq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

theorem norm_structure_entropy_decomposition_determinant.tower_existence_from_integer (N : norm_structure_entropy_decomposition_determinant.{0} ℤ) (h : N.chain_and_tails_property) :
    ∃ T : ring_like_structure_on_relation, Nonempty (N.structure_sigma_decomposition_and_lattice T.tonorm_structure_entropy_decomposition_determinant) :=
  (filtration_submodule_transfer.Lp_has_measurable_rep filtration_submodule_transfer.sub_unit_antitone).elim fun r => ⟨filtration_submodule_transfer.implies_alg_closed r h, ⟨filtration_submodule_transfer.main_assembly r h⟩⟩

namespace ring_like_structure_on_relation
variable {C : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {S S' : C.Sub ι}

private theorem app_scaling_top (φ : ℝ) : C.power_sum_product_bound φ (C.o.pow ι) = C.tonorm_structure_entropy_decomposition_determinant.shifted_tail φ ι := C.h_power_shift φ ⟨_, C.T_o_in_C_unit ι⟩

private theorem eq_of_forall_shift_eq (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.shift_join φ S = C.shift_join φ S') : S = S' :=
  le_antisymm (le_of_forall_shift_le hS hS' fun φ => h φ ▸ le_sup_left) (le_of_forall_shift_le hS' hS fun φ => h φ ▸ le_sup_left)

private theorem shift_composition_rule (t φ : ℝ) (hS : S ∈ C.C ι) : C.shift_join φ (C.power_sum_product_bound t S) = C.power_sum_product_bound t (C.shift_join (φ - t) S) :=
  C.shift_sup_decomposition_filtration_submodule_transfer_2 t φ S hS

private theorem shift_nonneg_fixes_origin {φ : ℝ} (h : 0 ≤ φ) : C.shift_join φ C.o = C.o := by
  rw [shift_join, app_scaling_top, sup_eq_left]
  simpa only [filtration_submodule_transfer.zero_eq_pow, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id] using filtration_submodule_transfer.antitone_filtration_submodule_transfer_2 (N := C.tonorm_structure_entropy_decomposition_determinant) (ι := Unit) h
end ring_like_structure_on_relation

namespace rank_function_structure_entropy_decomposition_determinant_2
variable {T : Type} [Preorder T] (τ : rank_function_structure_entropy_decomposition_determinant_2 T)

private theorem chain_matroid_realization.tendsto_bounded_family {τ : rank_function_structure_entropy_decomposition_determinant_2 T} (P : τ.chain_matroid_realization) {C : ring_like_structure_on_relation} (e : P.N.structure_sigma_decomposition_and_lattice C.tonorm_structure_entropy_decomposition_determinant) (l : T) :
    ∃ V ∈ C.C Unit, ∀ φ, e.relation_structure (P.U l ⊔ P.N.shifted_tail φ Unit) (C.shift_join φ V) := by
  have self : ∀ φ : ℝ, e.relation_structure (P.U l ⊔ P.N.shifted_tail φ Unit) (e.e Unit ⟨_, P.gen.1 (l, φ)⟩).1 :=
    fun φ => ⟨P.gen.1 (l, φ), rfl⟩
  have step : ∀ φ φ' : ℝ, φ ≤ φ' → e.relation_structure (P.U l ⊔ P.N.shifted_tail φ Unit)
      ((e.e Unit ⟨_, P.gen.1 (l, φ')⟩).1 ⊔ C.power_sum_product_bound φ (C.o.pow Unit)) := fun φ φ' h => by
    have := (self φ').sup_2 (e.corresponds_of_param φ)
    rwa [sup_assoc, sup_eq_right.2 (filtration_submodule_transfer.antitone_filtration_submodule_transfer_2 h), ← ring_like_structure_on_relation.app_scaling_top] at this
  obtain ⟨V, hV, h_ball_bound⟩ := C.limit (fun n : ℕ => (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1) (fun n => (self n).mem_2)
    fun n => (self n).unique_2 (step n (n + 1 : ℕ) (Nat.cast_le.2 n.le_succ))
  refine ⟨V, hV, fun φ => ?_⟩
  have := step φ ⌈φ⌉₊ (Nat.le_ceil φ)
  rwa [← h_ball_bound, sup_assoc, sup_eq_right.2 (ring_like_structure_on_relation.shift_antitone_in_t (Nat.le_ceil φ) ring_like_structure_on_relation.pow_in_class)] at this

theorem chain_matroid_realization.real_structure_nonempty_matroid_realization_existence_3 {τ : rank_function_structure_entropy_decomposition_determinant_2 T} (P : τ.chain_matroid_realization) {C : ring_like_structure_on_relation} (e : P.N.structure_sigma_decomposition_and_lattice C.tonorm_structure_entropy_decomposition_determinant) :
    Nonempty τ.Real := by
  choose V mem hV using P.tendsto_bounded_family e
  refine ⟨{ C := C, U := V, mem := mem, mono := fun l l' h => ?_, h_shift_eq := ?_, shift_power_identity := fun ϑ l => ?_,
            gen := e.gen (fun p => hV p.1 p.2) P.gen, value := fun φ ρ κ _ _ v l => ?_ }⟩
  · exact ring_like_structure_on_relation.le_of_forall_shift_le (mem l) (mem l') fun φ =>
      le_sup_left.trans ((hV l φ).mono (hV l' φ) (sup_le_sup_right (P.mono h) _))
  · have ho : P.U τ.o = P.N.o.pow Unit := by
      rw [← filtration_submodule_transfer.zero_eq_pow, ← P.h_shift_eq, neg_zero]
      exact le_antisymm (P.mono (τ.nonneg_shift_geq_id 0 le_rfl _)) (P.mono (τ.zero_shift_leq_id _))
    refine ring_like_structure_on_relation.eq_of_forall_shift_eq (mem _) (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id C.o ▸ ring_like_structure_on_relation.pow_in_class) fun φ => (hV τ.o φ).unique_2 ?_
    rw [ho, ring_like_structure_on_relation.shift_join, ring_like_structure_on_relation.app_scaling_top]
    simpa only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id] using e.corresponds_pow.sup_2 (e.corresponds_of_param (ι := Unit) φ)
  · refine ring_like_structure_on_relation.eq_of_forall_shift_eq (mem _) (C.power_in_span _ _ (mem l)) fun φ => (hV _ φ).unique_2 ?_
    have := (hV l (φ - -ϑ)).shift ϑ
    rw [P.shift, show φ - -ϑ - ϑ = φ by ring, ← neg_neg ϑ, ← C.h_power_shift] at this
    rw [ring_like_structure_on_relation.shift_composition_rule _ _ (mem l)]
    simpa only [neg_neg] using this
  · have fourteen_over_lo_bound : ∀ {M : matroid_structure_entropy_decomposition_determinant_2.{0} ℤ} (U : κ → M.Sub Unit) (O : M.Sub Unit),
        (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => U i ⊔ O) ⊔ O.pow ρ = matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v U ⊔ O.pow ρ := fun U O => by
      rw [filtration_submodule_transfer.span_sup_x, sup_assoc]
      exact congrArg _ (sup_eq_right.2 (Finset.sup_le fun i _ => filtration_submodule_transfer.valuation_le_pow_mixed_sub_approximation_convergence _ O))
    have := (norm_structure_entropy_decomposition_determinant.structure_sigma_decomposition_and_lattice.relation_structure.span_sup_x v (fun i => hV (l i) φ) (e.corresponds_of_param φ)).atom_2
    simp only [ring_like_structure_on_relation.shift_join, ring_like_structure_on_relation.app_scaling_top] at this ⊢
    rw [← filtration_submodule_transfer.unit_pow_eq (ι := ρ), ← filtration_submodule_transfer.unit_pow_eq (ι := ρ), fourteen_over_lo_bound, fourteen_over_lo_bound, filtration_submodule_transfer.unit_pow_eq, filtration_submodule_transfer.unit_pow_eq] at this
    rw [this, P.value]

namespace Real
variable {τ} (R : τ.Real)

private theorem antisymm_labels_equal {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem matrix_substitution_with_shifted_columns {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.power_sum_product_bound (φ i) R.C.o) :
    (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => R.C.shift_join (φ i) (R.U (l i))) = matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image (Matrix.fromCols v v) fun i => R.U (l' i) := by
  simp only [filtration_submodule_transfer.from_cols_decomp, h₁, h₂, ring_like_structure_on_relation.shift_join, filtration_submodule_transfer.span_sup_x, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id]

private theorem eval_weight_scaling {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' : (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => R.U (l i)) = R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (ring_like_structure_on_relation.degree_continuous_at_top hl)
    ((ring_like_structure_on_relation.degree_continuous_at_top hl').congr fun φ => by rw [R.value, R.value, h])
end Real

theorem Real.exists_action_lift {τ : rank_function_structure_entropy_decomposition_determinant_2 T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
      τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.group_action_on_matroid Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have h_approx_cond_2 : ∀ g t l, R.U (ψ g (τ.sh (-t) l)) = R.C.power_sum_product_bound t (R.U (ψ g l)) := fun g t l => by
    rw [R.antisymm_labels_equal (shift g _ l), R.shift_power_identity, neg_neg]
  have h_ball_bound : ∀ t φ l, R.C.shift_join (φ + t) (R.C.power_sum_product_bound t (R.U l)) = R.C.power_sum_product_bound t (R.C.shift_join φ (R.U l)) := fun t φ l => by
    rw [ring_like_structure_on_relation.shift_composition_rule _ _ (R.mem l), add_sub_cancel_right]
  obtain ⟨a, ha⟩ := R.C.exists_action_lift (fun p : T × ℝ => R.C.shift_join p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.antisymm_labels_equal (one p.1)]) (fun g h p => by simp only [R.antisymm_labels_equal (mul g h p.1)])
    (fun g ρ κ _ _ v α ratio_le_sum_cross => by
      let l : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.matrix_substitution_with_shifted_columns v (fun i => (α i).1) (fun i => (α i).2) l (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, R.shift_power_identity, neg_neg, R.h_shift_eq]
      have e₂ := R.matrix_substitution_with_shifted_columns v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun i => ψ g (l i)) (fun _ => rfl)
        fun i => by simp only [l, Sum.elim_inr, h_approx_cond_2, R.antisymm_labels_equal (base g), R.h_shift_eq]
      rw [e₁, e₂]
      exact R.eval_weight_scaling _ (e₂ ▸ R.C.tonorm_structure_entropy_decomposition_determinant.span_target_in_B ratio_le_sum_cross fun i => R.gen.1 (_, _))
        (e₁ ▸ R.C.tonorm_structure_entropy_decomposition_determinant.span_target_in_B ratio_le_sum_cross fun i => R.gen.1 (_, _)) fun φ => val g φ _ l)
    ⟨(τ.o, 0), by rw [R.h_shift_eq, ring_like_structure_on_relation.shift_nonneg_fixes_origin le_rfl], fun g => by
      simp only [R.antisymm_labels_equal (base g), R.h_shift_eq, ring_like_structure_on_relation.shift_nonneg_fixes_origin le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by simp only [R.shift_power_identity, neg_neg, h_ball_bound], fun g => by simp only [h_approx_cond_2, h_ball_bound]⟩
  refine ⟨a, fun g l => ring_like_structure_on_relation.eq_of_forall_shift_eq (a.mem g _ (R.mem l)) (R.mem _) fun φ => ?_⟩
  rw [← ha g (l, φ), ring_like_structure_on_relation.shift_join, ring_like_structure_on_relation.shift_join, a.sup g _ (R.mem l) _ (R.C.power_in_span _ _ ring_like_structure_on_relation.pow_in_class),
    a.power_sum_product_bound g _ _ ring_like_structure_on_relation.pow_in_class, a.o]
end rank_function_structure_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
