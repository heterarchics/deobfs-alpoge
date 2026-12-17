module

public import Proofs.coupled_submodule_pairs
public import Proofs.kronecker_rank_scaling
public import Proofs.supported_path_algebra

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
open matroid_structure_entropy_decomposition_determinant_2.Sub

variable {r₀ : tagged_rmk (path_x Nat_index_type) (path_x Nat_index_type)} {I : Finset Nat_index_type} (F : indexed_extension_data r₀ I)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def is_valid_c (u : F.C) : Prop := u = F.pc path_x.zero_2 ∨ ∃ x b, is_valid_indexed_element I x ∧ 0 < indexed_norm I x ∧ u = F.value_group_s x b
def is_valid_r (τ : F.R) : Prop := τ = F.pr path_x.zero_2 ∨ ∃ x b, is_valid_indexed_element I x ∧ 0 < indexed_norm I x ∧ τ = F.sτ x b

theorem unit_rank_bound (μ : Type) [Fintype μ] [DecidableEq μ] :
    (F.r.N (tag_of 0 fun _ => F.pr path_x.zero_2) (tag_of 0 fun _ => F.pc path_x.zero_2) (1 : Matrix μ μ ℚ) : ℝ) =
      Fintype.card μ := by
  have h := F.valid_c_implies_N_property (ρ := μ) (Empty.elim : Empty → F.C) 0 0 le_rfl fun i => i.elim
  rw [Real.exp_zero, sub_self, zero_mul, zero_add,
    ← F.r.sub_reindex_invariant _ _ _ (Equiv.emptySum Empty μ).symm (Equiv.refl μ)] at h
  exact h

theorem valid_c_implies_N_property [DecidableEq μ] {a : ι → F.C} (ha : ∀ i, is_valid_c F (a i)) (v : Matrix μ ι ℚ) :
    column_exponential_shift_identity F.r (F.pc path_x.zero_2) (F.pr path_x.zero_2) a v := fun c hc => F.valid_c_implies_N_property a v c hc ha

theorem valid_r_implies_N_property [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, is_valid_r F (b k)) (v : Matrix κ μ ℚ) :
    row_exponential_shift_identity F.r (F.pc path_x.zero_2) (F.pr path_x.zero_2) b v := fun c hc => F.valid_r_implies_N_property b v c hc hb

structure compatible_embedding_submodule_rank_relation {C R : Type} (r : tagged_rmk C R) (lattice_relation_polynomial_family : F.C → C) (fr : F.R → R) : Prop where
  commutation_preserves_relation : r.good_shift_structure
  S_N_recurrence : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag F.R) (a : ι → Tag F.C) (m : Matrix κ ι ℚ),
    r.N (Tag.map fr ∘ b) (Tag.map lattice_relation_polynomial_family ∘ a) m = F.r.N b a m
  dual_relation_holds_for_inr_element : ∀ u, is_valid_c F u → r.rmk_monotone_in_element (lattice_relation_polynomial_family u) (lattice_relation_polynomial_family (F.pc path_x.zero_2))
  filter_limit_single_component : ∀ τ, is_valid_r F τ → r.monotone_in_tau (fr τ) (fr (F.pr path_x.zero_2))

variable {F} {C R : Type} {r : tagged_rmk C R} {lattice_relation_polynomial_family : F.C → C} {fr : F.R → R} {ρ : relation_data_indexed_norm_entropy_fiber r}

def is_valid_subspace (lattice_relation_polynomial_family : F.C → C) (fr : F.R → R) {c₀ : C} {t₀ : R} (W : parameter_conditions ρ c₀ t₀) (U : W.N.Sub Unit) : Prop :=
  U = ⊥ ∨ U = ⊤ ∨ ∃ u τ, is_valid_c F u ∧ is_valid_r F τ ∧ U = mapped_sub W (lattice_relation_polynomial_family u) ∧ U = psi_bot_comap W (fr τ)

theorem gaussian_tail_at_zero_is_zero_or_one (b : ℝ) : gaussian_tail_probability_indexed_norm_entropy_fiber 0 b = 0 ∨ gaussian_tail_probability_indexed_norm_entropy_fiber 0 b = 1 := by
  unfold gaussian_tail_probability_indexed_norm_entropy_fiber
  by_cases hb : b ≤ 0
  · right; simp [hb]
  · left; simp [hb]

namespace compatible_embedding_submodule_rank_relation
variable (E : compatible_embedding_submodule_rank_relation F r lattice_relation_polynomial_family fr) (W : parameter_conditions ρ (lattice_relation_polynomial_family (F.pc path_x.zero_2)) (fr (F.pr path_x.zero_2)))
include E

theorem one_eq_mk_zero_zero_gamma_ordered_group_construction (b : Tag F.R) (a : Tag F.C) : r.one_2 (b.map fr) (a.map lattice_relation_polynomial_family) = F.r.one_2 b a :=
  congrArg NNReal.toReal (E.S_N_recurrence (fun _ : Unit => b) (fun _ : Unit => a) 1)

theorem cardinality_q_transform {a : ι → F.C} (ha : ∀ i, is_valid_c F (a i)) (q : Matrix μ ι ℚ) :
    finite_strict_complete_distance.log_cubed_bound (M := W.N) (sup_map_matrix q fun i => mapped_sub W (lattice_relation_polynomial_family (a i))) = F.r.N (tag_of 0 fun _ => F.pr path_x.zero_2) (tag_of 0 a) q := by
  rw [submodule_rank_relation.cardinality_q_transform (fun i => E.dual_relation_holds_for_inr_element _ (ha i)), ← E.S_N_recurrence]
  rfl

theorem cardinality_p_transform [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, is_valid_r F (b k)) (p : Matrix κ μ ℚ) :
    finite_strict_complete_distance.log_cubed_bound (M := W.N) (prodLift_x p fun k => psi_bot_comap W (fr (b k))) =
      Fintype.card μ - F.r.N (tag_of 0 b) (tag_of 0 fun _ => F.pc path_x.zero_2) p := by
  rw [submodule_rank_relation.cardinality_p_transform (fun k => E.filter_limit_single_component _ (hb k)), ← unit_rank_bound F μ, ← E.S_N_recurrence, ← E.S_N_recurrence]
  rfl

theorem val_top_formula : finite_strict_complete_distance.log_cubed_bound (⊤ : W.N.Sub Unit) = 1 := by
  have h := E.cardinality_p_transform W (μ := Unit) (b := (Empty.elim : Empty → F.R)) (fun k => k.elim) 0
  simpa [kernel_empty_eq_top, F.r.zero] using h

theorem pc_pr_decomposition (h : compatible_relation r₀) {x : path_x Nat_index_type} (hx : is_valid_indexed_element I x) :
    gaussian_embedding_chernoff r (fun (_ : Bool) y => lattice_relation_polynomial_family (F.pc (truncated_shift x y))) (fun _ y => fr (F.pr (truncated_shift x y)))
      fun _ _ => path_x.step_repr_inner_product_formula I x x := by
  obtain ⟨q, ξ, r', hf, hG, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.supported_implies_self_comparable
  refine ⟨q, ξ, r', hf, hG, fun b a m => ?_⟩
  rw [← hN, ← F.agree _ _ _ (fun _ => hx.truncated_shift _) fun _ => hx.truncated_shift _, ← E.S_N_recurrence]
  rfl

theorem read_validity (h : compatible_relation r₀) {x : path_x Nat_index_type} (hx : is_valid_indexed_element I x) (b : ℝ) :
    is_valid_subspace lattice_relation_polynomial_family fr W (W.read Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨fr (F.pr path_x.zero_2), 0⟩ (fun y => lattice_relation_polynomial_family (F.pc (truncated_shift x y))) 0 b)) := by
  have h0 : truncated_shift x 0 = path_x.zero_2 := ite_eq_left le_rfl
  have hF := E.pc_pr_decomposition h hx
  have hc : ∀ _ : Bool, lattice_relation_polynomial_family (F.pc (truncated_shift x 0)) = lattice_relation_polynomial_family (F.pc path_x.zero_2) := fun _ => by rw [h0]
  have hr : ∀ _ : Bool, fr (F.pr (truncated_shift x 0)) = fr (F.pr path_x.zero_2) := fun _ => by rw [h0]
  rcases (Real.sqrt_nonneg (path_x.step_repr_inner_product_formula I x x)).eq_or_lt with hσ | hσ
  · have hb := bounds_submodule_rank_relation ρ ⟨fr (F.pr path_x.zero_2), 0⟩ (fun y => lattice_relation_polynomial_family (F.pc (truncated_shift x y))) 0 b
    rw [h0] at hb
    have hl := read_rel_to_real W le_sup_right ((sub_pow_unit_eq_id _).le.trans hb.1) (hb.2.trans (sub_pow_unit_eq_id _).ge)
    rw [sub_pow_unit_eq_id, hF.rel_measure_single hc hr ρ true, ← hσ, Real.exp_zero, one_mul] at hl
    rcases gaussian_tail_at_zero_is_zero_or_one b with e | e <;> rw [e] at hl
    · exact .inl (finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 bot_le (by simp [hl, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation])).symm
    · exact .inr (.inl (finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 le_top (by simp [hl, E.val_top_formula W])))
  · have hu : is_valid_c F (F.value_group_s x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hτ : is_valid_r F (F.sτ x b) := .inr ⟨x, b, hx, hσ, rfl⟩
    have hs := F.source x b hx hσ
    have ht := F.target x b hx hσ
    refine .inr (.inr ⟨_, _, hu, hτ, congrArg _ (Eq.symm ?_), congrArg _ (Eq.symm ?_)⟩)
    · exact hF.U_join_K_equals_gaussian hc hr ρ E.commutation_preserves_relation true (Real.sqrt_pos.1 hσ)
        ⟨E.dual_relation_holds_for_inr_element _ hu, fun y hy => (E.one_eq_mk_zero_zero_gamma_ordered_group_construction ⟨_, 0⟩ ⟨_, 0⟩).trans_le (hs.kill y hy),
          hs.mass.trans_eq (E.one_eq_mk_zero_zero_gamma_ordered_group_construction ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
    · exact hF.U_meet_K_join_K_equals_gaussian hc hr ρ E.commutation_preserves_relation true (Real.sqrt_pos.1 hσ)
        ⟨E.filter_limit_single_component _ hτ, fun y hy => (E.one_eq_mk_zero_zero_gamma_ordered_group_construction ⟨_, 0⟩ ⟨_, 0⟩).trans_le (ht.kill y hy),
          ht.mass.trans_eq (E.one_eq_mk_zero_zero_gamma_ordered_group_construction ⟨_, 0⟩ ⟨_, 0⟩).symm⟩ 0
end compatible_embedding_submodule_rank_relation

variable {W : parameter_conditions ρ (lattice_relation_polynomial_family (F.pc path_x.zero_2)) (fr (F.pr path_x.zero_2))}

theorem exists_complex_lift {U : ι → W.N.Sub Unit} (hU : ∀ i, is_valid_subspace lattice_relation_polynomial_family fr W (U i)) (q : Matrix μ ι ℚ) :
    ∃ (a : ι → F.C) (q' : Matrix μ ι ℚ), (∀ i, is_valid_c F (a i)) ∧ sup_map_matrix q U = sup_map_matrix q' fun i => mapped_sub W (lattice_relation_polynomial_family (a i)) := by
  have : ∀ i, ∃ (u : F.C) (v : μ → ℚ), is_valid_c F u ∧ Sub_scaled (fun m => q m i) (U i) = Sub_scaled v (mapped_sub W (lattice_relation_polynomial_family u)) := fun i => by
    rcases hU i with h | h | ⟨u, τ, hu, -, h, -⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3 _).trans (le_bot_iff.1 (submodule_map_le_comap_iff.2 (le_top.trans (sub_comap_zero _).ge))).symm
    · exact ⟨_, _, .inl rfl, by rw [h, sub_u_at_c0_is_top]⟩
    · exact ⟨u, _, hu, by rw [h]⟩
  choose a v ha boolean_component_weight using this
  exact ⟨a, fun m i => v i m, ha, Finset.sup_congr rfl fun i _ => boolean_component_weight i⟩

theorem exists_real_lift {K : κ → W.N.Sub Unit} (hK : ∀ k, is_valid_subspace lattice_relation_polynomial_family fr W (K k)) (p : Matrix κ μ ℚ) :
    ∃ (b : κ → F.R) (p' : Matrix κ μ ℚ), (∀ k, is_valid_r F (b k)) ∧ prodLift_x p K = prodLift_x p' fun k => psi_bot_comap W (fr (b k)) := by
  have : ∀ k, ∃ (τ : F.R) (v : μ → ℚ), is_valid_r F τ ∧
      (K k).reindex_T (fun _ m => p k m) = (psi_bot_comap W (fr τ)).reindex_T fun _ m => v m := fun k => by
    rcases hK k with h | h | ⟨u, τ, -, hτ, -, h⟩
    · exact ⟨_, _, .inl rfl, by rw [h, sub_tau_at_r0_is_bot]⟩
    · refine ⟨_, 0, .inl rfl, ?_⟩
      rw [h]
      exact (sub_comap_top _).trans (sub_comap_zero _).symm
    · exact ⟨τ, _, hτ, by rw [h]⟩
  choose b v hb boolean_component_weight using this
  exact ⟨b, v, hb, Finset.inf_congr rfl fun k _ => boolean_component_weight k⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
