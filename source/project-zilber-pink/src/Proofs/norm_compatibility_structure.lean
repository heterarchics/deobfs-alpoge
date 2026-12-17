module

public import Proofs.canonical_submodule_pair
public import Proofs.submodular_rank_shift_bounds
public import Proofs.path_support_pairing_algebra

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
open matroid_structure_entropy_decomposition_determinant_4.Sub

variable {r₀ : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)} {I : Finset Nat_index_type} (F : indexed_extension_data r₀ I)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def approximation_data_approximation_hypotheses_valuation_definitions_2 (u : F.C) : Prop := u = F.pc path_x.integrable_zero_2 ∨ ∃ x b, is_valid_indexed_element I x ∧ 0 < indexed_norm I x ∧ u = F.trace_zero_sl2_subalgebra x b
def is_valid_r (τ : F.R) : Prop := τ = F.pr path_x.integrable_zero_2 ∨ ∃ x b, is_valid_indexed_element I x ∧ 0 < indexed_norm I x ∧ τ = F.sτ x b

theorem unit_card_cubed_bounded (μ : Type) [Fintype μ] [DecidableEq μ] :
    (F.r.N (tag_of 0 fun _ => F.pr path_x.integrable_zero_2) (tag_of 0 fun _ => F.pc path_x.integrable_zero_2)
      (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ := by
  have h := F.column_norm_nonneg (ι := Empty) (ρ := μ) Empty.elim 0 0 le_rfl fun i => i.elim
  rwa [← matrix_norm_structure_indexed_norm_entropy_fiber.indep_family_reindex _ _ _ _ (Equiv.emptySum Empty μ).symm (Equiv.refl _), Real.exp_zero,
    sub_self, zero_mul, zero_add] at h

theorem column_norm_nonneg [DecidableEq μ] {a : ι → F.C} (ha : ∀ i, approximation_data_approximation_hypotheses_valuation_definitions_2 F (a i)) (v : Matrix μ ι ℚ) :
    column_shift_rank_identity F.r (F.pc path_x.integrable_zero_2) (F.pr path_x.integrable_zero_2) a v :=
  fun c hc => F.column_norm_nonneg a v c hc ha

theorem row_norm_nonneg [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, is_valid_r F (b k)) (v : Matrix κ μ ℚ) :
    row_shift_rank_identity F.r (F.pc path_x.integrable_zero_2) (F.pr path_x.integrable_zero_2) b v :=
  fun c hc => F.row_norm_nonneg b v c hc hb

structure embedding_data_automorphic_transfer_framework {C R : Type} (r : finite_generation_bound C R) (A_factorial_bound : F.C → C) (fr : F.R → R) : Prop where
  integral_scaling_preserves_relation : r.good_shift_structure
  S_N_recurrence : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag F.R) (a : ι → Tag F.C)
    (m : Matrix κ ι ℚ), r.N (Tag.map fr ∘ b) (Tag.map A_factorial_bound ∘ a) m = F.r.N b a m
  norm_at_inr_point_v2 : ∀ u, approximation_data_approximation_hypotheses_valuation_definitions_2 F u → r.column_monotone_in_tag (A_factorial_bound u) (A_factorial_bound (F.pc path_x.integrable_zero_2))
  norm_at_inr_point : ∀ τ, is_valid_r F τ → r.row_monotone_in_tag (fr τ) (fr (F.pr path_x.integrable_zero_2))

variable {F} {C R : Type} {r : finite_generation_bound C R} {A_factorial_bound : F.C → C} {fr : F.R → R} {ρ : relation_data_indexed_norm_entropy_fiber r}

def is_trivial_or_atomic_sub (A_factorial_bound : F.C → C) (fr : F.R → R) {c₀ : C} {t₀ : R} (W : parameter_conditions ρ c₀ t₀)
    (U : W.N.Sub Unit) : Prop :=
  U = ⊥ ∨ U = ⊤ ∨ ∃ u τ, approximation_data_approximation_hypotheses_valuation_definitions_2 F u ∧ is_valid_r F τ ∧ U = g_S_bound W (A_factorial_bound u) ∧ U = equiv_extension_pointwise_iff W (fr τ)

theorem indicator_zero_or_one (b : ℝ) : gaussian_tail_probability_indexed_norm_entropy_fiber 0 b = 0 ∨ gaussian_tail_probability_indexed_norm_entropy_fiber 0 b = 1 := by
  unfold gaussian_tail_probability_indexed_norm_entropy_fiber
  rcases le_or_gt b 0 with h | h
  · simp [h]
  · simp [h.not_ge]

namespace embedding_data_automorphic_transfer_framework
variable (E : embedding_data_automorphic_transfer_framework F r A_factorial_bound fr) (W : parameter_conditions ρ (A_factorial_bound (F.pc path_x.integrable_zero_2)) (fr (F.pr path_x.integrable_zero_2)))
include E

theorem ev_z_ratio_formula (b : Tag F.R) (a : Tag F.C) : r.one_2 (b.map fr) (a.map A_factorial_bound) = F.r.one_2 b a :=
  congrArg _ (E.S_N_recurrence (fun _ : Unit => b) (fun _ : Unit => a) 1)

theorem sup_only_eq_rN {a : ι → F.C} (ha : ∀ i, approximation_data_approximation_hypotheses_valuation_definitions_2 F (a i)) (q : Matrix μ ι ℚ) :
    finite_strict_complete_distance.theta_log_map (M := W.N) (growth_from_cols q fun i => g_S_bound W (A_factorial_bound (a i))) =
      F.r.N (tag_of 0 fun _ => F.pr path_x.integrable_zero_2) (tag_of 0 a) q := by
  rw [submodule_rank_relation.sup_only_eq_rN (W := W) (fun i => E.norm_at_inr_point_v2 _ (ha i)) q]
  exact congrArg _ (E.S_N_recurrence (tag_of 0 fun _ => F.pr path_x.integrable_zero_2) (tag_of 0 a) q)

theorem row_sub_norm_eq [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, is_valid_r F (b k)) (p : Matrix κ μ ℚ) :
    finite_strict_complete_distance.theta_log_map (M := W.N) (row_at_label p fun k => equiv_extension_pointwise_iff W (fr (b k))) =
      Fintype.card μ - F.r.N (tag_of 0 b) (tag_of 0 fun _ => F.pc path_x.integrable_zero_2) p := by
  rw [submodule_rank_relation.row_sub_norm_eq (W := W) (fun k => E.norm_at_inr_point _ (hb k)) p, ← unit_card_cubed_bounded F μ]
  exact congrArg₂ (fun s t : ℝ≥0 => (s : ℝ) - t)
    (E.S_N_recurrence (tag_of 0 fun _ => F.pr path_x.integrable_zero_2) (tag_of 0 fun _ => F.pc path_x.integrable_zero_2) 1)
    (E.S_N_recurrence (tag_of 0 b) (tag_of 0 fun _ => F.pc path_x.integrable_zero_2) p)

theorem rank_top_formula : finite_strict_complete_distance.theta_log_map (⊤ : W.N.Sub Unit) = 1 := by
  have h := E.row_sub_norm_eq W (b := Empty.elim) (fun k => k.elim) (0 : Matrix Empty Unit ℚ)
  simpa [row_at_label, F.r.zero] using h

theorem pair_eval_property (h : compatible_relation r₀) {x : path_x Nat_index_type} (hx : is_valid_indexed_element I x) :
    gaussian_embedding_chernoff r (fun (_ : Bool) y => A_factorial_bound (F.pc (supported_smul x y))) (fun _ y => fr (F.pr (supported_smul x y)))
      fun _ _ => path_x.pairing_formula_via_coefficients I x x := by
  obtain ⟨q, ξ, r', hF, hG, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.supported_self_pairing
  refine ⟨q, ξ, r', hF, hG, fun b a m => ?_⟩
  rw [← hN]
  exact (E.S_N_recurrence _ _ m).trans (F.agree (fun k => ⟨supported_smul x (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨supported_smul x (a i).2.1, (a i).2.2⟩) m (fun _ => hx.supported_smul _) fun _ => hx.supported_smul _)

theorem read_unit_is_trivial_or_atomic (h : compatible_relation r₀) {x : path_x Nat_index_type} (hx : is_valid_indexed_element I x) (b : ℝ) :
    is_trivial_or_atomic_sub A_factorial_bound fr W (W.read Unit
      (ρ.predicate_monotone_in_radius_v2 ⟨fr (F.pr path_x.integrable_zero_2), 0⟩ (fun y => A_factorial_bound (F.pc (supported_smul x y))) 0 b)) := by
  have hI := E.pair_eval_property h hx
  have hc : ∀ _ : Bool, A_factorial_bound (F.pc (supported_smul x 0)) = A_factorial_bound (F.pc path_x.integrable_zero_2) := fun _ => by simp [supported_smul]
  have hr : ∀ _ : Bool, fr (F.pr (supported_smul x 0)) = fr (F.pr path_x.integrable_zero_2) := fun _ => by simp [supported_smul]
  rcases (Real.sqrt_nonneg (path_x.pairing_formula_via_coefficients I x x)).eq_or_lt with hσ | hσ
  · obtain ⟨h1, h2⟩ := kernel_bounded_by ρ ⟨fr (F.pr path_x.integrable_zero_2), 0⟩ (fun y => A_factorial_bound (F.pc (supported_smul x y))) 0 b
    have hl := read_rel_toReal W le_sup_right (S := ρ.predicate_monotone_in_radius_v2 _ _ 0 b) (by rwa [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id])
      (by simpa [supported_smul, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id] using h2)
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id, hI.measure_rel_pc_base hc hr ρ true, ← hσ, Real.exp_zero, one_mul] at hl
    rcases indicator_zero_or_one b with ht | ht <;> rw [ht, ENNReal.toReal_ofReal (by norm_num)] at hl
    · exact Or.inl (finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 bot_le (by rw [hl, finite_strict_complete_distance.rank_bot_zero])).symm
    · exact Or.inr (Or.inl (finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 le_top (by rw [hl, E.rank_top_formula W])))
  have hs : 0 < indexed_norm I x := hσ
  have hG := Real.sqrt_pos.mp hσ
  have eval2_homogeneous_scaling_compatible_embedding_lifting := F.source x b hx hs
  have divisibility_property_for_object := F.target x b hx hs
  refine .inr (.inr ⟨_, _, .inr ⟨x, b, hx, hs, rfl⟩, .inr ⟨x, b, hx, hs, rfl⟩, ?_, ?_⟩)
  · rw [← hI.U_join_K_eq_pc_halfspace hc hr ρ E.integral_scaling_preserves_relation true hG ⟨E.norm_at_inr_point_v2 _ (.inr ⟨x, b, hx, hs, rfl⟩),
      fun y hy => (E.ev_z_ratio_formula _ _).trans_le (eval2_homogeneous_scaling_compatible_embedding_lifting.kill y hy), eval2_homogeneous_scaling_compatible_embedding_lifting.mass.trans_eq (E.ev_z_ratio_formula _ _).symm⟩ 0]
    rfl
  · rw [← hI.U_meet_K_eq_pc_halfspace hc hr ρ E.integral_scaling_preserves_relation true hG ⟨E.norm_at_inr_point _ (.inr ⟨x, b, hx, hs, rfl⟩),
      fun y hy => (E.ev_z_ratio_formula _ _).trans_le (divisibility_property_for_object.kill y hy), divisibility_property_for_object.mass.trans_eq (E.ev_z_ratio_formula _ _).symm⟩ 0]
    rfl
end embedding_data_automorphic_transfer_framework

variable {W : parameter_conditions ρ (A_factorial_bound (F.pc path_x.integrable_zero_2)) (fr (F.pr path_x.integrable_zero_2))}

theorem exists_column_decomposition {U : ι → W.N.Sub Unit} (hU : ∀ i, is_trivial_or_atomic_sub A_factorial_bound fr W (U i)) (q : Matrix μ ι ℚ) :
    ∃ (a : ι → F.C) (q' : Matrix μ ι ℚ), (∀ i, approximation_data_approximation_hypotheses_valuation_definitions_2 F (a i)) ∧
      growth_from_cols q U = growth_from_cols q' fun i => g_S_bound W (A_factorial_bound (a i)) := by
  have : ∀ i, ∃ u v, approximation_data_approximation_hypotheses_valuation_definitions_2 F u ∧ vec_single_of_vanishing (fun m => q m i) (U i) = vec_single_of_vanishing v (g_S_bound W (A_factorial_bound u)) := fun i => by
    rcases hU i with h | h | ⟨u, -, hu, -, h, -⟩
    · exact ⟨_, 0, .inl rfl, by rw [h, vec_single_of_vanishing, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_bot_submodule_lattice_operations_3]; exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_zero_eq_bot _).symm⟩
    · exact ⟨_, _, .inl rfl, by rw [h, sub_u_at_c0_is_top]⟩
    · exact ⟨u, _, hu, by rw [h]⟩
  choose a v ha boolean_component_weight using this
  exact ⟨a, Matrix.of fun m i => v i m, ha, Finset.sup_congr rfl fun i _ => boolean_component_weight i⟩

theorem exists_row_decomposition {K : κ → W.N.Sub Unit} (hK : ∀ k, is_trivial_or_atomic_sub A_factorial_bound fr W (K k)) (p : Matrix κ μ ℚ) :
    ∃ (b : κ → F.R) (p' : Matrix κ μ ℚ), (∀ k, is_valid_r F (b k)) ∧
      row_at_label p K = row_at_label p' fun k => equiv_extension_pointwise_iff W (fr (b k)) := by
  have : ∀ k, ∃ (τ : F.R) (v : μ → ℚ), is_valid_r F τ ∧
      preimage_2 (fun _ m => p k m) (K k) = preimage_2 (fun _ m => v m) (equiv_extension_pointwise_iff W (fr τ)) := fun k => by
    rcases hK k with h | h | ⟨-, τ, -, hτ, -, h⟩
    · exact ⟨_, _, .inl rfl, by rw [h, at_r0_is_bot]⟩
    · exact ⟨_, 0, .inl rfl, by rw [h]; exact (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_top _).trans (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_zero_eq_top _).symm⟩
    · exact ⟨τ, _, hτ, by rw [h]⟩
  choose b v hb boolean_component_weight using this
  exact ⟨b, Matrix.of fun k m => v k m, hb, Finset.inf_congr rfl fun k _ => boolean_component_weight k⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
