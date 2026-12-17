module
public import Proofs.unit_subobject_action

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open matroid_structure_entropy_decomposition_determinant_4
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem valuation_smul_le_probabilistic_independence_bounds (c : K) (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : proj_first_component (c • f) ≤ proj_first_component f := matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_smul_le_submodule_lattice_operations_2 c f ⊤
theorem valuation_zero_is_bot : proj_first_component (0 : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) = ⊥ := support_eq_bot_iff_x.2 rfl

namespace Stab
variable {S : M.Sub Unit}

theorem top (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : Stab f ⊤ := le_top
theorem bot_2 (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : Stab f ⊥ := (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_bot_is_bot f).le

theorem stab_mul_eq_self {u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ} (h : Stab u.1 S) : S.sub_map_by_endomorphism u.1 = S :=
  finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 h (unit_action_preserves_card u S).ge

theorem action_preserves_membership {u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ} (h : Stab u.1 S) : Stab (u⁻¹).1 S :=
  ((congrArg (fun T => T.sub_map_by_endomorphism (u⁻¹).1) (stab_mul_eq_self h)).symm.trans (matroid_structure_entropy_decomposition_determinant_4.Sub.seminorm_map_unit_smul u S)).le
end Stab

def stab_subalgebra (S : M.Sub Unit) : Subalgebra K M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra where
  carrier := {f | Stab f S}
  mul_mem' := Stab.mul
  add_mem' := Stab.add
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.one_2 S).smul c

namespace orthogonal_decomposition_probabilistic_independence_bounds
variable (G : orthogonal_decomposition_probabilistic_independence_bounds M) {f g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}

theorem pi_separation_implies_eq (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.left_cancellation_generators fun a => G.right_cancellation_generators fun b => h a b

theorem pi_mul_sum_left (φ : ℤ → K) (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (a b : ℤ) :
    G.π a * (G.of_Over_pair φ * f) * G.π b = φ a • (G.π a * f * G.π b) := by
  rw [← mul_assoc, G.left_mul_pi_as_smul, smul_mul_assoc, smul_mul_assoc]

theorem pi_mul_char_shift (φ : ℤ → K) (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (a b : ℤ) :
    G.π a * (f * G.of_Over_pair φ) * G.π b = φ b • (G.π a * f * G.π b) := by
  rw [← mul_assoc, mul_assoc _ (G.of_Over_pair φ), G.right_mul_pi_as_smul, mul_smul_comm]

theorem product_expansion_dual_module_derivation_divided_power (s : Finset ℤ) (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  have zero : ∀ m ∉ s, f * G.π m * g = 0 := fun m hm =>
    (h m hm).elim (fun h => by rw [h, zero_mul]) fun h => by rw [mul_assoc, h, mul_zero]
  rw [← sub_eq_zero]
  refine norm_zero_of_tendsto_zero_bound G.trace_complement_tendsto_zero ((Filter.eventually_ge_atTop s).mono fun t ht => ?_)
  have : f * g - ∑ m ∈ s, f * G.π m * g = f * (1 - ∑ i ∈ t, G.π i) * g := by
    rw [Finset.sum_subset ht fun m _ hm => zero m hm, mul_sub, sub_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
  exact this ▸ (finite_strict_complete_distance.seminorm_submultiplicative _ _).1.trans (finite_strict_complete_distance.seminorm_submultiplicative _ _).2

theorem pi_shift_via_injection {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ)
    (b : ℤ) : f * G.π b = G.π (σ b) * f := G.left_cancellation_generators fun a => by
  rw [← mul_assoc, ← mul_assoc, G.pi_mul_orthogonality_filtration_shift_and_stabilization_3]
  split_ifs with ha
  · subst ha
    refine G.right_cancellation_generators fun c => ?_
    by_cases hc : c = b
    · rw [hc, mul_assoc _ (G.π b), G.idem]
    · rw [mul_assoc _ (G.π b), G.multidim_character_sum b c (Ne.symm hc), mul_zero, h (σ b) c fun e => hc (hσ e).symm]
  · rw [zero_mul]
    exact h a b ha

def div_nat_map (s : Set ℤ) : M.Sub Unit := ⨆ l ∈ s, proj_first_component (G.π l)
theorem eq_Ici_filter (i : ℤ) : G.upper_tail_sup i = G.div_nat_map (Set.Ici i) := rfl
theorem eq_Iio_filter (i : ℤ) : G.lower_tail_sup i = G.div_nat_map (Set.Iio i) := rfl
theorem apply_eq_sup (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (s : Set ℤ) : (G.div_nat_map s).sub_map_by_endomorphism f = ⨆ l ∈ s, proj_first_component (f * G.π l) := by
  rw [div_nat_map, ← G.of_filtration_pair_tov_chain_3, G.indicator_pi_action]

theorem pi_val_le {s : Set ℤ} {l : ℤ} (h : l ∈ s) : proj_first_component (G.π l) ≤ G.div_nat_map s := le_iSup₂_of_le l h le_rfl
theorem le_iff_annihilate {s : Set ℤ} : proj_first_component f ≤ G.div_nat_map s ↔ ∀ a ∉ s, G.π a * f = 0 := by
  refine ⟨fun h a ha => ?_, fun h => ?_⟩
  · rw [← support_eq_bot_iff_x, support_mul_anti_mul, ← le_bot_iff]
    refine (matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ h).trans ?_
    rw [G.apply_eq_sup]
    exact iSup₂_le fun l hl => le_of_eq (by rw [G.multidim_character_sum a l (ne_of_mem_of_not_mem hl ha).symm, valuation_zero_is_bot])
  · rw [div_nat_map, ← G.of_filtration_pair_tov_chain_3, support_le_idempotent_iff (G.indicator_idempotent_filtration_shift_and_stabilization s)]
    refine G.left_cancellation_generators fun a => ?_
    rw [← mul_assoc, probability_x, left_mul_pi_as_smul]
    by_cases ha : a ∈ s
    · rw [Set.indicator_of_mem ha, Pi.one_apply, one_smul]
    · rw [Set.indicator_of_notMem ha, zero_smul, zero_mul, h a ha]

theorem le_two_sets_iff {s t : Set ℤ} :
    (G.div_nat_map s).sub_map_by_endomorphism f ≤ G.div_nat_map t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  rw [G.apply_eq_sup, iSup₂_le_iff]
  simp only [G.le_iff_annihilate, ← mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

theorem le_iff_filtration_shift_and_stabilization_2 {i j : ℤ} :
    (G.upper_tail_sup i).sub_map_by_endomorphism f ≤ G.upper_tail_sup j ↔ ∀ a < j, ∀ b ≥ i, G.π a * f * G.π b = 0 := by
  rw [G.eq_Ici_filter i, G.eq_Ici_filter j, le_two_sets_iff]
  simp only [Set.mem_Ici, not_le, ge_iff_le]

theorem le_iff_filtration_shift_and_stabilization_3 {i j : ℤ} :
    (G.lower_tail_sup i).sub_map_by_endomorphism f ≤ G.lower_tail_sup j ↔ ∀ a ≥ j, ∀ b < i, G.π a * f * G.π b = 0 := by
  rw [G.eq_Iio_filter i, G.eq_Iio_filter j, le_two_sets_iff]
  simp only [Set.mem_Iio, not_lt, ge_iff_le]

theorem stab (φ : ℤ → K) (s : Set ℤ) : Stab (G.of_Over_pair φ) (G.div_nat_map s) := by
  refine G.stab_of_distinguished (fun i => ?_) φ
  rw [Stab, G.apply_eq_sup]
  refine iSup₂_le fun l hl => ?_
  rw [G.pi_mul_orthogonality_filtration_shift_and_stabilization_3]
  split_ifs with h
  · exact G.pi_val_le (by rwa [h])
  · rw [valuation_zero_is_bot]
    exact bot_le

def good_action_structure (g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : Prop := ∀ a b, a ≤ b → G.π a * g * G.π b = G.π a * G.π b

variable {G}

theorem iff_upper_filter : G.good_action_structure g ↔ ∀ i, (G.upper_tail_sup i).sub_map_by_endomorphism (g - 1) ≤ G.upper_tail_sup (i + 1) := by
  simp only [good_action_structure, le_iff_filtration_shift_and_stabilization_2, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩

theorem good_action_structure.lift_matrix_invariance (h : G.good_action_structure g) (i : ℤ) : Stab g (G.upper_tail_sup i) :=
  G.le_iff_filtration_shift_and_stabilization_2.2 fun a ha b hb => by rw [h a b (by omega), G.multidim_character_sum a b (by omega)]

theorem good_action_structure.mul (hf : G.good_action_structure f) (hg : G.good_action_structure g) : G.good_action_structure (f * g) := by
  intro a b hab
  have key : G.π a * (f * g) * G.π b = ∑ m ∈ Finset.Icc b a, G.π a * f * G.π m * (g * G.π b) := by
    rw [← mul_assoc, mul_assoc _ g]
    refine G.product_expansion_dual_module_derivation_divided_power _ fun m hm => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hm | hm
    · exact .inr (by rw [← mul_assoc, hg m b (by omega), G.multidim_character_sum m b (by omega)])
    · exact .inl (by rw [hf a m (by omega), G.multidim_character_sum a m (by omega)])
  rw [key]
  rcases hab.lt_or_eq with hab | rfl
  · rw [Finset.Icc_eq_empty_of_lt hab, Finset.sum_empty, G.multidim_character_sum a b hab.ne]
  · rw [Finset.Icc_self, Finset.sum_singleton, hf a a le_rfl, G.idem, ← mul_assoc, hg a a le_rfl, G.idem]

theorem good_action_structure.stab_eq_one (h : G.good_action_structure g) (h' : ∀ i, Stab g (G.lower_tail_sup i)) : g = 1 := G.pi_separation_implies_eq fun a b => by
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [G.le_iff_filtration_shift_and_stabilization_3.1 (h' a) a le_rfl b hab, G.multidim_character_sum a b hab.ne']
end orthogonal_decomposition_probabilistic_independence_bounds
end entropy_decomposition_determinant.probabilistic_independence_bounds
