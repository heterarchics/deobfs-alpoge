module
public import Proofs.pi_map_submodule_rank
public import Proofs.submodule_seminorm_lattice

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
namespace matrix_step_filtration_foundations.step_idempotent_family_filtration
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {z z' : M.F} {R : ℕ}

theorem step_top_for_large_a (hz : is_step_function_matrix_step_filtration_foundations z R) {m : ℤ} (hm : m ≤ -R) : z.step m = ⊤ :=
  top_unique (by rw [← hz.2.1]; exact z.anti (by exact_mod_cast hm))

theorem step_above_range_is_bot (hz : is_step_function_matrix_step_filtration_foundations z R) {m : ℤ} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  eq_bot_iff.2 (by rw [← hz.2.2]; exact z.anti (by exact_mod_cast Int.add_one_le_iff.2 hm))

theorem step_sup_over_half_line (hz : is_step_function_matrix_step_filtration_foundations z R) (a : ℝ) : ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    exact z.anti (Int.cast_le.2 (Int.le_ceil_iff.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])))
  · exact Set.mem_Ioi.2 (by push_cast; linarith [Int.ceil_lt_add_one a])

theorem transform_eq_half (hz : is_step_function_matrix_step_filtration_foundations z R) (m : ℤ) : z.measure_m_equals_opaque_constant {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have hs : z.step (m - 1 / 2) = z.step m := by
    rw [hz.1]; congr 2; exact Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  refine ⟨?_, hs⟩
  have h0 : z.measure_m_equals_opaque_constant.real (Set.Ico ((m : ℝ) - 1 / 2) m) = 0 := by
    rw [← Set.Ici_sdiff_Ici, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, hs, sub_self]
  rw [measureReal_eq_zero_iff] at h0
  exact measure_mono_null (Set.singleton_subset_iff.2
    (show (m : ℝ) - 1 / 2 ∈ Set.Ico ((m : ℝ) - 1 / 2) m from ⟨le_rfl, by linarith⟩)) h0

private theorem compl_unique_step_idempotent_family_filtration {x y c : M.Sub Unit} (hxy : x ≤ y) (hx : IsCompl x c) (hy : IsCompl y c) : x = y := by
  have v := valued_lattice.val_add_modular x c
  have w := valued_lattice.val_add_modular y c
  rw [hx.sup_eq_top, hx.inf_eq_bot] at v
  rw [hy.sup_eq_top, hy.inf_eq_bot] at w
  exact hxy.eq_of_not_lt fun hlt => (valued_lattice.strict hlt).ne (by linarith)

variable (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z') (hz : is_step_function_matrix_step_filtration_foundations z R)
include h hz

theorem step_compl (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) := by
  rw [← step_sup_over_half_line hz a]; exact h.symm.neg_relation_step_sup_compl a

theorem step_compl_at_integer (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := step_compl h hz ((1 - m : ℤ) : ℝ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

theorem z_prime_satisfies_R : is_step_function_matrix_step_filtration_foundations z' R := by
  refine ⟨fun a => (compl_unique_step_idempotent_family_filtration (z'.anti (Int.le_ceil a))
    (by simpa using step_compl h hz (⌈a⌉ : ℤ)) (step_compl h hz a)).symm, ?_, ?_⟩
  · simpa [hz.2.2] using (step_compl_at_integer h hz (R + 1)).sup_eq_top
  · simpa [hz.2.1, add_comm] using (step_compl_at_integer h hz (-R)).inf_eq_bot

omit h hz in
structure step_idempotent_structure (z z' : M.F) (R : ℕ) (e : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : Prop where
  weight_inverse_exists : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z'
  int : is_step_function_matrix_step_filtration_foundations z R
  idem : ∀ m, e m * e m = e m
  g_S_bound : ∀ m : ℤ, sub_map_by_endomorphism (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, sub_map_by_endomorphism (1 - e m) ⊤ = z'.step (1 - m : ℤ)

theorem exists_idempotent_family : ∃ e, step_idempotent_structure z z' R e := by
  choose e he using fun m : ℤ => matroid_structure_entropy_decomposition_determinant_4.compl_pair_gives_idempotent (step_compl_at_integer h hz m)
  exact ⟨e, h, hz, fun m => (he m).1, fun m => (he m).2.1, fun m => (he m).2.2⟩

omit h hz
def div_nat_map (e : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (m : ℤ) : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra := e m - e (m + 1)

private theorem sum_difference_telescopes (e : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (a : ℤ) :
    ∀ n : ℕ, ∑ m ∈ Finset.Icc a (a + n), div_nat_map e m = e a - e (a + n + 1)
  | 0 => by simp [div_nat_map]
  | n + 1 => by
    rw [Nat.cast_succ, ← add_assoc, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
      Finset.sum_insert (by simp), sum_difference_telescopes e a n, div_nat_map]
    abel

namespace step_idempotent_structure
variable {e : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (c : step_idempotent_structure z z' R e)
include c

theorem one_minus_em_idempotent (m : ℤ) : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem ker_one_minus_em_shifted (m : ℤ) : sub_map_by_endomorphism (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem e_mul_e_eq_e_left {l m : ℤ} (hl : l ≤ m) : e l * e m = e m :=
  (matroid_structure_entropy_decomposition_determinant_4.Sub.top_seminorm_le_iff_mul_eq (c.idem l)).1 (by rw [c.g_S_bound, c.g_S_bound]; exact z.anti (Int.cast_le.2 hl))

theorem e_mul_e_eq_e_right {l m : ℤ} (hl : l ≤ m) : e m * e l = e m := by
  have H := (matroid_structure_entropy_decomposition_determinant_4.Sub.top_seminorm_le_iff_mul_eq (f := 1 - e l) (c.one_minus_em_idempotent m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  calc _ = (1 - e m) * (1 - e l) - (1 - e m - e l) := by noncomm_ring
    _ = e m := by rw [H]; abel

theorem e_vanishes_above_R {m : ℤ} (hm : (R : ℤ) < m) : e m = 0 :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.annihilator_top_eq_bot_iff.1 (by rw [c.g_S_bound]; exact step_above_range_is_bot c.int hm)

theorem stab_eq_one {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.annihilator_top_eq_bot_iff.1
    (by rw [c.ker]; exact step_above_range_is_bot (z_prime_satisfies_R c.weight_inverse_exists c.int) (by omega)))).symm

theorem e_mul_diff_absorbs {l m : ℤ} (hl : l ≤ m) : e l * div_nat_map e m = div_nat_map e m := by
  rw [div_nat_map, mul_sub, c.e_mul_e_eq_e_left hl, c.e_mul_e_eq_e_left (by omega : l ≤ m + 1)]

theorem e_mul_diff_vanishes {l m : ℤ} (hl : m < l) : e l * div_nat_map e m = 0 := by
  rw [div_nat_map, mul_sub, c.e_mul_e_eq_e_right hl.le, c.e_mul_e_eq_e_right (by omega : m + 1 ≤ l), sub_self]

theorem diff_mul_e_absorbs {l m : ℤ} (hl : l ≤ m) : div_nat_map e m * e l = div_nat_map e m := by
  rw [div_nat_map, sub_mul, c.e_mul_e_eq_e_right hl, c.e_mul_e_eq_e_right (by omega : l ≤ m + 1)]

theorem diff_mul_e_vanishes {l m : ℤ} (hl : m < l) : div_nat_map e m * e l = 0 := by
  rw [div_nat_map, sub_mul, c.e_mul_e_eq_e_left hl.le, c.e_mul_e_eq_e_left (by omega : m + 1 ≤ l), sub_self]

theorem diff_idempotent (m : ℤ) : div_nat_map e m * div_nat_map e m = div_nat_map e m := by
  nth_rw 1 [div_nat_map]
  rw [sub_mul, c.e_mul_diff_absorbs le_rfl, c.e_mul_diff_vanishes (lt_add_one m), sub_zero]

theorem orthogonal_idempotents_vanish {l m : ℤ} (hl : l ≠ m) : div_nat_map e l * div_nat_map e m = 0 := by
  rw [div_nat_map, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.e_mul_diff_absorbs hl.le, c.e_mul_diff_absorbs (by omega), sub_self]
  · rw [c.e_mul_diff_vanishes hl, c.e_mul_diff_vanishes (by omega), sub_zero]

theorem sum_idempotents_eq_one : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, div_nat_map e m = 1 := by
  have := sum_difference_telescopes e (-R) (2 * R)
  rw [show -(R : ℤ) + ((2 * R : ℕ) : ℤ) = R by push_cast; ring] at this
  rw [this, c.stab_eq_one le_rfl, c.e_vanishes_above_R (by omega), sub_zero]

theorem annihilator_step_decomposition (m : ℤ) : sub_map_by_endomorphism (div_nat_map e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have h1 : div_nat_map e m = e m * (1 - e (m + 1)) := by
    rw [div_nat_map, mul_sub, mul_one, c.e_mul_e_eq_e_left (by omega)]
  rw [← c.g_S_bound m, ← c.ker_one_minus_em_shifted m, matroid_structure_entropy_decomposition_determinant_4.Sub.top_seminorm_inf_idempotent (c.idem m) (c.one_minus_em_idempotent (m + 1)) ?_, ← h1]
  rw [mul_sub, sub_mul, mul_one, one_mul, c.e_mul_e_eq_e_left (by omega : m ≤ m + 1), c.e_mul_e_eq_e_right (by omega : m ≤ m + 1)]

theorem annihilator_bound_by_sup {f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → div_nat_map e i * f = 0) :
    sub_map_by_endomorphism f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (sub_map_by_endomorphism (div_nat_map e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.sum_idempotents_eq_one, Finset.sum_mul]
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.seminorm_finset_sum_le fun i _ => ?_
  by_cases hp : p i
  · exact le_iSup₂_of_le i hp (matroid_structure_entropy_decomposition_determinant_4.Sub.top_seminorm_mul_le_fst _ _)
  · rw [hf i hp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_zero]; exact bot_le

theorem step_as_sup_annihilators (m : ℤ) : z.step m = ⨆ i ≥ m, (sub_map_by_endomorphism (div_nat_map e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.g_S_bound m]; exact c.annihilator_bound_by_sup fun i hi => c.diff_mul_e_vanishes (not_le.1 hi)
  · rw [c.annihilator_step_decomposition]; exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem step_prime_as_sup_annihilators (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (sub_map_by_endomorphism (div_nat_map e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.ker_one_minus_em_shifted m]
    exact c.annihilator_bound_by_sup fun i hi => by rw [mul_sub, mul_one, c.diff_mul_e_absorbs (by omega), sub_self]
  · rw [c.annihilator_step_decomposition]; exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem pair_iff_annihilator_condition (S : M.Sub Unit) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level z z' S ↔ ∀ m, S.sub_map_by_endomorphism (e m) ≤ S := by
  have h' := z_prime_satisfies_R c.weight_inverse_exists c.int
  have key : ∀ m : ℤ, S.sub_map_by_endomorphism (e m) ≤ S ↔ S = S ⊓ z.step m ⊔ S ⊓ z'.step (1 - m : ℤ) := fun m => by
    rw [matroid_structure_entropy_decomposition_determinant_4.idempotent_decomposition_of_submodule (c.idem m), c.g_S_bound, c.ker]
  simp only [key, c.weight_inverse_exists.equality_characterization]
  refine ⟨fun H m => ?_, fun H a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · obtain ⟨h0, hs⟩ := transform_eq_half c.int m
    have := H _ h0
    rwa [hs, h'.1, show ⌈-((m : ℝ) - 1 / 2)⌉ = 1 - m from
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩] at this
  · have := (H (1 - ⌈-a⌉)).le
    rw [sub_sub_cancel, ← h'.1] at this
    exact this.trans (sup_le_sup_right (inf_le_inf_left _
      (z.anti (by push_cast; linarith [Int.ceil_lt_add_one (-a)]))) _)

theorem equality_characterization (S : M.Sub Unit) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level z z' S ↔ ∀ m, S.sub_map_by_endomorphism (div_nat_map e m) ≤ S := by
  rw [c.pair_iff_annihilator_condition]
  refine ⟨fun H m => (matroid_structure_entropy_decomposition_determinant_4.Sub.seminorm_sub_le_add (e m) (e (m + 1)) S).trans (sup_le (H m) (H (m + 1))), fun H m => ?_⟩
  rw [← mul_one (e m), ← c.sum_idempotents_eq_one, Finset.mul_sum]
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.seminorm_finset_sum_le fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.e_mul_diff_absorbs hi]; exact H i
  · rw [c.e_mul_diff_vanishes hi, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_zero]; exact bot_le
end step_idempotent_structure

end matrix_step_filtration_foundations.step_idempotent_family_filtration
end entropy_decomposition_determinant
