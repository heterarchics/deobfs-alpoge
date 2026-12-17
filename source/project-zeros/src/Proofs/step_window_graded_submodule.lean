module
public import Proofs.step_function_lattice

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
namespace matrix_step_filtration_foundations.step_idempotent_family_filtration
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

def rep_level_set (z z' : M.F) (m : ℤ) (S : M.Sub ι) : M.Sub ι :=
  ((S ⊓ singletons_iInf fun _ => z.step m) ⊔ singletons_iInf fun _ => z.step (m + 1)) ⊓ singletons_iInf fun _ => z'.step (-m)
def to_onnf_abbrev (z z' : M.F) (S : M.Sub ι) : M.Sub ι := ⨆ m : ℤ, rep_level_set z z' m S

variable {z z' : M.F} {R : ℕ} {e : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}

theorem monotone_of_graded_component : Monotone (to_onnf_abbrev z z' : M.Sub ι → M.Sub ι) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)

theorem step_monotone_bound (m : ℤ) (S : M.Sub ι) : rep_level_set z z' m S ≤ to_onnf_abbrev z z' S := le_iSup (rep_level_set z z' · S) m

theorem pi_unit_id (U : M.Sub Unit) : (singletons_iInf fun _ : Unit => U) = U :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => (pi_mem_iff_forall _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem morphism_composition_evaluation {f g k : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (h : f * g = k) (w : M.W) : f.1 (g.1 w) = k.1 w := by
  subst h; rfl

theorem projection_difference_formula (m : ℤ) (w : M.W) : (div_nat_map e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace step_idempotent_structure
variable (c : step_idempotent_structure z z' R e)
include c

theorem mem_sub_pow {m : ℤ} {x : ι → M.W} : x ∈ (singletons_iInf fun _ : ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [pi_mem_iff_forall, ← c.g_S_bound m, top_seminorm_idempotent_mem_iff (c.idem m)]
  exact forall_congr' fun _ => ⟨fun h => h (), fun h _ => h⟩

theorem mem_fixed_points_at_step {m : ℤ} {x : ι → M.W} :
    x ∈ (singletons_iInf fun _ : ι => z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  simpa using c.mem_sub_pow (m := m + 1)

theorem mem_ker_projection_at_step {m : ℤ} {x : ι → M.W} : x ∈ (singletons_iInf fun _ : ι => z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [pi_mem_iff_forall, ← c.ker_one_minus_em_shifted m, top_seminorm_idempotent_mem_iff (c.one_minus_em_idempotent (m + 1))]
  exact forall_congr' fun _ => ⟨fun h => by simpa using h (), fun h _ => by simp [h]⟩

private theorem pi_sub_eq_equiv_reindex_prod (m : ℤ) : (singletons_iInf fun _ : ι => z.step m) = (⊤ : M.Sub ι).sub_map_by_endomorphism (e m) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun _ => c.mem_sub_pow.trans (top_seminorm_idempotent_mem_iff (c.idem m)).symm

omit [Fintype ι] in
theorem sum_projections_decomposition (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i => (div_nat_map e m).1 (x i)) = x := by
  funext i
  rw [Finset.sum_apply, ← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, c.sum_idempotents_eq_one]
  rfl

theorem mem_graded_piece_char {m : ℤ} {S : M.Sub ι} {x : ι → M.W} : x ∈ (rep_level_set z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (div_nat_map e m).1 (s i)) = x := by
  have idem := morphism_composition_evaluation (c.idem (m + 1))
  simp only [rep_level_set, submodule_inf_membership, sub_sup_mem_iff, c.mem_sub_pow, c.mem_fixed_points_at_step, c.mem_ker_projection_at_step]
  constructor
  · rintro ⟨⟨s, ⟨hs, fix⟩, d, hd, rfl⟩, kill⟩
    refine ⟨s, hs, fix, funext fun i => ?_⟩
    have := kill i
    rw [Pi.add_apply, map_add, hd i] at this
    rw [projection_difference_formula, fix i, Pi.add_apply, eq_neg_of_add_eq_zero_left this, sub_eq_add_neg, neg_neg]
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨s, ⟨hs, fix⟩, fun i => -(e (m + 1)).1 (s i), fun i => by simp [idem],
      funext fun i => by simp [projection_difference_formula, fix, sub_eq_add_neg]⟩, fun i => by simp [projection_difference_formula, fix, idem]⟩

theorem graded_piece_eq_inf_map (m : ℤ) (S : M.Sub ι) : rep_level_set z z' m S = (S ⊓ singletons_iInf fun _ => z.step m).sub_map_by_endomorphism (div_nat_map e m) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun _ => c.mem_graded_piece_char.trans (by simp only [Sub.mem_map_algEndo, submodule_inf_membership, c.mem_sub_pow, and_assoc])

theorem mem_saturated_char {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (to_onnf_abbrev z z' S).1 ↔ ∀ m, (fun i => (div_nat_map e m).1 (x i)) ∈ (rep_level_set z z' m S).1 := by
  refine ⟨fun hx m =>
    (iSup_le fun l => ?_ : to_onnf_abbrev z z' S ≤ (rep_level_set z z' m S).sub_comap_by_endomorphism (div_nat_map e m)) hx, fun h => ?_⟩
  · intro _ hy
    obtain ⟨s, hs, fix, rfl⟩ := c.mem_graded_piece_char.1 hy
    obtain rfl | hl := eq_or_ne l m
    · exact c.mem_graded_piece_char.2 ⟨s, hs, fix, funext fun i => (morphism_composition_evaluation (c.diff_idempotent l) _).symm⟩
    · simp only [Sub.mem_comap_algEndo, morphism_composition_evaluation (c.orthogonal_idempotents_vanish hl.symm)]
      exact zero_mem _
  · rw [← c.sum_projections_decomposition x]
    exact (to_onnf_abbrev z z' S).1.sum_mem fun m _ => step_monotone_bound m S (h m)

theorem graded_piece_saturated_idempotent (m : ℤ) (S : M.Sub ι) : rep_level_set z z' m (to_onnf_abbrev z z' S) = rep_level_set z z' m S := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩ <;> obtain ⟨s, hs, fix, rfl⟩ := c.mem_graded_piece_char.1 hx
  · exact c.mem_saturated_char.1 hs m
  · exact c.mem_graded_piece_char.2 ⟨_, step_monotone_bound m S hx, fun i => morphism_composition_evaluation (c.e_mul_diff_absorbs le_rfl) _,
      funext fun i => morphism_composition_evaluation (c.diff_idempotent m) _⟩

theorem graded_piece_length (m : ℤ) (S : M.Sub ι) : finite_strict_complete_distance.is_pow_of_succ (M := M) (S ⊓ singletons_iInf fun _ => z.step m) =
    finite_strict_complete_distance.is_pow_of_succ (rep_level_set z z' m S) + finite_strict_complete_distance.is_pow_of_succ (M := M) (S ⊓ singletons_iInf fun _ => z.step (m + 1 : ℤ)) := by
  have ker : (S ⊓ singletons_iInf fun _ => z.step m) ⊓ Sub.sub_comap_by_endomorphism (div_nat_map e m) ⊥ = S ⊓ singletons_iInf fun _ => z.step (m + 1 : ℤ) := by
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => ?_
    simp only [submodule_inf_membership, Sub.mem_comap_algEndo, mem_bot_iff_x, c.mem_sub_pow, funext_iff, Pi.zero_apply, projection_difference_formula, sub_eq_zero]
    refine ⟨fun ⟨⟨hs, fix⟩, h⟩ => ⟨hs, fun i => (h i).symm.trans (fix i)⟩, fun ⟨hs, fix⟩ => ?_⟩
    have fix' : ∀ i, (e m).1 (x i) = x i := fun i => by
      rw [← fix i, morphism_composition_evaluation (c.e_mul_e_eq_e_left (le_add_of_nonneg_right zero_le_one))]
    exact ⟨⟨hs, fix'⟩, fun i => (fix' i).trans (fix i).symm⟩
  rw [c.graded_piece_eq_inf_map, ← ker]
  exact finite_strict_complete_distance.rank_decompose_via_hom _ _

theorem dim_saturated_step_eq (m : ℤ) (S : M.Sub ι) :
    finite_strict_complete_distance.is_pow_of_succ (M := M) (to_onnf_abbrev z z' S ⊓ singletons_iInf fun _ => z.step m) = finite_strict_complete_distance.is_pow_of_succ (M := M) (S ⊓ singletons_iInf fun _ => z.step m) := by
  have zero : ∀ (T : M.Sub ι) (n : ℤ), (R : ℤ) < n → finite_strict_complete_distance.is_pow_of_succ (M := M) (T ⊓ singletons_iInf fun _ => z.step n) = 0 :=
    fun T n h => by rw [step_above_range_is_bot c.int h, pi_bot_x, inf_bot_eq, finite_strict_complete_distance.rank_bot_zero]
  obtain h | h := lt_or_ge (R : ℤ) m
  · rw [zero _ _ h, zero _ _ h]
  induction m, h using Int.leInductionDown with
  | base =>
    rw [c.graded_piece_length _ (to_onnf_abbrev z z' S), c.graded_piece_length _ S, c.graded_piece_saturated_idempotent, zero _ _ (lt_add_one _),
      zero _ _ (lt_add_one _)]
  | pred n _ ih => rw [c.graded_piece_length _ (to_onnf_abbrev z z' S), c.graded_piece_length _ S, c.graded_piece_saturated_idempotent, sub_add_cancel, ih]

theorem length_preserved_by_graded (S : M.Sub ι) : finite_strict_complete_distance.is_pow_of_succ (to_onnf_abbrev z z' S) = finite_strict_complete_distance.is_pow_of_succ S := by
  have := c.dim_saturated_step_eq (-R) S
  rwa [step_top_for_large_a c.int le_rfl, pi_map_top, inf_top_eq, inf_top_eq] at this

theorem map_top_is_top : to_onnf_abbrev z z' (⊤ : M.Sub ι) = ⊤ := finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 le_top (c.length_preserved_by_graded ⊤).ge

theorem determinant_bot_eq_bot : to_onnf_abbrev z z' (⊥ : M.Sub ι) = ⊥ := (finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 bot_le (c.length_preserved_by_graded ⊥).le).symm

theorem saturated_map_le (t : Matrix κ ι K) (A : M.Sub ι) : (to_onnf_abbrev z z' A).map t ≤ to_onnf_abbrev z z' (A.map t) := by
  rw [to_onnf_abbrev, to_onnf_abbrev, finite_strict_complete_distance.map_sup_commutes]
  refine iSup_mono fun m => ?_
  rw [c.graded_piece_eq_inf_map, c.graded_piece_eq_inf_map, ← Sub.sub_map_commutativity]
  refine Sub.monotone_in_sub_submodule_rank_support _ ((sub_map_inf_le _ _ _).trans (inf_le_inf_left _ ?_))
  rw [c.pi_sub_eq_equiv_reindex_prod, c.pi_sub_eq_equiv_reindex_prod, ← Sub.sub_map_commutativity]
  exact Sub.monotone_in_sub_submodule_rank_support _ le_top

theorem map_comap_le_map_submodule (t : Matrix κ ι K) (B : M.Sub κ) : to_onnf_abbrev z z' (B.preimage_2 t) ≤ (to_onnf_abbrev z z' B).preimage_2 t :=
  map_le_iff_le_comap_2.1 ((c.saturated_map_le t _).trans (monotone_of_graded_component (map_le_iff_le_comap_2.2 le_rfl)))

theorem sup_inf_pow_distrib (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    rep_level_set z z' m (A.sum_submodule B) = (rep_level_set z z' m A).sum_submodule (rep_level_set z z' m B) := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => ?_
  simp only [c.mem_graded_piece_char, Sub.mem_sub_sup]
  constructor
  · rintro ⟨s, ⟨ha, hb⟩, fix, rfl⟩
    exact ⟨⟨_, ha, fun _ => fix _, rfl⟩, _, hb, fun _ => fix _, rfl⟩
  · rintro ⟨⟨a, ha, fa, idempotent_commutes_with_a⟩, b, hb, fb, matrix_dim⟩
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, fun j => ?_, funext fun j => ?_⟩ <;> rcases j with i | k
    exacts [fa i, fb k, congrFun idempotent_commutes_with_a i, congrFun matrix_dim k]

theorem saturated_commutes_with_quotient (A : M.Sub ι) (B : M.Sub κ) : to_onnf_abbrev z z' (A.sum_submodule B) = (to_onnf_abbrev z z' A).sum_submodule (to_onnf_abbrev z z' B) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun _ => by simp only [c.mem_saturated_char, c.sup_inf_pow_distrib, Sub.mem_sub_sup, forall_and]

theorem saturated_is_complemented (S : M.Sub Unit) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level z z' (to_onnf_abbrev z z' S) :=
  (c.equality_characterization _).2 fun m => Sub.submodule_map_le_iff.2 fun _ hx => step_monotone_bound m S (c.mem_saturated_char.1 hx m)

theorem saturated_eq_self_if_complemented {S : M.Sub Unit} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level z z' S) : to_onnf_abbrev z z' S = S := by
  refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 (iSup_le fun m => ?_) (c.length_preserved_by_graded S).ge
  rw [c.graded_piece_eq_inf_map]
  exact (Sub.monotone_in_sub_submodule_rank_support _ inf_le_left).trans ((c.equality_characterization S).1 h m)

theorem dim_saturated_step_eq_real (S : M.Sub Unit) (b : ℝ) :
    finite_strict_complete_distance.is_pow_of_succ (M := M) (to_onnf_abbrev z z' S ⊓ z.step b) = finite_strict_complete_distance.is_pow_of_succ (M := M) (S ⊓ z.step b) := by
  have := c.dim_saturated_step_eq ⌈b⌉ S
  rwa [pi_unit_id, ← c.int.1 b] at this
end step_idempotent_structure

end matrix_step_filtration_foundations.step_idempotent_family_filtration
end entropy_decomposition_determinant
