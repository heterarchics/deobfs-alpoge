module

public import Proofs.galois_base_change

@[expose] public section

open scoped BigOperators TensorProduct ENNReal
noncomputable section
namespace entropy_decomposition_determinant.galois_correspondence_rank
open matroid_structure_entropy_decomposition_determinant_4 finite_strict_complete_distance
universe u

variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}

theorem exists_finite_dim_extension_matrix_lift [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t : Matrix κ ι K')
    (F₀ : IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F),
      F₀ ≤ F ∧ s.map F.val = t := by
  let E := IntermediateField.adjoin K (Set.range fun p : κ × ι => t p.1 p.2)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨F₀ ⊔ E, inferInstance, Matrix.of fun k i => ⟨t k i, (le_sup_right : E ≤ F₀ ⊔ E)
    (IntermediateField.subset_adjoin K _ ⟨(k, i), rfl⟩)⟩, le_sup_left, rfl⟩

def def_rational_submodule (M : matroid_structure_entropy_decomposition_determinant_4.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n)
    (b : Module.Basis n K F) (X : M.Sub (ι × n)), galois_correspondence_structure b S X

theorem galois_correspondence_structure.compat_implies_rational {M : matroid_structure_entropy_decomposition_determinant_4.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n]
    [DecidableEq n] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)}
    {X : M.Sub (ι × n)} (h : galois_correspondence_structure b S X) :
    def_rational_submodule M S := ⟨F, n, inferInstance, inferInstance, b, X, h⟩

variable {M : finite_strict_complete_distance.{u} K} [Fintype ι] [Fintype κ]

theorem card_D_pos {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr b.index_nonempty)

private theorem card_weight_proportional {S : Submodule K' (ι → K' ⊗[K] M.W)} {F E : IntermediateField K K'}
    {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {b : Module.Basis n K F}
    {c : Module.Basis m K E} {X : M.Sub (ι × n)} {Y : M.Sub (ι × m)} (hX : galois_correspondence_structure b S X)
    (hY : galois_correspondence_structure c S Y) : (Fintype.card m : ℝ) * theta_log_map X = Fintype.card n * theta_log_map Y := by
  have := Module.Finite.of_basis b
  have := Module.Finite.of_basis c
  have d := Module.finBasis K ↥(F ⊔ E)
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, e₁⟩ := hX.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) d
  obtain ⟨Z', hZ', e₂⟩ := hY.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) d
  cases one_point_weighted_sum_probabilistic_independence_bounds.supported_on_finset_xi_unique hZ'
  refine mul_left_cancel₀ (card_D_pos d).ne' ?_
  linear_combination (-(Fintype.card m : ℝ)) * e₁ + (Fintype.card n : ℝ) * e₂

theorem exists_faithful_embedding (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), galois_correspondence_structure b S X → theta_log_map X = Fintype.card n * r := by
  by_cases hS : def_rational_submodule M.tomatroid_structure_entropy_decomposition_determinant_4 S
  · obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
    refine ⟨theta_log_map X₁ / Fintype.card n₁, fun F n _ _ b X h => ?_⟩
    rw [mul_div_assoc', eq_div_iff (card_D_pos b₁).ne']
    linear_combination -card_weight_proportional h₁ h
  · exact ⟨0, fun F n _ _ b X h => (hS h.compat_implies_rational).elim⟩

def level_bound (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (exists_faithful_embedding S).choose

theorem galois_correspondence_structure.card_eq_of_equiv_x {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : galois_correspondence_structure b S X) :
    theta_log_map X = Fintype.card n * level_bound S :=
  (exists_faithful_embedding S).choose_spec F n b X h

private theorem bot_is_rational {M : matroid_structure_entropy_decomposition_determinant_4.{u} K} : def_rational_submodule M (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) :=
  (galois_correspondence_structure.bot_2 (M := M) (ι := ι) (Module.finBasis K (⊥ : IntermediateField K K'))).compat_implies_rational

variable [Algebra.IsAlgebraic K K']

theorem finite_support_union {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : def_rational_submodule M.tomatroid_structure_entropy_decomposition_determinant_4 S) (hT : def_rational_submodule M.tomatroid_structure_entropy_decomposition_determinant_4 T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n)
      (b : Module.Basis n K F) (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      galois_correspondence_structure b S X ∧ galois_correspondence_structure b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, Y₁, h₂⟩ := hT
  have := Module.Finite.of_basis b₁
  have := Module.Finite.of_basis b₂
  obtain ⟨F, hF, s, hle, hs⟩ := exists_finite_dim_extension_matrix_lift t (F₁ ⊔ F₂)
  have d := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans hle)) (fun _ => rfl) d
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans hle)) (fun _ => rfl) d
  exact ⟨F, _, inferInstance, inferInstance, d, X, Y, s, hX, hY, hs⟩

omit [Algebra.IsAlgebraic K K'] in
theorem base_change_preserves_condition_galois_correspondence_rank {M : matroid_structure_entropy_decomposition_determinant_4.{u} K} (A : M.Sub ι) : def_rational_submodule M (quarter_min K' A.1) :=
  (galois_correspondence_structure.quarter_min (Module.finBasis K (⊥ : IntermediateField K K')) A).compat_implies_rational

theorem rational_submodule_bot_closed (M : finite_strict_complete_distance.{u} K) : DistinguishedSubmoduleSet K' (K' ⊗[K] M.W) fun _ => {S | def_rational_submodule M.tomatroid_structure_entropy_decomposition_determinant_4 S} where
  bot_mem _ := bot_is_rational
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := finite_support_union (M := M) hA hB (0 : Matrix _ _ K')
    exact (hX.good_map_inter hY).compat_implies_rational
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := finite_support_union (M := M) hA hB (0 : Matrix _ _ K')
    exact (hX.height_sup_le_bounded_arithmetic_instances_3 hY).compat_implies_rational
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, Y, s, hX, -, rfl⟩ := finite_support_union (M := M) hA bot_is_rational t
    exact (hX.map s).compat_implies_rational
  mem_comap_of_mem_valuation_subring t _ hB := by
    obtain ⟨F, n, _, _, b, X, Y, s, -, hY, rfl⟩ := finite_support_union (M := M) bot_is_rational hB t
    exact (hY.preimage_2 s).compat_implies_rational

variable (K') in
def def_base_change_module (M : finite_strict_complete_distance.{u} K) : matroid_structure_entropy_decomposition_determinant_4.{u} K' :=
  matroid_structure_entropy_decomposition_determinant_4.of_exists_and_bound (K' ⊗[K] M.W) (fun _ => {S | def_rational_submodule M.tomatroid_structure_entropy_decomposition_determinant_4 S}) (rational_submodule_bot_closed M)

theorem volume_monotone_in_submodule {S T : (def_base_change_module K' M).Sub ι} (h : S ≤ T) : level_bound (M := M) S.1 ≤ level_bound (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := finite_support_union (M := M) S.2 T.2 (0 : Matrix ι ι K')
  have h' := val_strictMono_x.monotone ((hX.iff_not_succ hY).mp h)
  rw [hX.card_eq_of_equiv_x, hY.card_eq_of_equiv_x] at h'
  exact le_of_mul_le_mul_left h' (card_D_pos b)

theorem volume_map_sup_subtraction (t : Matrix κ ι K') (S : (def_base_change_module K' M).Sub ι) (T : (def_base_change_module K' M).Sub κ) :
    level_bound (M := M) (S.map t ⊔ T).1 - level_bound (M := M) T.1 =
      level_bound (M := M) S.1 - level_bound (M := M) (S ⊓ T.preimage_2 t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := finite_support_union (M := M) S.2 T.2 t
  have e₁ : theta_log_map (M := M) (X.map (blockExpand b s) ⊔ Y) =
      Fintype.card n * level_bound (M := M) (S.map (s.map (algebraMap F K')) ⊔ T).1 :=
    ((hX.map s).height_sup_le_bounded_arithmetic_instances_3 hY).card_eq_of_equiv_x
  have e₄ : theta_log_map (M := M) (X ⊓ Y.preimage_2 (blockExpand b s)) =
      Fintype.card n * level_bound (M := M) (S ⊓ T.preimage_2 (s.map (algebraMap F K'))).1 :=
    (hX.good_map_inter (hY.preimage_2 s)).card_eq_of_equiv_x
  have key := congrArg ENNReal.toReal (M.rel_map (blockExpand b s) X Y)
  rw [rel_toReal_eq_rel, rel_toReal_eq_rel] at key
  simp only [valued_lattice.rel, val_unfold,
    inf_eq_right.mpr (le_sup_right : Y ≤ X.map (blockExpand b s) ⊔ Y)] at key
  refine mul_left_cancel₀ (card_D_pos b).ne' ?_
  linear_combination -e₁ + hY.card_eq_of_equiv_x + hX.card_eq_of_equiv_x - e₄ + key

theorem volume_rel_is_bounded_lattice_hom (M : finite_strict_complete_distance.{u} K) : distance_axioms_entropy_decomposition_determinant (def_base_change_module K' M)
    fun S T => ENNReal.ofReal (level_bound (M := M) S.1 - level_bound (M := M) (S ⊓ T).1) where
  rel_zero_of_le h := by simp only [inf_eq_left.mpr h, sub_self, ENNReal.ofReal_zero]
  rel_inf_eq_rel A B := by simp only [← inf_assoc, inf_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.mpr (hCB.trans hBA), inf_eq_right.mpr hBA, inf_eq_right.mpr hCB]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (volume_monotone_in_submodule hBA)) (sub_nonneg.mpr (volume_monotone_in_submodule hCB))]
    congr 1
    ring
  rel_map t A B := by
    simp only [inf_eq_right.mpr (le_sup_right : B ≤ A.map t ⊔ B)]
    rw [volume_map_sup_subtraction]

variable (K') in
def relative_volume_measure (M : finite_strict_complete_distance.{u} K) : distance_structure_entropy_decomposition_determinant.{u} K' :=
  distance_structure_entropy_decomposition_determinant.of_exists_and_bound (def_base_change_module K' M) (fun S T => ENNReal.ofReal (level_bound (M := M) S.1 - level_bound (M := M) (S ⊓ T).1))
    (volume_rel_is_bounded_lattice_hom M)

variable (K') in
def submodule_lattice_hom_to_relative (M : finite_strict_complete_distance.{u} K) (ι : Type) [Fintype ι] :
    BoundedLatticeHom (M.Sub ι) ((relative_volume_measure K' M).tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) where
  toFun A := ⟨quarter_min K' A.1, base_change_preserves_condition_galois_correspondence_rank A⟩
  map_sup' A B := Subtype.ext (span_sup_comm A B)
  map_inf' A B := Subtype.ext (span_inf_comm A B)
  map_top' := Subtype.ext span_top_eq_top
  map_bot' := Subtype.ext span_bot_eq_bot

theorem lattice_hom_map_compat (t : Matrix κ ι K) (A : M.Sub ι) :
    submodule_lattice_hom_to_relative K' M κ (A.map t) = (submodule_lattice_hom_to_relative K' M ι A).map (t.map (algebraMap K K')) :=
  Subtype.ext (span_map_comm t A)

theorem lattice_hom_comap_compat (t : Matrix κ ι K) (B : M.Sub κ) :
    submodule_lattice_hom_to_relative K' M ι (B.preimage_2 t) = (submodule_lattice_hom_to_relative K' M κ B).preimage_2 (t.map (algebraMap K K')) :=
  Subtype.ext (span_comap_comm t B)

theorem relative_volume_card_mul_eq {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F}
    {S : (relative_volume_measure K' M).tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} {X : M.Sub (ι × n)} (h : galois_correspondence_structure b S.1 X) :
    Fintype.card n * ((relative_volume_measure K' M).rel S ⊥).toReal = theta_log_map X := by
  have d := Module.finBasis K (⊥ : IntermediateField K K')
  have h0 := (galois_correspondence_structure.bot_2 (M := M.tomatroid_structure_entropy_decomposition_determinant_4) (ι := ι) (K' := K') d).card_eq_of_equiv_x
  rw [rank_bot_zero, zero_eq_mul] at h0
  replace h0 := h0.resolve_left (card_D_pos d).ne'
  change _ * (ENNReal.ofReal (_ - level_bound (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq, h.card_eq_of_equiv_x, ENNReal.toReal_ofReal] <;> erw [h0]
  · ring
  · exact sub_nonneg.mpr (h0.ge.trans (volume_monotone_in_submodule bot_le))

theorem relative_volume_matrix_map_eq {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * ((relative_volume_measure K' M).rel ((submodule_lattice_hom_to_relative K' M ι A).map (t.map F.val)) ⊥).toReal =
      theta_log_map (M := M) ((Sub.iInf_mem_x fun _ : n => A).map (blockExpand b t)) :=
  relative_volume_card_mul_eq ((galois_correspondence_structure.quarter_min b A).map t)

theorem relative_volume_bot_eq_vol (A : M.Sub ι) : ((relative_volume_measure K' M).rel (submodule_lattice_hom_to_relative K' M ι A) ⊥).toReal = theta_log_map A := by
  have b := Module.finBasis K (⊥ : IntermediateField K K')
  have h := relative_volume_card_mul_eq (S := submodule_lattice_hom_to_relative K' M ι A) (galois_correspondence_structure.quarter_min b A)
  rw [rank_of_pi_sub_eq_sum_rank, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (card_D_pos b).ne' h

theorem submodule_exists_matrix_factorization (S : (relative_volume_measure K' M).tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (submodule_lattice_hom_to_relative K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ : def_rational_submodule M.tomatroid_structure_entropy_decomposition_determinant_4 S.1 := S.2
  exact ⟨ι × n, inferInstance, X, (block_diagonal_basis_matrix b ι).map (algebraMap F K'), Subtype.ext h.submodule_eq_image_of_mul_vec⟩

theorem rel_C_L_finite (S T : (relative_volume_measure K' M).tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : (relative_volume_measure K' M).rel S T ≠ ∞ :=
  ENNReal.ofReal_ne_top

end entropy_decomposition_determinant.galois_correspondence_rank
