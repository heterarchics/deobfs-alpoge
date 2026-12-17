module

public import Proofs.sign_function_integral
public import Proofs.pow_submodule_relation
public import Proofs.cover_quotient_matroid

@[expose] public section

open MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem sub_measure_pow_scaling (X : M.Sub Unit) : is_pow_of_succ (M := M) (X.pow ι) = Fintype.card ι * is_pow_of_succ X := by
  simpa [is_pow_of_succ, bot_pow_eq_bot, ENNReal.toReal_mul] using
    congrArg ENNReal.toReal (M.todistance_structure_entropy_decomposition_determinant.rel_pow_fintype_eq_card_nsmul ι X ⊥)

theorem rank_subadditivity_with_step (X : M.Sub Unit) (t : Matrix κ ι R) (A : M.Sub ι) :
    is_pow_of_succ (M := M) (A ⊓ X.pow ι) ≤
      is_pow_of_succ (M := M) (A ⊓ preimage_2 t ⊥ ⊓ X.pow ι) + is_pow_of_succ (M := M) (A.map t ⊓ X.pow κ) := by
  rw [inf_right_comm]
  have h := valued_lattice.val_monotone_orthogonal_pair_lattice_steps_3 (le_inf (sub_map_mono t (@inf_le_left _ _ A _))
    ((sub_map_mono t inf_le_right).trans (pow_map_le_pow_interval_module_maps t X)))
  rw [val_unfold, val_unfold] at h
  linarith [rank_map_decomposition t (A ⊓ X.pow ι)]

theorem rank_complement_identity (t : Matrix κ ι R) (B : M.Sub κ) :
    is_pow_of_succ (M := M) (⊤ : M.Sub ι) + is_pow_of_succ (M := M) (B ⊓ map t ⊤) =
      is_pow_of_succ (M := M) (B.preimage_2 t) + is_pow_of_succ (M := M) (map t ⊤) := by
  have h₁ := rank_map_decomposition t (⊤ : M.Sub ι)
  have h₂ := rank_map_decomposition t (preimage_2 t B)
  rw [← top_inf_eq (preimage_2 t B), sub_map_inf_comap_eq, inf_assoc, ← sub_comap_inf, inf_bot_eq] at h₂
  simp only [top_inf_eq, inf_comm _ B] at h₁ h₂
  linarith

theorem rank_subadditivity_with_step_top (X : M.Sub Unit) (t : Matrix κ ι R) (B : M.Sub κ) :
    is_pow_of_succ (M := M) (⊤ ⊓ X.pow ι) + is_pow_of_succ (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      is_pow_of_succ (M := M) (B.preimage_2 t ⊓ X.pow ι) + is_pow_of_succ (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have h₂ := rank_map_decomposition t (X.pow ι ⊓ preimage_2 t B)
  rw [sub_map_inf_comap_eq, inf_assoc, ← sub_comap_inf, inf_bot_eq, inf_comm _ B] at h₂
  have h₃ := valued_lattice.meet_val_difference_bound B (le_inf (sub_map_mono t le_top) (pow_map_le_pow_interval_module_maps t X))
  simp only [val_unfold] at h₃
  rw [top_inf_eq, inf_comm (preimage_2 t B), inf_assoc B]
  linarith [rank_map_decomposition t (X.pow ι)]

def weighted_sum_f (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  is_pow_of_succ (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then is_pow_of_succ S else 0

def integrated_slice_measure (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, weighted_sum_f x S a

theorem entropy_rank_equivalence (x : M.F) (S : M.Sub Unit) : integrated_slice_measure x S = inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule S) x := by
  rw [step_function_structure_entropy_decomposition_determinant.inner_product_step_of_set, integrated_slice_measure]
  congr 1 with a
  rw [weighted_sum_f, sub_pow_unit_eq_id, val_unfold, val_unfold]

theorem slice_measure_empty_index [IsEmpty ι] (x : M.F) (S : M.Sub ι) : weighted_sum_f x S = 0 := by
  funext a
  simp [weighted_sum_f, sub_eq_of_isEmpty S ⊥, rank_bot_zero]

section Power

variable (M ι) [Nonempty ι]

theorem card_inv_ne_zero_probabilistic_independence_bounds_3 : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp

abbrev normalized_submodule_type_probabilistic_independence_bounds_3 : Type := (M.scale_module _ (card_inv_ne_zero_probabilistic_independence_bounds_3 ι)).Sub ι

variable {M ι}

def to_normalized_submodule (S : M.Sub ι) : normalized_submodule_type_probabilistic_independence_bounds_3 M ι := S

theorem normalized_submodule_val (S : M.Sub ι) : val (to_normalized_submodule S) = is_pow_of_succ S / Fintype.card ι :=
  (scale_module_volume_scales M _ (card_inv_ne_zero_probabilistic_independence_bounds_3 ι) S).trans (by rw [div_eq_inv_mul]; simp)

variable (ι)

def pow_as_monotone_map : M.Sub Unit →o normalized_submodule_type_probabilistic_independence_bounds_3 M ι := ⟨fun U => U.pow ι, fun _ _ h => sub_pow_mono h⟩

theorem pow_preserves_val (U : M.Sub Unit) : val (pow_as_monotone_map ι U) = val U := by
  change valued_lattice.val (to_normalized_submodule (matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι U)) = _
  rw [normalized_submodule_val, sub_measure_pow_scaling, finite_strict_complete_distance.val_unfold, mul_div_cancel_left₀ _ (by positivity)]

theorem pow_maps_top_to_top : pow_as_monotone_map ι (⊤ : M.Sub Unit) = ⊤ := matroid_structure_entropy_decomposition_determinant_4.Sub.pow_top_eq_top_submodule_rank_relation_3

def rank_of_pow_sub_def (x : M.F) : step_function_structure_entropy_decomposition_determinant (normalized_submodule_type_probabilistic_independence_bounds_3 M ι) := step_function_structure_entropy_decomposition_determinant.map_step_function (pow_as_monotone_map ι) (pow_preserves_val ι) (pow_maps_top_to_top ι) x

theorem embed_preserves_dist (x y : M.F) : dist (rank_of_pow_sub_def ι x) (rank_of_pow_sub_def ι y) = dist x y :=
  step_function_structure_entropy_decomposition_determinant.map_preserves_distance_orthogonal_pair_lattice_steps_3 _ (pow_preserves_val ι) (pow_maps_top_to_top ι) (fun U V => matroid_structure_entropy_decomposition_determinant_4.Sub.pow_inf_distrib U V) x y

theorem embed_preserves_measure (x : M.F) : norm_from_origin (rank_of_pow_sub_def ι x) = norm_from_origin x := by
  have h0 : rank_of_pow_sub_def ι (0 : M.F) = 0 := step_function_structure_entropy_decomposition_determinant.map_zero_orthogonal_pair_lattice_steps _ (pow_preserves_val ι) (pow_maps_top_to_top ι)
  rw [normed_smul_metric_space.norm_from_origin, normed_smul_metric_space.norm_from_origin, ← h0, embed_preserves_dist]

theorem coe_add_commutes (x y : M.F) : rank_of_pow_sub_def ι (x ⊞₂ y) = rank_of_pow_sub_def ι x ⊞₂ rank_of_pow_sub_def ι y :=
  step_function_structure_entropy_decomposition_determinant.midpoint_commutes_unconditionally _ (pow_preserves_val ι) (pow_maps_top_to_top ι) (fun U V => matroid_structure_entropy_decomposition_determinant_4.Sub.pow_inf_distrib U V) x y

variable {ι}

theorem entropy_step_formula (x : M.F) (S : M.Sub ι) (a : ℝ) : weighted_sum_f x S a = Fintype.card ι *
    (val (to_normalized_submodule S ⊓ (rank_of_pow_sub_def ι x).step a) - if a ≤ 0 then val (to_normalized_submodule S) else 0) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [show (rank_of_pow_sub_def ι x).step a = matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι (x.step a) from
    step_function_structure_entropy_decomposition_determinant.map_step_eq_apply _ (pow_preserves_val ι) (pow_maps_top_to_top ι) x a, weighted_sum_f]
  change _ = _ * (valued_lattice.val (to_normalized_submodule (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι (x.step a))) - _)
  rw [normalized_submodule_val, normalized_submodule_val, mul_sub, mul_div_cancel₀ _ hc]
  split_ifs <;> simp [mul_div_cancel₀ _ hc]

theorem entropy_integral_formula (x : M.F) (S : M.Sub ι) :
    integrated_slice_measure x S = Fintype.card ι * inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (to_normalized_submodule S)) (rank_of_pow_sub_def ι x) := by
  rw [integrated_slice_measure, step_function_structure_entropy_decomposition_determinant.inner_product_step_of_set, ← integral_const_mul]
  exact integral_congr_ae (.of_forall (entropy_step_formula x S))

end Power

theorem entropy_step_integrable (x : M.F) (S : M.Sub ι) : Integrable (weighted_sum_f x S) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact slice_measure_empty_index x S ▸ integrable_zero _ _ _
  · exact funext (entropy_step_formula x S) ▸ (step_function_structure_entropy_decomposition_determinant.lattice_meet_integrable (to_normalized_submodule S) (rank_of_pow_sub_def ι x)).const_mul _

private theorem entropy_empty_index_zero [IsEmpty ι] (x : M.F) (S : M.Sub ι) : integrated_slice_measure x S = 0 := by
  simp [integrated_slice_measure, slice_measure_empty_index x S]

theorem entropy_superadditive (x y : M.F) (S : M.Sub ι) : integrated_slice_measure x S + integrated_slice_measure y S ≤ integrated_slice_measure (x ⊞₂ y) S := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [entropy_empty_index_zero]
  · rw [entropy_integral_formula, entropy_integral_formula, entropy_integral_formula, coe_add_commutes, ← mul_add]
    exact mul_le_mul_of_nonneg_left (normed_smul_metric_space.additive_pairing _ _ _) (Nat.cast_nonneg _)

theorem entropy_bounded_by_norm (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, integrated_slice_measure x S ≤ C * norm_from_origin x := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, le_rfl, fun x => by simp [entropy_empty_index_zero]⟩
  refine ⟨Fintype.card ι * normed_smul_metric_space.norm_from_origin (step_function_structure_entropy_decomposition_determinant.of_submodule (to_normalized_submodule S)),
    mul_nonneg (Nat.cast_nonneg _) dist_nonneg, fun x => ?_⟩
  rw [entropy_integral_formula, mul_assoc, ← embed_preserves_measure ι x]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (normed_smul_metric_space.inner_le_norm_mul_norm_normed_cone_structure_3 _ _)) (by positivity)

theorem entropy_translation_formula (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    integrated_slice_measure ((step_function_structure_entropy_decomposition_determinant.of_submodule U).translate_step c) S = is_pow_of_succ (M := M) (S ⊓ U.pow ι) + c * is_pow_of_succ S := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [entropy_empty_index_zero, sub_eq_of_isEmpty S ⊥, sub_eq_of_isEmpty (S ⊓ U.pow ι) ⊥, finite_strict_complete_distance.rank_bot_zero]
  have hP : rank_of_pow_sub_def ι ((step_function_structure_entropy_decomposition_determinant.of_submodule U).translate_step c) = (rank_of_pow_sub_def ι (step_function_structure_entropy_decomposition_determinant.of_submodule U)).translate_step c := rfl
  have hV : val (to_normalized_submodule S ⊓ pow_as_monotone_map ι U) = finite_strict_complete_distance.is_pow_of_succ (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι U) / Fintype.card ι :=
    normalized_submodule_val (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι U)
  rw [entropy_integral_formula, hP, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, show rank_of_pow_sub_def ι (step_function_structure_entropy_decomposition_determinant.of_submodule U) = step_function_structure_entropy_decomposition_determinant.of_submodule (pow_as_monotone_map ι U)
    from step_function_structure_entropy_decomposition_determinant.f_preserves_step _ _ _ _, step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val, hV, normalized_submodule_val]
  field_simp

theorem entropy_top_submodule (x : M.F) : integrated_slice_measure x (⊤ : M.Sub ι) = Fintype.card ι * x.step_mean := by
  rw [← step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm, ← entropy_rank_equivalence, integrated_slice_measure, integrated_slice_measure, ← integral_const_mul]
  congr 1 with a
  simp only [weighted_sum_f, top_inf_eq, sub_measure_pow_scaling, finite_strict_complete_distance.rank_top_formula]; split_ifs <;> simp [mul_sub]

theorem entropy_bot_submodule_zero (x : M.F) : integrated_slice_measure x (⊥ : M.Sub ι) = 0 := by
  simp [integrated_slice_measure, weighted_sum_f, finite_strict_complete_distance.rank_bot_zero]

theorem entropy_four_submodule_inequality {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {x : M.F} {A : M.Sub ι₁} {B : M.Sub ι₂} {C : M.Sub ι₃} {D : M.Sub ι₄}
    (h : ∀ X : M.Sub Unit, is_pow_of_succ (M := M) (A ⊓ X.pow _) + is_pow_of_succ (M := M) (B ⊓ X.pow _) ≤
      is_pow_of_succ (M := M) (C ⊓ X.pow _) + is_pow_of_succ (M := M) (D ⊓ X.pow _)) (e : is_pow_of_succ A + is_pow_of_succ B = is_pow_of_succ C + is_pow_of_succ D) :
    integrated_slice_measure x A + integrated_slice_measure x B ≤ integrated_slice_measure x C + integrated_slice_measure x D := by
  have hI {ι : Type} [Fintype ι] (T : M.Sub ι) := entropy_step_integrable x T
  rw [integrated_slice_measure, integrated_slice_measure, integrated_slice_measure, integrated_slice_measure, ← integral_add (hI A) (hI B), ← integral_add (hI C) (hI D)]
  refine integral_mono ((hI A).add (hI B)) ((hI C).add (hI D)) fun a => ?_
  simp only [weighted_sum_f]; split_ifs <;> linarith [h (x.step a)]

theorem entropy_submodular (x : M.F) (A B : M.Sub ι) :
    integrated_slice_measure x A + integrated_slice_measure x B ≤ integrated_slice_measure x (A ⊔ B) + integrated_slice_measure x (A ⊓ B) := by
  refine entropy_four_submodule_inequality (fun X => ?_) (by rw [finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation])
  have h1 := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation (A ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι X) (B ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι X)
  rw [inf_inf_inf_comm, inf_idem] at h1
  linarith [finite_strict_complete_distance.rank_monotone_in_naturals (sup_le (inf_le_inf_right (matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι X) (le_sup_left (b := B)))
    (inf_le_inf_right (matroid_structure_entropy_decomposition_determinant_4.Sub.pow ι X) (le_sup_right (a := A))))]

theorem entropy_matrix_map_inequality (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) :
    integrated_slice_measure x A ≤ integrated_slice_measure x (A ⊓ preimage_2 t ⊥ : M.Sub ι) + integrated_slice_measure x (A.map t : M.Sub κ) := by
  simpa [entropy_bot_submodule_zero] using entropy_four_submodule_inequality (x := x) (B := (⊥ : M.Sub ι))
    (fun X => by simpa [finite_strict_complete_distance.rank_bot_zero] using rank_subadditivity_with_step X t A)
    (by rw [finite_strict_complete_distance.rank_bot_zero, finite_strict_complete_distance.rank_map_decomposition t A]; ring)

theorem entropy_matrix_dual_inequality (x : M.F) (t : Matrix κ ι R) (B : M.Sub κ) :
    integrated_slice_measure x (⊤ : M.Sub ι) + integrated_slice_measure x (B ⊓ map t ⊤ : M.Sub κ) ≤
      integrated_slice_measure x (B.preimage_2 t : M.Sub ι) + integrated_slice_measure x (map t ⊤ : M.Sub κ) :=
  entropy_four_submodule_inequality (fun X => rank_subadditivity_with_step_top X t B) (rank_complement_identity t B)

theorem entropy_vanishing_criterion {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.step_mean = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), sub_module_closure_inductive 𝒰 ι S → integrated_slice_measure x S ≤ 0)
    (gen : ∀ U ∈ 𝒰, integrated_slice_measure x U = 0) {S : M.Sub ι} (hS : sub_module_closure_inductive 𝒰 ι S) : integrated_slice_measure x S = 0 := by
  induction hS with
  | gen hU => exact gen _ hU
  | bot ι => exact entropy_bot_submodule_zero x
  | @inf ι _ A B hA hB ih_result_2 sub_equiv_mapped_2 | @sup ι _ A B hA hB ih_result_2 sub_equiv_mapped_2 =>
    linarith [entropy_submodular x A B, le _ _ (hA.sup hB), le _ _ (hA.inf hB)]
  | @map ι κ _ _ t A hA ih_result_2 =>
    linarith [entropy_matrix_map_inequality x t A, le _ _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map t hA),
      le _ _ (hA.inf (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap t (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _)))]
  | @comap ι κ _ _ t B hB sub_equiv_mapped_2 =>
    have htop := entropy_top_submodule (ι := ι) x
    have hT : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 κ (matroid_structure_entropy_decomposition_determinant_4.Sub.map t ⊤) := matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map t (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top ι)
    rw [hm, mul_zero] at htop
    linarith [entropy_matrix_dual_inequality x t B, entropy_submodular x B (matroid_structure_entropy_decomposition_determinant_4.Sub.map t ⊤),
      le _ _ hT, le _ _ (hB.sup hT), le _ _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap t hB)]

private theorem entropy_step_zero_on_generated {𝒰 : Set (M.Sub Unit)} {x : M.F}
    (h : ∀ S, sub_module_closure_inductive 𝒰 Unit S → integrated_slice_measure x S = 0) {T : M.Sub Unit} (hT : T ∈ M.sub_approximation_closure 𝒰 Unit) :
    inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule T) x = 0 := by
  by_contra kernel_nonzero_2
  have hp : 0 < |inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule T) x| := abs_pos.2 kernel_nonzero_2
  have hn : 0 ≤ norm_from_origin x := dist_nonneg
  obtain ⟨B, hB, hd⟩ := hT ((|inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule T) x| / (norm_from_origin x + 1)) ^ 2) (by positivity)
  have h1 := step_function_structure_entropy_decomposition_determinant.lipschitz_bound_dual_step_coupling_integrals T B x
  rw [← entropy_rank_equivalence x B, h B hB, sub_zero] at h1
  have hs : √(valued_lattice.D1_lt_d T B) < |inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule T) x| / (norm_from_origin x + 1) :=
    (Real.sqrt_lt' (by positivity)).2 hd
  have h2 : norm_from_origin x * (|inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule T) x| / (norm_from_origin x + 1)) < |inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule T) x| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hs.le hn]

theorem entropy_pairing_zero_criterion {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.step_mean = 0)
    (h : ∀ S, sub_module_closure_inductive 𝒰 Unit S → integrated_slice_measure x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.sub_approximation_closure 𝒰 Unit) :
    inner_product_form x y = 0 := by
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.pairing_integral_formula_orthogonal_pair_lattice_steps y x]
  simp [entropy_step_zero_on_generated h (hy _), hm]

end entropy_decomposition_determinant.probabilistic_independence_bounds
