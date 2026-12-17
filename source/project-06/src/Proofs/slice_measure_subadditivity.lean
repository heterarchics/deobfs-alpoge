module

public import Proofs.step_indicator_integral_2
public import Proofs.submodule_pow_relations
public import Proofs.approximable_valuation_place

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem entropy_pow_eq_card_mul (X : M.Sub Unit) : log_cubed_bound (M := M) (X.pow ι) = Fintype.card ι * log_cubed_bound X := by
  rw [log_cubed_bound, ← submodule_unit_pow_bot (ι := ι), M.rel_pow_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, log_cubed_bound]

theorem subadditivity_with_step_filter (X : M.Sub Unit) (t : Matrix κ ι R) (A : M.Sub ι) :
    log_cubed_bound (M := M) (A ⊓ X.pow ι) ≤ log_cubed_bound (M := M) (A ⊓ reindex_T t ⊥ ⊓ X.pow ι) + log_cubed_bound (M := M) (A.map t ⊓ X.pow κ) := by
  have h : log_cubed_bound (M := M) ((A ⊓ X.pow ι).map t) ≤ log_cubed_bound (M := M) (A.map t ⊓ X.pow κ) :=
    rank_mono_x ((sub_map_inf_le t _ _).trans (inf_le_inf_left _ (sub_pow_map_le t X)))
  rw [entropy_map_add_comap t, inf_right_comm]
  linarith

theorem comul_rank_add_one (t : Matrix κ ι R) (B : M.Sub κ) :
    log_cubed_bound (M := M) (⊤ : M.Sub ι) + log_cubed_bound (M := M) (B ⊓ map t ⊤) = log_cubed_bound (M := M) (B.reindex_T t) + log_cubed_bound (M := M) (map t ⊤) := by
  rw [entropy_map_add_comap t (B.reindex_T t), entropy_map_add_comap t ⊤, sub_map_comap, ← sub_comap_inf, inf_bot_eq, top_inf_eq, inf_comm B]
  ring

theorem subadditivity_top_step_filter (X : M.Sub Unit) (t : Matrix κ ι R) (B : M.Sub κ) :
    log_cubed_bound (M := M) (⊤ ⊓ X.pow ι) + log_cubed_bound (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      log_cubed_bound (M := M) (B.reindex_T t ⊓ X.pow ι) + log_cubed_bound (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have le : (X.pow ι).map t ≤ map t ⊤ ⊓ X.pow κ := le_inf (sub_map_mono t le_top) (sub_pow_map_le t X)
  have h₁ := valued_lattice.inf_val_difference_bound (L := M.Sub κ) B le
  have h₂ := entropy_map_add_comap (M := M) t (X.pow ι)
  have h₃ := entropy_map_add_comap (M := M) t (X.pow ι ⊓ B.reindex_T t)
  rw [sub_map_inf_comap, inf_assoc, ← sub_comap_inf, inf_bot_eq, inf_comm _ B] at h₃
  simp only [val_unfold] at h₁
  rw [top_inf_eq, inf_assoc, inf_comm (B.reindex_T t)]
  linarith

def slice_measure_difference (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  log_cubed_bound (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then log_cubed_bound S else 0
def integrated_slice_measure (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, slice_measure_difference x S a

theorem integrated_slice_equals_transform (x : M.F) (S : M.Sub Unit) : integrated_slice_measure x S = inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) x := by
  simp only [integrated_slice_measure, slice_measure_difference, sub_pow_unit_eq_id, step_function_structure_entropy_decomposition_determinant.meet_val_integral_formula, val_unfold]

theorem slice_measure_empty_index [IsEmpty ι] (x : M.F) (S : M.Sub ι) : slice_measure_difference x S = 0 := by
  funext a
  simp [slice_measure_difference, submodule_eq_of_isEmpty S ⊥, val_bot_eq_zero_matroid_filtration_valuation]

section Power
variable (M ι) [Nonempty ι]
theorem card_inv_ne_zero_probabilistic_independence_bounds_2 : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp
abbrev normalized_submodule_type_probabilistic_independence_bounds_2 : Type := (M.scale_matroid _ (card_inv_ne_zero_probabilistic_independence_bounds_2 ι)).Sub ι
variable {M ι}
def cast_to_normalized_sub (S : M.Sub ι) : normalized_submodule_type_probabilistic_independence_bounds_2 M ι := S
theorem normalized_val_formula (S : M.Sub ι) : val (cast_to_normalized_sub S) = log_cubed_bound S / Fintype.card ι := by
  change ((((Fintype.card ι : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) * M.rel S ⊥).toReal = _
  rw [ENNReal.toReal_mul, log_cubed_bound, div_eq_inv_mul]
  simp
variable (ι)
def pow_map_to_normalized : M.Sub Unit →o normalized_submodule_type_probabilistic_independence_bounds_2 M ι := ⟨fun U => U.pow ι, fun _ _ h => submodule_unit_pow_mono h⟩
theorem pow_map_preserves_val (U : M.Sub Unit) : val (pow_map_to_normalized ι U) = val U := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  rw [val_unfold U, ← mul_div_cancel_left₀ (log_cubed_bound U) this, ← entropy_pow_eq_card_mul, ← normalized_val_formula]
  rfl
theorem pow_map_sends_top_to_top : pow_map_to_normalized ι (⊤ : M.Sub Unit) = ⊤ := submodule_unit_pow_top
def sub_module_finite_indexed (x : M.F) : step_function_structure_entropy_decomposition_determinant (normalized_submodule_type_probabilistic_independence_bounds_2 M ι) := step_function_structure_entropy_decomposition_determinant.ball_map (pow_map_to_normalized ι) (pow_map_preserves_val ι) (pow_map_sends_top_to_top ι) x
theorem lift_preserves_distance_probabilistic_independence_bounds (x y : M.F) : dist (sub_module_finite_indexed ι x) (sub_module_finite_indexed ι y) = dist x y :=
  step_function_structure_entropy_decomposition_determinant.map_preserves_distance_orthogonal_pair_lattice_steps_2 _ _ _ (fun U V => submodule_unit_pow_inf_distrib U V) x y
theorem map_preserves_norm_probabilistic_independence_bounds_2 (x : M.F) : poly_resultant (sub_module_finite_indexed ι x) = poly_resultant x := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ x x).2
theorem map_preserves_addition_submodule_rank_support (x y : M.F) : sub_module_finite_indexed ι (x ⊞₂ y) = sub_module_finite_indexed ι x ⊞₂ sub_module_finite_indexed ι y :=
  step_function_structure_entropy_decomposition_determinant.norm_preserving_implies_add_hom _ _ _ x y (by
    rw [inner_product_form, inner_product_form, ← map_preserves_norm_probabilistic_independence_bounds_2 ι x, ← map_preserves_norm_probabilistic_independence_bounds_2 ι y, ← lift_preserves_distance_probabilistic_independence_bounds ι x y]; rfl)
variable {ι}
theorem weight_step_formula (x : M.F) (S : M.Sub ι) (a : ℝ) : slice_measure_difference x S a = Fintype.card ι *
    (val (cast_to_normalized_sub S ⊓ (sub_module_finite_indexed ι x).step a) - if a ≤ 0 then val (cast_to_normalized_sub S) else 0) := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  have e : val (cast_to_normalized_sub S ⊓ (sub_module_finite_indexed ι x).step a) = log_cubed_bound (M := M) (S ⊓ (x.step a).pow ι) / Fintype.card ι :=
    normalized_val_formula (M := M) (S ⊓ (x.step a).pow ι)
  rw [e, normalized_val_formula, slice_measure_difference, mul_sub, mul_ite, mul_div_cancel₀ _ this, mul_div_cancel₀ _ this, mul_zero]
theorem weight_as_intersection_number (x : M.F) (S : M.Sub ι) : integrated_slice_measure x S = Fintype.card ι * inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (cast_to_normalized_sub S)) (sub_module_finite_indexed ι x) := by
  simp only [integrated_slice_measure, weight_step_formula, integral_const_mul, step_function_structure_entropy_decomposition_determinant.meet_val_integral_formula]
end Power

theorem weight_function_integrable_probabilistic_independence_bounds (x : M.F) (S : M.Sub ι) : Integrable (slice_measure_difference x S) := by
  cases isEmpty_or_nonempty ι
  · rw [slice_measure_empty_index]; exact integrable_zero _ _ _
  · exact funext (weight_step_formula x S) ▸ (step_function_structure_entropy_decomposition_determinant.meet_val_integrable _ _).const_mul _

theorem weight_superadditive (x y : M.F) (S : M.Sub ι) : integrated_slice_measure x S + integrated_slice_measure y S ≤ integrated_slice_measure (x ⊞₂ y) S := by
  cases isEmpty_or_nonempty ι
  · simp [integrated_slice_measure, slice_measure_empty_index]
  · rw [weight_as_intersection_number, weight_as_intersection_number, weight_as_intersection_number, map_preserves_addition_submodule_rank_support, ← mul_add]
    exact mul_le_mul_of_nonneg_left (inner_add_le_right _ _ _) (Nat.cast_nonneg _)

theorem weight_bounded_by_norm (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, integrated_slice_measure x S ≤ C * poly_resultant x := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, le_rfl, fun x => by simp [integrated_slice_measure, slice_measure_empty_index]⟩
  · refine ⟨Fintype.card ι * poly_resultant (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (cast_to_normalized_sub S)), mul_nonneg (Nat.cast_nonneg _) (norm_nonneg_normed_cone_structure_2 _),
      fun x => ?_⟩
    rw [weight_as_intersection_number, mul_assoc, ← map_preserves_norm_probabilistic_independence_bounds_2 ι x]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_2 _ _)) (Nat.cast_nonneg _)

theorem weight_of_scaled_element (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    integrated_slice_measure ((step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U).is_unit_translation c) S = log_cubed_bound (M := M) (S ⊓ U.pow ι) + c * log_cubed_bound S := by
  cases isEmpty_or_nonempty ι
  · simp [integrated_slice_measure, slice_measure_empty_index, submodule_eq_of_isEmpty S ⊥, val_bot_eq_zero_matroid_filtration_valuation]
  · have : (Fintype.card ι : ℝ) ≠ 0 := by simp
    have e : sub_module_finite_indexed ι ((step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U).is_unit_translation c) = (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (pow_map_to_normalized ι U)).is_unit_translation c := by
      rw [← step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_2 _ (pow_map_preserves_val ι)  (pow_map_sends_top_to_top ι)]; rfl
    have e' : val (cast_to_normalized_sub S ⊓ pow_map_to_normalized ι U) = log_cubed_bound (M := M) (S ⊓ U.pow ι) / Fintype.card ι :=
      normalized_val_formula (M := M) (S ⊓ U.pow ι)
    rw [weight_as_intersection_number, e, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val, e', normalized_val_formula]
    field_simp

theorem weight_top_submodule (x : M.F) : integrated_slice_measure x (⊤ : M.Sub ι) = Fintype.card ι * x.step_mean := by
  have e : ∀ a, slice_measure_difference x (⊤ : M.Sub ι) a = Fintype.card ι * slice_measure_difference x (⊤ : M.Sub Unit) a := fun a => by
    simp only [slice_measure_difference, top_inf_eq, entropy_pow_eq_card_mul, val_top_formula, Fintype.card_unit]
    split_ifs <;> ring
  rw [integrated_slice_measure, funext e, integral_const_mul, ← integrated_slice_measure, integrated_slice_equals_transform, step_function_structure_entropy_decomposition_determinant.step_fun_top_equals_const_one, step_function_structure_entropy_decomposition_determinant.pairing_const_left, one_mul]

theorem weight_bot_submodule (x : M.F) : integrated_slice_measure x (⊥ : M.Sub ι) = 0 := by simp [integrated_slice_measure, slice_measure_difference, val_bot_eq_zero_matroid_filtration_valuation]

theorem weight_submodular_inequality_probabilistic_independence_bounds {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] {x : M.F}
    {A : M.Sub ι₁} {B : M.Sub ι₂} {C : M.Sub ι₃} {D : M.Sub ι₄}
    (h : ∀ X : M.Sub Unit, log_cubed_bound (M := M) (A ⊓ X.pow _) + log_cubed_bound (M := M) (B ⊓ X.pow _) ≤
      log_cubed_bound (M := M) (C ⊓ X.pow _) + log_cubed_bound (M := M) (D ⊓ X.pow _)) (e : log_cubed_bound A + log_cubed_bound B = log_cubed_bound C + log_cubed_bound D) :
    integrated_slice_measure x A + integrated_slice_measure x B ≤ integrated_slice_measure x C + integrated_slice_measure x D := by
  rw [integrated_slice_measure, integrated_slice_measure, integrated_slice_measure, integrated_slice_measure, ← integral_add (weight_function_integrable_probabilistic_independence_bounds _ _) (weight_function_integrable_probabilistic_independence_bounds _ _),
    ← integral_add (weight_function_integrable_probabilistic_independence_bounds _ _) (weight_function_integrable_probabilistic_independence_bounds _ _)]
  refine integral_mono ((weight_function_integrable_probabilistic_independence_bounds _ _).add (weight_function_integrable_probabilistic_independence_bounds _ _))
    ((weight_function_integrable_probabilistic_independence_bounds _ _).add (weight_function_integrable_probabilistic_independence_bounds _ _)) fun a => ?_
  have := h (x.step a)
  simp only [slice_measure_difference]
  split_ifs <;> linarith

theorem weight_lattice_inequality (x : M.F) (A B : M.Sub ι) : integrated_slice_measure x A + integrated_slice_measure x B ≤ integrated_slice_measure x (A ⊔ B) + integrated_slice_measure x (A ⊓ B) :=
  weight_submodular_inequality_probabilistic_independence_bounds (fun X => by
    simpa only [inf_comm (X.pow ι), val_unfold] using valued_lattice.val_meet_sum_ineq (L := M.Sub ι) (X.pow ι) A B)
    (modular_law A B).symm

theorem weight_matrix_inequality (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) :
    integrated_slice_measure x A ≤ integrated_slice_measure x (A ⊓ reindex_T t ⊥ : M.Sub ι) + integrated_slice_measure x (A.map t : M.Sub κ) := by
  have := weight_submodular_inequality_probabilistic_independence_bounds (x := x) (A := A) (B := (⊥ : M.Sub ι)) (C := A ⊓ reindex_T t ⊥) (D := A.map t)
    (fun X => by simpa [val_bot_eq_zero_matroid_filtration_valuation] using subadditivity_with_step_filter X t A) (by rw [val_bot_eq_zero_matroid_filtration_valuation, entropy_map_add_comap t A]; ring)
  rwa [weight_bot_submodule, add_zero] at this

theorem weight_matrix_dual_inequality (x : M.F) (t : Matrix κ ι R) (B : M.Sub κ) : integrated_slice_measure x (⊤ : M.Sub ι) + integrated_slice_measure x (B ⊓ map t ⊤ : M.Sub κ) ≤
    integrated_slice_measure x (B.reindex_T t : M.Sub ι) + integrated_slice_measure x (map t ⊤ : M.Sub κ) :=
  weight_submodular_inequality_probabilistic_independence_bounds (fun X => subadditivity_top_step_filter X t B) (comul_rank_add_one t B)

theorem weight_vanishing_criterion {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.step_mean = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), sub_module_closure_inductive 𝒰 ι S → integrated_slice_measure x S ≤ 0) (gen : ∀ U ∈ 𝒰, integrated_slice_measure x U = 0)
    {S : M.Sub ι} (hS : sub_module_closure_inductive 𝒰 ι S) : integrated_slice_measure x S = 0 := by
  have top : ∀ (ι : Type) [Fintype ι], integrated_slice_measure x (⊤ : M.Sub ι) = 0 := fun ι _ => by rw [weight_top_submodule, hm, mul_zero]
  have energy_vector : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), sub_module_closure_inductive 𝒰 ι A → sub_module_closure_inductive 𝒰 ι B → integrated_slice_measure x A = 0 → integrated_slice_measure x B = 0 →
      integrated_slice_measure x (A ⊔ B) = 0 ∧ integrated_slice_measure x (A ⊓ B) = 0 := fun ι _ A B a b ha hb => by
    have h₁ := weight_lattice_inequality x A B
    have h₂ := le _ _ (a.sup b)
    have h₃ := le _ _ (a.inf b)
    constructor <;> linarith
  have mapped_sub : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι), sub_module_closure_inductive 𝒰 ι A → integrated_slice_measure x A = 0 →
      integrated_slice_measure x (A.map t : M.Sub κ) = 0 := fun ι κ _ _ t A a ha => by
    have h₁ := weight_matrix_inequality x t A
    have h₂ := le _ _ (a.inf ((sub_module_closure_inductive.bot κ).comap t))
    have h₃ := le _ _ (a.map t)
    linarith
  induction hS with
  | gen h => exact gen _ h
  | bot => exact weight_bot_submodule x
  | inf a b ha hb => exact (energy_vector _ _ _ a b ha hb).2
  | sup a b ha hb => exact (energy_vector _ _ _ a b ha hb).1
  | map t a ha => exact mapped_sub _ _ t _ a ha
  | @comap ι κ _ _ t B b hb =>
    have h₀ := mapped_sub _ _ t ⊤ (.top ι) (top ι)
    have h₁ := weight_matrix_dual_inequality x t B
    have h₂ := (energy_vector _ _ _ b ((sub_module_closure_inductive.top ι).map t) hb h₀).2
    have h₃ := le _ _ (b.comap t)
    have h₄ := top ι
    linarith

theorem pairing_vanishing_criterion {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.step_mean = 0)
    (h : ∀ S, sub_module_closure_inductive 𝒰 Unit S → integrated_slice_measure x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.approximable_set_matroid_filtration_valuation 𝒰 Unit) : inner_product_form x y = 0 := by
  have step : ∀ a, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (y.step a)) x = 0 := fun a => by
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    have hn : 0 < poly_resultant x + 1 := by linarith [norm_nonneg_normed_cone_structure_2 x]
    obtain ⟨S, hS, of_target⟩ := hy a ((ε / (poly_resultant x + 1)) ^ 2) (by positivity)
    have h₁ := bregman_abs_lipschitz x (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (y.step a)) (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S)
    rw [dist_symm_normed_cone_structure x (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S), ← integrated_slice_equals_transform, h S hS, sub_zero, dist_symm_normed_cone_structure] at h₁
    rw [← step_function_structure_entropy_decomposition_determinant.squared_distance_equals_bilinear_form] at of_target
    have h₂ := (lt_div_iff₀ hn).1 (lt_of_pow_lt_pow_left₀ 2 (by positivity) of_target)
    nlinarith [dist_nonneg (x := step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (y.step a)) (y := step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S)]
  simp [dist_symm_normed_cone_structure x, step_function_structure_entropy_decomposition_determinant.bilinear_form_integral_formula y, step, hm]

end entropy_decomposition_determinant.probabilistic_independence_bounds
