module

public import Proofs.empty_module_placeholder_4
public import Proofs.empty_module_8

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.shifted_submodule_shift
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
variable (T : ring_like_structure_on_relation) {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev shift_join (φ : ℝ) (ι : Type) [Fintype ι] : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι := T.power_2 φ (T.o.pow ι)

theorem shift_zero_is_id (A : T.L ι) : T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
theorem pow_in_class : T.o.pow ι ∈ T.C ι := T.pointwise_bound ι (T.T_o_in_C_unit ι)
theorem shifted_subobject_as_shift (φ : ℝ) : shift_join T φ ι = (T.shift (-φ) ι ⟨_, T.T_o_in_C_unit ι⟩).1 := T.h_power_shift φ ⟨_, T.T_o_in_C_unit ι⟩
theorem shift_composition_shifted_submodule_shift_2 (ϑ φ : ℝ) : T.power_2 ϑ (shift_join T φ ι) = shift_join T (ϑ + φ) ι := by
  rw [shifted_subobject_as_shift, shifted_subobject_as_shift, T.h_power_shift, ← T.shift_add, neg_add]
theorem shift_antitone_shifted_submodule_shift_2 {φ φ' : ℝ} (h : φ ≤ φ') : shift_join T φ' ι ≤ shift_join T φ ι := by
  have := (T.shift (-φ') ι).monotone (show (⟨_, T.T_o_in_C_unit ι⟩ : T.L ι) ≤ T.shift (φ' - φ) ι ⟨_, T.T_o_in_C_unit ι⟩ from
    (T.shift_bound (φ' - φ) ι (sub_nonneg.2 h)).1)
  rw [← T.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this
  rw [shifted_subobject_as_shift, shifted_subobject_as_shift]
  exact this
theorem rel_of_shifted_subobject {φ : ℝ} (h : 0 ≤ φ) : T.rel (T.o.pow ι) (shift_join T φ ι) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have := T.rel_shift_invariant φ ι ⟨_, T.T_o_in_C_unit ι⟩ (T.shift (-φ) ι ⟨_, T.T_o_in_C_unit ι⟩)
  rw [← T.shift_add, add_neg_cancel, shift_zero_is_id, (T.shift_bound φ ι h).2] at this
  rw [shifted_subobject_as_shift, this]

variable {T}
theorem relation_as_sup_of_shifts {X Y : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel X Y = ⨆ φ : ℝ, T.rel (X ⊔ shift_join T φ ι) (Y ⊔ shift_join T φ ι) := by
  refine le_antisymm ?_ (iSup_le fun φ => T.rel_join_le _ _ _)
  rw [T.relation_power_formula X hX Y hY]
  refine iSup_le fun n => le_iSup_of_le (n : ℝ) (le_of_eq ?_)
  rw [← T.rel_sup_right (X ⊔ _), sup_sup_distrib_right X Y]
theorem le_of_forall_shift_le {X Y : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, 0 ≤ φ → X ≤ Y ⊔ shift_join T φ ι) : X ≤ Y := by
  refine T.strict ?_
  rw [T.relation_power_formula X hX Y hY]
  exact le_zero_iff.1 (iSup_le fun n =>
    (T.rel_eq_zero_of_le_modular_lattice_metric (sup_le (sup_le (h n n.cast_nonneg) le_sup_left) le_sup_right)).le)
theorem eq_of_forall_shift_eq {X Y : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, X ⊔ shift_join T φ ι = Y ⊔ shift_join T φ ι) : X = Y :=
  le_antisymm (le_of_forall_shift_le hX hY fun φ _ => h φ ▸ le_sup_left) (le_of_forall_shift_le hY hX fun φ _ => h φ ▸ le_sup_left)
theorem shift_join_shift_decomp (ϑ φ : ℝ) {X : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : X ∈ T.C ι) :
    T.power_2 ϑ X ⊔ shift_join T φ ι = (T.shift (-ϑ) ι ⟨_, T.sup_power_mem (φ - ϑ) X hX⟩).1 :=
  (T.shift_sup_decomposition_filtration_submodule_transfer_2 ϑ φ X hX).trans (T.h_power_shift ϑ ⟨_, T.sup_power_mem (φ - ϑ) X hX⟩)
theorem rel_scaled_by_t (ϑ : ℝ) {X Y : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel (T.power_2 ϑ X) (T.power_2 ϑ Y) = T.rel X Y := by
  rw [relation_as_sup_of_shifts (T.power_in_span_2 ϑ X hX) (T.power_in_span_2 ϑ Y hY), relation_as_sup_of_shifts hX hY,
    ← (Equiv.subRight ϑ).iSup_comp (g := fun φ => T.rel (X ⊔ shift_join T φ ι) (Y ⊔ shift_join T φ ι))]
  refine iSup_congr fun φ => ?_
  rw [shift_join_shift_decomp ϑ φ hX, shift_join_shift_decomp ϑ φ hY, T.rel_shift_invariant]
  rfl
theorem shift_le_iff_le (ϑ : ℝ) {X Y : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.power_2 ϑ X ≤ T.power_2 ϑ Y ↔ X ≤ Y :=
  ⟨fun h => T.strict (by rw [← rel_scaled_by_t ϑ hX hY, T.rel_eq_zero_of_le_modular_lattice_metric h]),
    fun h => T.strict (by rw [rel_scaled_by_t ϑ hX hY, T.rel_eq_zero_of_le_modular_lattice_metric h])⟩
theorem shift_bot_x (ϑ : ℝ) : T.power_2 ϑ (⊥ : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) = ⊥ :=
  eq_of_forall_shift_eq (T.power_in_span_2 ϑ _ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => by
    rw [T.shift_sup_decomposition_filtration_submodule_transfer_2 ϑ φ _ (T.bot_mem' ι), bot_sup_eq, bot_sup_eq, shift_composition_shifted_submodule_shift_2, add_sub_cancel]
theorem shift_compose (ϑ threshold_val : ℝ) {X : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : X ∈ T.C ι) : T.power_2 ϑ (T.power_2 threshold_val X) = T.power_2 (ϑ + threshold_val) X :=
  eq_of_forall_shift_eq (T.power_in_span_2 _ _ (T.power_in_span_2 _ _ hX)) (T.power_in_span_2 _ _ hX) fun φ => by
    rw [T.shift_sup_decomposition_filtration_submodule_transfer_2 ϑ φ _ (T.power_in_span_2 _ _ hX), shift_join_shift_decomp threshold_val _ hX, T.h_power_shift, ← T.shift_add, shift_join_shift_decomp _ _ hX]
    simp only [neg_add, sub_sub]
theorem map_shift_le_shift (t : Matrix κ ι ℤ) (φ : ℝ) : (shift_join T φ ι).map t ≤ shift_join T φ κ := by
  have := T.shift_commutes_with_ring_map (-φ) t ⟨_, T.T_o_in_C_unit ι⟩ ⟨_, T.T_o_in_C_unit κ⟩
  simp only [sup_eq_right.2 (sub_pow_map_le t T.o)] at this
  rw [shifted_subobject_as_shift, shifted_subobject_as_shift]
  exact le_sup_left.trans this.ge
theorem shift_map_shift_lift_convexity (ϑ : ℝ) (t : Matrix κ ι ℤ) {X : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : X ∈ T.C ι) :
    T.power_2 ϑ (X.map t) = (T.power_2 ϑ X).map t :=
  eq_of_forall_shift_eq (T.power_in_span_2 _ _ (T.map_preserves t X hX)) (T.map_preserves t _ (T.power_in_span_2 _ _ hX)) fun φ => by
    have e : ∀ (ψ : ℝ) (Z : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), (Z ⊔ shift_join T ψ ι).map t ⊔ shift_join T ψ κ = Z.map t ⊔ shift_join T ψ κ := fun ψ Z => by
      rw [Sub.map_sup_2, sup_assoc, sup_eq_right.2 (map_shift_le_shift t ψ)]
    have := T.shift_commutes_with_ring_map (-ϑ) t ⟨_, T.sup_power_mem (φ - ϑ) X hX⟩ (T.shift (-(φ - ϑ)) κ ⟨_, T.T_o_in_C_unit κ⟩)
    rw [← shift_join_shift_decomp ϑ φ hX, ← T.shift_add, show -ϑ + -(φ - ϑ) = -φ by ring, ← shifted_subobject_as_shift T φ, e] at this
    rw [shift_join_shift_decomp ϑ φ (T.map_preserves t X hX), ← this]
    simp only [← shifted_subobject_as_shift, e]

theorem rel_shift_finite {X : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : T.approximation_data_structure_dual_basis_and_approximation X) {φ : ℝ} (h : 0 ≤ φ) : T.rel X (shift_join T φ ι) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.rel_mono_left_modular_lattice_metric_2 hX.2.1 _).trans (rel_of_shifted_subobject T h).le)
theorem rel_shift_eq_rel_shift_op {X : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : T.approximation_data_structure_dual_basis_and_approximation X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.power_2 φ X) = T.rel X (shift_join T φ ι) := by rw [← hX.2.2 φ h, T.rel_inf_eq_rel]
theorem shift_le_self {X : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : T.approximation_data_structure_dual_basis_and_approximation X) {φ : ℝ} (h : 0 ≤ φ) : T.power_2 φ X ≤ X :=
  hX.2.2 φ h ▸ inf_le_left
theorem additive_nonneg_is_linear_shifted_submodule_shift {l : ℝ → ℝ} (bound_add_diophantine_approximation_bounds_7 : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have h0 : l 0 = 0 := by simpa using bound_add_diophantine_approximation_bounds_7 0 0 le_rfl le_rfl
  have hn : ∀ (n : ℕ) b, 0 ≤ b → l (n * b) = n * l b := fun n b hb => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_one_mul, bound_add_diophantine_approximation_bounds_7 _ _ (by positivity) hb, ih, add_one_mul]
  have mono : ∀ b c, 0 ≤ b → b ≤ c → l b ≤ l c := fun b c hb hbc => by
    have := bound_add_diophantine_approximation_bounds_7 b (c - b) hb (sub_nonneg.2 hbc)
    rw [add_sub_cancel] at this
    linarith [hpos (c - b) (sub_nonneg.2 hbc)]
  have key : ∀ n : ℕ, n * |l a - a * l 1| ≤ l 1 := fun n => by
    have hna : 0 ≤ n * a := by positivity
    have h₁ := Nat.floor_le hna
    have h₂ := (Nat.lt_floor_add_one (n * a)).le
    have h₃ := mono _ _ (Nat.cast_nonneg _) h₁
    have h₄ := mono _ _ hna h₂
    have h₅ := hn ⌊n * a⌋₊ 1 zero_le_one
    have h₆ := bound_add_diophantine_approximation_bounds_7 (⌊n * a⌋₊ : ℝ) 1 (Nat.cast_nonneg _) zero_le_one
    have h₇ := hpos 1 zero_le_one
    rw [mul_one] at h₅
    rw [hn n a ha] at h₃ h₄
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h₁ h₇, mul_le_mul_of_nonneg_right h₂ h₇]
  by_contra kernel_nonzero
  obtain ⟨n, hlt⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  exact (key n).not_gt ((div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 kernel_nonzero))).1 hlt)
theorem rel_shift_formula_shifted_submodule_shift {X : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : T.approximation_data_structure_dual_basis_and_approximation X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (shift_join T φ ι) = ENNReal.ofReal (φ * T.rank_in_subset X) := by
  have := additive_nonneg_is_linear_shifted_submodule_shift (l := fun a => (T.rel X (shift_join T a ι)).toReal) (fun a b ha hb => ?_)
    (fun _ _ => ENNReal.toReal_nonneg) h
  · rw [ring_like_structure_on_relation.rank_in_subset, ← this, ENNReal.ofReal_toReal (rel_shift_finite hX h)]
  · have hle : T.power_2 (a + b) X ≤ T.power_2 a X := by
      rw [← shift_compose a b hX.1]
      exact (shift_le_iff_le a (T.power_in_span_2 _ _ hX.1) hX.1).2 (shift_le_self hX hb)
    rw [← ENNReal.toReal_add (rel_shift_finite hX ha) (rel_shift_finite hX hb), ← rel_shift_eq_rel_shift_op hX ha,
      ← rel_shift_eq_rel_shift_op hX hb, ← rel_shift_eq_rel_shift_op hX (add_nonneg ha hb), T.rel_add hle (shift_le_self hX ha),
      ← shift_compose a b hX.1, rel_scaled_by_t a hX.1 (T.power_in_span_2 _ _ hX.1)]
theorem rel_scaling_formula {X : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : T.approximation_data_structure_dual_basis_and_approximation X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.power_2 φ X) = ENNReal.ofReal (φ * T.rank_in_subset X) := by rw [rel_shift_eq_rel_shift_op hX h, rel_shift_formula_shifted_submodule_shift hX h]
theorem eq_of_le_same_volume {X Y : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : T.approximation_data_structure_dual_basis_and_approximation X) (hY : T.approximation_data_structure_dual_basis_and_approximation Y) (h : X ≤ Y) (hr : T.rank_in_subset X = T.rank_in_subset Y) :
    X = Y := by
  refine le_antisymm h (le_of_forall_shift_le hY.1 hX.1 fun φ hφ => T.strict ?_)
  have e := T.rel_add (le_sup_right : shift_join T φ ι ≤ X ⊔ shift_join T φ ι) (sup_le_sup_right h (shift_join T φ ι))
  rw [T.rel_sup_right, T.rel_sup_right, rel_shift_formula_shifted_submodule_shift hX hφ, rel_shift_formula_shifted_submodule_shift hY hφ, hr] at e
  have e' : T.rel (Y ⊔ shift_join T φ ι) (X ⊔ shift_join T φ ι) = 0 :=
    (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (by rw [← e, zero_add])
  exact le_zero_iff.1 ((T.rel_mono_left_modular_lattice_metric_2 le_sup_left _).trans e'.le)
theorem bot_is_linear_with_zero : T.approximation_data_structure_dual_basis_and_approximation (⊥ : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :=
  ⟨T.bot_mem' ι, bot_le, fun ϑ _ => by rw [bot_inf_eq, shift_bot_x]⟩
theorem bottom_submodule_card_is_zero : T.rank_in_subset (⊥ : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) = 0 := by rw [ring_like_structure_on_relation.rank_in_subset, T.rel_eq_zero_of_le_modular_lattice_metric bot_le, ENNReal.toReal_zero]
theorem top_submodule_is_full_rank : T.approximation_data_structure_dual_basis_and_approximation (T.o.pow ι) :=
  ⟨pow_in_class T, le_rfl, fun ϑ h => inf_eq_right.2 <| by
    have := shift_antitone_shifted_submodule_shift_2 T (ι := ι) h
    rwa [shifted_subobject_as_shift T 0, neg_zero, shift_zero_is_id] at this⟩
theorem top_submodule_card_eq_fintype_card : T.rank_in_subset (T.o.pow ι) = Fintype.card ι := by
  rw [ring_like_structure_on_relation.rank_in_subset, rel_of_shifted_subobject T zero_le_one, one_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
theorem matrix_map_submodular_identity (t : Matrix κ ι ℤ) {X : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : T.approximation_data_structure_dual_basis_and_approximation X) (hK : T.approximation_data_structure_dual_basis_and_approximation (X ⊓ reindex_T t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.power_2 ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.rank_in_subset (X ⊓ reindex_T t ⊥)) =
      ENNReal.ofReal (ϑ * T.rank_in_subset X) := by
  rw [shift_map_shift_lift_convexity ϑ t hX.1, ← rel_scaling_formula hX h, T.rel_decomposition_submodule_relation_properties t (shift_le_self hX h),
    ← rel_shift_formula_shifted_submodule_shift hK h, ← hX.2.2 ϑ h]
  congr 1
  exact T.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_right_comm X _ X, inf_idem])

end entropy_decomposition_determinant.shifted_submodule_shift
