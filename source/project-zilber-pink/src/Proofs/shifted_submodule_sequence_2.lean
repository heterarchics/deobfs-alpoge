module
public import Proofs.empty_module_placeholder_4
public import Proofs.empty_module_7

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.eigenvalue_scaling_condition_p_adic_valuation_galois_2
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
variable (T : ring_like_structure_on_relation) {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev holds_for_small_eta (φ : ℝ) (ι : Type) [Fintype ι] : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι := T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)

theorem shift_zero_eq_id_lattice_rank_shift_3 (A : T.L ι) : T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
theorem pow_in_class : T.o.pow ι ∈ T.C ι := T.pointwise_bound ι (T.o_in_C_unit ι)
theorem shifted_subobject_as_shift (φ : ℝ) : holds_for_small_eta T φ ι = (T.shift (-φ) ι ⟨_, T.o_in_C_unit ι⟩).1 := T.h_power_shift φ ⟨_, T.o_in_C_unit ι⟩
theorem shift_composition_shifted_submodule_shift_3 (ϑ φ : ℝ) : T.nat_poly_bound_growth_bound_predicates ϑ (holds_for_small_eta T φ ι) = holds_for_small_eta T (ϑ + φ) ι := (ring_like_structure_on_relation.add_apply_2 ϑ φ (pow_in_class T)).symm
theorem weight_antitone_in_threshold {φ φ' : ℝ} (h : φ ≤ φ') : holds_for_small_eta T φ' ι ≤ holds_for_small_eta T φ ι := ring_like_structure_on_relation.antitone_in_time h (pow_in_class T)
theorem rel_of_shift_nonneg {φ : ℝ} (h : 0 ≤ φ) : T.rel (T.o.pow ι) (holds_for_small_eta T φ ι) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have ho := pow_in_class T (ι := ι)
  rw [← ring_like_structure_on_relation.rel_scaled_by_t (-φ) ho (T.power_in_span φ _ ho), ← ring_like_structure_on_relation.add_apply_2 _ _ ho, neg_add_cancel,
    ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity ho, T.h_power_shift (-φ) ⟨_, T.o_in_C_unit ι⟩, neg_neg]
  exact (T.shift_bound φ ι h).2

variable {T}
private theorem rel_sup_right_cancel (X Y W : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : T.rel (X ⊔ W) (Y ⊔ W) = T.rel X (Y ⊔ W) := by
  rw [← T.rel_sup_right_eq_submodule_relation_properties (X ⊔ W), ← T.rel_sup_right_eq_submodule_relation_properties X, sup_assoc, sup_eq_right.2 (le_sup_right : W ≤ Y ⊔ W)]
theorem rel_as_sup_of_shifts {X Y : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel X Y = ⨆ φ : ℝ, T.rel (X ⊔ holds_for_small_eta T φ ι) (Y ⊔ holds_for_small_eta T φ ι) := by
  have mono : Monotone fun φ : ℝ => T.rel (X ⊔ holds_for_small_eta T φ ι) (Y ⊔ holds_for_small_eta T φ ι) := fun a b hab => by
    simp only [rel_sup_right_cancel]
    exact T.rel_antitone_right_submodule_relation_properties X (sup_le_sup_left (weight_antitone_in_threshold T hab) Y)
  exact tendsto_nhds_unique (ring_like_structure_on_relation.rel_tendsto_at_top hX hY) (tendsto_atTop_iSup mono)
theorem le_of_shift_le {X Y : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, 0 ≤ φ → X ≤ Y ⊔ holds_for_small_eta T φ ι) : X ≤ Y :=
  ring_like_structure_on_relation.le_of_shift_le hX hY fun n => h n n.cast_nonneg
theorem eq_of_shift_eq {X Y : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, X ⊔ holds_for_small_eta T φ ι = Y ⊔ holds_for_small_eta T φ ι) : X = Y :=
  le_antisymm (le_of_shift_le hX hY fun φ _ => le_sup_left.trans (h φ).le)
    (le_of_shift_le hY hX fun φ _ => le_sup_left.trans (h φ).ge)
theorem shift_join_shift_decomp (ϑ φ : ℝ) {X : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : X ∈ T.C ι) :
    T.nat_poly_bound_growth_bound_predicates ϑ X ⊔ holds_for_small_eta T φ ι = (T.shift (-ϑ) ι ⟨_, T.sup_power_mem (φ - ϑ) X hX⟩).1 :=
  (T.join_shift ϑ φ X hX).trans (T.h_power_shift ϑ ⟨_, T.sup_power_mem (φ - ϑ) X hX⟩)
theorem rel_scaled_by_t (ϑ : ℝ) {X Y : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel (T.nat_poly_bound_growth_bound_predicates ϑ X) (T.nat_poly_bound_growth_bound_predicates ϑ Y) = T.rel X Y := ring_like_structure_on_relation.rel_scaled_by_t ϑ hX hY
theorem shift_preserves_order (ϑ : ℝ) {X Y : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.nat_poly_bound_growth_bound_predicates ϑ X ≤ T.nat_poly_bound_growth_bound_predicates ϑ Y ↔ X ≤ Y := ring_like_structure_on_relation.strict_mono_iff ϑ hX hY
theorem shift_preserves_bot (ϑ : ℝ) : T.nat_poly_bound_growth_bound_predicates ϑ (⊥ : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) = ⊥ := ring_like_structure_on_relation.shift_preserves_bot ϑ
theorem tensor_reindexing (ϑ threshold_val : ℝ) {X : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : X ∈ T.C ι) : T.nat_poly_bound_growth_bound_predicates ϑ (T.nat_poly_bound_growth_bound_predicates threshold_val X) = T.nat_poly_bound_growth_bound_predicates (ϑ + threshold_val) X :=
  (ring_like_structure_on_relation.add_apply_2 ϑ threshold_val hX).symm
theorem scaling_map_inequality (t : Matrix κ ι ℤ) (φ : ℝ) : (holds_for_small_eta T φ ι).map t ≤ holds_for_small_eta T φ κ := by
  rw [← ring_like_structure_on_relation.phi_map_matrix_commutes φ t (pow_in_class T)]
  exact (ring_like_structure_on_relation.strict_mono_iff φ (T.map_preserves t _ (pow_in_class T)) (pow_in_class T)).2 (pow_map_le_pow_interval_module_maps t _)
theorem phi_map_matrix_commutes (ϑ : ℝ) (t : Matrix κ ι ℤ) {X : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : X ∈ T.C ι) :
    T.nat_poly_bound_growth_bound_predicates ϑ (X.map t) = (T.nat_poly_bound_growth_bound_predicates ϑ X).map t := ring_like_structure_on_relation.phi_map_matrix_commutes ϑ t hX

theorem scaled_rel_finite {X : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : T.is_admissible_sub X) {φ : ℝ} (h : 0 ≤ φ) : T.rel X (holds_for_small_eta T φ ι) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.rel_mono_left_modular_lattice_metric_3 hX.2.1 _).trans_eq (rel_of_shift_nonneg T h))
theorem rel_scaling_eq_rel_univ {X : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : T.is_admissible_sub X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.nat_poly_bound_growth_bound_predicates φ X) = T.rel X (holds_for_small_eta T φ ι) := by
  rw [← hX.2.2 φ h, T.rel_inf_eq_rel]
theorem scaling_decreases_set {X : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : T.is_admissible_sub X) {φ : ℝ} (h : 0 ≤ φ) : T.nat_poly_bound_growth_bound_predicates φ X ≤ X :=
  T.infl_bound_via φ h X hX.1
theorem additive_nonneg_function_is_linear {l : ℝ → ℝ} (bound_add_diophantine_approximation_bounds_7 : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have h0 : l 0 = 0 := by
    have e := bound_add_diophantine_approximation_bounds_7 0 0 le_rfl le_rfl
    rw [add_zero] at e
    linarith
  have mono : ∀ x y, 0 ≤ x → x ≤ y → l x ≤ l y := fun x y hx hxy => by
    have e := bound_add_diophantine_approximation_bounds_7 x (y - x) hx (sub_nonneg.2 hxy)
    rw [add_sub_cancel] at e
    linarith [hpos (y - x) (sub_nonneg.2 hxy)]
  have nsmul : ∀ (n : ℕ) x, 0 ≤ x → l (n * x) = n * l x := fun n x hx => by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, bound_add_diophantine_approximation_bounds_7 _ _ (by positivity) hx, ih]; ring
  have c0 := hpos 1 zero_le_one
  have err : ∀ n : ℕ, 0 < n → |l a - a * l 1| * n ≤ l 1 := fun n hn => by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h1 : ((⌊(n : ℝ) * a⌋₊ : ℕ) : ℝ) ≤ n * a := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) * a < (⌊(n : ℝ) * a⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
    have e1 := mono _ _ (Nat.cast_nonneg _) h1
    have e2 := mono _ _ (by positivity) h2.le
    have f1 := nsmul ⌊(n : ℝ) * a⌋₊ 1 zero_le_one
    have f2 := nsmul (⌊(n : ℝ) * a⌋₊ + 1) 1 zero_le_one
    push_cast at f2
    rw [mul_one] at f1 f2
    rw [nsmul n a ha, f1] at e1
    rw [nsmul n a ha, f2] at e2
    rw [← abs_of_pos hn', ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h1 c0, mul_le_mul_of_nonneg_right h2.le c0]
  by_contra kernel_nonzero
  have hd : 0 < |l a - a * l 1| := abs_pos.2 (sub_ne_zero.2 kernel_nonzero)
  obtain ⟨n, hn⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  have quadratic_form_real_part_nonnegativity : 0 < n := Nat.cast_pos.1 ((div_nonneg c0 hd.le).trans_lt hn)
  rw [div_lt_iff₀ hd] at hn
  nlinarith [err n quadratic_form_real_part_nonnegativity]
theorem rel_scaling_equals_phi_times_measure {X : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : T.is_admissible_sub X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (holds_for_small_eta T φ ι) = ENNReal.ofReal (φ * T.rank_in_subset X) :=
  (rel_scaling_eq_rel_univ hX h).symm.trans (hX.rel_scaled_by_t h)
theorem rel_scaling_formula {X : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : T.is_admissible_sub X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.nat_poly_bound_growth_bound_predicates φ X) = ENNReal.ofReal (φ * T.rank_in_subset X) := hX.rel_scaled_by_t h
theorem equal_measure_and_leq_implies_eq {X Y : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : T.is_admissible_sub X) (hY : T.is_admissible_sub Y) (h : X ≤ Y) (hr : T.rank_in_subset X = T.rank_in_subset Y) :
    X = Y := hX.antitone_eq_of_le hY h hr.ge
theorem bottom_is_valid : T.is_admissible_sub (⊥ : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) := ring_like_structure_on_relation.bottom_is_valid.1
theorem bot_val_is_zero : T.rank_in_subset (⊥ : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) = 0 := ring_like_structure_on_relation.bottom_is_valid.2
theorem full_space_is_valid : T.is_admissible_sub (T.o.pow ι) := ring_like_structure_on_relation.full_space_is_valid.1
theorem full_space_measure_is_card : T.rank_in_subset (T.o.pow ι) = Fintype.card ι := ring_like_structure_on_relation.full_space_is_valid.2
theorem rel_mapped_scaling_decomposition (t : Matrix κ ι ℤ) {X : T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hX : T.is_admissible_sub X) (hK : T.is_admissible_sub (X ⊓ preimage_2 t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.nat_poly_bound_growth_bound_predicates ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.rank_in_subset (X ⊓ preimage_2 t ⊥)) =
      ENNReal.ofReal (ϑ * T.rank_in_subset X) := by
  have e := T.rel_decomposition_map t (T.infl_bound_via ϑ h X hX.1)
  have k : T.rel (X ⊓ preimage_2 t ⊥) (T.nat_poly_bound_growth_bound_predicates ϑ X) = T.rel (X ⊓ preimage_2 t ⊥) (T.nat_poly_bound_growth_bound_predicates ϑ (X ⊓ preimage_2 t ⊥)) := by
    refine T.rel_meet_congr ?_
    rw [← hX.2.2 ϑ h, ← hK.2.2 ϑ h, inf_left_idem, inf_assoc, inf_left_comm _ X, inf_left_idem, inf_assoc]
  rw [ring_like_structure_on_relation.phi_map_matrix_commutes ϑ t hX.1, ← hX.rel_scaled_by_t h, ← hK.rel_scaled_by_t h, ← k, e]

end entropy_decomposition_determinant.eigenvalue_scaling_condition_p_adic_valuation_galois_2
