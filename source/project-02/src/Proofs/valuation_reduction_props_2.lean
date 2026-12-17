import Proofs.frame_weight_bounds
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def compatibility_condition_extension_data_boundedness (y : valuation_subring_data_reduced_basis_valuation k K) (a : K) (c : k) : Prop := y.upper_tail_sup 0 a ∧ y.val a = c

variable [alg_closed_char_zero_with_transcendental_ext k K] (cl : conjecture_bundle_reduced_basis_valuation) {y : valuation_subring_data_reduced_basis_valuation k K} {a a' : K} {c c' : k}
include cl

theorem mem_ring_iff_sum_decomposition {X : Frame k K} {w : ℕ} : a ∈ X.R w 0 ↔ ∀ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup (-(w * X.K y)) a := by
  rw [Frame.R, cl.valuation_ring_membership]
  simp

theorem compatibility_condition_extension_data_boundedness.const (c : k) : compatibility_condition_extension_data_boundedness y (algebraMap k K c) c :=
  ⟨y.zero_algebraMap cl.trivial_on_base c, y.val_algebraMap_eq_id cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx c⟩

theorem compatibility_condition_extension_data_boundedness.add (h : compatibility_condition_extension_data_boundedness y a c) (h' : compatibility_condition_extension_data_boundedness y a' c') : compatibility_condition_extension_data_boundedness y (a + a') (c + c') :=
  ⟨cl.multiplicative_to_additive_valuation k K y 0 _ _ h.1 h'.1, by rw [y.val_add_height_bound_valuation_framework cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx h.1 h'.1, h.2, h'.2]⟩

theorem compatibility_condition_extension_data_boundedness.mul (h : compatibility_condition_extension_data_boundedness y a c) (h' : compatibility_condition_extension_data_boundedness y a' c') : compatibility_condition_extension_data_boundedness y (a * a') (c * c') :=
  ⟨by simpa using y.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio h.1 h'.1,
    by rw [y.valuation_val_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx h.1 h'.1, h.2, h'.2]⟩

theorem compatibility_condition_extension_data_boundedness.smul (h : compatibility_condition_extension_data_boundedness y a c) (e : k) : compatibility_condition_extension_data_boundedness y (e • a) (e * c) := by
  rw [Algebra.smul_def]
  exact (compatibility_condition_extension_data_boundedness.const cl e).mul cl h

theorem compatibility_condition_extension_data_boundedness.neg_mem_2 (h : compatibility_condition_extension_data_boundedness y a c) : compatibility_condition_extension_data_boundedness y (-a) (-c) := by simpa using h.smul cl (-1)

theorem compatibility_condition_extension_data_boundedness.sub_2 (h : compatibility_condition_extension_data_boundedness y a c) (h' : compatibility_condition_extension_data_boundedness y a' c') : compatibility_condition_extension_data_boundedness y (a - a') (c - c') := by
  simpa [sub_eq_add_neg] using h.add cl (h'.neg_mem_2 cl)

theorem compatibility_condition_extension_data_boundedness.growth_bound_finset_sum {ι : Type} (s : Finset ι) {f : ι → K} {g : ι → k} (h : ∀ i ∈ s, compatibility_condition_extension_data_boundedness y (f i) (g i)) :
    compatibility_condition_extension_data_boundedness y (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using compatibility_condition_extension_data_boundedness.const cl (y := y) 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add cl (ih fun j hj => h j (by simp [hj]))

theorem compatibility_condition_extension_data_boundedness.finprod_2 {ι : Type} (s : Finset ι) {f : ι → K} {g : ι → k} (h : ∀ i ∈ s, compatibility_condition_extension_data_boundedness y (f i) (g i)) :
    compatibility_condition_extension_data_boundedness y (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using compatibility_condition_extension_data_boundedness.const cl (y := y) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul cl (ih fun j hj => h j (by simp [hj]))

theorem compatibility_condition_extension_data_boundedness.pow (h : compatibility_condition_extension_data_boundedness y a c) (n : ℕ) : compatibility_condition_extension_data_boundedness y (a ^ n) (c ^ n) := by
  simpa using compatibility_condition_extension_data_boundedness.finprod_2 cl (Finset.range n) fun _ _ => h

theorem compatibility_condition_extension_data_boundedness.is_reduction_of_one (h : y.upper_tail_sup 1 (a - algebraMap k K c)) : compatibility_condition_extension_data_boundedness y a c :=
  ⟨by simpa using cl.multiplicative_to_additive_valuation k K y 0 _ _ (y.val_mono_valuation_algebraic_properties_3 zero_le_one h) (y.zero_algebraMap cl.trivial_on_base c),
    y.val_one_eq cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx h⟩

theorem compatibility_condition_extension_data_boundedness.upper_tail_sup (h : compatibility_condition_extension_data_boundedness y a c) : y.upper_tail_sup 1 (a - algebraMap k K c) := h.2 ▸ cl.val_residue_approx k K y a h.1

theorem compatibility_condition_extension_data_boundedness.one_inv_x (h : compatibility_condition_extension_data_boundedness y a c) (hc : c ≠ 0) : compatibility_condition_extension_data_boundedness y a⁻¹ c⁻¹ := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hc (h.2.symm.trans (by simpa using (compatibility_condition_extension_data_boundedness.const cl (y := y) 0).2))
  have h0 : y.upper_tail_sup 0 a⁻¹ := by
    rw [y.iff_le_valuation (inv_ne_zero ha), y.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio ha]
    by_contra h1
    exact hc (h.2.symm.trans (compatibility_condition_extension_data_boundedness.is_reduction_of_one cl (by simpa using (y.iff_le_valuation ha).mpr (by omega))).2)
  have h1 := (h.mul cl ⟨h0, rfl⟩).2
  rw [mul_inv_cancel₀ ha, show y.val (1 : K) = 1 by simpa using (compatibility_condition_extension_data_boundedness.const cl (y := y) 1).2] at h1
  exact ⟨h0, eq_inv_of_mul_eq_one_right h1.symm⟩

theorem compatibility_condition_extension_data_boundedness.sup_det_log_bound (h : ¬y.upper_tail_sup 0 a) : compatibility_condition_extension_data_boundedness y a⁻¹ 0 := by
  have ha : a ≠ 0 := fun e => h (.inl e)
  rw [y.iff_le_valuation ha] at h
  exact compatibility_condition_extension_data_boundedness.is_reduction_of_one cl (by simpa using (y.iff_le_valuation (inv_ne_zero ha)).mpr (by rw [y.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio ha]; omega))

theorem val_power_mul {n : ℤ} (h : y.upper_tail_sup n a) (m : ℕ) : y.upper_tail_sup (m * n) (a ^ m) := by
  induction m with
  | zero => simpa using y.zero_algebraMap cl.trivial_on_base 1
  | succ m ih => simpa [pow_succ, add_mul] using y.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio ih h

theorem compatibility_condition_extension_data_boundedness.minimal_poly_product {X : Frame k K} (h : compatibility_condition_extension_data_boundedness y X.x c) {s : ℕ} (b : Fin s → k) : compatibility_condition_extension_data_boundedness y (minimal_poly_product X b) (∏ i, (c - b i)) :=
  compatibility_condition_extension_data_boundedness.finprod_2 cl _ fun i _ => h.sub_2 cl (.const cl (b i))

theorem val_neg_degree_bound (X : Frame k K) (h : y.upper_tail_sup 0 a) : y.upper_tail_sup (-X.K y) (X.D a) := by
  have hz := y.valuation_uniformizer_val cl.h_val_surjective
  obtain ⟨h1, h2⟩ := X.frame_derivative_and_K_identity cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value cl.frame_k_formula y hz
  have h3 := (cl.h_derivation_coeff_formula k K y y.frame_K_of_other_place (((X.D y.frame_K_of_other_place)⁻¹ • X.D).restrictScalars ℤ) 0 hz (by simp)).1.mpr
    (by simp [h1]) a ((cl.valuation_ring_char k K y a).mpr h)
  have h4 := y.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio ((y.iff_le_valuation h1).mpr le_rfl) ((cl.valuation_ring_char k K y _).mp h3)
  simpa [h1, h2] using h4

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
