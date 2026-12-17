import Proofs.wronskian_frame_filtration
import Proofs.derivation_lattice_reduction
import Proofs.valuation_subspace_map
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.schneider_transcendence_height

open reduced_basis_valuation lattice_reduction_core
open scoped Classical NNReal

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {X : Frame k F}

theorem indicator_eq_ite_frame_wronskian_filtration (T : Finset (valuation_subring_data_reduced_basis_valuation k F)) (y : valuation_subring_data_reduced_basis_valuation k F) : adjoin_element_of_sequence T y = if y ∈ T then 1 else 0 :=
  evaluation_of_finite_sum_of_singles T 1 y

theorem witt_vector_single_valuation (y : valuation_subring_data_reduced_basis_valuation k F) (n : ℤ) : divisor_data.degree_2 (Finsupp.single y n) = n := Finsupp.sum_single_index rfl

theorem weight_bounded_set_insert {T : Finset (valuation_subring_data_reduced_basis_valuation k F)} {y : valuation_subring_data_reduced_basis_valuation k F} (h : y ∉ T) :
    adjoin_element_of_sequence (insert y T) = Finsupp.single y 1 + adjoin_element_of_sequence T := Finset.sum_insert h

variable [alg_closed_char_zero_with_transcendental_ext k F]

theorem indicator_total_degree (T : Finset (valuation_subring_data_reduced_basis_valuation k F)) : (adjoin_element_of_sequence T).degree_2 = T.card := by
  induction T using Finset.induction_on with
  | empty => simp [adjoin_element_of_sequence, divisor_data.degree_2]
  | insert y T h ih =>
    rw [weight_bounded_set_insert h, divisor_data.add_is_additive, ih, witt_vector_single_valuation, Finset.card_insert_of_notMem h]; push_cast; ring

theorem degree_monotone_subspace {E E' : divisor_data k F} (h : E ≤ E') : E.degree_2 ≤ E'.degree_2 := by
  have : 0 ≤ (E' - E).degree_2 := Finset.sum_nonneg fun y _ => by simpa using h y
  rw [divisor_data.degree_sub] at this
  omega

theorem membership_R_n_zero_char (cl : conjecture_bundle_reduced_basis_valuation) {n : ℤ} {q : F} : q ∈ X.R n 0 ↔ ∀ y : valuation_subring_data_reduced_basis_valuation k F, y.upper_tail_sup (-(n * X.K y)) q := by
  simp [frame_R_characterization cl]

theorem mem_ball_iff_series_lt (cl : conjecture_bundle_reduced_basis_valuation) {n : ℤ} {q : F} {T : Finset (valuation_subring_data_reduced_basis_valuation k F)} :
    q ∈ X.R n (-adjoin_element_of_sequence T) ↔ q ∈ X.R n 0 ∧ ∀ y ∈ T, divisibility_at_point X n y q := by
  rw [frame_R_characterization cl, membership_R_n_zero_char cl]
  simp only [Finsupp.neg_apply, neg_neg, indicator_eq_ite_frame_wronskian_filtration]
  refine ⟨fun h => ⟨fun y => y.val_mono_valuation_algebraic_properties_3 ?_ (h y), fun y hy => by simpa [hy, divisibility_at_point] using h y⟩, fun h y => ?_⟩
  · split_ifs <;> omega
  · split_ifs with hy
    · exact h.2 y hy
    · simpa using h.1 y

theorem cube_element_in_R_three (cl : conjecture_bundle_reduced_basis_valuation) {S : Set (valuation_subring_data_reduced_basis_valuation k F)} {q : F} (h : q ∈ pullback_uniqueness X S) : q ∈ X.R 3 0 := by
  obtain ⟨-, T, -, hT⟩ := h
  exact ((mem_ball_iff_series_lt cl).1 (hT ▸ Submodule.mem_span_singleton_self q)).1

theorem nonvanishing_implies_nonzero_and_value (cl : conjecture_bundle_reduced_basis_valuation) {n : ℤ} {q : F} {y : valuation_subring_data_reduced_basis_valuation k F} (hq : q ∈ X.R n 0) (h : ¬divisibility_at_point X n y q) :
    q ≠ 0 ∧ y.to_fin_conversion q = -(n * X.K y) := by
  have h0 : q ≠ 0 := fun e => h (Or.inl e)
  have h1 := (y.iff_le_valuation h0).1 ((membership_R_n_zero_char cl).1 hq y)
  rw [divisibility_at_point, y.iff_le_valuation h0] at h
  exact ⟨h0, by omega⟩

theorem divide_valuation_by_unit (cl : conjecture_bundle_reduced_basis_valuation) {n : ℤ} {q q' : F} {y : valuation_subring_data_reduced_basis_valuation k F} (hq : q ∈ X.R n 0) (hq' : q' ∈ X.R n 0)
    (h : ¬divisibility_at_point X n y q') : y.upper_tail_sup 0 (q / q') := by
  obtain ⟨h0, h1⟩ := nonvanishing_implies_nonzero_and_value cl hq' h
  rcases (membership_R_n_zero_char cl).1 hq y with rfl | h2
  · exact Or.inl (zero_div _)
  by_cases h3 : q = 0
  · exact Or.inl (by rw [h3, zero_div])
  · exact Or.inr (by rw [y.valuation_div_subtracts cl.valuation_log_index_multiplicative_height_valuation_decompositio h3 h0]; omega)

theorem relation_scalar_invariance (cl : conjecture_bundle_reduced_basis_valuation) {n : ℤ} {q : F} {y : valuation_subring_data_reduced_basis_valuation k F} {c : k} (hc : c ≠ 0) :
    divisibility_at_point X n y (c • q) ↔ divisibility_at_point X n y q :=
  ⟨fun h => by simpa [hc, divisibility_at_point] using valuation_smul_right cl c⁻¹ h, valuation_smul_right cl c⟩

theorem smul_fst_commutes (cl : conjecture_bundle_reduced_basis_valuation) {y : valuation_subring_data_reduced_basis_valuation k F} (c : k) {f : F} (hf : y.upper_tail_sup 0 f) : y.val (c • f) = c * y.val f := by
  rw [Algebra.smul_def, y.valuation_val_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx (y.zero_algebraMap cl.trivial_on_base c) hf,
    y.val_algebraMap_eq_id cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx]

theorem val_zero_iff_degree_one (cl : conjecture_bundle_reduced_basis_valuation) {y : valuation_subring_data_reduced_basis_valuation k F} {f : F} (hf : y.upper_tail_sup 0 f) : y.val f = 0 ↔ y.upper_tail_sup 1 f :=
  ⟨fun h => by simpa [h] using y.val_residue_exists cl.val_residue_approx hf,
    fun h => y.val_one_eq cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx (by simpa using h)⟩

theorem relation_iff_vanishing (H : master_structure) {n : ℤ} {q : F} (hq : q ∈ X.R n 0) (y : valuation_subring_data_reduced_basis_valuation k F) :
    divisibility_at_point X n y q ↔ dual_coefficient_map X n y.frame_K_of_other_place y 0 q = 0 := by
  have hz := y.valuation_uniformizer_val H.def_X.h_val_surjective
  have h0 := (valuation_coefficient_vanishing_iff X H.trace.has_valuation_axioms_2 hz n 0 q).1 (by simpa using (membership_R_n_zero_char H.def_X).1 hq y)
  rw [divisibility_at_point, valuation_coefficient_vanishing_iff X H.trace.has_valuation_axioms_2 hz]
  refine ⟨fun h => h 0 one_pos, fun h l hl => ?_⟩
  rcases (Int.lt_add_one_iff.1 (by simpa using hl) : l ≤ 0).lt_or_eq with h1 | rfl
  exacts [h0 l h1, h]

theorem root_set_of_polynomial (cl : conjecture_bundle_reduced_basis_valuation) {n : ℤ} {q : F} (hq : q ∈ X.R n 0) (h0 : q ≠ 0) : ∃ E : divisor_data k F,
    E = property_closed_under_division k q + n • X.K ∧ 0 ≤ E ∧ E.degree_2 = n * (2 * genus_2 k F - 2) ∧ (∀ y, E y = y.to_fin_conversion q + n * X.K y) ∧
      ∀ y, y ∈ E.support ↔ divisibility_at_point X n y q := by
  have h1 : ∀ y, (property_closed_under_division k q + n • X.K) y = y.to_fin_conversion q + n * X.K y := fun y => by simp [valuation_agrees_with cl.valuation_finite_support_3 h0]
  have h2 := fun y : valuation_subring_data_reduced_basis_valuation k F => (y.iff_le_valuation h0).1 ((membership_R_n_zero_char cl).1 hq y)
  refine ⟨_, rfl, fun y => ?_, ?_, h1, fun y => ?_⟩
  · have := h2 y
    rw [h1, Finsupp.zero_apply]; omega
  · rw [divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, cl.valuation_sep k F q h0, cl.rank_formula_3 k F X, zero_add]
  · have := h2 y
    rw [Finsupp.mem_support_iff, h1, divisibility_at_point, y.iff_le_valuation h0]; omega

theorem support_card_le_pow_height {E : divisor_data k F} (h : 0 ≤ E) : (E.support.card : ℤ) ≤ E.degree_2 := by
  rw [← indicator_total_degree]
  refine degree_monotone_subspace fun y => ?_
  have := h y
  rw [indicator_eq_ite_frame_wronskian_filtration]
  split_ifs with hy
  · have := Finsupp.mem_support_iff.1 hy
    simp only [Finsupp.zero_apply] at *; omega
  · exact this

theorem finite_generation_of_R (cl : conjecture_bundle_reduced_basis_valuation) (n : ℤ) (E : divisor_data k F) : ∃ (r : ℕ) (e : Fin r → F), is_basis_of k e (X.R n E) :=
  haveI : FiniteDimensional k (X.R n E) := cl.h_finite_dim_7 k F _
  ⟨_, _, basis_linear_independent_and_spans _⟩

end

theorem has_orthogonal_basis.map_ne_zero_2 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : has_orthogonal_basis b ν W) {v : V} (frame_derivative_formula : v ∈ W) (h0 : v ≠ 0) : ν v ≠ 0 := by
  obtain ⟨r, e, rfl, h_witness_3⟩ := h
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 frame_derivative_formula
  rw [h_witness_3 a]
  intro h
  refine h0 (Finset.sum_eq_zero fun i _ => ?_)
  have : b (a i) ≤ 0 := h ▸ Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [(map_eq_zero b).1 (nonpos_iff_eq_zero.1 this), zero_smul]

theorem nonnegativity_of_R_n_zero (H : master_structure) {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]
    {t : Ω} (ht : transcendental_extension_setup L t) (hg : 2 ≤ genus_2 Ω F) (C : derivation_interpolation_data L F t) {n : ℤ} (hn : 2 ≤ n) :
    0 ≤ volume_of_submodule (C.ν n) (C.X.R n 0) := by
  obtain ⟨h1, h2, -⟩ := H.positivity L Ω F t ht hg C
  rw [(H.delta_lacunary_formula L Ω F t ht hg C).2.2 n hn]
  have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : 0 ≤ C.la := by unfold derivation_interpolation_data.scaled_la_minus_delta at h1; linarith
  have h5 : (0 : ℝ) ≤ n * (n - 1) / 2 := by nlinarith
  positivity

end bounded_height_framework.definable_field_height_frame.schneider_transcendence_height
