import Proofs.valuation_norm_properties
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

section Degree

variable {L Ω Y Y' : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] (hA : combined_axioms_bundle) (ht : transcendental_extension_setup L t)

include hA ht

theorem mass_zero : step_mean (fun _ : ring_hom_data L t => (0 : ℝ)) = 0 := (hA.mean L Ω t ht).integral_axioms_2.zero_2

theorem norm_bot_eq_zero (ν : ring_hom_data L t → Y → ℝ≥0) : volume_of_submodule ν (⊥ : Submodule Ω Y) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω Y))) := by rw [finrank_bot]; infer_instance
  simp [volume_of_submodule, atom_2, valuation_one_eq_zero_reduced_basis_valuation, mass_zero hA ht]

theorem bounded_submodule_sub {ν : ring_hom_data L t → Y → ℝ≥0} {U U' : Submodule Ω Y} (h : admissible_norm ν U) (h' : U' ≤ U) : admissible_norm ν U' :=
  (hA.degree L Ω t ht Y Y Y).sub ν U U' h h'

theorem bounded_norm_inequality_via_kernel {ν : ring_hom_data L t → Y → ℝ≥0} {ν' : ring_hom_data L t → Y' → ℝ≥0} (f : Y →ₗ[Ω] Y') {U : Submodule Ω Y}
    (h : admissible_norm ν U) (h' : admissible_norm ν' (U.map f)) (hf : ∀ b, ∀ v ∈ U, ν' b (f v) ≤ ν b v) :
    volume_of_submodule ν U ≤ volume_of_submodule ν (U ⊓ LinearMap.ker f) + volume_of_submodule ν' (U.map f) := by
  have := (hA.degree L Ω t ht Y Y' Y).map_le ν ν' f U (fun _ => 1) h h' (fun _ => one_pos)
    (by simp only [valuation_one_eq_zero_reduced_basis_valuation]; exact zero_satisfies_reduced_basis_valuation) (by simpa using hf)
  simp only [valuation_one_eq_zero_reduced_basis_valuation, mass_zero hA ht] at this
  linarith

theorem bounded_norm_injective_inequality {ν : ring_hom_data L t → Y → ℝ≥0} {ν' : ring_hom_data L t → Y' → ℝ≥0} (f : Y →ₗ[Ω] Y') {U : Submodule Ω Y}
    (h : admissible_norm ν U) (h' : admissible_norm ν' (U.map f)) (hf : ∀ b, ∀ v ∈ U, ν' b (f v) ≤ ν b v)
    (hi : ∀ v ∈ U, f v = 0 → v = 0) : volume_of_submodule ν U ≤ volume_of_submodule ν' (U.map f) := by
  have := bounded_norm_inequality_via_kernel hA ht f h h' hf
  rwa [(Submodule.eq_bot_iff (U ⊓ LinearMap.ker f)).mpr fun v frame_derivative_formula => hi v frame_derivative_formula.1 frame_derivative_formula.2, norm_bot_eq_zero hA ht, zero_add] at this

omit hA ht in
theorem has_nat_size.to_nat_primrec {l : ring_hom_data L t → ℝ≥0} (h : has_nat_size l) (b : ring_hom_data L t) : 0 < l b := by
  obtain ⟨c, h0, e⟩ := h.1 b
  rw [← e]
  exact zero_lt_iff.mpr (by simpa using h0)

omit hA ht in
theorem norm_le_iff_componentwise {J : Type} [Fintype J] {l : J → ring_hom_data L t → ℝ≥0} (h : ∀ j, has_nat_size (l j)) {b : ring_hom_data L t} {z : J → Ω}
    {r : ℝ≥0} : const_map_witt_vector_valuation_filtration_2 l b z ≤ r ↔ ∀ j, b.1 (z j) ≤ l j b * r := by
  simp only [const_map_witt_vector_valuation_filtration_2, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  exact forall_congr' fun j => by rw [div_le_iff₀ ((h j).to_nat_primrec b), mul_comm]

end Degree

section step_function_structure_matrix_step_filtration_foundations

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation)

theorem witt_vector_single_valuation (P : valuation_subring_data_reduced_basis_valuation Ω F) (n : ℤ) : divisor_data.degree_2 (Finsupp.single P n) = n := by simp [divisor_data.degree_2]

theorem degree_sum_singles (Z : Finset (valuation_subring_data_reduced_basis_valuation Ω F)) : divisor_data.degree_2 (∑ P ∈ Z, Finsupp.single P 1 : divisor_data Ω F) = Z.card := by
  induction Z using Finset.induction_on with
  | empty => simp [divisor_data.degree_2]
  | insert P Z h ih => rw [Finset.sum_insert h, divisor_data.add_is_additive, ih, witt_vector_single_valuation, Finset.card_insert_of_notMem h]; omega

theorem degree_nsmul (n : ℕ) (D : divisor_data Ω F) : (n • D).degree_2 = n * D.degree_2 := by
  rw [← divisor_data.divisor_smul_coeff, natCast_zsmul]

include hC

theorem valuation_mul_valuation_module_main_theorems {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : property_closed_under_division Ω (a * b) = property_closed_under_division Ω a + property_closed_under_division Ω b := by
  ext P
  rw [Finsupp.add_apply, valuation_agrees_with hC.valuation_finite_support_3 (mul_ne_zero ha hb), valuation_agrees_with hC.valuation_finite_support_3 ha,
    valuation_agrees_with hC.valuation_finite_support_3 hb, hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F P a b ha hb]

theorem valuation_finset_prod_valuation_module_main_theorems {ι : Type} (s : Finset ι) {a : ι → F} (ha : ∀ i ∈ s, a i ≠ 0) :
    property_closed_under_division Ω (∏ i ∈ s, a i) = ∑ i ∈ s, property_closed_under_division Ω (a i) := by
  induction s using Finset.induction_on with
  | empty => ext P; simp [valuation_agrees_with hC.valuation_finite_support_3, P.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio]
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, a j ≠ 0 := fun j hj => ha j (by simp [hj])
    rw [Finset.prod_insert hi, Finset.sum_insert hi, valuation_mul_valuation_module_main_theorems hC (ha i (by simp)) (Finset.prod_ne_zero_iff.mpr h'),
      ih h']

theorem valuation_divisibility_coeff {E : divisor_data Ω F} {a : F} (ha : a ∈ bounded_element_submodule Ω E) (P : valuation_subring_data_reduced_basis_valuation Ω F) : P.upper_tail_sup 0 (a * P.frame_K_of_other_place ^ E P) := by
  have h := P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ((hC.valuation_ring_membership Ω F E a).mp ha P) (m := E P) (b := P.frame_K_of_other_place ^ E P) (Or.inr (by
    rw [P.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio (P.valuation_uniformizer_is_nonzero hC.h_val_surjective), P.valuation_uniformizer_val hC.h_val_surjective, mul_one]))
  rwa [neg_add_cancel] at h

theorem valuation_mul_divisor_sum {E E' : divisor_data Ω F} {a a' : F} (ha : a ∈ bounded_element_submodule Ω E) (ha' : a' ∈ bounded_element_submodule Ω E') (P : valuation_subring_data_reduced_basis_valuation Ω F) :
    P.val (a * a' * P.frame_K_of_other_place ^ (E + E') P) = P.val (a * P.frame_K_of_other_place ^ E P) * P.val (a' * P.frame_K_of_other_place ^ E' P) := by
  rw [← P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (valuation_divisibility_coeff hC ha P) (valuation_divisibility_coeff hC ha' P), Finsupp.add_apply,
    zpow_add₀ (P.valuation_uniformizer_is_nonzero hC.h_val_surjective), mul_mul_mul_comm]

theorem is_data_bundle.card {L : Type} [Field L] [Algebra L Ω] {S : Finset F} {a : F} {Z : Finset (valuation_subring_data_reduced_basis_valuation Ω F)} (h : is_data_bundle L S a Z) :
    (Z.card : ℤ) = (monomial_weight Ω S).degree_2 := by
  rw [← degree_sum_singles, ← h.2.2, divisor_data.add_is_additive, hC.valuation_sep Ω F a h.1, zero_add]

end step_function_structure_matrix_step_filtration_foundations

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] {t : Ω} {x : K} {y : F} {B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ} [IsAlgClosed K]

theorem linear_constraints.scaled_finrank_bilinear_form (hB : bilinear_form_axioms L t x B) {D D' E E' : lattice_integral_closure K} (h : linear_constraints L Ω D D') (h' : linear_constraints L Ω E E') :
    scaled_finrank_bilinear_form Ω y B D E = scaled_finrank_bilinear_form Ω y B D' E' := by rw [integral_element_structure.scaled_finrank_bilinear_form, integral_element_structure.scaled_finrank_bilinear_form, h.both hB h']

theorem linear_constraints.threshold_count (hB : bilinear_form_axioms L t x B) {D D' : lattice_integral_closure K} (h : linear_constraints L Ω D D') : threshold_count t y B D = threshold_count t y B D' := by
  rw [integral_element_structure.threshold_count, integral_element_structure.threshold_count, linear_constraints.rfl.scaled_finrank_bilinear_form hB h]

omit [IsAlgClosed K] in
theorem bounded_to_subring.T_r_determine_point {N N' : lattice_integral_closure K} {ν : ring_hom_data L t → F → ℝ≥0} {U : Submodule Ω F} (h : bounded_to_subring (line_chart F N) ν U)
    (e : equivalent_characters L Ω N N') : bounded_to_subring (line_chart F N') ν U :=
  ⟨h.1, fun b V hV φ hφ hn => by
    have := h.2 b V hV φ hφ hn
    simp only [line_chart, Set.mem_setOf_eq] at this ⊢
    rwa [← e V hV.over]⟩

theorem nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2.T_r_determine_point (hB : bilinear_form_axioms L t x B) {N N' : lattice_integral_closure K} (h : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 L t y B N) (e : equivalent_characters L Ω N' N) : nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 L t y B N' :=
  ⟨h.1.congr e, h.2.trans_eq (linear_constraints.rfl.scaled_finrank_bilinear_form hB e.valuation_eventually_max).symm⟩

theorem Loc.nat_smul {E : lattice_integral_closure K → divisor_data Ω F} {l : lattice_integral_closure K → valuation_subring_data_reduced_basis_valuation Ω F → ring_hom_data L t → ℝ≥0} (h : Loc y B E l) {N A : lattice_integral_closure K}
    (hN : norm_decomposition L Ω F N) (hA : norm_decomposition L Ω F A) (j : ℕ) :
    E (N + (j : ℚ) • A) = E N + j • E A ∧ l (N + (j : ℚ) • A) = l N * l A ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h1, h2⟩ := h.add _ _ (N + ((j + 1 : ℕ) : ℚ) • A) (hN.add (hA.nat_smul j)) hA fun V _ => by
      congr 1; push_cast; module
    rw [h1, h2, ih.1, ih.2, succ_nsmul, pow_succ, add_assoc, mul_assoc]
    exact ⟨rfl, rfl⟩

end bounded_height_framework.scheme_height_bounds.integral_element_structure
