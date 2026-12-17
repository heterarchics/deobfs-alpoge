import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Helpers

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

private theorem valuation_zero_implies_one_at_pole (hC : conjecture_bundle_reduced_basis_valuation) (y : valuation_subring_data_reduced_basis_valuation Ω F) {c q : Ω} (hc : c ≠ 0)
    {x : F} (h : ¬y.upper_tail_sup 0 (algebraMap Ω F c / (x - algebraMap Ω F q))) :
    y.upper_tail_sup 1 (x - algebraMap Ω F q) := by
  by_cases hd : x - algebraMap Ω F q = 0
  · exact Or.inl hd
  have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  have kernel_nonzero : algebraMap Ω F c / (x - algebraMap Ω F q) ≠ 0 := div_ne_zero hc' hd
  rw [y.iff_le_valuation kernel_nonzero, y.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio hc' hd, hC.trivial_on_base Ω F y c hc] at h
  exact Or.inr (by omega)

private theorem valuation_nonzero_at_pole (hC : conjecture_bundle_reduced_basis_valuation) (y : valuation_subring_data_reduced_basis_valuation Ω F) (c q : Ω) {x : F}
    (hx : ¬y.upper_tail_sup 0 x) : y.upper_tail_sup 1 (algebraMap Ω F c / (x - algebraMap Ω F q)) := by
  have hd : ¬y.upper_tail_sup 0 (x - algebraMap Ω F q) := fun h => hx (by
    have h2 := hC.multiplicative_to_additive_valuation Ω F y 0 _ _ h (y.zero_algebraMap hC.trivial_on_base q)
    rwa [sub_add_cancel] at h2)
  have moller_character_formula : x - algebraMap Ω F q ≠ 0 := fun h0 => hd (Or.inl h0)
  rw [y.iff_le_valuation moller_character_formula] at hd
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  refine Or.inr ?_
  rw [y.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio hc' moller_character_formula, hC.trivial_on_base Ω F y c hc]
  omega

private theorem valuation_transform_value (hC : conjecture_bundle_reduced_basis_valuation) (y : valuation_subring_data_reduced_basis_valuation Ω F) (c q : Ω) {x : F}
    (hx : y.upper_tail_sup 0 x) (hq : y.val x ≠ q) :
    y.upper_tail_sup 0 (algebraMap Ω F c / (x - algebraMap Ω F q)) ∧
      y.val (algebraMap Ω F c / (x - algebraMap Ω F q)) = c / (y.val x - q) := by
  have h_valuation_bound_12 : y.upper_tail_sup 0 (x - algebraMap Ω F q) :=
    y.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hx (y.zero_algebraMap hC.trivial_on_base q)
  have h_mv_poly_ring_hom : y.val (x - algebraMap Ω F q) = y.val x - q := by
    apply y.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
    have h2 : x - algebraMap Ω F q - algebraMap Ω F (y.val x - q) = x - algebraMap Ω F (y.val x) := by
      rw [map_sub]; ring
    rw [h2]
    exact y.val_residue_exists hC.val_residue_approx hx
  have kernel_nonzero : y.val x - q ≠ 0 := sub_ne_zero.mpr hq
  have h_z_nonzero : ∀ d : F, y.upper_tail_sup 1 d → y.val d = 0 := fun d hd =>
    y.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (by rwa [map_zero, sub_zero])
  have moller_character_formula : x - algebraMap Ω F q ≠ 0 := by
    intro h0
    apply kernel_nonzero
    rw [← h_mv_poly_ring_hom, h0]
    exact h_z_nonzero 0 (Or.inl rfl)
  have add_order_eq_n : y.to_fin_conversion (x - algebraMap Ω F q) = 0 := by
    have h0 : 0 ≤ y.to_fin_conversion (x - algebraMap Ω F q) := (y.iff_le_valuation moller_character_formula).mp h_valuation_bound_12
    by_contra hne'
    have h1 : y.upper_tail_sup 1 (x - algebraMap Ω F q) := Or.inr (by omega)
    exact kernel_nonzero (h_mv_poly_ring_hom ▸ h_z_nonzero _ h1)
  have independent_on_Z : y.upper_tail_sup 0 (algebraMap Ω F c / (x - algebraMap Ω F q)) := by
    by_cases hc : c = 0
    · exact Or.inl (by simp [hc])
    have hc' : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
    exact Or.inr (by rw [y.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio hc' moller_character_formula, hC.trivial_on_base Ω F y c hc, add_order_eq_n]; norm_num)
  refine ⟨independent_on_Z, ?_⟩
  have hmul : algebraMap Ω F c / (x - algebraMap Ω F q) * (x - algebraMap Ω F q) = algebraMap Ω F c :=
    div_mul_cancel₀ _ moller_character_formula
  have h3 := y.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx independent_on_Z h_valuation_bound_12
  rw [hmul, y.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx, h_mv_poly_ring_hom] at h3
  rw [eq_div_iff kernel_nonzero]
  exact h3.symm

private theorem valuation_additive_on_sum_valuation_residue_field_approximation (hC : conjecture_bundle_reduced_basis_valuation) (y : valuation_subring_data_reduced_basis_valuation Ω F) {ι : Type} (s : Finset ι)
    (f : ι → F) (h : ∀ i ∈ s, y.upper_tail_sup 0 (f i)) : y.val (∑ i ∈ s, f i) = ∑ i ∈ s, y.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using y.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      y.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (h j (Finset.mem_insert_self j s))
        (y.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end Helpers

private theorem injective_map_on_off_diagonal {Ω : Type} [Field Ω] {b : Valuation Ω ℝ≥0} {B : Finset Ω}
    {p : Ω × Ω → Ω} (hp : separating_polynomial_condition b B p) {π π' : Ω × Ω} (hπ : π ∈ B.offDiag)
    (hπ' : π' ∈ B.offDiag) (kernel_nonzero : π ≠ π') : p π ≠ p π' := by
  intro h
  have h1 := hp.tail_span π hπ π' hπ' kernel_nonzero
  rw [h, sub_self, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff, sub_eq_zero] at h1
  exact (Finset.mem_offDiag.mp hπ).2.2 h1.symm

theorem off_diagonal_valuation_membership : off_diagonal_valuation_membership_hypotheses := by
  intro hC L Ω F _ _ _ _ _ b hb _ x B p y hp hx
  have hc : ∀ π ∈ B.offDiag, π.2 - π.1 ≠ 0 := fun π hπ =>
    sub_ne_zero.mpr (Finset.mem_offDiag.mp hπ).2.2.symm
  have complex_sign_to_zmod2 := fun {d : F} {c : Ω} (h : y.upper_tail_sup 1 (d - algebraMap Ω F c)) =>
    y.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx h
  refine ⟨fun hS π hπ => ?_, fun hB => ?_⟩
  · by_contra degree_bound_eq_2
    have h_val_eq_5 : y.val x = p π := complex_sign_to_zmod2 (valuation_zero_implies_one_at_pole hC y (hc π hπ) degree_bound_eq_2)
    have h_prod_bound : ∀ π' ∈ B.offDiag.erase π, y.upper_tail_sup 0 (cross_ratio_term x p π') := by
      intro π' hπ'
      obtain ⟨kernel_nonzero, h_mem_erase_3⟩ := Finset.mem_erase.mp hπ'
      by_contra h'
      have h_val_eq_p : y.val x = p π' := complex_sign_to_zmod2 (valuation_zero_implies_one_at_pole hC y (hc π' h_mem_erase_3) h')
      exact injective_map_on_off_diagonal hp h_mem_erase_3 hπ kernel_nonzero (h_val_eq_p.symm.trans h_val_eq_5)
    apply degree_bound_eq_2
    have hsplit : cross_ratio_term x p π = (∑ π ∈ B.offDiag, cross_ratio_term x p π) - ∑ π' ∈ B.offDiag.erase π, cross_ratio_term x p π' := by
      rw [← Finset.add_sum_erase B.offDiag (cross_ratio_term x p) hπ]
      ring
    rw [hsplit]
    exact y.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hS (y.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation _ 0 _ h_prod_bound)
  · by_cases hx0 : y.upper_tail_sup 0 x
    · have ha := hB hx0
      have hreg : ∀ π ∈ B.offDiag, y.upper_tail_sup 0 (cross_ratio_term x p π) ∧
          y.val (cross_ratio_term x p π) = (π.2 - π.1) / (y.val x - p π) := by
        intro π hπ
        refine valuation_transform_value hC y _ _ hx0 fun h => ?_
        have h1 := hp.off π hπ _ ha
        rw [← h, sub_self, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h1
        exact hc π hπ h1
      refine ⟨y.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation _ 0 _ fun π hπ => (hreg π hπ).1, ?_⟩
      rw [valuation_additive_on_sum_valuation_residue_field_approximation hC y _ _ fun π hπ => (hreg π hπ).1]
      refine Valuation.map_sum_le b fun π hπ => ?_
      rw [(hreg π hπ).2, map_div₀]
      have h1 : b (π.2 - π.1) ≤ b (y.val x - p π) := by
        rw [Valuation.map_sub_swap b (y.val x)]
        exact hp.off π hπ _ ha
      exact div_le_one_of_le₀ h1 zero_le
    · have h1 : y.upper_tail_sup 1 (∑ π ∈ B.offDiag, cross_ratio_term x p π) :=
        y.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation _ 1 _ fun π _ => valuation_nonzero_at_pole hC y _ _ hx0
      refine ⟨y.val_mono_valuation_algebraic_properties_3 (by norm_num) h1, ?_⟩
      have h2 : y.val (∑ π ∈ B.offDiag, cross_ratio_term x p π) = 0 := complex_sign_to_zmod2 (by rwa [map_zero, sub_zero])
      rw [h2, map_zero]
      exact zero_le

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
