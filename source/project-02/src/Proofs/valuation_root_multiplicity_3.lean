import Proofs.valuation_finitary_sum_properties
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

section good_hypothesis

variable {k E : Type} [Field k] [Field E] [Algebra k E] [alg_closed_char_zero_with_transcendental_ext k E]

private theorem unique_max_neg_degree_one {α : Type} (D : α →₀ ℤ)
    (h : (D.sum fun _ n => max 0 (-n)) = 1) :
    ∃ P, max 0 (-D P) = 1 ∧ ∀ Q, Q ≠ P → max 0 (-D Q) = 0 := by
  unfold Finsupp.sum at h
  have hnn : ∀ x, 0 ≤ max 0 (-D x) := fun x => le_max_left _ _
  obtain ⟨P, hP, hP0⟩ : ∃ P ∈ D.support, max 0 (-D P) ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero hc] at h
    exact zero_ne_one h
  have hle : max 0 (-D P) ≤ 1 := h ▸ Finset.single_le_sum (fun x _ => hnn x) hP
  refine ⟨P, le_antisymm hle (by have := hnn P; omega), fun Q hQ => ?_⟩
  by_cases hQs : Q ∈ D.support
  · have hsub : ({Q, P} : Finset α) ⊆ D.support := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hnn x)
    rw [Finset.sum_pair hQ, h] at h2
    have := hnn Q
    have := hnn P
    omega
  · rw [Finsupp.notMem_support_iff.1 hQs]
    simp

private theorem unique_minimal_polynomial_of_inverse_generator (hC : conjecture_bundle_reduced_basis_valuation) {t : E} (ht : ∀ c : k, t⁻¹ ≠ algebraMap k E c)
    (hgen : k⟮t⁻¹⟯ = ⊤) : ∃ P : valuation_subring_data_reduced_basis_valuation k E, P.to_fin_conversion t = 1 ∧ ∀ Q : valuation_subring_data_reduced_basis_valuation k E, 0 < Q.to_fin_conversion t → Q = P := by
  have height_of_finite_family_nonneg : t ≠ 0 := by
    intro h
    apply ht 0
    simp [h]
  obtain ⟨_, total_coeff_degree⟩ := hC.derivation_negativity_degree k E t⁻¹ ht
  rw [hgen, IntermediateField.finrank_top, Nat.cast_one] at total_coeff_degree
  obtain ⟨P, hP, hQ⟩ := unique_max_neg_degree_one _ total_coeff_degree
  have complex_sign_to_zmod2 : ∀ Q : valuation_subring_data_reduced_basis_valuation k E, reduced_basis_valuation.property_closed_under_division k t⁻¹ Q = -Q.to_fin_conversion t := fun Q => by
    rw [bounded_height_framework.reduced_basis_valuation.valuation_agrees_with hC.valuation_finite_support_3 (inv_ne_zero height_of_finite_family_nonneg), Q.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio height_of_finite_family_nonneg]
  refine ⟨P, ?_, fun Q h_log_height_nonneg_2 => ?_⟩
  · rw [complex_sign_to_zmod2, neg_neg] at hP
    omega
  · by_contra kernel_nonzero
    have := hQ Q kernel_nonzero
    rw [complex_sign_to_zmod2, neg_neg] at this
    omega

private theorem valuation_positive_iff_in_ring_not_inverse (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k E) {y : E} (hy : y ≠ 0) :
    0 < P.to_fin_conversion y ↔ y ∈ P.R ∧ y⁻¹ ∉ P.R := by
  rw [hC.valuation_ring_char k E P, hC.valuation_ring_char k E P, P.iff_le_valuation hy, P.iff_le_valuation (inv_ne_zero hy),
    P.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hy]
  omega

omit [alg_closed_char_zero_with_transcendental_ext k E] in
private theorem valuation_ring_closed_under_polynomial_eval (P : valuation_subring_data_reduced_basis_valuation k E) {g : E} (hg : g ∈ P.R) (r : k[X]) :
    aeval g r ∈ P.R := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact mul_mem (P.h_algebra_map_mem_3 a) (pow_mem hg n)

private theorem valuation_of_eval_equals_root_multiplicity (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k E) {g : E} {c : k}
    (hg : P.to_fin_conversion (g - algebraMap k E c) = 1) {r : k[X]} (hr : aeval g r ≠ 0) :
    P.to_fin_conversion (aeval g r) = r.rootMultiplicity c := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  obtain ⟨s, hs, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr0 c
  have h_cont_at : g - algebraMap k E c ≠ 0 := by
    intro h
    rw [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at hg
    exact zero_ne_one hg
  have homogeneous_form_eval_diophantine_approximation_main_2 : s.eval c ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
  obtain ⟨u, hu⟩ := X_sub_C_dvd_sub_C_eval (p := s) (a := c)
  have h_g_le_n_2 : g ∈ P.R := by
    have h1 : g - algebraMap k E c ∈ P.R := (hC.valuation_ring_char k E P _).2 (Or.inr (by rw [hg]; norm_num))
    simpa using add_mem h1 (P.h_algebra_map_mem_3 c)
  have hsplit : aeval g s = algebraMap k E (s.eval c) + (g - algebraMap k E c) * aeval g u := by
    have := congrArg (aeval g) hu
    simp only [map_sub, aeval_C, map_mul, aeval_X] at this
    rw [← this]
    ring
  have h_aeval_zero_9 : aeval g r = (g - algebraMap k E c) ^ r.rootMultiplicity c * aeval g s := by
    conv_lhs => rw [hs]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  have hs0 : aeval g s ≠ 0 := by
    intro h
    apply hr
    rw [h_aeval_zero_9, h, mul_zero]
  have submodule_morphism_zero : P.to_fin_conversion (aeval g s) = 0 := by
    have hy : P.upper_tail_sup 1 ((g - algebraMap k E c) * aeval g u) := by
      have := P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (Or.inr hg.ge : P.upper_tail_sup 1 (g - algebraMap k E c))
        ((hC.valuation_ring_char k E P _).1 (valuation_ring_closed_under_polynomial_eval P h_g_le_n_2 u))
      simpa using this
    have h0 : P.upper_tail_sup 0 (aeval g s) := by
      rw [hsplit]
      exact hC.multiplicative_to_additive_valuation k E P 0 _ _ (P.zero_algebraMap hC.trivial_on_base _) (P.val_mono_valuation_algebraic_properties_3 (by norm_num) hy)
    rw [P.iff_le_valuation hs0] at h0
    by_contra kernel_nonzero
    have h1 : P.upper_tail_sup 1 (aeval g s) := (P.iff_le_valuation hs0).2 (by omega)
    have h2 := P.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation h1 hy
    rw [hsplit, add_sub_cancel_right] at h2
    exact homogeneous_form_eval_diophantine_approximation_main_2 (P.valuation_algebra_map_one_iff_zero hC.trivial_on_base h2)
  rw [h_aeval_zero_9, hC.valuation_log_index_multiplicative_height_valuation_decompositio k E P _ _ (pow_ne_zero _ h_cont_at) hs0, P.valuation_nat_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio h_cont_at, hg, submodule_morphism_zero]
  ring

private theorem valuation_positive_iff_vanishing_and_value (hC : conjecture_bundle_reduced_basis_valuation) {f : E} (c : k) (x : valuation_subring_data_reduced_basis_valuation k E)
    (hfc : f - algebraMap k E c ≠ 0) :
    (x.upper_tail_sup 0 f ∧ x.val f = c) ↔ 0 < x.to_fin_conversion (f - algebraMap k E c) := by
  constructor
  · rintro ⟨h0, rfl⟩
    have := x.val_residue_exists hC.val_residue_approx h0
    rw [x.iff_le_valuation hfc] at this
    omega
  · intro h
    have h1 : x.upper_tail_sup 1 (f - algebraMap k E c) := Or.inr (by omega)
    refine ⟨?_, x.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx h1⟩
    have := hC.multiplicative_to_additive_valuation k E x 0 _ _ (x.val_mono_valuation_algebraic_properties_3 (by norm_num) h1) (x.zero_algebraMap hC.trivial_on_base c)
    simpa using this

omit [alg_closed_char_zero_with_transcendental_ext k E] in
private theorem adjoin_simple_gen_is_top_valuation_residue_field_approximation (f : E) : k⟮AdjoinSimple.gen k f⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h := IntermediateField.adjoin_map k {AdjoinSimple.gen k f} (k⟮f⟯).val
  have frame_derivative_formula : (k⟮f⟯).val (AdjoinSimple.gen k f) = f := AdjoinSimple.coe_gen k f
  rw [Set.image_singleton, frame_derivative_formula] at h
  have hx : (x : E) ∈ IntermediateField.map (k⟮f⟯).val k⟮AdjoinSimple.gen k f⟯ := by
    rw [h]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  rwa [show y = x from Subtype.ext hyx] at hy

end good_hypothesis

theorem root_multiplicity_formula_implication_result : root_multiplicity_formula_implication := by
  intro hC k F _ _ _ _ f a p q hf ha hq hpq
  have pred_trace : Transcendental k f := not_in_base_field_implies_transcendental hf
  have hbot : k⟮f⟯ ≠ ⊥ := by
    intro h
    rw [adjoin_simple_eq_bot_iff, IntermediateField.mem_bot] at h
    obtain ⟨c, hc⟩ := h
    exact hf c hc.symm
  obtain ⟨hKc, hfin⟩ := hC.intermediate_field k F k⟮f⟯ hbot
  have := hKc
  have := hfin
  set g := AdjoinSimple.gen k f with def_g_def
  have hgf : algebraMap k⟮f⟯ F g = f := AdjoinSimple.algebraMap_gen k f
  have is_unit_preserved_under_ring_map : ∀ r : k[X], algebraMap k⟮f⟯ F (aeval g r) = aeval f r := fun r => by
    rw [← aeval_algebraMap_apply, hgf]
  have h_aeval_zero_9 : ∀ r : k[X], r ≠ 0 → aeval g r ≠ 0 := fun r hr h =>
    pred_trace ⟨r, hr, by rw [← is_unit_preserved_under_ring_map, h, map_zero]⟩
  set N := Algebra.norm k⟮f⟯ a with h_n_def
  have valuation_bound_submodule_2 : N ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hK : N * aeval g q = aeval g p := by
    apply (algebraMap k⟮f⟯ F).injective
    rw [map_mul, is_unit_preserved_under_ring_map, is_unit_preserved_under_ring_map]
    exact hpq
  have hp : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hK
    exact mul_ne_zero valuation_bound_submodule_2 (h_aeval_zero_9 q hq) hK
  refine ⟨hp, fun c => ?_⟩
  set t : k⟮f⟯ := g - algebraMap k k⟮f⟯ c with h_t_def_2
  have htF : algebraMap k⟮f⟯ F t = f - algebraMap k F c := by
    rw [h_t_def_2, map_sub, hgf, ← IsScalarTower.algebraMap_apply]
  have height_of_finite_family_nonneg : t ≠ 0 := by
    intro h
    apply hf c
    have := congrArg (algebraMap k⟮f⟯ F) h
    rw [htF, map_zero] at this
    exact sub_eq_zero.1 this
  have h_smooth_scale_invariant : ∀ e : k, t⁻¹ ≠ algebraMap k k⟮f⟯ e := by
    intro e he
    apply hf (e⁻¹ + c)
    have h1 : t = algebraMap k k⟮f⟯ e⁻¹ := by rw [map_inv₀, ← he, inv_inv]
    have := congrArg (algebraMap k⟮f⟯ F) h1
    rw [htF, ← IsScalarTower.algebraMap_apply] at this
    rw [map_add, ← this]
    ring
  have hgen : k⟮t⁻¹⟯ = ⊤ := by
    rw [eq_top_iff, ← adjoin_simple_gen_is_top_valuation_residue_field_approximation f, adjoin_simple_le_iff]
    have hg' : AdjoinSimple.gen k f = (t⁻¹)⁻¹ + algebraMap k k⟮f⟯ c := by
      rw [inv_inv, h_t_def_2, sub_add_cancel]
    rw [hg']
    exact add_mem (inv_mem (mem_adjoin_simple_self k _)) (IntermediateField.algebraMap_mem _ c)
  obtain ⟨P, hP1, surj_witness⟩ := unique_minimal_polynomial_of_inverse_generator hC h_smooth_scale_invariant hgen
  have hfc : f - algebraMap k F c ≠ 0 := by
    rw [← htF]
    exact (_root_.map_ne_zero _).2 height_of_finite_family_nonneg
  have h_nilpotent_3 : ∀ x : valuation_subring_data_reduced_basis_valuation k F, (x.upper_tail_sup 0 f ∧ x.val f = c) ↔ x.restrict_2 k⟮f⟯ = P := by
    intro x
    rw [valuation_positive_iff_vanishing_and_value hC c x hfc, valuation_positive_iff_in_ring_not_inverse hC x hfc, ← htF, ← map_inv₀]
    have hiff : 0 < (x.restrict_2 k⟮f⟯).to_fin_conversion t ↔ x.restrict_2 k⟮f⟯ = P :=
      ⟨surj_witness _, fun h => by rw [h, hP1]; norm_num⟩
    rw [← hiff, valuation_positive_iff_in_ring_not_inverse hC _ height_of_finite_family_nonneg]
    exact Iff.rfl
  obtain ⟨S, hS, h_contradiction_3⟩ := hC.norm_decomp_sum_val k k⟮f⟯ F P a ha
  have hsum :=
    tsum_finite_support_eq_finset_sum (fun x : valuation_subring_data_reduced_basis_valuation k F => x.upper_tail_sup 0 f ∧ x.val f = c) (fun x => x.to_fin_conversion a) S
      (fun x hx _ => (hS x).1 ((h_nilpotent_3 x).1 hx))
  have h_filter_eq : ∑ x ∈ S with (x.upper_tail_sup 0 f ∧ x.val f = c), x.to_fin_conversion a = ∑ Q ∈ S, Q.to_fin_conversion a :=
    Finset.sum_filter_of_ne fun x hx _ => (h_nilpotent_3 x).2 ((hS x).2 hx)
  rw [hsum]
  refine (?_ : _ = ∑ Q ∈ S, Q.to_fin_conversion a).trans ?_
  · convert h_filter_eq using 2
    ext x
    simp only [Finset.mem_filter]
  rw [← h_contradiction_3, ← h_n_def]
  have h_bound_56 : P.to_fin_conversion (g - algebraMap k k⟮f⟯ c) = 1 := hP1
  have h1 := hC.valuation_log_index_multiplicative_height_valuation_decompositio k k⟮f⟯ P N (aeval g q) valuation_bound_submodule_2 (h_aeval_zero_9 q hq)
  rw [hK, valuation_of_eval_equals_root_multiplicity hC P h_bound_56 (h_aeval_zero_9 p hp), valuation_of_eval_equals_root_multiplicity hC P h_bound_56 (h_aeval_zero_9 q hq)] at h1
  omega

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
