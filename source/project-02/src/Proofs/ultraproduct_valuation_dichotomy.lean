import Proofs.ultraproduct_fiber_transfer
import Proofs.frame_derivative_root

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework.ultraproduct_valuation_transfer

open reduced_basis_valuation Filter

section Limit

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k}
  {Φ : ∀ i, F₀ → F i}

def ultraproduct_valuation_subring (hΦ : almost_everywhere_ring_hom_scheme_height_bounds (U : Filter I) Φ) (Q : ∀ i, valuation_subring_data_reduced_basis_valuation k (F i)) : ValuationSubring F₀ where
  carrier := {f | ∀ᶠ i in U, Φ i f ∈ (Q i).R}
  mul_mem' {a b} ha hb := by
    filter_upwards [ha, hb, hΦ.mul a b] with i h1 h2 h3
    rw [h3]
    exact mul_mem h1 h2
  one_mem' := by
    filter_upwards [hΦ.one] with i h1
    rw [h1]
    exact one_mem _
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb, hΦ.add a b] with i h1 h2 h3
    rw [h3]
    exact add_mem h1 h2
  zero_mem' := by
    filter_upwards [hΦ.zero_2] with i h1
    rw [h1]
    exact zero_mem _
  neg_mem' {a} ha := by
    filter_upwards [ha, hΦ.neg_mem_2 a] with i h1 h2
    rw [h2]
    exact neg_mem h1
  mem_or_inv_mem' a := by
    by_contra h
    rw [not_or] at h
    have h1 : ∀ᶠ i in U, Φ i a ∉ (Q i).R := Ultrafilter.eventually_not.mpr h.1
    have h2 : ∀ᶠ i in U, Φ i a⁻¹ ∉ (Q i).R := Ultrafilter.eventually_not.mpr h.2
    have h3 : ∀ᶠ i in (U : Filter I), False := by
      filter_upwards [h1, h2, hΦ.one_inv_x a] with i g1 g2 galois_factor_multiplicative
      rw [galois_factor_multiplicative] at g2
      exact ((Q i).R.mem_or_inv_mem (Φ i a)).elim g1 g2
    exact h3.exists.elim fun _ h => h

theorem ultraproduct_valuation_dichotomy (hL : structure_good_function U φ Φ) (Q : ∀ i, valuation_subring_data_reduced_basis_valuation k (F i)) :
    independent_pair_structure U Φ Q ∨ ∃ P : valuation_subring_data_reduced_basis_valuation k₀ F₀, filter_convergence_of_ideals U Φ Q P := by
  by_cases h : ultraproduct_valuation_subring U hL.hom Q = ⊤
  · left
    intro f
    have hf : f ∈ ultraproduct_valuation_subring U hL.hom Q := h ▸ ValuationSubring.mem_top f
    exact hf
  · right
    refine ⟨⟨ultraproduct_valuation_subring U hL.hom Q, fun c => ?_, h⟩, fun f => Iff.rfl⟩
    show ∀ᶠ i in (U : Filter I), _
    filter_upwards [hL.comm c] with i hi
    rw [hi]
    exact (Q i).h_algebra_map_mem_3 _

end Limit

theorem valuation_val_eq_zero_of_not_le (L : conjecture_bundle_reduced_basis_valuation) {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K]
    (P : valuation_subring_data_reduced_basis_valuation k K) {a : K} (ha : ¬P.upper_tail_sup 0 a) : P.val a = 0 := by
  unfold valuation_subring_data_reduced_basis_valuation.val
  split_ifs with hc0
  · obtain ⟨c, hc⟩ := hc0
    exfalso
    apply ha
    have h : a = (a - algebraMap k K c) + algebraMap k K c := by ring
    rw [h]
    exact L.multiplicative_to_additive_valuation k K P 0 _ _ (P.val_mono_valuation_algebraic_properties_3 (by norm_num) hc) (P.zero_algebraMap L.trivial_on_base c)
  · rfl

section filter_convergence_of_ideals

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [alg_closed_char_zero_with_transcendental_ext k₀ F₀]
  [∀ i, alg_closed_char_zero_with_transcendental_ext k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (L : conjecture_bundle_reduced_basis_valuation) (hL : structure_good_function U φ Φ)
  {Q : ∀ i, valuation_subring_data_reduced_basis_valuation k (F i)} {P : valuation_subring_data_reduced_basis_valuation k₀ F₀} (hT : filter_convergence_of_ideals U Φ Q P)
include L hL hT

theorem valuation_zero_eventually {u : F₀} (hu : P.to_fin_conversion u = 0) (hu0 : u ≠ 0) : ∀ᶠ i in U, (Q i).to_fin_conversion (Φ i u) = 0 := by
  have h1 : u ∈ P.R := (L.valuation_ring_char k₀ F₀ P u).mpr (Or.inr hu.ge)
  have h2 : u⁻¹ ∈ P.R := (L.valuation_ring_char k₀ F₀ P u⁻¹).mpr (Or.inr (by rw [P.valuation_inv_negates L.valuation_log_index_multiplicative_height_valuation_decompositio hu0, hu]; rfl))
  filter_upwards [(hT u).mp h1, (hT u⁻¹).mp h2, hL.hom.one_inv_x u, hL.hom.map_ne_zero_2 hu0] with i g1 g2 galois_factor_multiplicative analytic_zeta_polynomial_dependence_result
  rw [galois_factor_multiplicative] at g2
  have e1 := ((Q i).iff_le_valuation analytic_zeta_polynomial_dependence_result).mp ((L.valuation_ring_char k (F i) (Q i) _).mp g1)
  have e2 := ((Q i).iff_le_valuation (inv_ne_zero analytic_zeta_polynomial_dependence_result)).mp ((L.valuation_ring_char k (F i) (Q i) _).mp g2)
  rw [(Q i).valuation_inv_negates L.valuation_log_index_multiplicative_height_valuation_decompositio analytic_zeta_polynomial_dependence_result] at e2
  omega

theorem uniformizer_positive_valuation_eventually : ∀ᶠ i in U, 0 < (Q i).to_fin_conversion (Φ i P.frame_K_of_other_place) := by
  have hz := P.valuation_uniformizer_val L.h_val_surjective
  have norm_nonneg_z := P.valuation_uniformizer_is_nonzero L.h_val_surjective
  have h1 : P.frame_K_of_other_place ∈ P.R := (L.valuation_ring_char k₀ F₀ P _).mpr (Or.inr (by rw [hz]; norm_num))
  have h2 : P.frame_K_of_other_place⁻¹ ∉ P.R := by
    rw [L.valuation_ring_char k₀ F₀ P, P.iff_le_valuation (inv_ne_zero norm_nonneg_z), P.valuation_inv_negates L.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, hz]
    norm_num
  have h3 : ∀ᶠ i in U, Φ i P.frame_K_of_other_place⁻¹ ∉ (Q i).R := Ultrafilter.eventually_not.mpr fun h => h2 ((hT _).mpr h)
  filter_upwards [h3, hL.hom.one_inv_x P.frame_K_of_other_place, hL.hom.map_ne_zero_2 norm_nonneg_z] with i g1 g2 galois_factor_multiplicative
  rw [g2, L.valuation_ring_char k (F i) (Q i), (Q i).iff_le_valuation (inv_ne_zero galois_factor_multiplicative), (Q i).valuation_inv_negates L.valuation_log_index_multiplicative_height_valuation_decompositio galois_factor_multiplicative] at g1
  omega

theorem over_coefficient_identity (f : F₀) : ∀ᶠ i in U, (Q i).to_fin_conversion (Φ i f) = P.to_fin_conversion f * (Q i).to_fin_conversion (Φ i P.frame_K_of_other_place) := by
  by_cases hf : f = 0
  · filter_upwards [hL.hom.zero_2] with i hi
    rw [hf, hi, (Q i).valuation_alt_zero_maps_to_zero, P.valuation_alt_zero_maps_to_zero, zero_mul]
  set z := P.frame_K_of_other_place
  have hz := P.valuation_uniformizer_val L.h_val_surjective
  have norm_nonneg_z : z ≠ 0 := P.valuation_uniformizer_is_nonzero L.h_val_surjective
  set n := P.to_fin_conversion f
  have h_z_eq_neg_sum : z ^ (-n) ≠ 0 := zpow_ne_zero _ norm_nonneg_z
  have hu0 : f * z ^ (-n) ≠ 0 := mul_ne_zero hf h_z_eq_neg_sum
  have hu : P.to_fin_conversion (f * z ^ (-n)) = 0 := by
    rw [L.valuation_log_index_multiplicative_height_valuation_decompositio k₀ F₀ P _ _ hf h_z_eq_neg_sum, P.valuation_int_pow_scales L.valuation_log_index_multiplicative_height_valuation_decompositio norm_nonneg_z, hz]
    ring
  have hfu : f = f * z ^ (-n) * z ^ n := by
    rw [mul_assoc, ← zpow_add₀ norm_nonneg_z, neg_add_cancel, zpow_zero, mul_one]
  filter_upwards [valuation_zero_eventually U L hL hT hu hu0, hL.hom.mul (f * z ^ (-n)) (z ^ n), hL.hom.map_pow_int z n,
    hL.hom.map_ne_zero_2 hu0, hL.hom.map_ne_zero_2 norm_nonneg_z] with i g1 g2 galois_factor_multiplicative analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result
  rw [hfu, g2, galois_factor_multiplicative, L.valuation_log_index_multiplicative_height_valuation_decompositio k (F i) (Q i) _ _ analytic_zeta_polynomial_dependence_result (zpow_ne_zero _ integer_null_vector_existence_result), g1,
    (Q i).valuation_int_pow_scales L.valuation_log_index_multiplicative_height_valuation_decompositio integer_null_vector_existence_result, zero_add]

theorem val_one_eq (f : F₀) : ∀ᶠ i in U, (Q i).val (Φ i f) = φ i (P.val f) := by
  by_cases hf : P.upper_tail_sup 0 f
  · set c := P.val f
    set g := f - algebraMap k₀ F₀ c
    have hg : P.upper_tail_sup 1 g := P.val_residue_exists L.val_residue_approx hf
    filter_upwards [over_coefficient_identity U L hL hT g, uniformizer_positive_valuation_eventually U L hL hT, hL.hom.sub_2 f (algebraMap k₀ F₀ c),
      hL.comm c, hL.hom.map_eq_zero_iff_2 g] with i g1 g2 galois_factor_multiplicative analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result
    apply (Q i).val_one_eq L.valuation_log_index_multiplicative_height_valuation_decompositio L.multiplicative_to_additive_valuation L.trivial_on_base L.val_residue_approx
    rw [← analytic_zeta_polynomial_dependence_result, ← galois_factor_multiplicative]
    rcases hg with hg | hg
    · exact Or.inl (integer_null_vector_existence_result.mpr hg)
    · right
      rw [g1]
      nlinarith
  · have h1 : f ∉ P.R := fun h => hf ((L.valuation_ring_char k₀ F₀ P f).mp h)
    have h2 : ∀ᶠ i in U, Φ i f ∉ (Q i).R := Ultrafilter.eventually_not.mpr fun h => h1 ((hT f).mpr h)
    filter_upwards [h2, hL.const.zero_2] with i g1 g2
    rw [valuation_val_eq_zero_of_not_le L P hf, g2]
    exact valuation_val_eq_zero_of_not_le L (Q i) fun h => g1 ((L.valuation_ring_char k (F i) (Q i) _).mpr h)

end filter_convergence_of_ideals

end ultraproduct_valuation_transfer

open ultraproduct_valuation_transfer in
theorem implication_main_to_alternative_result : implication_main_to_alternative := by
  intro L I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL Q
  refine ⟨ultraproduct_valuation_dichotomy U hL Q, fun P hT f => ?_⟩
  filter_upwards [uniformizer_positive_valuation_eventually U L hL hT, over_coefficient_identity U L hL hT f, val_one_eq U L hL hT f] with i h1 h2 h3
  exact ⟨h1, h2, h3⟩

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework
