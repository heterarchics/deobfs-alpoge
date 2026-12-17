import Proofs.height_divisor_axioms
import Proofs.bounded_submodule_norm
import Proofs.valuation_min_filtration
import Proofs.integral_value_algebra

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace modular_action_structure

open Inter

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω}

def safe_pair_index (b : Valuation Ω ℝ≥0) (P : valuation_subring_data_reduced_basis_valuation Ω F) (g : F) : ℝ≥0 := b (P.val (g / P.frame_K_of_other_place ^ P.to_fin_conversion g))

variable (hC : conjecture_bundle_reduced_basis_valuation) {b : Valuation Ω ℝ≥0} {P : valuation_subring_data_reduced_basis_valuation Ω F}
include hC

theorem residue_valuation_nonzero {g : F} (hg : g ≠ 0) : safe_pair_index b P g ≠ 0 := (map_ne_zero b).2 (normalized_element_properties hC P hg).2.2

theorem residue_valuation_mul {g g' : F} (hg : g ≠ 0) (hg' : g' ≠ 0) : safe_pair_index b P (g * g') = safe_pair_index b P g * safe_pair_index b P g' := by
  unfold safe_pair_index
  rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F P g g' hg hg', zpow_add₀ (P.valuation_uniformizer_is_nonzero hC.h_val_surjective), mul_div_mul_comm,
    P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (Or.inr (normalized_element_properties hC P hg).2.1.ge)
      (Or.inr (normalized_element_properties hC P hg').2.1.ge), map_mul]

theorem residue_valuation_product_bound (hm : integral_valuation_structure L t) {ι : Type} [Fintype ι] {s : ι → F} (hs : s ≠ 0) (P : valuation_subring_data_reduced_basis_valuation Ω F) :
    finite_dg_structure fun b : ring_hom_data L t => neg_log (center_subring s P b.1) := by
  obtain ⟨i, hi, h⟩ := valuation_attains_minimum hs P
  simp only [center_subring, sup_valuation_filter_eq _ fun i => P.val (s i / P.frame_K_of_other_place ^ low s P)]
  exact of_finset_sup hm _ _ ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h ▸ (normalized_element_properties hC P hi).2.2⟩⟩
    fun j hj => (Finset.mem_filter.1 hj).2

variable {V : ValuationSubring K} (hV : ∀ a : F, algebraMap F K a ∈ V ↔ P.upper_tail_sup 0 a ∧ b (P.val a) ≤ 1)
include hV

theorem le {a g : F} (hg : g ≠ 0) (h : V.valuation (algebraMap F K a) ≤ V.valuation (algebraMap F K g)) :
    P.upper_tail_sup (P.to_fin_conversion g) a ∧ b (P.val (a / P.frame_K_of_other_place ^ P.to_fin_conversion g)) ≤ safe_pair_index b P g := by
  obtain ⟨h1, h2⟩ := (hV (a / g)).1 ((V.valuation_le_one_iff _).1 (by
    rw [map_div₀, map_div₀]
    exact div_le_one_of_le₀ h zero_le'))
  refine ⟨by simpa [hg] using P.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio h1 (b := g) (Or.inr le_rfl), ?_⟩
  rw [← div_mul_div_cancel₀ hg, P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx h1
    (Or.inr (normalized_element_properties hC P hg).2.1.ge), map_mul]
  exact mul_le_of_le_one_left' h2

theorem eq {g g' : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (h : V.valuation (algebraMap F K g) = V.valuation (algebraMap F K g')) :
    P.to_fin_conversion g = P.to_fin_conversion g' ∧ safe_pair_index b P g = safe_pair_index b P g' := by
  obtain ⟨a1, a2⟩ := le hC hV hg' h.le
  obtain ⟨exponential_size_bound, product_le_exponential⟩ := le hC hV hg h.ge
  have e : P.to_fin_conversion g = P.to_fin_conversion g' := le_antisymm ((P.iff_le_valuation hg').1 exponential_size_bound) ((P.iff_le_valuation hg).1 a1)
  exact ⟨e, le_antisymm (by rwa [← e] at a2) (by rwa [e] at product_le_exponential)⟩

theorem top [IsAlgClosed K] {S : Finset F} (hS : finset_nontrivial S) : ∃ g, g ≠ 0 ∧ V.valuation (algebraMap F K g) = weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V ∧
    P.to_fin_conversion g = -monomial_weight Ω S P ∧ safe_pair_index b P g = center_subring (fun s : S => (s : F)) P b := by
  obtain ⟨g, hg, e⟩ := valuation_of_integral_closure_attained (K := K) hS V
  have h0 : g ≠ 0 := fun h => divisor_valuation_ne_zero (norm_of_finset K S) V (by simp [← e, h])
  have h1 := fun s : S => le hC hV h0 (e ▸ valuation_of_element_le_integral_closure hS V s.2)
  have h2 : P.to_fin_conversion g = low (fun s : S => (s : F)) P := by
    obtain ⟨i, hi, h⟩ := valuation_attains_minimum hS.map_ne_x P
    exact le_antisymm (h ▸ (P.iff_le_valuation hi).1 (h1 i).1) (low_le (s := fun s : S => (s : F)) P (i := ⟨g, hg⟩) h0)
  refine ⟨g, h0, e, by rw [monomial_weight, eq_neg_low hC hS.map_ne_x, neg_neg, h2], ?_⟩
  rw [center_subring, ← h2, safe_pair_index]
  exact le_antisymm (Finset.le_sup (f := fun s : S => b (P.val (s / P.frame_K_of_other_place ^ P.to_fin_conversion g))) (Finset.mem_univ (⟨g, hg⟩ : S)))
    (Finset.sup_le fun s _ => (h1 s).2)

end modular_action_structure

theorem trivial_implication_wrapper : main_implication_final := by
  intro ⟨hC, hA⟩ h_intro_78 _ hK L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy
  have := hx.closed
  have hm := hA.mean L Ω t ht
  obtain ⟨b₀, -⟩ := h_intro_78 L Ω t ht ⊤ fun _ => trivial
  choose V v1 v2 using hK L Ω K t x ht hx F
  have hD : ∀ N : lattice_integral_closure K, norm_decomposition L Ω F N → ∃ S T : Finset F, finset_nontrivial S ∧ finset_nontrivial T ∧ equivalent_characters L Ω N (norm_of_finset K S - norm_of_finset K T) := fun _ h => h
  choose! S T hS hT hN using hD
  have ex : ∀ N, norm_decomposition L Ω F N → ∀ P b, ∃ g, g ≠ 0 ∧ (V P b).valuation (algebraMap F K g) = weight_function_sieve_bilinear_intersection_axioms N (V P b) ∧
      P.to_fin_conversion g = -(monomial_weight Ω (S N) - monomial_weight Ω (T N)) P ∧ modular_action_structure.safe_pair_index b.1 P g =
        center_subring (fun s : S N => (s : F)) P b.1 / center_subring (fun s : T N => (s : F)) P b.1 := fun N h P b => by
    obtain ⟨g, a0, a1, a2, a3⟩ := modular_action_structure.top hC (v2 P b) (hS N h)
    obtain ⟨g', index_three, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ := modular_action_structure.top hC (v2 P b) (hT N h)
    refine ⟨g / g', div_ne_zero a0 index_three, by rw [hN N h _ (v1 P b).over, valuation_sub_div, map_div₀, map_div₀, a1, exponential_size_bound], ?_, ?_⟩
    · rw [P.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio a0 index_three, a2, product_le_exponential, Finsupp.sub_apply]
      ring
    · rw [← a3, ← card_le_two_pow_threshold, eq_div_iff (modular_action_structure.residue_valuation_nonzero hC index_three), ← modular_action_structure.residue_valuation_mul hC (div_ne_zero a0 index_three) index_three, div_mul_cancel₀ _ index_three]
  refine ⟨fun N => monomial_weight Ω (S N) - monomial_weight Ω (T N),
    fun N P b => center_subring (fun s : S N => (s : F)) P b.1 / center_subring (fun s : T N => (s : F)) P b.1, fun N N' N'' h h' e => ?_,
    fun R hR => ?_, fun N h P => ⟨fun b => ?_, ?_⟩, fun N h => ?_, fun N h b a ha => ?_⟩
  · suffices key : ∀ P b, _ ∧ _ from
      ⟨Finsupp.ext fun P => (key P b₀).1, funext fun P => funext fun b => (key P b).2⟩
    intro P b
    obtain ⟨g, a0, a1, a2, a3⟩ := ex N h P b
    obtain ⟨g', index_three, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ := ex N' h' P b
    obtain ⟨g'', c0, c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := ex N'' ((h.add h').congr e) P b
    have := modular_action_structure.eq hC (v2 P b) c0 (mul_ne_zero a0 index_three) (by
      rw [c1, e _ (v1 P b).over, S_bound_add_le_shift, map_mul, map_mul, a1, exponential_size_bound])
    rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F P _ _ a0 index_three, modular_action_structure.residue_valuation_mul hC a0 index_three, a2, a3, product_le_exponential, card_le_two_pow_threshold, c2, matrix_divisibility_implies_subspace_preservation, ← neg_add, neg_inj] at this
    exact this
  · suffices key : ∀ P b, _ ∧ _ from
      ⟨Finsupp.ext fun P => (key P b₀).1, fun P b => (key P b).2⟩
    intro P b
    obtain ⟨g, a0, a1, a2, a3⟩ := modular_action_structure.top hC (v2 P b) hR
    obtain ⟨g', index_three, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ := ex _ (integral_closure_is_integral_element hR) P b
    have := modular_action_structure.eq hC (v2 P b) index_three a0 (exponential_size_bound.trans a1.symm)
    rw [a2, a3, product_le_exponential, card_le_two_pow_threshold, neg_inj] at this
    exact this
  · obtain ⟨g, a0, -, -, a3⟩ := ex N h P b
    exact ⟨_, (Inter.normalized_element_properties hC P a0).2.2, a3⟩
  · have := hm.map₂ (· - ·) _ _ (by simp) (modular_action_structure.residue_valuation_product_bound hC hm (hS N h).map_ne_x P) (modular_action_structure.residue_valuation_product_bound hC hm (hT N h).map_ne_x P)
    refine (congrArg finite_dg_structure (funext fun b => ?_)).mp this
    beta_reduce
    rw [div_eq_mul_inv, log_mul_nonneg (Inter.never_zero hC (hS N h).map_ne_x P _)
      (inv_ne_zero (Inter.never_zero hC (hT N h).map_ne_x P _)), valuation_inv_reduced_basis_valuation, sub_eq_add_neg]
  · rw [scaled_finrank_bilinear_form, linear_constraints.right hB (hN N h).valuation_eventually_max, map_sub, mul_sub, divisor_data.degree_sub, Int.cast_sub]
    exact congrArg₂ _ (hB.def_X F y hy _ _ (hS N h).map_ne_x).fibre (hB.def_X F y hy _ _ (hT N h).map_ne_x).fibre
  · suffices key : ∀ P, _ ∧ _ from
      ⟨(hC.valuation_ring_membership Ω F _ _).2 fun P => (key P).1, fun P => (key P).2⟩
    intro P
    obtain ⟨g, a0, a1, a2, a3⟩ := ex N h P b
    have := modular_action_structure.le hC (v2 P b) a0 (le_of_le_of_eq (ha _ (v1 P b)) a1.symm)
    rw [a3, a2, zpow_neg, div_inv_eq_mul] at this
    exact this

end bounded_height_framework.scheme_height_bounds.integral_element_structure
