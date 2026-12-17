import Proofs.valuation_norm_properties
import Proofs.norm_decomposition_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section section_name_30

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def adjoin_element_to_valuation_subring (hb : transcendental_extension_setup L t) (a : Ω) : finite_intermediate_fields L t :=
  ⟨IntermediateField.adjoin L⟮t⟯ {a},
    IntermediateField.adjoin.finiteDimensional (hb.alg.isAlgebraic a).isIntegral⟩

theorem adjoined_element_is_in_adjoin (hb : transcendental_extension_setup L t) (a : Ω) : a ∈ (adjoin_element_to_valuation_subring hb a).1 :=
  IntermediateField.mem_adjoin_simple_self _ a

theorem adjoin_le_any_containing_subring (hb : transcendental_extension_setup L t) {a : Ω} {N : finite_intermediate_fields L t} (ha : a ∈ N.1) :
    (adjoin_element_to_valuation_subring hb a).1 ≤ N.1 :=
  IntermediateField.adjoin_simple_le_iff.mpr ha

theorem generator_in_valuation_subring (N : finite_intermediate_fields L t) : t ∈ N.1 :=
  N.1.algebraMap_mem (⟨t, IntermediateField.mem_adjoin_simple_self L t⟩ : L⟮t⟯)

theorem base_field_maps_into_valuation_subring (N : finite_intermediate_fields L t) (c : L) : algebraMap L Ω c ∈ N.1 :=
  N.1.algebraMap_mem (algebraMap L L⟮t⟯ c)

theorem surjection_from_balls_to_valuation_subring (hc : conjecture_bundle_reduced_basis_valuation) (hm : integral_valuation_structure L t) (N : finite_intermediate_fields L t) :
    ∃ π : ring_hom_data L t → valuation_subring_data_reduced_basis_valuation L N.1, Function.Surjective π ∧
      (∀ b b', π b = π b' ↔ ring_hom_data.equivalent_characters N b b') ∧ alg_closed_char_zero_with_transcendental_ext L N.1 ∧
      ∀ b (a : N.1), (a ∈ (π b).R ↔ b.1 a ≤ 1) := by
  obtain ⟨h_hom_bound, π, hs, h_c_prime_3, add_order_eq_n, -⟩ := hm.nonempty_extension_existence_valuation_ideal_multiplicative_properties N
  refine ⟨π, hs, h_c_prime_3, h_hom_bound, fun b a => ?_⟩
  rw [hc.valuation_ring_char L N.1 (π b) a]
  by_cases ha : a = 0
  · subst ha
    simp [valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
  · rw [valuation_subring_data_reduced_basis_valuation.iff_le_valuation (π b) ha]
    have hu := (hm.pair_AD_satisfies N b).1
    have h := add_order_eq_n b a
    have e1 : (0 : ℤ) ≤ (π b).to_fin_conversion a ↔ 0 ≤ neg_log (b.1 a) := by
      rw [h, mul_nonneg_iff_of_pos_right hu]
      exact Int.cast_nonneg_iff.symm
    rw [e1, neg_log, neg_nonneg, Real.log_nonpos_iff (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_one

def ball_represents_valuation_subring (V : ValuationSubring Ω) (N : finite_intermediate_fields L t) (b : ring_hom_data L t) : Prop :=
  ∀ a ∈ N.1, (b.1 a ≤ 1 ↔ a ∈ V)

theorem existence_of_representing_ball (hb : transcendental_extension_setup L t) (hc : conjecture_bundle_reduced_basis_valuation) (hm : integral_valuation_structure L t)
    (V : ValuationSubring Ω) (hV : ∀ c : L, algebraMap L Ω c ∈ V) (kernel_nonzero : V ≠ ⊤)
    (N : finite_intermediate_fields L t) : ∃ b, ball_represents_valuation_subring V N b := by
  obtain ⟨π, hs, -, h_hom_bound, hr⟩ := surjection_from_balls_to_valuation_subring hc hm N
  have := h_hom_bound
  let R : ValuationSubring N.1 := V.comap (algebraMap N.1 Ω)
  have h_algebra_map_mem : ∀ c : L, algebraMap L N.1 c ∈ R := fun c =>
    ValuationSubring.mem_comap.mpr (hV c)
  have r_ne_top : R ≠ ⊤ := by
    intro h
    apply kernel_nonzero
    have hF : ∀ a : N.1, algebraMap N.1 Ω a ∈ V := fun a => by
      have : a ∈ R := by rw [h]; exact ValuationSubring.mem_top a
      exact ValuationSubring.mem_comap.mp this
    let _ : Algebra N.1 V := ((algebraMap N.1 Ω).codRestrict V hF).toAlgebra
    have : IsScalarTower N.1 V Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have := hb.alg
    have : Algebra.IsAlgebraic N.1 Ω := Algebra.IsAlgebraic.tower_top (K := L⟮t⟯) N.1
    rw [eq_top_iff]
    intro e _
    have hi : IsIntegral N.1 e := (Algebra.IsAlgebraic.isAlgebraic e).isIntegral
    have hi' : IsIntegral V e := hi.tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
    rw [← hy]
    exact y.2
  obtain ⟨b, hb'⟩ := hs ⟨R, h_algebra_map_mem, r_ne_top⟩
  refine ⟨b, fun a ha => ?_⟩
  rw [← hr b ⟨a, ha⟩, hb']
  exact ValuationSubring.mem_comap

theorem representing_ball_unique_on_subring (hc : conjecture_bundle_reduced_basis_valuation) (hm : integral_valuation_structure L t) {V : ValuationSubring Ω}
    {N : finite_intermediate_fields L t} {b b' : ring_hom_data L t} (h : ball_represents_valuation_subring V N b) (h' : ball_represents_valuation_subring V N b') :
    ∀ a ∈ N.1, b.1 a = b'.1 a := by
  obtain ⟨π, -, h_c_prime_3, h_hom_bound, hr⟩ := surjection_from_balls_to_valuation_subring hc hm N
  have := h_hom_bound
  have e : π b = π b' := by
    apply valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical
    ext x
    rw [hr b x, hr b' x, h x x.2, h' x x.2]
  exact (h_c_prime_3 b b').1 e

theorem valuation_extension_on_valuation_subring (hb : transcendental_extension_setup L t) (hc : conjecture_bundle_reduced_basis_valuation) (hm : integral_valuation_structure L t)
    (V : ValuationSubring Ω) (hV : ∀ c : L, algebraMap L Ω c ∈ V) (kernel_nonzero : V ≠ ⊤) :
    ∃ v : Valuation Ω ℝ≥0, ∀ (N : finite_intermediate_fields L t) (b : ring_hom_data L t), ball_represents_valuation_subring V N b →
      ∀ a ∈ N.1, v a = b.1 a := by
  have good := existence_of_representing_ball hb hc hm V hV kernel_nonzero
  choose bN h_b_le_n using good
  let f : Ω → ℝ≥0 := fun a => (bN (adjoin_element_to_valuation_subring hb a)).1 a
  have key : ∀ (N : finite_intermediate_fields L t) (b : ring_hom_data L t), ball_represents_valuation_subring V N b → ∀ a ∈ N.1, f a = b.1 a := by
    intro N b h a ha
    exact representing_ball_unique_on_subring hc hm (h_b_le_n (adjoin_element_to_valuation_subring hb a))
      (fun x hx => h x (adjoin_le_any_containing_subring hb ha hx)) a (adjoined_element_is_in_adjoin hb a)
  have two : ∀ a a' : Ω, ∃ N : finite_intermediate_fields L t, a ∈ N.1 ∧ a' ∈ N.1 := by
    intro a a'
    obtain ⟨N', hle, hs, -⟩ := hm.level (adjoin_element_to_valuation_subring hb a) {a'}
    exact ⟨N', hle (adjoined_element_is_in_adjoin hb a), hs a' (Finset.mem_singleton_self a')⟩
  refine ⟨{
      toFun := f
      map_zero' := ?_
      map_one' := ?_
      map_mul' := ?_
      map_add_le_max' := ?_ }, ?_⟩
  · rw [key _ _ (h_b_le_n (adjoin_element_to_valuation_subring hb 0)) 0 (adjoined_element_is_in_adjoin hb 0)]
    exact map_zero _
  · rw [key _ _ (h_b_le_n (adjoin_element_to_valuation_subring hb 1)) 1 (adjoined_element_is_in_adjoin hb 1)]
    exact map_one _
  · intro a a'
    obtain ⟨N, ha, ha'⟩ := two a a'
    have hG := h_b_le_n N
    rw [key N _ hG _ (N.1.mul_mem ha ha'), key N _ hG a ha, key N _ hG a' ha']
    exact map_mul _ _ _
  · intro a a'
    obtain ⟨N, ha, ha'⟩ := two a a'
    have hG := h_b_le_n N
    rw [key N _ hG _ (N.1.add_mem ha ha'), key N _ hG a ha, key N _ hG a' ha']
    exact Valuation.map_add _ _ _
  · exact key

end section_name_30

theorem base_implies_valuation_subring_bounded_valuation_module_main_theorems_2 : base_implies_valuation_subring_bounded_valuation_module_main_theorems_3 := by
  rintro ⟨hc, hA⟩ L Ω _ _ _ t hb V hV
  have hm := hA.mean L Ω t hb
  by_cases kernel_nonzero : V = ⊤
  · obtain ⟨π, hs, -, h_hom_bound, -⟩ := surjection_from_balls_to_valuation_subring hc hm (adjoin_element_to_valuation_subring hb t)
    have := h_hom_bound
    have := hc.infinitely_many_valuations_2 L (adjoin_element_to_valuation_subring hb t).1
    obtain ⟨P⟩ := (inferInstance : Nonempty (valuation_subring_data_reduced_basis_valuation L (adjoin_element_to_valuation_subring hb t).1))
    obtain ⟨b, -⟩ := hs P
    exact ⟨b, fun a _ => kernel_nonzero ▸ ValuationSubring.mem_top a⟩
  obtain ⟨v, frame_derivative_formula⟩ := valuation_extension_on_valuation_subring hb hc hm V hV kernel_nonzero
  have good := existence_of_representing_ball hb hc hm V hV kernel_nonzero
  obtain ⟨b₀, h₀⟩ := good (adjoin_element_to_valuation_subring hb t)
  have e₀ := frame_derivative_formula _ _ h₀
  refine ⟨⟨v, fun c hc0 => ?_, ?_⟩, fun a ha => ?_⟩
  · rw [e₀ _ (base_field_maps_into_valuation_subring _ c)]
    exact b₀.2.1 c hc0
  · rcases b₀.2.2 with h | ⟨c, h⟩
    · left
      rw [e₀ _ (generator_in_valuation_subring _)]
      exact h
    · right
      refine ⟨c, ?_⟩
      rw [e₀ _ (IntermediateField.sub_mem _ (generator_in_valuation_subring _) (base_field_maps_into_valuation_subring _ c))]
      exact h
  · obtain ⟨b, hG⟩ := good (adjoin_element_to_valuation_subring hb a)
    have e := frame_derivative_formula _ _ hG a (adjoined_element_is_in_adjoin hb a)
    exact (hG a (adjoined_element_is_in_adjoin hb a)).1 (e ▸ ha)

end bounded_height_framework.scheme_height_bounds.integral_element_structure
