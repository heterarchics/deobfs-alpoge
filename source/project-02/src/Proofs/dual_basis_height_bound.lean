import Proofs.height_divisor_axioms
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem quotient_etale_pderiv_vanishing.height_pair_formula_valuation_module_main_theorems (hC : conjecture_bundle_reduced_basis_valuation) (hL : height_and_divisor_axioms) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] {u : F}
    (hu : u ≠ 0) (P : valuation_subring_data_reduced_basis_valuation Ω F) : monomial_weight Ω {1, u} P = max 0 (-P.to_fin_conversion u) := by
  obtain ⟨h1, -, h2⟩ := (hL Ω F).1 {1, u} (finset_pair_satisfies_predicate u)
  have a1 := (P.iff_le_valuation one_ne_zero).1 ((hC.valuation_ring_membership Ω F _ _).1 (h1 1 (by simp)) P)
  have a2 := (P.iff_le_valuation hu).1 ((hC.valuation_ring_membership Ω F _ _).1 (h1 u (by simp)) P)
  have a3 := P.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio
  obtain ⟨-, s, hs, -, e⟩ := h2 P
  rcases Finset.mem_insert.1 hs with rfl | hs
  · omega
  · rw [Finset.mem_singleton.1 hs] at e
    omega

theorem dual_basis_from_derivations : phi_property := by
  intro ⟨hC, _⟩ hV hL L Ω K _ _ _ _ _ t x ht hx B hB
  have := hx.closed
  have block_to_move_alt : ∀ S : Finset K, ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K) (_ : IsScalarTower Ω F K)
      (_ : alg_closed_char_zero_with_transcendental_ext Ω F) (y : F), algebraMap F K y = x ∧ ∀ s : S, ∃ a, algebraMap F K a = s := fun S =>
    let ⟨F, hF, h, hS⟩ := hV L Ω K t x ht hx S
    ⟨F, _, _, _, inferInstance, hF, ⟨x, h⟩, rfl, fun s => ⟨⟨s, hS s s.2⟩, rfl⟩⟩
  obtain ⟨F, _, _, _, _, _, y, h, -⟩ := block_to_move_alt ∅
  have key : ∀ S : Finset F, finset_nontrivial S → finrank Ω⟮y⟯ F * B (ef K t) (norm_of_finset K S) = (monomial_weight Ω S).degree_2 := fun S hS =>
    (hB.def_X F y h S _ hS.map_ne_x).fibre
  have d0 := (zero_lt_one.trans_le (finrank_ge_one hC hx h)).ne'
  have s1 : equivalent_characters L Ω (ef K t) (norm_of_finset K ({1, algebraMap Ω F t} : Finset F)) := fun V _ => by
    rw [valuation_of_integral_closure_singleton_omega, valuation_of_integral_closure_pair, ← IsScalarTower.algebraMap_apply]
  have t0 : t ≠ 0 := fun e => ht.trans (e ▸ isAlgebraic_zero)
  refine ⟨mul_left_cancel₀ d0 ?_, fun D => ?_, mul_left_cancel₀ d0 ?_, s1.valuation_eventually_max.equivalence_implies_property_transfer (integral_closure_is_integral_valuation_module_main_theorems (finset_pair_satisfies_predicate _)), fun D hD => ?_⟩
  · have : monomial_weight Ω ({1, algebraMap Ω F t} : Finset F) = 0 := Finsupp.ext fun P => by
      rw [quotient_etale_pderiv_vanishing.height_pair_formula_valuation_module_main_theorems hC hL (by simpa using t0), hC.trivial_on_base Ω F P t t0]
      simp
    rw [s1.valuation_eventually_max.right hB, key _ (finset_pair_satisfies_predicate _), this]
    simp [divisor_data.degree_2]
  · induction D using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add D D' h h' =>
      obtain ⟨q, h⟩ := h
      obtain ⟨q', h'⟩ := h'
      exact ⟨q + q', by simp [h, h']⟩
    | single S q =>
      obtain ⟨F, _, _, _, _, _, y, h, hS⟩ := block_to_move_alt S.1
      choose a ha using hS
      have d0 := (zero_lt_one.trans_le (finrank_ge_one hC hx h)).ne'
      obtain ⟨s, hs, s0⟩ := S.2
      have a0 : algebraMap F K ∘ a ≠ 0 := Function.ne_iff.2 ⟨⟨s, hs⟩, by simpa [ha] using s0⟩
      have s2 : equivalent_characters L Ω (Finsupp.single S 1) (mk_word (algebraMap F K ∘ a)) := fun V _ => by
        simp only [valuation_single_divisor, valuation_of_support_divisor a0, Function.comp, ha]
        exact (Finset.sup_attach _ _).symm
      refine ⟨q * ((neg_low_s Ω a).degree_2 / finrank Ω⟮y⟯ F), ?_⟩
      rw [← Finsupp.smul_single_one, map_smul, s2.valuation_eventually_max.right hB, Rat.smul_def]
      push_cast
      rw [← (hB.def_X F y h _ a fun e => a0 (by simp [e])).fibre, mul_div_cancel_left₀ _ d0]
  · have s2 : equivalent_characters L Ω (norm_of_finset K ({1, x} : Finset K)) (norm_of_finset K ({1, y} : Finset F)) := fun V _ => by
      rw [valuation_of_integral_closure_pair, valuation_of_integral_closure_pair, h]
      rfl
    have mv := algebraic_over_omega hx h _ (List.mem_singleton_self _)
    have residual_vector : y ≠ 0 := by simpa only [map_zero] using mv 0
    have : monomial_weight Ω ({1, y} : Finset F) = (property_closed_under_division Ω y).mapRange (fun n => max 0 (-n)) (by simp) :=
      Finsupp.ext fun P => by rw [quotient_etale_pderiv_vanishing.height_pair_formula_valuation_module_main_theorems hC hL residual_vector, Finsupp.mapRange_apply, valuation_agrees_with hC.valuation_finite_support_3 residual_vector]
    rw [s2.valuation_eventually_max.right hB, key _ (finset_pair_satisfies_predicate _), this, divisor_data.degree_2, Finsupp.sum_mapRange_index fun _ => rfl, mul_one]
    exact_mod_cast (hC.derivation_negativity_degree Ω F _ mv).2
  · rw [s1.valuation_eventually_max.both hB linear_constraints.rfl]
    exact valuation_nonneg_on_bounded_set hB (finset_pair_satisfies_predicate _) hD

end bounded_height_framework.scheme_height_bounds.integral_element_structure
