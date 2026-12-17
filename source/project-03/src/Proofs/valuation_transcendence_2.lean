module
public import Proofs.valuation_trace_equivalence
public import Proofs.kaehler_differential_transcendental
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial IntermediateField

namespace valuation_transcendence_and_wronskian

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem inverse_not_in_valuation_subring {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (boolean_component_weight : O.valuation x < 1) : x⁻¹ ∉ O := by
  intro h
  have h1 : 1 < O.valuation x⁻¹ := (Valuation.one_lt_val_iff _ (inv_ne_zero hx)).2 (by rwa [inv_inv])
  exact absurd ((O.valuation_le_one_iff x⁻¹).2 h) (not_le.2 h1)

theorem transcendental_degree_one {t : K} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hi : AlgebraicIndependent k (fun _ : Unit => t) := (algebraicIndependent_singleton_iff ()).2 ht
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => t)) K := by
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  have hb := (hi.isTranscendenceBasis_iff_isAlgebraic).2 this
  simpa using hb.lift_cardinalMk_eq_trdeg.symm

theorem transcendental_of_small_valuation {O : ValuationSubring K} (hO : valuation_subring_contains_base k K O) {π : K} (pi_ne_zero_2 : π ≠ 0)
    (boolean_component_weight : O.valuation π < 1) : Transcendental k π := by
  intro halg
  have hint : IsIntegral k π⁻¹ := (halg.inv).isIntegral
  let f : k →+* O := (algebraMap k K).codRestrict O.toSubring hO
  have h_integrable : IsIntegral O π⁻¹ := by
    refine ⟨(minpoly k π⁻¹).map f, (minpoly.monic hint).map f, ?_⟩
    rw [eval₂_map]
    exact minpoly.aeval k π⁻¹
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h_integrable
  exact inverse_not_in_valuation_subring pi_ne_zero_2 boolean_component_weight (hy ▸ y.2)

theorem wronskian_nonzero_transcendental [CharZero k] (pred_trace : Algebra.trdeg k K = 1) {t π : K} (ht : Transcendental k t)
    (hπ : Transcendental k π) : kaehler_differential_ratio_valuation_transcendence_main k K t π ≠ 0 := by
  obtain ⟨b, hb⟩ := kaehler_differential_basis.field_linear_independent_basis pred_trace t ht
  obtain ⟨c, hc⟩ := kaehler_differential_basis.field_linear_independent_basis pred_trace π hπ
  have h : ∃ s : K, KaehlerDifferential.D k K π = s • KaehlerDifferential.D k K t := by
    refine ⟨b.repr (KaehlerDifferential.D k K π) (), ?_⟩
    conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D k K π)]
    simp [hb]
  have hs := h.choose_spec
  intro h0
  simp only [kaehler_differential_ratio_valuation_transcendence_main, h, ↓reduceDIte] at h0
  rw [h0, zero_smul, ← hc] at hs
  exact c.ne_zero () hs

theorem kaehler_differential_membership_criterion [CharZero k] (hD : uniformizer_divisibility_closure) (factorization_eq : transcendental_degree_one_fundamentals) (h_nm : irreducible_polynomial_valuation_ratio)
    {t : K} {P : k[X]} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) (hP : Irreducible P)
    {O : ValuationSubring K} (hO : type_extension_compatible k K t P O) {π : K} (hπ : is_uniformizer_valuation_transcendence_main K O π) (s : K) :
    mem_kahler_span_of_valuation_subring k K O (s • KaehlerDifferential.D k K t) ↔ s * aeval t P / π ∈ O := by
  have h_val_lt_one : O.valuation π < 1 := (hπ.2.2 π hπ.1).2 ⟨1, O.one_mem, (mul_one π).symm⟩
  have hd : kaehler_differential_ratio_valuation_transcendence_main k K t π ≠ 0 := wronskian_nonzero_transcendental (transcendental_degree_one ht hfin) ht
    (transcendental_of_small_valuation hO.1 hπ.2.1 h_val_lt_one)
  have h_bound_49 : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
  have pi_ne_zero_2 := hπ.2.1
  obtain ⟨hu, hu'⟩ := h_nm hD k K t P O π ht hfin hP hO hπ
  rw [factorization_eq hD k K t ht hfin O π hO.1 hπ s]
  constructor
  · intro h
    have := mul_mem h hu
    convert this using 1
    field_simp
  · intro h
    have := mul_mem h hu'
    convert this using 1
    field_simp

end valuation_transcendence_and_wronskian

open valuation_transcendence_and_wronskian in
theorem main_theorem_module_valuation_transcendence_main : valuation_transcendence_and_wronskian := by
  intro hU hD factorization_eq h_nm rank_bound_inequality h_extra_54 k K _ _ _ _ t P ht hfin hP s
  rw [h_extra_54 rank_bound_inequality hU k K t P ht hfin hP s]
  refine forall_congr' fun O => imp_congr_right fun hO => ⟨fun hreg π hπ => ?_, fun h => ?_⟩
  · exact (kaehler_differential_membership_criterion hD factorization_eq h_nm ht hfin hP hO hπ s).1 hreg
  · have h_bound_49 : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
    obtain ⟨π, hπ⟩ := hU k K t ht hfin O hO.1 ⟨_, inverse_not_in_valuation_subring h_bound_49 hO.2.2⟩
    exact (kaehler_differential_membership_criterion hD factorization_eq h_nm ht hfin hP hO hπ s).2 (h π hπ)

end bounded_height_framework.valuation_transcendence_main
