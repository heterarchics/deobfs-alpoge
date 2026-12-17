module
public import Proofs.witt_kahler_derivation
public import Proofs.valuation_transcendence_4
public import Proofs.valuation_integral_closure
public import Proofs.transcendental_valuation_trdeg
public import Proofs.valuation_transcendence_2
public import Proofs.uniformizer_existence
public import Proofs.valuation_trdeg_transfer
public import Proofs.kaehler_differential_valuation_2
public import Proofs.ramification_discriminant_instance
public import Proofs.valuation_subring_integral

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler
namespace kaehler_trace_equivalence_heights_valuations_kahler

open Polynomial IntermediateField bounded_height_framework.valuation_transcendence_main

variable {k K : Type} [Field k] [Field K] [Algebra k K] {t : K}

theorem transcendental_aeval_eq_zero (ht : Transcendental k t) {p : k[X]} (h : aeval t p = 0) : p = 0 := by
  by_contra hp
  exact ht ⟨p, hp, h⟩

theorem transcendental_aeval_injective_transcendental_adjoin_integrality (ht : Transcendental k t) {p q : k[X]} (h : aeval t p = aeval t q) : p = q :=
  sub_eq_zero.mp (transcendental_aeval_eq_zero ht (by rw [map_sub, h, sub_self]))

theorem denominator_degree_adjoin (ht : Transcendental k t) {q : K}
    (h : ∀ P : k[X], Irreducible P → ∃ a b : k[X], ¬ P ∣ b ∧ q = aeval t a / aeval t b) (n : ℕ) :
    ∀ a b : k[X], b ≠ 0 → b.natDegree = n → q = aeval t a / aeval t b → q ∈ Algebra.adjoin k ({t} : Set K) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b corollary_Q hn hq
  have kernel_nonzero : ∀ {p : k[X]}, p ≠ 0 → aeval t p ≠ 0 := fun hp h0 => hp (transcendental_aeval_eq_zero ht h0)
  by_cases hu : IsUnit b
  · obtain ⟨c, -, rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨C c⁻¹ * a, ?_⟩
    rw [hq]
    simp [div_eq_mul_inv, mul_comm]
  · obtain ⟨P, hP, b₁, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu corollary_Q
    obtain ⟨a', b', hb', hq'⟩ := h P hP
    have h_basis_prop_3 : b' ≠ 0 := fun h0 => hb' (h0 ▸ dvd_zero P)
    have hP0 : P ≠ 0 := left_ne_zero_of_mul corollary_Q
    have h_b1_nonneg : b₁ ≠ 0 := right_ne_zero_of_mul corollary_Q
    have heq : a * b' = a' * (P * b₁) := by
      apply transcendental_aeval_injective_transcendental_adjoin_integrality ht
      rw [hq, div_eq_div_iff (kernel_nonzero corollary_Q) (kernel_nonzero h_basis_prop_3)] at hq'
      rw [map_mul, map_mul, hq']
    have hPa : P ∣ a := by
      have hd : P ∣ a * b' := ⟨a' * b₁, by rw [heq]; ring⟩
      exact (hP.prime.dvd_or_dvd hd).resolve_right hb'
    obtain ⟨a₁, rfl⟩ := hPa
    refine ih b₁.natDegree ?_ a₁ b₁ h_b1_nonneg rfl ?_
    · rw [← hn, natDegree_mul hP0 h_b1_nonneg]
      have := hP.natDegree_pos
      omega
    · rw [hq, map_mul, map_mul, mul_div_mul_left _ _ (kernel_nonzero hP0)]

theorem coprime_denominator_adjoin (ht : Transcendental k t) {q : K}
    (h : ∀ P : k[X], Irreducible P → ∃ a b : k[X], ¬ P ∣ b ∧ q = aeval t a / aeval t b) :
    q ∈ Algebra.adjoin k ({t} : Set K) := by
  obtain ⟨a, b, hb, hq⟩ := h X irreducible_X
  exact denominator_degree_adjoin ht h _ a b (fun h0 => hb (h0 ▸ dvd_zero X)) rfl hq

theorem integral_clearing_denominator_transcendental_adjoin_integrality (hfin : FiniteDimensional k⟮t⟯ K) (x : K) :
    ∃ g : k[X], g ≠ 0 ∧ IsIntegral (Algebra.adjoin k ({t} : Set K)) (aeval t g * x) := by
  have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic (Algebra.adjoin k ({t} : Set K)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  obtain ⟨y, hy, hint⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k ({t} : Set K)) x).exists_integral_multiple
  obtain ⟨g, hg⟩ : (y : K) ∈ (aeval (R := k) t).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact y.2
  replace hg : aeval t g = (y : K) := hg
  refine ⟨g, ?_, ?_⟩
  · rintro rfl
    exact hy (Subtype.ext (by simpa using hg.symm))
  · rw [hg]
    simpa [Algebra.smul_def] using hint

theorem valuation_of_polynomial_eval_transcendental_adjoin_integrality {O : ValuationSubring K} (hk : valuation_subring_contains_base k K O) (t_in_o : t ∈ O)
    (hP : ∀ P : k[X], Irreducible P → ¬ O.valuation (aeval t P) < 1) {g : k[X]} (hg : g ≠ 0) :
    O.valuation (aeval t g) = 1 := by
  induction g using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hg
  | unit u hu =>
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hu
    rw [aeval_C]
    refine irreducible_polynomial_valuation_ratio.valuation_one_on_units ((_root_.map_ne_zero _).mpr hc.ne_zero) (hk c) ?_
    rw [← map_inv₀]
    exact hk _
  | mul a p ha hp ih =>
    rw [map_mul, Valuation.map_mul, ih ha, mul_one]
    exact le_antisymm ((O.valuation_le_one_iff _).mpr (irreducible_polynomial_valuation_ratio.aeval_t_in_adjoin_t hk t_in_o p))
      (not_lt.mp (hP p hp))

theorem integral_element_in_valuation_ring_transcendental_adjoin_integrality (hfin : FiniteDimensional k⟮t⟯ K) {O : ValuationSubring K} (hk : valuation_subring_contains_base k K O)
    (t_in_o : t ∈ O) (hP : ∀ P : k[X], Irreducible P → ¬ O.valuation (aeval t P) < 1) (x : K) : x ∈ O := by
  obtain ⟨g, hg, hint⟩ := integral_clearing_denominator_transcendental_adjoin_integrality hfin x
  have h1 : aeval t g * x ∈ O := (holds_valuation_transcendence_main k K t _).mpr hint O hk t_in_o
  have boolean_component_weight := valuation_of_polynomial_eval_transcendental_adjoin_integrality hk t_in_o hP hg
  have hg0 : aeval t g ≠ 0 := fun h0 => by
    rw [h0, map_zero] at boolean_component_weight
    exact zero_ne_one boolean_component_weight
  have hinv : (aeval t g)⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, boolean_component_weight, inv_one])
  have hm := mul_mem hinv h1
  rwa [← mul_assoc, inv_mul_cancel₀ hg0, one_mul] at hm

theorem exists_integral_multiple_mod_irreducible (hfin : FiniteDimensional k⟮t⟯ K) {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : x ∈ integral_closure_set_valuation_transcendence_main k K t P) :
    ∃ b : k[X], ¬ P ∣ b ∧ IsIntegral (Algebra.adjoin k ({t} : Set K)) (aeval t b * x) := by
  obtain ⟨g, hg, hint⟩ := integral_clearing_denominator_transcendental_adjoin_integrality hfin x
  obtain ⟨n, b, hb, rfl⟩ := WfDvdMonoid.max_power_factor hg hP
  refine ⟨b, hb, (holds_valuation_transcendence_main k K t _).mp fun O hk t_in_o => ?_⟩
  have hgx : aeval t (P ^ n * b) * x ∈ O := (holds_valuation_transcendence_main k K t _).mpr hint O hk t_in_o
  by_cases hlt : O.valuation (aeval t P) < 1
  · exact mul_mem (irreducible_polynomial_valuation_ratio.aeval_t_in_adjoin_t hk t_in_o b) (hx O ⟨hk, t_in_o, hlt⟩)
  · have h1 : O.valuation (aeval t P) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).mpr (irreducible_polynomial_valuation_ratio.aeval_t_in_adjoin_t hk t_in_o P)) (not_lt.mp hlt)
    have e : aeval t (P ^ n * b) * x = aeval t P ^ n * (aeval t b * x) := by
      rw [map_mul, map_pow]
      ring
    rw [← O.valuation_le_one_iff] at hgx ⊢
    rwa [e, Valuation.map_mul, Valuation.map_pow, h1, one_pow, one_mul] at hgx

theorem trace_mul_aeval_commutes (s x : K) (b : k[X]) :
    (Algebra.trace k⟮t⟯ K (s * (aeval t b * x)) : K) = aeval t b * Algebra.trace k⟮t⟯ K (s * x) := by
  have hb : aeval t b = algebraMap k⟮t⟯ K (aeval (AdjoinSimple.gen k t) b) := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [hb, mul_left_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  rfl

theorem kaehler_trace_equivalence_implication : secondary_implication_valuation_transcendence_main := by
  intro hD k K _ _ _ _ t s ht hfin
  constructor
  · intro hreg f hf
    refine coprime_denominator_adjoin ht fun P hP => ?_
    have hloc := (hD k K t P ht hfin hP s).mp fun O hO => hreg O hO.1 hO.2.1
    exact hloc f fun O hO => (holds_valuation_transcendence_main k K t f).mpr hf O hO.1 hO.2.1
  · intro pred_trace O hk t_in_o
    by_cases hP : ∃ P : k[X], Irreducible P ∧ O.valuation (aeval t P) < 1
    · obtain ⟨P, hP, hlt⟩ := hP
      refine (hD k K t P ht hfin hP s).mpr (fun x hx => ?_) O ⟨hk, t_in_o, hlt⟩
      obtain ⟨b, hb, hint⟩ := exists_integral_multiple_mod_irreducible hfin hP hx
      have hmem := pred_trace _ hint
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
      obtain ⟨a, ha⟩ := hmem
      refine ⟨a, b, hb, ?_⟩
      have corollary_Q : aeval t b ≠ 0 := fun h0 => hb (transcendental_aeval_eq_zero ht h0 ▸ dvd_zero P)
      rw [trace_mul_aeval_commutes] at ha
      rw [eq_div_iff corollary_Q, mul_comm]
      exact ha.symm
    · push Not at hP
      have hs := integral_element_in_valuation_ring_transcendental_adjoin_integrality hfin hk t_in_o (fun P hP' => not_lt.mpr (hP P hP')) s
      exact Submodule.subset_span ⟨s, hs, t, t_in_o, rfl⟩

end kaehler_trace_equivalence_heights_valuations_kahler

open bounded_height_framework.valuation_transcendence_main in
theorem kaehler_trace_equivalence_holds : kaehler_trace_equivalence_heights_valuations_kahler :=
  kaehler_trace_equivalence_heights_valuations_kahler.kaehler_trace_equivalence_implication (main_theorem_module_valuation_transcendence_main valuation_subring_uniformizer_main main_result_66 kaehler_differential_valuation_characterization_holds main_result_valuation_transcendence_main_3
    ramification_not_divide_discriminant_instance main_result_valuation_transcendence_main_2)

end valuation_height_bounds_3.heights_valuations_kahler
