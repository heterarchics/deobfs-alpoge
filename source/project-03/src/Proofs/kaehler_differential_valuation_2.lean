module
public import Proofs.valuation_trace_equivalence
public import Proofs.kaehler_differential_transcendental

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
namespace transcendental_degree_one_fundamentals

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem transcendental_degree_one (t : K) (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) := by
    refine ((algebraicIndependent_singleton_iff ()).2 ht).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm

theorem uniformizer_transcendental_transcendental_degree_one_fundamentals {O : ValuationSubring K} {π : K} (hO : valuation_subring_contains_base k K O)
    (hπ : is_uniformizer_valuation_transcendence_main K O π) : Transcendental k π := by
  intro halg
  let A : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have hinv : π⁻¹ ∈ O := Subalgebra.inv_mem_of_algebraic (A := A) (x := ⟨π, hπ.1⟩) halg
  have hlt : O.valuation 1 < 1 :=
    (hπ.2.2 1 O.one_mem).2 ⟨π⁻¹, hinv, (mul_inv_cancel₀ hπ.2.1).symm⟩
  rw [map_one] at hlt
  exact lt_irrefl _ hlt

theorem kaehler_differential_proportional {t u : K}
    (h : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K t) :
    KaehlerDifferential.D k K u = kaehler_differential_ratio_valuation_transcendence_main k K t u • KaehlerDifferential.D k K t := by
  simp only [kaehler_differential_ratio_valuation_transcendence_main, h, ↓reduceDIte]
  exact h.choose_spec

theorem basis_unit_repr (b : Module.Basis Unit K Ω[K⁄k]) (w : Ω[K⁄k]) : w = b.repr w () • b () := by
  conv_lhs => rw [← b.sum_repr w]
  simp

end transcendental_degree_one_fundamentals

open transcendental_degree_one_fundamentals in
theorem kaehler_differential_valuation_characterization_holds : transcendental_degree_one_fundamentals := by
  intro hderiv k K _ _ _ _ t ht hfin O π hO hπ s
  have pred_trace := transcendental_degree_one t ht hfin
  obtain ⟨monomial_eval_polynomial_representation_degree, hbt⟩ := kaehler_differential_basis.field_linear_independent_basis pred_trace t ht
  obtain ⟨h_wronskian_pair, hbx_2⟩ := kaehler_differential_basis.field_linear_independent_basis pred_trace π (uniformizer_transcendental_transcendental_degree_one_fundamentals hO hπ)
  have hdt : KaehlerDifferential.D k K t ≠ 0 := hbt ▸ monomial_eval_polynomial_representation_degree.ne_zero ()
  have v_d_pi_eq_mu : KaehlerDifferential.D k K π ≠ 0 := hbx_2 ▸ h_wronskian_pair.ne_zero ()
  have hq : KaehlerDifferential.D k K π = kaehler_differential_ratio_valuation_transcendence_main k K t π • KaehlerDifferential.D k K t :=
    kaehler_differential_proportional ⟨monomial_eval_polynomial_representation_degree.repr _ (), hbt ▸ basis_unit_repr monomial_eval_polynomial_representation_degree _⟩
  have zero_character_bounded_denominator : kaehler_differential_ratio_valuation_transcendence_main k K t π ≠ 0 := by
    intro h
    rw [h, zero_smul] at hq
    exact v_d_pi_eq_mu hq
  have hu : ∀ u : K, KaehlerDifferential.D k K u = kaehler_differential_ratio_valuation_transcendence_main k K π u • KaehlerDifferential.D k K π :=
    fun u => kaehler_differential_proportional ⟨h_wronskian_pair.repr _ (), hbx_2 ▸ basis_unit_repr h_wronskian_pair _⟩
  have key : ∀ w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u},
      ∃ r ∈ O, w = r • KaehlerDifferential.D k K π := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨c, hc, u, hu', rfl⟩ := hw
      exact ⟨c * kaehler_differential_ratio_valuation_transcendence_main k K π u, mul_mem hc (hderiv k K t ht hfin O π hO hπ u hu'),
        by rw [hu u, smul_smul]⟩
    | zero => exact ⟨0, O.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, add_mem ha hb, (add_smul _ _ _).symm⟩
    | smul a x _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨algebraMap k K a * b, mul_mem (hO a) hb, by rw [algebra_compatible_smul K a, smul_smul]⟩
  constructor
  · intro hreg
    obtain ⟨r, hr, hsr⟩ := key _ hreg
    rw [hq, smul_smul] at hsr
    rw [smul_left_injective K hdt hsr, mul_div_cancel_right₀ _ zero_character_bounded_denominator]
    exact hr
  · intro h
    refine Submodule.subset_span ⟨s / kaehler_differential_ratio_valuation_transcendence_main k K t π, h, π, hπ.1, ?_⟩
    rw [hq, smul_smul, div_mul_cancel₀ _ zero_character_bounded_denominator]

end bounded_height_framework.valuation_transcendence_main
