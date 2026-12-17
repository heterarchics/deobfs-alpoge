import Proofs.ramsey_tower_bound
import Proofs.field_valuation_structure

namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2 linear_recurrence_and_polynomial_bounds valuation_derivation_degree.V Module NumberField IsDedekindDomain IntermediateField Filter

def height_one_spectrum_bound_property (A : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F)
  (S : Finset (HeightOneSpectrum (𝓞 F))), 2 ≤ C.genus_2 → C.good_outside_finset S →
    exists_bounded_irreducible_poly F C.field (8 * C.genus_2 - 8) (A (C.genus_2 + finrank ℚ F) * conductor_bound F S)

theorem alg_closed_extension_implies_bound {k L : Type} [Field k] [Field L] [Algebra k L] {g : ℕ} (h : transcendental_growth_condition k L g) : transcendental_extension_class_valuation_derivation_degree k L :=
  ⟨h.1.imp fun φ hφ => ⟨(h.2 φ hφ).1, (h.2 φ hφ).2.1⟩⟩

theorem alg_closed_degree_equals_g (analytic_factorization_through_s : transcendental_valuation_structure) {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {g : ℕ}
    (h : transcendental_growth_condition k L g) : valuation_derivation_degree.V.genus_2 k L = g := by
  have := alg_closed_extension_implies_bound h
  obtain ⟨φ, hφ⟩ := h.1
  obtain ⟨tr, fin, ev⟩ := h.2 φ hφ
  obtain ⟨N, hN⟩ := canonical_galois_element_satisfies_property (k := k) (F := L)
  obtain ⟨m, hm, sigma_tendsto_at_top⟩ := (ev.and (eventually_ge_atTop N.toNat)).exists
  have ne : φ ≠ 0 := fun e => tr (e ▸ isAlgebraic_zero)
  have deg : (m • (monomial_weight k φ)⁻).degree = (m * finrank k⟮φ⟯ L : ℕ) := by simp [transcendental_negative_degree tr]
  have key (P : place_type_measure_minkowski_constructions k L) (f : L) : P.1.valuationSubring.valuation f ≤ max 1 (P.1.valuationSubring.valuation φ) ^ m ↔
      P.1 f ≤ WithZero.exp ((m • (monomial_weight k φ)⁻) P) := by
    have e := Valuation.isEquiv_valuation_valuationSubring P.1
    have d : (monomial_weight k φ)⁻ P = max (-P.valuation_log_val φ) 0 := by simp [negPart_def, valuation_of_element]
    rw [Finsupp.smul_apply, d]
    rcases le_total 0 (P.valuation_log_val φ) with o | o
    · rw [max_eq_left (e.le_one_iff_le_one.1 ((P.valuation_le_one_implies_int_val_nonneg φ).1 o)), max_eq_right (neg_nonpos.2 o), one_pow,
        ← e.le_one_iff_le_one, smul_zero, WithZero.exp_zero]
    · have : 1 ≤ P.1 φ := by rw [P.v_as_polynomial_in_V ne, ← WithZero.exp_zero, WithZero.exp_le_exp]; exact neg_nonneg.2 o
      rw [max_eq_right (e.one_le_iff_one_le.1 this), max_eq_left (neg_nonneg.2 o), ← map_pow, ← e, map_pow, P.v_as_polynomial_in_V ne,
        WithZero.exp_nsmul]
  have eq : integral_pair_set k φ m = bounded_element_submodule (m • (monomial_weight k φ)⁻) := by
    ext f
    rw [(analytic_factorization_through_s k L ⟨φ, tr, fin⟩ φ tr).2.2.2.1, mem_bounded_iff_valuation_bound]
    refine ⟨fun a P => (key P f).1 (a _ fun c => (P.valuation_le_one_implies_int_val_nonneg _).1 (P.valuation_base_field_trivial c).ge), fun a W hW => ?_⟩
    by_cases top : W = ⊤
    · exact ((W.valuation_le_one_iff f).2 (top ▸ trivial)).trans (one_le_pow₀ (le_max_left _ _))
    obtain ⟨P, hP⟩ := valuation_subring_gives_place W top hW
    obtain rfl : W = P.1.valuationSubring := by ext; exact hP _
    exact (key P f).2 (a P)
  have pos : 0 < finrank k⟮φ⟯ L := finrank_pos
  have := hN (m • (monomial_weight k φ)⁻) (by rw [deg]; have := Nat.le_mul_of_pos_right m pos; omega)
  rw [deg, bounded_dimension, ← eq] at this
  omega

theorem constructible_set_conclusion_bundle.subtype_structure_instance (T : constructible_set_conclusion_bundle) {F : Type} [Field F] [NumberField F] (C : smooth_proper_integral_curve F) : ∃ (L : Type) (_ : Field L)
    (_ : Algebra C.field L) (_ : Algebra (AlgebraicClosure F) L) (_ : Algebra F L) (_ : IsScalarTower F C.field L)
    (_ : IsScalarTower F (AlgebraicClosure F) L), Algebra.IsPushout F C.field (AlgebraicClosure F) L ∧
      transcendental_extension_class_valuation_derivation_degree (AlgebraicClosure F) L ∧ valuation_derivation_degree.V.genus_2 (AlgebraicClosure F) L = C.genus_2 ∧ ∀ l : HeightOneSpectrum (𝓞 F),
        C.has_smooth_proper_model (l.valuation F).valuationSubring → exists_good_base_change C.field (AlgebraicClosure F) L l := by
  obtain ⟨fn, -, gen, -⟩ := T.feasible_set_def F C
  obtain ⟨L, _, _, _, _, _, _, top⟩ := T.join_field_ranges F C.field (AlgebraicClosure F)
  have up := T.field_ext_valuation_transfer F C.field _ L fn inferInstance top _ gen
  refine ⟨L, _, _, _, _, ‹_›, ‹_›, (T.pushout_preserves F C.field _ L fn inferInstance top).1, alg_closed_extension_implies_bound up,
    alg_closed_degree_equals_g T.standard up, fun l good => ?_⟩
  obtain ⟨index_degree, sum_type_with_bool_pair, _, _, _, _, W, ρ, τ, x, surjective_cover, truncation_roundtrip, const, base, low, ⟨y, hy⟩, tr, deg, span⟩ :=
    T.valuation_subring_extensions F C.field _ L _ _ top gen ((T.finite_place_correspondence_property F C _ _ (T.valuation_subring_of_field_extension F l)).1 good)
  let R : extension_data_valuation_ring_integral_closure (AlgebraicClosure F) L index_degree sum_type_with_bool_pair := ⟨W, ρ, τ, surjective_cover, (T.pullback_valuation_subring L sum_type_with_bool_pair W ρ ⊤ surjective_cover).1, truncation_roundtrip, const⟩
  have res (f : W) : R.reduce_element f = ρ f := extension_data_valuation_ring_integral_closure.coeff_coe_subtype (R := R) f
  refine ⟨index_degree, sum_type_with_bool_pair, _, _, _, ‹_›, alg_closed_extension_implies_bound low, R, fun a => (base a).trans (T.valuation_subring_of_field_extension F l a).symm,
    ⟨y, hy ▸ ⟨x.2, (res x).symm ▸ tr, (res x).symm ▸ deg⟩⟩,
    (alg_closed_degree_equals_g T.standard up).trans (alg_closed_degree_equals_g T.standard low).symm, top_unique (span.ge.trans ?_)⟩
  refine adjoin.mono _ _ _ ?_
  rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
  exact ⟨a, (congrArg R.reduce_element ha).trans (res f)⟩

theorem sequence_property_from_growth_bound (T : constructible_set_conclusion_bundle) {A : ℕ → ℕ} (h : ∀ g d, 2 ≤ g → bounded_relation_property_linear_recurrence_and_polynomial_bounds g d (A (g + d))) : height_one_spectrum_bound_property A := by
  intro F _ _ C S two good
  obtain ⟨L, _, _, _, _, _, _, push, fn, gen, red⟩ := T.subtype_structure_instance C
  exact h _ _ two F rfl _ L push fn gen S fun l hl => red l (good l hl)

theorem conjecture_implication (T : constructible_set_conclusion_bundle) (h : bounded_irreducible_polynomials_exist) : finite_classification := by
  intro F _ _ S g two
  obtain ⟨B, hB⟩ := h F g S two
  obtain ⟨n, C, -, hC⟩ := T.classes F B fun G => FractionRing (MvPolynomial (Fin 2) F ⧸ Ideal.span {G.1})
  refine ⟨n, C, fun C' gen good => ?_⟩
  obtain ⟨L, _, _, _, _, _, _, push, fn, bounded_annihilator_existence, red⟩ := T.subtype_structure_instance C'
  obtain ⟨G, mem, -, e⟩ := hB _ L push fn (bounded_annihilator_existence.trans gen) fun l hl => red l (good l hl)
  exact hC C' ⟨G, mem⟩ e

end bounded_height_framework.smooth_proper_integral_curve
