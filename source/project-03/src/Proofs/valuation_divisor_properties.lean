module
public import Proofs.transcendental_valuation_approximation

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace valuation_derivation_degree.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]
open transcendental_valuation_approximation WithZero

theorem exists_element_satisfying_property_valuation_derivation_degree : ∃ t : F, transcendental_extension_transcendental_valuation_approximation_2 k t := (transcendental_extension_class_valuation_derivation_degree.ex (k := k) (F := F)).imp fun _ h => ⟨h.1⟩

theorem valuation_of_element (f : F) (P : place_type_measure_minkowski_constructions k F) : monomial_weight k f P = P.valuation_log_val f := by
  have : (Function.support fun P : place_type_measure_minkowski_constructions k F => P.valuation_log_val f).Finite := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp [place_type_measure_minkowski_constructions.valuation_log_val]
    obtain ⟨t, h⟩ := exists_element_satisfying_property_valuation_derivation_degree (k := k) (F := F)
    obtain ⟨D, hD⟩ := h.exists_divisor_for_nonzero_element hf
    exact D.hasFiniteSupport.subset fun P hP e => hP (by simp [place_type_measure_minkowski_constructions.valuation_log_val, hD P, e])
  rw [monomial_weight, dif_pos this]
  rfl

theorem valuation_nonzero_is_positive {f : F} (hf : f ≠ 0) : valuation_exponential_bound_transcendental_valuation_approximation_2 f (monomial_weight k f) := fun P => by rw [valuation_of_element, P.v_as_polynomial_in_V hf]

theorem valuation_of_zero_is_zero_valuation_derivation_degree : monomial_weight k (0 : F) = 0 := Finsupp.ext fun P => by simp [valuation_of_element, place_type_measure_minkowski_constructions.valuation_log_val]

theorem valuation_nonzero_inverse {f : F} (hf : f ≠ 0) : height_valuation_identity f (monomial_weight k f)⁻ := approx_neg_D_join_zero (valuation_nonzero_is_positive hf)

theorem divisor_eq_of_degree_le {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) (hd : E.degree ≤ D.degree) : D = E := by
  obtain ⟨y, e⟩ := transcendental_valuation_approximation.nonneg_finsupp_decomposition (sub_nonneg.2 h) (N := 0) (le_antisymm (by
    rw [map_sub]; simpa using hd) (finsupp_nonneg_degree_nonneg (sub_nonneg.2 h)))
  exact (sub_eq_zero.1 (by simpa using e)).symm

theorem p_adic_val_times_p_pow_m {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : monomial_weight k (f * g) = monomial_weight k f + monomial_weight k g := Finsupp.ext fun P => by
  simp only [Finsupp.add_apply, valuation_of_element, P.valuation_mul_brunn_minkowski_lattice hf hg]

theorem valuation_pow_valuation_derivation_degree (f : F) (n : ℤ) : monomial_weight k (f ^ n) = n • monomial_weight k f := Finsupp.ext fun P => by
  simp only [Finsupp.smul_apply, valuation_of_element, P.valuation_pow_additive_valuation_derivation_degree, smul_eq_mul]

theorem valuation_zero_iff_algebraic {f : F} : monomial_weight k f = 0 ↔ f ∈ Set.range (algebraMap k F) := by
  refine ⟨fun h => by_contra fun c => ?_, by
    rintro ⟨a, rfl⟩; exact Finsupp.ext fun P => by simp [valuation_of_element, P.valuation_base_field_trivial]⟩
  obtain ⟨P, hP⟩ := exists_place_over_prime (transcendental_iff_not_in_range.2 c) 0
  rw [map_zero, sub_zero, valuation_nonzero_is_positive (fun e => c ⟨0, by simp [e]⟩) P, h] at hP
  simp at hP

theorem transcendental_positive_degree {t : F} (ht : Transcendental k t) : (monomial_weight k t)⁺.degree = finrank k⟮t⟯ F := by
  have h := (transcendental_extension_transcendental_valuation_approximation_2.mk ht).inv_2
  rw [adjoin_eq_finrank_of_mutual_membership (y := t⁻¹) (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹))
    (inv_mem (mem_adjoin_simple_self k t)), ← h.transcendental_negative_degree (approx_neg_D_join_zero (approx_inv_neg_D
      (valuation_nonzero_is_positive fun e : t = 0 => ht (e ▸ isAlgebraic_zero)))), neg_neg]
  rfl

theorem transcendental_negative_degree {t : F} (ht : Transcendental k t) : (monomial_weight k t)⁻.degree = finrank k⟮t⟯ F := (transcendental_extension_transcendental_valuation_approximation_2.mk ht).transcendental_negative_degree (valuation_nonzero_inverse fun e => ht (e ▸ isAlgebraic_zero))

theorem valuation_degree_zero (f : F) : (monomial_weight k f).degree = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [valuation_of_zero_is_zero_valuation_derivation_degree, map_zero]
  · exact exists_element_satisfying_property_valuation_derivation_degree.elim fun _ h => h.associated_divisor_has_degree_zero (valuation_nonzero_is_positive hf)

theorem divisor_mem_iff_exists_valuation {D : derivation_structure_standard_etale_charts k F} : D ∈ valuation_span_submodule k F ↔ ∃ f : F, f ≠ 0 ∧ monomial_weight k f = D := by
  have one : monomial_weight k (1 : F) = 0 := valuation_zero_iff_algebraic.2 ⟨1, map_one _⟩
  refine ⟨fun h => ?_, fun ⟨f, _, h⟩ => Submodule.subset_span ⟨f, h⟩⟩
  induction h using Submodule.span_induction with
  | mem D h =>
    obtain ⟨f, rfl⟩ := h
    rcases eq_or_ne f 0 with rfl | e
    exacts [⟨1, one_ne_zero, one.trans valuation_of_zero_is_zero_valuation_derivation_degree.symm⟩, ⟨f, e, rfl⟩]
  | zero => exact ⟨1, one_ne_zero, one⟩
  | add D E _ _ h h' =>
    obtain ⟨f, pair_zero_eq_encode_decode_state, rfl⟩ := h
    obtain ⟨g, g_at_base, rfl⟩ := h'
    exact ⟨f * g, mul_ne_zero pair_zero_eq_encode_decode_state g_at_base, p_adic_val_times_p_pow_m pair_zero_eq_encode_decode_state g_at_base⟩
  | smul n D _ h =>
    obtain ⟨f, pair_zero_eq_encode_decode_state, rfl⟩ := h
    exact ⟨f ^ n, zpow_ne_zero _ pair_zero_eq_encode_decode_state, valuation_pow_valuation_derivation_degree f n⟩

theorem mem_divisor_module_iff {D : derivation_structure_standard_etale_charts k F} {f : F} (hf : f ≠ 0) : f ∈ bounded_element_submodule D ↔ 0 ≤ monomial_weight k f + D := by
  rw [mem_bounded_iff_valuation_lower_bound hf, Finsupp.le_def]
  exact forall_congr' fun P => by
    rw [Finsupp.add_apply, valuation_of_element, Finsupp.zero_apply, neg_le_iff_add_nonneg', add_comm]

instance divisor_module_finite_dimensional (D : derivation_structure_standard_etale_charts k F) : FiniteDimensional k (bounded_element_submodule D) := exists_element_satisfying_property_valuation_derivation_degree.elim fun _ h => h.finite_dimensional_extension_adjoin_eval_coefficients D

theorem negative_degree_divisor_is_bot {D : derivation_structure_standard_etale_charts k F} (hD : D.degree < 0) : bounded_element_submodule D = ⊥ := exists_element_satisfying_property_valuation_derivation_degree.elim fun _ h => h.negative_degree_divisor_is_bot hD

theorem zero_divisor_content_one : bounded_dimension (0 : derivation_structure_standard_etale_charts k F) = 1 := by
  obtain ⟨t, h⟩ := exists_element_satisfying_property_valuation_derivation_degree (k := k) (F := F)
  have a := h.v_bound_le_degree_plus_one (D := 0) (by simp)
  have b := plus_two_bounded_by_l (D := (0 : derivation_structure_standard_etale_charts k F)) (s := fun _ : Unit => (1 : F))
    (linearIndependent_unique_iff.2 one_ne_zero) fun _ => mem_bounded_iff_valuation_bound.2 fun P => by simp
  simp only [map_zero, zero_add, Fintype.card_unique] at a b
  omega

theorem v_bound_le_degree_plus_one {D : derivation_structure_standard_etale_charts k F} (hD : -1 ≤ D.degree) : (bounded_dimension D : ℤ) ≤ D.degree + 1 := exists_element_satisfying_property_valuation_derivation_degree.elim fun _ h => h.v_bound_le_degree_plus_one hD

theorem degree_change_by_polynomial (D : derivation_structure_standard_etale_charts k F) (P : place_type_measure_minkowski_constructions k F) :
    bounded_dimension (D - scaled_base_point P) ≤ bounded_dimension D ∧ bounded_dimension D ≤ bounded_dimension (D - scaled_base_point P) + 1 := exists_element_satisfying_property_valuation_derivation_degree.elim fun _ h => h.degree_change_by_polynomial D P

theorem v_bound_sub_effective_divisor (D : derivation_structure_standard_etale_charts k F) {E : derivation_structure_standard_etale_charts k F} (hE : 0 ≤ E) :
    (bounded_dimension D : ℤ) ≤ bounded_dimension (D - E) + E.degree := exists_element_satisfying_property_valuation_derivation_degree.elim fun _ h => h.v_bound_sub_effective_divisor D hE

theorem v_bound_add_principal_invariant {D : derivation_structure_standard_etale_charts k F} (hD : D ∈ valuation_span_submodule k F) (E : derivation_structure_standard_etale_charts k F) : bounded_dimension (E + D) = bounded_dimension E := by
  obtain ⟨f, pair_zero_eq_encode_decode_state, rfl⟩ := divisor_mem_iff_exists_valuation.1 hD
  rw [← sub_neg_eq_add, bounded_dimension, module_shift_by_divisor_map_mul_left (inv_ne_zero pair_zero_eq_encode_decode_state) (approx_inv_neg_D (valuation_nonzero_is_positive pair_zero_eq_encode_decode_state))]
  exact (Submodule.equivMapOfInjective _ (mul_right_injective₀ (inv_ne_zero pair_zero_eq_encode_decode_state)) _).finrank_eq.symm

theorem degree_zero_vpos_implies_special {D : derivation_structure_standard_etale_charts k F} (hD : D.degree = 0) (h : 0 < bounded_dimension D) : D ∈ valuation_span_submodule k F := by
  obtain ⟨f, hf, pair_zero_eq_encode_decode_state⟩ := (Submodule.ne_bot_iff (bounded_element_submodule D)).1 fun e => by
    rw [bounded_dimension, e, finrank_bot] at h; exact h.false
  have := divisor_eq_of_degree_le ((mem_divisor_module_iff pair_zero_eq_encode_decode_state).1 hf) (by rw [map_add, valuation_degree_zero, hD, map_zero, add_zero])
  rw [eq_neg_of_add_eq_zero_right this.symm]
  exact neg_mem (Submodule.subset_span ⟨f, rfl⟩)

theorem nonneg_finsupp_decomposition {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) {N : ℕ} (hN : D.degree = N) :
    ∃ y : Fin N → X, D = ∑ j, Finsupp.single (y j) 1 := transcendental_valuation_approximation.nonneg_finsupp_decomposition hD hN

theorem finsupp_antisymm_of_le_degree {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) (hd : E.degree ≤ D.degree) :
    D = E := divisor_eq_of_degree_le h hd

theorem polys_eval_finite_preimage {t : F} (ht : Transcendental k t) {S : Set k} (hS : S.Finite) :
    {P : place_type_measure_minkowski_constructions k F | P.ev t ∈ S}.Finite := (transcendental_extension_transcendental_valuation_approximation_2.mk ht).polys_eval_finite_preimage hS

theorem polys_coeff_ne_one_finite {f : F} (hf : f ≠ 0) : {P : place_type_measure_minkowski_constructions k F | P.1 f ≠ 1}.Finite := (monomial_weight k f).hasFiniteSupport.subset fun P hP e => hP (by rw [valuation_nonzero_is_positive hf P, e]; rfl)

theorem algebraically_closed_val_divisor_equiv {t : F} (ht : k⟮t⟯ = ⊤) : ∃ e : Option k ≃ place_type_measure_minkowski_constructions k F, (e none).valuation_log_val t = -1 ∧
    ∀ a, monomial_weight k (t - algebraMap k F a) = scaled_base_point (e (some a)) - scaled_base_point (e none) := by
  classical
  have tr : Transcendental k t := fun c => by
    obtain ⟨u, h, -⟩ := transcendental_extension_class_valuation_derivation_degree.ex (k := k) (F := F)
    have : k⟮t⟯ ≤ algebraicClosure k F := adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 c)
    exact h (mem_algebraicClosure_iff.1 (this (ht ▸ mem_top)))
  have one : ∀ a : k, finrank k⟮t - algebraMap k F a⟯ F = 1 := fun a => by
    rw [adjoin_eq_finrank_of_mutual_membership (y := t) (sub_mem (mem_adjoin_simple_self k t) (IntermediateField.algebraMap_mem _ a)) (by
      simpa using add_mem (mem_adjoin_simple_self k (t - algebraMap k F a)) (IntermediateField.algebraMap_mem _ a)),
      ht, IntermediateField.finrank_top]
  have sg : ∀ D : derivation_structure_standard_etale_charts k F, 0 ≤ D → D.degree = (1 : ℕ) → ∃ P, D = scaled_base_point P := fun D h1 h2 =>
    (nonneg_finsupp_decomposition h1 h2).elim fun y e => ⟨y 0, by simpa using e⟩
  have ta := fun a => (transcendental_sub_algebra_map ⟨tr⟩ a).tr
  have n0 : ∀ a, t - algebraMap k F a ≠ 0 := fun a e => ta a (e ▸ isAlgebraic_zero)
  choose z hz using fun a => sg _ (posPart_nonneg _) ((transcendental_positive_degree (ta a)).trans (congrArg _ (one a)))
  choose w hw using fun a => sg _ (negPart_nonneg _) ((transcendental_negative_degree (ta a)).trans (congrArg _ (one a)))
  have smul_zero_is_zero : ∀ a P, P = z a ↔ P.1 (t - algebraMap k F a) < 1 := fun a P => by
    have := DFunLike.congr_fun (hz a) P
    rw [← P.valuation_of_over_prime_positive (n0 a), ← valuation_of_element]
    change max (monomial_weight k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have power_2 : ∀ a P, P = w a ↔ 1 < P.1 t := fun a P => by
    have := DFunLike.congr_fun (hw a) P
    rw [show 1 < P.1 t ↔ 1 < P.1 (t - algebraMap k F a) from ⟨fun e => by
      rwa [P.1.map_sub_eq_of_lt_left ((valuation_algebra_map_le_one_transcendental_valuation_approximation_2 P a).trans_lt e)], fun e => not_le.1 fun c =>
        e.not_ge (P.1.map_sub_le c (valuation_algebra_map_le_one_transcendental_valuation_approximation_2 P a))⟩, ← not_le, ← P.valuation_le_one_implies_int_val_nonneg, ← valuation_of_element, not_le]
    change max (-monomial_weight k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have le : ∀ a, (z a).1 t ≤ 1 := fun a => by
    simpa using (z a).1.map_add_le ((smul_zero_is_zero a _).1 rfl).le (valuation_algebra_map_le_one_transcendental_valuation_approximation_2 _ a)
  have generator_difference : ∀ a, monomial_weight k (t - algebraMap k F a) = scaled_base_point (z a) - scaled_base_point (w 0) := fun a => by
    rw [(power_2 a _).2 ((power_2 0 _).1 rfl), ← hz, ← hw, posPart_sub_negPart]
  refine ⟨Equiv.ofBijective (fun o => o.elim (w 0) z) ⟨?_, fun P => ?_⟩, ?_, generator_difference⟩
  · rintro (_ | a) (_ | b) e
    · rfl
    · exact absurd ((power_2 0 _).1 e.symm) (le b).not_gt
    · exact absurd ((power_2 0 _).1 e) (le a).not_gt
    · exact congrArg _ (((z b).ev_eq_section_hom ((smul_zero_is_zero a _).1 e.symm)).symm.trans ((z b).ev_eq_section_hom ((smul_zero_is_zero b _).1 rfl)))
  · rcases le_or_gt (P.1 t) 1 with c | c
    exacts [⟨some _, ((smul_zero_is_zero _ P).2 (P.ring_hom_to_spec_construction c)).symm⟩, ⟨none, ((power_2 0 P).2 c).symm⟩]
  · have := DFunLike.congr_fun (generator_difference 0) (w 0)
    have ne : z 0 ≠ w 0 := fun e => (le 0).not_gt ((power_2 0 _).1 e)
    change (w 0).valuation_log_val t = -1
    simpa [valuation_of_element, ne] using this

end valuation_derivation_degree.V

end
