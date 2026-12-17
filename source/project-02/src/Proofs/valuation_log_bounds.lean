import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace main_theorem_46

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem antitone_ineq_nnreal {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : neg_log x ≤ neg_log y ↔ y ≤ x := by
  unfold neg_log
  rw [neg_le_neg_iff, Real.log_le_log_iff (by exact_mod_cast hy) (by exact_mod_cast hx)]
  exact NNReal.coe_le_coe

theorem injective_nnreal {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) (h : neg_log x = neg_log y) : x = y :=
  le_antisymm ((antitone_ineq_nnreal hy hx).1 h.ge) ((antitone_ineq_nnreal hx hy).1 h.le)

theorem max_one_min_zero_identity {x : ℝ≥0} (hx : 0 < x) : neg_log (max 1 x) = min 0 (neg_log x) := by
  rcases le_total 1 x with h | h
  · rw [max_eq_right h, min_eq_right]
    simpa [valuation_one_eq_zero_reduced_basis_valuation] using (antitone_ineq_nnreal hx one_pos).2 h
  · rw [max_eq_left h, valuation_one_eq_zero_reduced_basis_valuation, min_eq_left]
    simpa [valuation_one_eq_zero_reduced_basis_valuation] using (antitone_ineq_nnreal one_pos hx).2 h

theorem equiv_val_eq {N : finite_intermediate_fields L t} {b b' : ring_hom_data L t} (h : ring_hom_data.equivalent_characters N b b') :
    b.stdBasis_x N = b'.stdBasis_x N := by
  unfold ring_hom_data.stdBasis_x
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

theorem carrier_contains_t (N : finite_intermediate_fields L t) : t ∈ N.1 :=
  N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩

theorem valuation_span_bound_valuation_log_cubed_bound (N : finite_intermediate_fields L t) (b : Valuation Ω ℝ≥0) (hb : ∀ c : L, b (algebraMap L Ω c) ≤ 1)
    (S : Finset N.1) {f : N.1} (hf : f ∈ Submodule.span L (S : Set N.1)) :
    b f ≤ S.sup fun a => b a := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact Finset.le_sup (f := fun a : N.1 => b a) hx
  | zero => simp
  | add x y _ _ hx hy =>
    calc b ((x + y : N.1) : Ω) = b ((x : Ω) + y) := rfl
      _ ≤ max (b x) (b y) := b.map_add _ _
      _ ≤ _ := max_le hx hy
  | smul c x _ hx =>
    calc b ((c • x : N.1) : Ω) = b (algebraMap L Ω c * x) := by
          rw [← Algebra.smul_def]; rfl
      _ = b (algebraMap L Ω c) * b x := b.map_mul _ _
      _ ≤ 1 * b x := mul_le_mul_of_nonneg_right (hb c) zero_le
      _ = b x := one_mul _
      _ ≤ _ := hx


theorem adjoin_singleton_top (_h : transcendental_extension_setup L t) :
    IntermediateField.adjoin L {(⟨t, carrier_contains_t finite_intermediate_fields.app_bot⟩ : (finite_intermediate_fields.app_bot : finite_intermediate_fields L t).1)} = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : (y : Ω) ∈ (⊥ : IntermediateField L⟮t⟯ Ω) := y.2
  rw [IntermediateField.mem_bot] at hy
  obtain ⟨x, hx⟩ := hy
  let ι : (finite_intermediate_fields.app_bot : finite_intermediate_fields L t).1 →ₐ[L] Ω :=
    { toRingHom := (finite_intermediate_fields.app_bot : finite_intermediate_fields L t).1.val.toRingHom, commutes' := fun _ => rfl }
  have is_unit_preserved_under_ring_map := IntermediateField.adjoin_map L
    {(⟨t, carrier_contains_t finite_intermediate_fields.app_bot⟩ : (finite_intermediate_fields.app_bot : finite_intermediate_fields L t).1)} ι
  rw [Set.image_singleton] at is_unit_preserved_under_ring_map
  have hx' : (y : Ω) ∈ IntermediateField.adjoin L {ι ⟨t, carrier_contains_t finite_intermediate_fields.app_bot⟩} := by
    rw [← hx]
    change (x : Ω) ∈ IntermediateField.adjoin L {t}
    exact x.2
  rw [← is_unit_preserved_under_ring_map, IntermediateField.mem_map] at hx'
  obtain ⟨z, hz, hzy⟩ := hx'
  have : z = y := Subtype.ext (show (z : Ω) = y from hzy)
  exact this ▸ hz

theorem unbounded_mordell_solutions (extended_scheme_structure_instance : main_prop_structure) (h : transcendental_extension_setup L t) :
    finite_dg_structure (fun b : ring_hom_data L t => neg_log (max 1 (b.1 t))) ∧
      step_mean (fun b : ring_hom_data L t => neg_log (max 1 (b.1 t))) = -1 := by
  have diophantine_approximation_property_matrix_quadratic_form_bounds := extended_scheme_structure_instance.local_existence_main h
  have group_action_orbit_separation := extended_scheme_structure_instance.def_X
  obtain ⟨hc, π, -, -, hlg, hψ, -⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.nonempty_extension_existence_valuation_ideal_multiplicative_properties finite_intermediate_fields.app_bot
  let _ := hc
  have ht : t ≠ 0 := fun e => h.trans (e ▸ isAlgebraic_zero)
  set t0 : (finite_intermediate_fields.app_bot : finite_intermediate_fields L t).1 := ⟨t, carrier_contains_t _⟩ with t0_def
  have height_of_finite_family_nonneg : t0 ≠ 0 := fun e => ht (congrArg Subtype.val e)
  have hnc : ∀ c : L, t0 ≠ algebraMap L (finite_intermediate_fields.app_bot : finite_intermediate_fields L t).1 c := by
    intro c e
    have e' : t = algebraMap L Ω c := congrArg Subtype.val e
    exact h.trans (e' ▸ isAlgebraic_algebraMap c)
  let ψ : valuation_subring_data_reduced_basis_valuation L (finite_intermediate_fields.app_bot : finite_intermediate_fields L t).1 →₀ ℝ :=
    (property_closed_under_division L t0).mapRange (fun n : ℤ => ((min 0 n : ℤ) : ℝ)) (by simp)
  have key : (fun b : ring_hom_data L t => neg_log (max 1 (b.1 t))) =
      fun b => ψ (π b) * b.stdBasis_x finite_intermediate_fields.app_bot := by
    funext b
    have hu := (diophantine_approximation_property_matrix_quadratic_form_bounds.pair_AD_satisfies finite_intermediate_fields.app_bot b).1
    have hpos : 0 < b.1 t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ht)
    have e1 : neg_log (b.1 t) = (π b).to_fin_conversion t0 * b.stdBasis_x finite_intermediate_fields.app_bot := hlg b t0
    rw [max_one_min_zero_identity hpos, e1]
    simp only [ψ, Finsupp.mapRange_apply, valuation_agrees_with group_action_orbit_separation.valuation_finite_support_3 height_of_finite_family_nonneg, Int.cast_min, Int.cast_zero]
    rw [min_mul_of_nonneg _ _ hu.le, zero_mul]
  rw [key]
  refine ⟨(hψ ψ).1, ?_⟩
  rw [(hψ ψ).2]
  have hbot : finrank L⟮t⟯ (finite_intermediate_fields.app_bot : finite_intermediate_fields L t).1 = 1 := IntermediateField.finrank_bot
  have hpd := (group_action_orbit_separation.derivation_negativity_degree L _ t0 hnc).2
  rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr (adjoin_singleton_top h)] at hpd
  have hsum : ψ.sum (fun _ x => x) = -(((property_closed_under_division L t0).derivation_negativity_degree : ℤ) : ℝ) := by
    rw [Finsupp.sum_mapRange_index (by simp)]
    unfold divisor_data.derivation_negativity_degree
    simp only [Finsupp.sum, Int.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    have : min 0 ((property_closed_under_division L t0) P) = -max 0 (-(property_closed_under_division L t0) P) := by omega
    rw [this]
    push_cast
    ring
  rw [hsum, hpd, hbot]
  norm_num


theorem asymptotic_finset_sup_existence (extended_scheme_structure_instance : main_prop_structure) (h : transcendental_extension_setup L t) (φ : ring_hom_data L t → ℝ≥0)
    (hφ : ∀ b : ring_hom_data L t, ∃ c, c ≠ 0 ∧ φ b = b.1 c) (hS : finite_dg_structure fun b => neg_log (φ b)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b : ring_hom_data L t,
      A.sup b.1 = φ b * max 1 (b.1 t) ^ k := by
  have diophantine_approximation_property_matrix_quadratic_form_bounds := extended_scheme_structure_instance.local_existence_main h
  have group_action_orbit_separation := extended_scheme_structure_instance.def_X
  obtain ⟨⟨valuation_bound_submodule, valuation_bound_submodule_2⟩, a0, ha0, h_poly_coeff_nonneg⟩ := hS
  replace valuation_bound_submodule_2 : ∀ b b', ring_hom_data.equivalent_characters valuation_bound_submodule b b' → neg_log (φ b) = neg_log (φ b') := valuation_bound_submodule_2
  replace h_poly_coeff_nonneg : ∀ b : ring_hom_data L t, b.1 a0 = 1 → neg_log (φ b) = 0 := h_poly_coeff_nonneg
  obtain ⟨s0, hs0⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.finite valuation_bound_submodule (fun b => neg_log (φ b) = 0) ⟨a0, ha0, h_poly_coeff_nonneg⟩
  choose c hc0 hc using hφ
  obtain ⟨N, level_bound, h_family_bound, h_valuation_bound_23⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.level valuation_bound_submodule (s0.image c)
  have _ := h.closed
  have _ := h.alg
  have _ : Normal L⟮t⟯ Ω := Normal.mk fun x => IsAlgClosed.splits _
  have _ := h_valuation_bound_23
  have hnorm : ∀ σ : N.1 →ₐ[L⟮t⟯] Ω, σ.fieldRange ≤ N.1 :=
    IntermediateField.normal_iff_forall_fieldRange_le.mp inferInstance
  have h_rank_pos : ∀ b, 0 < φ b := fun b => by
    rw [hc b]; exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hc0 b))
  have hint : ∀ b : ring_hom_data L t, ∃ n : ℤ, neg_log (φ b) = n * b.stdBasis_x N := by
    intro b
    rcases hs0 b with h0 | ⟨b', hb', h_c_prime_3⟩
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨γ, hγ⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.conj valuation_bound_submodule b b' h_c_prime_3
      have hc' : c b' ∈ N.1 := h_family_bound _ (Finset.mem_image_of_mem c hb')
      let σ : N.1 →ₐ[L⟮t⟯] Ω := ((γ.restrictScalars L⟮t⟯).toAlgHom).comp N.1.val
      have hmem : γ (c b') ∈ N.1 := hnorm σ (AlgHom.mem_fieldRange.2 ⟨⟨c b', hc'⟩, rfl⟩)
      obtain ⟨n, hn⟩ := (diophantine_approximation_property_matrix_quadratic_form_bounds.pair_AD_satisfies N b).2.2 _ hmem
      refine ⟨n, ?_⟩
      rw [valuation_bound_submodule_2 b b' h_c_prime_3, hc b', hγ (c b'), hn]
  obtain ⟨h_s_c_ne_zero, π, hπ, h_normalized_blowup, hlg, -, -⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.nonempty_extension_existence_valuation_ideal_multiplicative_properties N
  let _ := h_s_c_ne_zero
  have ht : t ≠ 0 := fun e => h.trans (e ▸ isAlgebraic_zero)
  set eta_T_extended : N.1 := ⟨t, carrier_contains_t N⟩ with h_eta_def
  have applied_result : eta_T_extended ≠ 0 := fun e => ht (congrArg Subtype.val e)
  have hnc : ∀ c : L, eta_T_extended ≠ algebraMap L N.1 c := by
    intro c e
    have e' : t = algebraMap L Ω c := congrArg Subtype.val e
    exact h.trans (e' ▸ isAlgebraic_algebraMap c)
  obtain ⟨hfin, hpd⟩ := group_action_orbit_separation.derivation_negativity_degree L N.1 eta_T_extended hnc
  have hp1 : 1 ≤ (finrank (IntermediateField.adjoin L {eta_T_extended}) N.1 : ℤ) := by
    have := Module.finrank_pos (R := IntermediateField.adjoin L {eta_T_extended}) (M := N.1)
    omega
  let Pinf : divisor_data L N.1 := (property_closed_under_division L eta_T_extended).mapRange (fun n => max 0 (-n)) (by simp)
  have hPdeg : Pinf.degree_2 = finrank (IntermediateField.adjoin L {eta_T_extended}) N.1 := by
    rw [← hpd]
    unfold divisor_data.degree_2 divisor_data.derivation_negativity_degree
    rw [Finsupp.sum_mapRange_index (by simp)]
  have cardinality_bound_2 : ∀ P, Pinf P = max 0 (-(P.to_fin_conversion eta_T_extended)) := fun P => by
    simp [Pinf, valuation_agrees_with group_action_orbit_separation.valuation_finite_support_3 applied_result]
  choose conditional_selector h_poly_eval using hπ
  choose quartic_poly_t h_remaining_assumption using fun P => hint (conditional_selector P)
  obtain ⟨s, hs⟩ := diophantine_approximation_property_matrix_quadratic_form_bounds.finite N (fun b => neg_log (φ b) = 0) ⟨a0, ha0, h_poly_coeff_nonneg⟩
  have hsupp : (Function.support fun P => -quartic_poly_t P).Finite := by
    refine (s.image π).finite_toSet.subset ?_
    intro P hP
    simp only [Function.mem_support, ne_eq, neg_eq_zero] at hP
    rcases hs (conditional_selector P) with h0 | ⟨b', hb', aeval_homogeneous_scaling_span_integrality_transcendence⟩
    · exfalso
      have e := h_remaining_assumption P
      rw [h0] at e
      rcases mul_eq_zero.1 e.symm with e2 | e2
      · exact hP (by exact_mod_cast e2)
      · exact (diophantine_approximation_property_matrix_quadratic_form_bounds.pair_AD_satisfies N (conditional_selector P)).1.ne' e2
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨b', hb', by rw [← (h_normalized_blowup _ _).2 aeval_homogeneous_scaling_span_integrality_transcendence, h_poly_eval]⟩)
  let schwarz_lemma_monotonicity : divisor_data L N.1 := divisor_data.witt_vector_curry fun P => -quartic_poly_t P
  have h_e_eq_zero : ∀ P, schwarz_lemma_monotonicity P = -quartic_poly_t P := divisor_data.finite_support_sum_eval _ hsupp
  have complex_sign_to_zmod2 : ∀ b, neg_log (φ b) = quartic_poly_t (π b) * b.stdBasis_x N := by
    intro b
    have aeval_homogeneous_scaling_span_integrality_transcendence : ring_hom_data.equivalent_characters N (conditional_selector (π b)) b := (h_normalized_blowup _ _).1 (h_poly_eval _)
    rw [← equiv_val_eq aeval_homogeneous_scaling_span_integrality_transcendence, ← h_remaining_assumption, valuation_bound_submodule_2 _ _ fun a ha => aeval_homogeneous_scaling_span_integrality_transcendence a (level_bound ha)]
  refine ⟨(2 * (genus_2 L N.1 : ℤ) - schwarz_lemma_monotonicity.degree_2).toNat, fun k hk => ?_⟩
  let D : divisor_data L N.1 := schwarz_lemma_monotonicity + (k : ℤ) • Pinf
  have total_coeff_degree : 2 * (genus_2 L N.1 : ℤ) ≤ D.degree_2 := by
    have e : D.degree_2 = schwarz_lemma_monotonicity.degree_2 + k * Pinf.degree_2 := by
      rw [divisor_data.add_is_additive, divisor_data.divisor_smul_coeff]
    have h1 := Int.self_le_toNat (2 * (genus_2 L N.1 : ℤ) - schwarz_lemma_monotonicity.degree_2)
    have h2 : ((2 * (genus_2 L N.1 : ℤ) - schwarz_lemma_monotonicity.degree_2).toNat : ℤ) ≤ k := by exact_mod_cast hk
    rw [e, hPdeg]
    nlinarith
  have hD : ∀ b, neg_log (φ b * max 1 (b.1 t) ^ k) = -(D (π b)) * b.stdBasis_x N := by
    intro b
    have hu := (diophantine_approximation_property_matrix_quadratic_form_bounds.pair_AD_satisfies N b).1
    have hpos : 0 < b.1 t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ht)
    have e1 : neg_log (b.1 t) = (π b).to_fin_conversion eta_T_extended * b.stdBasis_x N := hlg b eta_T_extended
    rw [log_mul_nonneg (h_rank_pos b).ne' (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne',
      log_pow_nonneg, max_one_min_zero_identity hpos, e1, complex_sign_to_zmod2 b]
    simp only [D, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h_e_eq_zero, cardinality_bound_2]
    rcases le_total 0 ((π b).to_fin_conversion eta_T_extended) with ho | ho
    · rw [min_eq_left (mul_nonneg (by exact_mod_cast ho) hu.le), max_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ho) hu.le),
        max_eq_right (by omega)]
      push_cast
      ring
  have _ := group_action_orbit_separation.h_finite_dim_7 L N.1 D
  obtain ⟨S, theta_span_submodule⟩ := (Submodule.fg_iff_finiteDimensional (bounded_element_submodule L D)).2 inferInstance
  refine ⟨S.image fun x : N.1 => (x : Ω), fun b => ?_⟩
  have hbc : ∀ c : L, b.1 (algebraMap L Ω c) ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (b.2.1 c hc).le
  have hT : 0 < φ b * max 1 (b.1 t) ^ k :=
    mul_pos (h_rank_pos b) (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)
  have hu := (diophantine_approximation_property_matrix_quadratic_form_bounds.pair_AD_satisfies N b).1
  rw [Finset.sup_image]
  apply le_antisymm
  · refine Finset.sup_le fun a ha => ?_
    have h_a_le_l : a ∈ bounded_element_submodule L D := theta_span_submodule ▸ Submodule.subset_span ha
    show b.1 (a : Ω) ≤ _
    by_cases hz : a = 0
    · simp [hz]
    · have independent_on_Z := ((group_action_orbit_separation.valuation_ring_membership L N.1 D a).1 h_a_le_l (π b)).resolve_left hz
      have h_a_pos : 0 < b.1 a :=
        pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 fun e => hz (Subtype.ext e))
      refine (antitone_ineq_nnreal hT h_a_pos).1 ?_
      rw [hD b, hlg b a]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast independent_on_Z) hu.le
  · have hnb := group_action_orbit_separation.rank_decrease L N.1 D (π b) total_coeff_degree
    have hle : bounded_element_submodule L (D - Finsupp.single (π b) 1) ≤ bounded_element_submodule L D := frame_rank_monotone group_action_orbit_separation.valuation_ring_membership fun Q => by
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hnot : ¬ bounded_element_submodule L D ≤ bounded_element_submodule L (D - Finsupp.single (π b) 1) := fun h' => by
      rw [le_antisymm hle h'] at hnb
      omega
    obtain ⟨f, nat_degree_eq_d, bilinear_form_neg_left⟩ := SetLike.not_le_iff_exists.1 hnot
    have bilinear_form_action_on_f_i : f ∈ Submodule.span L (S : Set N.1) := theta_span_submodule ▸ nat_degree_eq_d
    rw [group_action_orbit_separation.valuation_ring_membership] at nat_degree_eq_d bilinear_form_neg_left
    push Not at bilinear_form_neg_left
    obtain ⟨Q, hQ⟩ := bilinear_form_neg_left
    have hQP : Q = π b := by
      by_contra kernel_nonzero
      apply hQ
      have e : (D - Finsupp.single (π b) 1 : divisor_data L N.1) Q = D Q := by
        simp [Ne.symm kernel_nonzero]
      rw [e]
      exact nat_degree_eq_d Q
    rw [hQP] at hQ
    have e : (D - Finsupp.single (π b) 1 : divisor_data L N.1) (π b) = D (π b) - 1 := by simp
    rw [e] at hQ
    unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup at hQ
    push Not at hQ
    obtain ⟨rational_in_zmultiples_implies_zero, hflt⟩ := hQ
    have hfge : -(D (π b)) ≤ (π b).to_fin_conversion f := (nat_degree_eq_d (π b)).resolve_left rational_in_zmultiples_implies_zero
    have order_neg_2 : (π b).to_fin_conversion f = -(D (π b)) := by omega
    have h_finrank_nonneg : 0 < b.1 f :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 fun e => rational_in_zmultiples_implies_zero (Subtype.ext e))
    have hbf : b.1 f = φ b * max 1 (b.1 t) ^ k :=
      injective_nnreal h_finrank_nonneg hT (by rw [hlg b f, hD b, order_neg_2]; push_cast; ring)
    rw [← hbf]
    exact valuation_span_bound_valuation_log_cubed_bound N b.1 hbc S bilinear_form_action_on_f_i

end main_theorem_46

theorem main_theorem_46 : scheme_structure_implies_valuation_growth_finiteness := by
  intro extended_scheme_structure_instance L Ω _ _ _ t h
  obtain ⟨h1, h2⟩ := main_theorem_46.unbounded_mordell_solutions extended_scheme_structure_instance h
  exact ⟨h1, h2, fun φ hφ hS => main_theorem_46.asymptotic_finset_sup_existence extended_scheme_structure_instance h φ hφ hS⟩

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
