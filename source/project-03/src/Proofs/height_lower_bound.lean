module
public import Proofs.complexity_bound_helpers
import Proofs.finite_place_height_lemmas

public section

noncomputable section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open NumberField IsDedekindDomain Module Real Height Function
open valuation_height_bounds_3.mordell_heights_and_laurent_derivatives valuation_height_bounds_3.collinear_cospherical_decomposition valuation_height_bounds_3.matrix_filtration_data bounded_height_framework.V.algebraic_independence_bounding

variable {K : Type} [Field K] [NumberField K]

private lemma finite_place_valuation_unit_iff (w : FinitePlace K) (y : K) :
    w y = 1 ↔ (FinitePlace.maximalIdeal w).valuation K y = 1 := by
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal w]
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
    NNReal.coe_eq_one, ← map_one (WithZeroMulInt.toNNReal _)]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)).injective.eq_iff

omit [NumberField K] in
private lemma index_extraction_quadratic_field_height_bounds {M : ℕ} (e : Fin M → K) (x : K) (a : Fin M) :
    cauchy_determinant (shifted_vector_map e x) (fun _ _ ↦ 1) (fun _ : Unit ↦ .inr a) = inverse_differences e x a := by
  simp [cauchy_determinant, Matrix.det_unique, shifted_vector_map, inverse_differences]

private def height_one_spectrum_separation_condition_quadratic_field_height_bounds {M : ℕ} (e e' : Fin M → K) (x : K) (v : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  unit_valuation_at_e e v ∧ unit_valuation_at_e e' v ∧ (1 < v.valuation K x ∨ ∃ a, v.valuation K (x - e a) < 1)

private lemma finite_place_separation_lemma {M : ℕ} {e e' : Fin M → K} (he : distinct_nonzero_tuple e)
    (coroot_commutes_with_other_e : distinct_nonzero_tuple e') {x : K} {w : FinitePlace K} {a : Fin M}
    (hz : ∀ j, difference_map_on_sum_type e e' j ≠ 0 → w (difference_map_on_sum_type e e' j) = 1) (hx : w (x - e a) ≠ 1) :
    height_one_spectrum_separation_condition_quadratic_field_height_bounds e e' x (FinitePlace.maximalIdeal w) := by
  set v := FinitePlace.maximalIdeal w
  have hunit : ∀ j, difference_map_on_sum_type e e' j ≠ 0 → v.valuation K (difference_map_on_sum_type e e' j) = 1 :=
    fun j hj ↦ (finite_place_valuation_unit_iff w _).mp (hz j hj)
  refine ⟨fun b ↦ ⟨hunit (.inl (.inl b)) (he.2 b), fun c hbc ↦
      hunit (.inr (.inl (b, c))) (sub_ne_zero.mpr (he.1.ne hbc))⟩,
    fun b ↦ ⟨hunit (.inl (.inr b)) (coroot_commutes_with_other_e.2 b), fun c hbc ↦
      hunit (.inr (.inr (b, c))) (sub_ne_zero.mpr (coroot_commutes_with_other_e.1.ne hbc))⟩, ?_⟩
  rcases lt_or_gt_of_ne (mt (finite_place_valuation_unit_iff w _).mpr hx) with h | h
  · exact .inr ⟨a, h⟩
  · refine .inl (lt_of_not_ge fun hx1 ↦ h.not_ge ?_)
    have h_remainder_9 : v.valuation K (e a) = 1 := hunit (.inl (.inl a)) (he.2 a)
    exact (Valuation.map_sub _ _ _).trans (max_le hx1 h_remainder_9.le)

private lemma separation_implies_close_element {M : ℕ} [NeZero M] {e e' : Fin M → K} {x : K}
    {w : FinitePlace K} (h : height_one_spectrum_separation_condition_quadratic_field_height_bounds e e' x (FinitePlace.maximalIdeal w)) :
    ∃ a, w (x - e a) ≠ 1 := by
  obtain ⟨hg, -, hp | ⟨a, ha⟩⟩ := h
  · refine ⟨0, fun h1 ↦ hp.ne' ?_⟩
    rw [finite_place_valuation_unit_iff, Valuation.map_sub_eq_of_lt_left _ (by rw [(hg 0).1]; exact hp)] at h1
    exact h1
  · exact ⟨a, fun h1 ↦ ha.ne ((finite_place_valuation_unit_iff w _).mp h1)⟩

theorem height_lower_bound_main : height_lower_bound_statement := by
  intro M K _ _ e e' x E hM he coroot_commutes_with_other_e hx h_j_bound_2
  classical
  have : NeZero M := ⟨hM.ne'⟩
  set u := inverse_differences e x with h_u_exists_2
  have hu : ∀ a, u a ≠ 0 := fun a ↦ inv_ne_zero (sub_ne_zero.mpr (hx a))
  choose a ha using fun w : InfinitePlace K ↦ Finite.exists_max fun i ↦ w (u i)
  choose b hb using fun w : FinitePlace K ↦ Finite.exists_max fun i ↦ w (u i)
  have hia : ∀ w : InfinitePlace K, ⨆ i, w (u i) = w (u (a w)) := fun w ↦
    le_antisymm (ciSup_le (ha w)) (Finite.le_ciSup_of_le (a w) le_rfl)
  have hib : ∀ w : FinitePlace K, ⨆ i, w (u i) = w (u (b w)) := fun w ↦
    le_antisymm (ciSup_le (hb w)) (Finite.le_ciSup_of_le (b w) le_rfl)
  set S := ⋃ i, mulSupport fun w : FinitePlace K ↦ w (x - e i)
  have hS : S.Finite :=
    Set.finite_iUnion fun i ↦ FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (hx i))
  set g := fun w : FinitePlace K ↦
    if height_one_spectrum_separation_condition_quadratic_field_height_bounds e e' x (FinitePlace.maximalIdeal w) then bounded_height_framework.V.affine_cover_data_matrix_quadratic_forms.local_height_weight w else 0
  have hg : (support g).Finite := hS.subset fun w hw ↦ by
    by_cases h : height_one_spectrum_separation_condition_quadratic_field_height_bounds e e' x (FinitePlace.maximalIdeal w)
    · exact Set.mem_iUnion.mpr (separation_implies_close_element h)
    · simp [g, h] at hw
  have h := h_j_bound_2 (fun w _ ↦ .inr (a w)) (fun w _ ↦ .inr (b w))
    (fun w ↦ by rw [index_extraction_quadratic_field_height_bounds]; exact hu _)
    (fun w ↦ by rw [index_extraction_quadratic_field_height_bounds]; exact hu _)
  simp only [index_extraction_quadratic_field_height_bounds, ← h_u_exists_2] at h
  obtain ⟨c, hcg, hc, h⟩ : ∃ c : FinitePlace K → ℝ, (∀ w, c w ≤ g w) ∧ (support c).Finite ∧
      ∑ w : InfinitePlace K, (w.mult : ℝ) * log (w (u (a w))) +
        ∑ᶠ w : FinitePlace K, (log (w (u (b w))) - c w) ≤ E := by
    refine ⟨_, fun w ↦ ?_, ?_, h⟩
    · dsimp only [g]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · obtain ⟨hz, -, kernel_nonzero⟩ := h1
        exact absurd (finite_place_separation_lemma he coroot_commutes_with_other_e hz kernel_nonzero) h2
      · exact log_natCast_nonneg _
      · exact le_rfl
    · refine hS.subset fun w hw ↦ ?_
      rw [Function.mem_support] at hw
      split_ifs at hw with h1
      · obtain ⟨-, -, kernel_nonzero⟩ := h1
        exact Set.mem_iUnion.mpr ⟨b w, kernel_nonzero⟩
      · exact absurd rfl hw
  have hL : (support fun w : FinitePlace K ↦ log (w (u (b w)))).Finite :=
    Set.Finite.subset
      (finite_place_height_lemmas.finite_place_sup_finite_support (Function.ne_iff.mpr ⟨0, hu 0⟩))
      fun w hw h1 ↦ hw (by simp only [← hib, h1, log_one])
  have hH : logHeight u = ∑ w : InfinitePlace K, (w.mult : ℝ) * log (w (u (a w))) +
      ∑ᶠ w : FinitePlace K, log (w (u (b w))) := by
    have hinf : ∀ w : InfinitePlace K, 0 < (⨆ i, w (u i)) ^ w.mult := fun w ↦ by
      rw [hia]
      exact pow_pos (w.pos_iff.mpr (hu _)) _
    have hfin : ∀ w : FinitePlace K, 0 < ⨆ i, w (u i) := fun w ↦ by
      rw [hib]
      exact FinitePlace.pos_iff.mpr (hu _)
    rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq (Function.ne_iff.mpr ⟨0, hu 0⟩),
      log_mul (Finset.prod_pos fun w _ ↦ hinf w).ne' (finprod_ne_zero fun w ↦ (hfin w).ne'),
      log_prod fun w _ ↦ (hinf w).ne', log_finprod hfin]
    simp [hia, hib, log_pow]
  have top_val_eq : (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : unit_valuation_at_e e v ∧ unit_valuation_at_e e' v ∧
      (1 < v.valuation K x ∨ ∃ a, v.valuation K (x - e a) < 1)), log (Ideal.absNorm v.asIdeal)) =
      ∑ᶠ w, g w := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finsum_congr fun v ↦ ?_
    have boolean_component_weight : FinitePlace.maximalIdeal (FinitePlace.equivHeightOneSpectrum.symm v) = v :=
      FinitePlace.maximalIdeal_mk v
    rw [finsum_eq_if]
    simp only [g, height_one_spectrum_separation_condition_quadratic_field_height_bounds, bounded_height_framework.V.affine_cover_data_matrix_quadratic_forms.local_height_weight, boolean_component_weight]
  have hex : (finrank ℚ K : ℝ) * defect_at_b e e' x = logHeight u - ∑ᶠ w, g w := by
    have hd : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
    simp only [defect_at_b, top_val, normalized_log_height_height_bounds_special_sets, ← h_u_exists_2]
    rw [top_val_eq]
    field_simp
  rw [finsum_sub_distrib hL hc] at h
  have := finsum_le_finsum hc hg hcg
  rw [hex, hH]
  linarith

end valuation_height_bounds_3.quadratic_field_height_bounds
