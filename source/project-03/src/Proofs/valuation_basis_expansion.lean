module
public import Proofs.degree_bound_integral_adjoin

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler.integral_closure_valuation_3
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι]

theorem minimal_integral_family.valuation_sum_monotone {t : K} {ω ω' : ι → K} (exists_orthogonal_nilpotent_element : minimal_integral_family k t ω)
    (h_omega_ge_half : integral_basis_structure_integral_closure_valuation_2 k t ω')
    (hle : ∑ l, minimal_integral_power k t (ω' l) ≤ ∑ l, minimal_integral_power k t (ω l)) : minimal_integral_family k t ω' :=
  ⟨h_omega_ge_half, fun h_orthogonal_nilpotent_3 h'' => hle.trans (exists_orthogonal_nilpotent_element.2 h_orthogonal_nilpotent_3 h'')⟩

theorem integral_valuation_zero_implies_base
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t w : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hw : IsIntegral (Algebra.adjoin k {t}) w) (h0 : minimal_integral_power k t w = 0) :
    ∃ a : k, algebraMap k K a = w := by
  have hB := integral_at_minimal_power (transcendental_implies_nonzero_heights_valuations_kahler ht) hw
  rw [h0, pow_zero, mul_one] at hB
  exact hK w (integral_both_sides_implies_algebraic ht hw hB)

theorem basis_exists_with_unit_element
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (exists_orthogonal_nilpotent_element : minimal_integral_family k t ω)
    (i0 : ι) : ∃ ω' : ι → K, minimal_integral_family k t ω' ∧ ω' i0 = 1 := by
  classical
  obtain ⟨c, hc⟩ := exists_orthogonal_nilpotent_element.1.y_bound_implies_integral 1 isIntegral_one
  obtain ⟨relative_measure_of_cell_submodule, h_last_bound⟩ : ∃ relative_measure_of_cell_submodule, c relative_measure_of_cell_submodule ≠ 0 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    simp [cubic_diophantine_bound_for_helper_fn] at hc
  have total_coeff_degree := exists_orthogonal_nilpotent_element.degree_bound_integral_over_adjoin hK ht hcard c (D := 0) (by simpa [← hc] using isIntegral_one)
    relative_measure_of_cell_submodule h_last_bound
  obtain ⟨a, ha⟩ := integral_valuation_zero_implies_base hK ht (exists_orthogonal_nilpotent_element.1.integral relative_measure_of_cell_submodule)
    (by omega)
  have hli := exists_orthogonal_nilpotent_element.1.integral_basis_independent hcard
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hli.ne_zero relative_measure_of_cell_submodule (by rw [← ha, map_zero])
  have h_update_col : integral_basis_structure_integral_closure_valuation_2 k t (Function.update ω relative_measure_of_cell_submodule 1) := by
    convert exists_orthogonal_nilpotent_element.1.integral_family_update_one_index relative_measure_of_cell_submodule (inv_ne_zero ha0) 0 using 2
    simp only [← ha, Pi.zero_apply, map_zero, zero_mul, sum_const_zero, add_zero, map_inv₀]
    exact (inv_mul_cancel₀ ((map_ne_zero_iff _ (algebraMap k K).injective).2 ha0)).symm
  have sep_poly_cond : minimal_integral_family k t (Function.update ω relative_measure_of_cell_submodule 1) := by
    refine exists_orthogonal_nilpotent_element.weight_dominate h_update_col fun l => ?_
    rcases eq_or_ne l relative_measure_of_cell_submodule with rfl | hl
    · rw [Function.update_self, integral_bound_of_one]
      exact Nat.zero_le _
    · rw [Function.update_of_ne hl]
  refine ⟨Function.update ω relative_measure_of_cell_submodule 1 ∘ Equiv.swap i0 relative_measure_of_cell_submodule,
    sep_poly_cond.valuation_sum_monotone (h_update_col.dual_hom_preserves_proportionality _) ?_, by simp⟩
  exact le_of_eq (Equiv.sum_comp (Equiv.swap i0 relative_measure_of_cell_submodule)
    fun l => minimal_integral_power k t (Function.update ω relative_measure_of_cell_submodule 1 l))

theorem basis_with_unit_and_zero_trace [CharZero k] {t : K} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ K] {ω : ι → K} (exists_orthogonal_nilpotent_element : minimal_integral_family k t ω) (i0 : ι)
    (h1 : ω i0 = 1) : ∃ ω' : ι → K, minimal_integral_family k t ω' ∧ ω' i0 = 1 ∧
      ∀ l, l ≠ i0 → Algebra.trace k⟮t⟯ K (ω' l) = 0 := by
  classical
  have height_of_finite_family_nonneg := transcendental_implies_nonzero_heights_valuations_kahler ht
  have hp : ∀ l, ∃ p : k[X], ((Algebra.trace k⟮t⟯ K (ω l) : k⟮t⟯) : K) = aeval t p :=
    fun l => trace_of_s_omega_degree_bound ht k⟮t⟯ rfl (exists_orthogonal_nilpotent_element.1.integral l)
  choose p hp using hp
  have total_coeff_degree : ∀ l, (p l).natDegree ≤ minimal_integral_power k t (ω l) := by
    intro l
    have hB := integral_at_minimal_power height_of_finite_family_nonneg (exists_orthogonal_nilpotent_element.1.integral l)
    obtain ⟨q, hq⟩ := trace_of_s_omega_degree_bound (transcendental_inv_integral_closure_valuation_2 ht) k⟮t⟯ (adjoin_inv_eq_adjoin_integral_closure_valuation_2 t).symm hB
    have hmem : t⁻¹ ^ minimal_integral_power k t (ω l) ∈ k⟮t⟯ :=
      pow_mem (inv_mem (mem_adjoin_simple_self k t)) _
    have aeval_homogeneous_scaling_span_integrality_transcendence : ω l * t⁻¹ ^ minimal_integral_power k t (ω l) =
        (⟨t⁻¹ ^ minimal_integral_power k t (ω l), hmem⟩ : k⟮t⟯) • ω l := by
      rw [smul_eq_mul_adjoin, mul_comm]
    rw [aeval_homogeneous_scaling_span_integrality_transcendence, LinearMap.map_smul, smul_eq_mul, MulMemClass.coe_mul, hp l] at hq
    apply transcendental_degree_bound_from_inv_eval ht (q := q)
    rw [← hq, mul_comm _ (aeval t (p l)), mul_assoc, ← mul_pow, inv_mul_cancel₀ height_of_finite_family_nonneg, one_pow,
      mul_one]
  have quadratic_form_real_part_nonnegativity : (finrank k⟮t⟯ K : k) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  let r : ι → k[X] := fun l => if l = i0 then 0 else -(C ((finrank k⟮t⟯ K : k)⁻¹) * p l)
  have hr0 : r i0 = 0 := by simp [r]
  have h_omega_ge_half := exists_orthogonal_nilpotent_element.1.eval_succ_poly i0 r hr0
  have sep_poly_cond := exists_orthogonal_nilpotent_element.weight_dominate h_omega_ge_half fun l => by
    apply minimal_power_bound
    rw [add_mul]
    refine (integral_at_minimal_power height_of_finite_family_nonneg (exists_orthogonal_nilpotent_element.1.integral l)).add ?_
    refine integral_after_inverting_t height_of_finite_family_nonneg (exists_orthogonal_nilpotent_element.1.integral i0) ?_
    rw [h1, integral_bound_of_one, add_zero]
    by_cases hl : l = i0
    · simp [r, hl]
    · simp only [r, hl, ↓reduceIte, natDegree_neg]
      exact (natDegree_C_mul_le _ _).trans (total_coeff_degree l)
  refine ⟨_, sep_poly_cond, by simp [hr0, h1], fun l hl => ?_⟩
  apply Subtype.ext
  have hρ : aeval t (r l) * ω i0 =
      algebraMap k⟮t⟯ K ⟨aeval t (r l), aeval_in_adjoin_integral_closure_valuation_2 t _⟩ := by
    rw [h1, mul_one]
    rfl
  rw [hρ, map_add, Algebra.trace_algebraMap, AddMemClass.coe_add, hp l]
  have n_cast_ne_zero : (finrank k⟮t⟯ K : K) ≠ 0 := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    exact Nat.cast_ne_zero.2 finrank_pos.ne'
  simp only [hl, ↓reduceIte, aeval_neg, map_mul, aeval_C, map_inv₀, map_natCast,
    SetLike.mk_smul_of_tower_mk, smul_neg, nsmul_eq_mul, ZeroMemClass.coe_zero, r]
  rw [← mul_assoc, mul_inv_cancel₀ n_cast_ne_zero, one_mul, add_neg_cancel]

theorem minimal_integral_family.nonunit_basis_valuation_positive
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (exists_orthogonal_nilpotent_element : minimal_integral_family k t ω)
    {i0 : ι} (h1 : ω i0 = 1) {l : ι} (hl : l ≠ i0) : 0 < minimal_integral_power k t (ω l) := by
  classical
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨a, ha⟩ := integral_valuation_zero_implies_base hK ht (exists_orthogonal_nilpotent_element.1.integral l) h0
  have hli := exists_orthogonal_nilpotent_element.1.integral_basis_independent hcard
  have key := Fintype.linearIndependent_iff.1 hli
    (Pi.single l 1 - Pi.single i0 (algebraMap k k⟮t⟯ a)) ?_ l
  · simp [hl] at key
  · simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1, ← ha, Algebra.smul_def, mul_one, sub_eq_zero]
    rfl

theorem minimal_integral_family.integral_element_expansion_in_basis_integral_closure_valuation_2
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (exists_orthogonal_nilpotent_element : minimal_integral_family k t ω)
    {f : K} (hf : IsIntegral (Algebra.adjoin k {t⁻¹}) f) :
    ∃ c : ι → k[X], f = ∑ l, aeval t⁻¹ (c l) * (ω l / t ^ minimal_integral_power k t (ω l)) := by
  have height_of_finite_family_nonneg := transcendental_implies_nonzero_heights_valuations_kahler ht
  obtain ⟨N, hN⟩ : ∃ N, IsIntegral (Algebra.adjoin k {t}) (f * t ^ N) := by
    have h := integral_adjoin_inv_scaling (inv_ne_zero height_of_finite_family_nonneg) hf
    rwa [inv_inv] at h
  obtain ⟨c, hc⟩ := exists_orthogonal_nilpotent_element.1.y_bound_implies_integral _ hN
  have hfe : (∑ l, aeval t (c l) * ω l) * t⁻¹ ^ N = f := by
    rw [← hc, mul_assoc, ← mul_pow, mul_inv_cancel₀ height_of_finite_family_nonneg, one_pow, mul_one]
  have total_coeff_degree := exists_orthogonal_nilpotent_element.degree_bound_integral_over_adjoin hK ht hcard c (D := N) (by rw [hfe]; exact hf)
  refine ⟨fun l => reflect (N - minimal_integral_power k t (ω l)) (c l), ?_⟩
  rw [← hfe, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : c l = 0
  · simp [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
  have hl := total_coeff_degree l nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  rw [← reflect_aeval_identity height_of_finite_family_nonneg (show (c l).natDegree ≤ N - minimal_integral_power k t (ω l) by omega)]
  obtain ⟨E, hE⟩ : ∃ E, N = E + minimal_integral_power k t (ω l) := ⟨N - minimal_integral_power k t (ω l), by omega⟩
  rw [hE, Nat.add_sub_cancel, pow_add]
  field_simp
  rw [mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ height_of_finite_family_nonneg, one_pow, mul_one]

end valuation_height_bounds_3.heights_valuations_kahler.integral_closure_valuation_3
