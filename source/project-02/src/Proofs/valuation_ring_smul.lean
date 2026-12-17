import Proofs.valuation_subring_classification

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
namespace matrix_valuation_submodule
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

def row_at_label {n : ℕ} (B : Matrix (Fin n) (Fin n) E) (s : Fin n → K) : Fin n → K := fun i => ∑ j, B i j • s j

abbrev good_function_structure_probabilistic_independence_bounds (v : FinitePlace E) (L : Submodule (𝓞 E) K) {n : ℕ} (s : Fin n → K)
    (B : Matrix (Fin n) (Fin n) E) : Prop :=
  B.det ≠ 0 ∧ Submodule.span (bounded_degree_set v) (Set.range (row_at_label B s)) = Submodule.span (bounded_degree_set v) (L : Set K)

theorem valuation_ring_smul_mem {v : FinitePlace E} {S : Submodule (bounded_degree_set v) K} {x : E} (hx : x ∈ bounded_degree_set v) {y : K}
    (hy : y ∈ S) : x • y ∈ S := by
  have h2 : (⟨x, hx⟩ : bounded_degree_set v) • y = x • y := (algebraMap_smul E (⟨x, hx⟩ : bounded_degree_set v) y).symm
  exact h2 ▸ S.smul_mem _ hy

theorem integral_smul_eq_algebraMap_smul (r : 𝓞 E) (y : K) : r • y = algebraMap (𝓞 E) E r • y := (algebraMap_smul E r y).symm

theorem valuation_ring_smul_coe {v : FinitePlace E} (o : bounded_degree_set v) (y : K) : o • y = (o : E) • y :=
  (algebraMap_smul E o y).symm

theorem unit_val_mem_valuation_ring {v : FinitePlace E} {x : E} (hx : v x = 1) : x⁻¹ ∈ bounded_degree_set v := by
  rw [valuation_ring_finite_place.local_integrality_iff, map_inv₀, hx, inv_one]

theorem integral_closure_mem_valuation_ring (v : FinitePlace E) (r : 𝓞 E) : algebraMap (𝓞 E) E r ∈ bounded_degree_set v :=
  valuation_ring_finite_place.coe_mem_valuation_subring _ r

theorem valuation_unit_has_val_one {v : FinitePlace E} {r : 𝓞 E} (hr : r ∉ v.maximalIdeal.asIdeal) :
    v (algebraMap (𝓞 E) E r) = 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact (FinitePlace.norm_eq_one_iff_notMem (K := E) (v := v.maximalIdeal) r).mpr hr

theorem finite_place_mk_eq_valuation (P : HeightOneSpectrum (𝓞 E)) (x : E) :
    FinitePlace.mk P x = (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero P)
      (P.valuation E x) : ℝ) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']

theorem exp_neg_one_eq_abs_norm_inv (P : HeightOneSpectrum (𝓞 E)) :
    (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero P) (WithZero.exp (-1 : ℤ)) : ℝ)
      = (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  have h : Multiplicative.toAdd (WithZero.unzero (WithZero.exp_ne_zero (a := (-1 : ℤ)))) = -1 := rfl
  rw [h]; simp

theorem exists_uniformizer_with_abs_norm_inv (P : HeightOneSpectrum (𝓞 E)) : ∃ π : 𝓞 E, π ∈ P.asIdeal ∧
    FinitePlace.mk P (algebraMap (𝓞 E) E π) = (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := by
  obtain ⟨π, hπ⟩ := P.intValuation_exists_uniformizer
  refine ⟨π, (P.intValuation_lt_one_iff_mem π).mp ?_, ?_⟩
  · rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  · rw [finite_place_mk_eq_valuation, P.valuation_of_algebraMap (K := E) π, hπ, exp_neg_one_eq_abs_norm_inv]

theorem finite_place_lt_one_le_abs_norm_inv (P : HeightOneSpectrum (𝓞 E)) {x : E} (hx : FinitePlace.mk P x < 1) :
    FinitePlace.mk P x ≤ (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := by
  have he := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal P
  rw [finite_place_mk_eq_valuation] at hx ⊢
  rw [← exp_neg_one_eq_abs_norm_inv P, NNReal.coe_le_coe]
  rw [NNReal.coe_lt_one, WithZeroMulInt.toNNReal_lt_one_iff he] at hx
  apply (WithZeroMulInt.toNNReal_strictMono he).monotone
  by_cases h0 : P.valuation E x = 0
  · rw [h0]; exact zero_le
  · have hl : WithZero.log (P.valuation E x) < (0 : ℤ) := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_log h0, WithZero.exp_zero]; exact hx
    rw [← WithZero.exp_log h0, WithZero.exp_le_exp]; omega

theorem not_mem_span_if_annihilated_by_ideal (P : HeightOneSpectrum (𝓞 E)) (M0 : Submodule (𝓞 E) K) (m : K) (hm : m ∉ M0)
    (hP : ∀ a ∈ P.asIdeal, a • m ∈ M0) :
    m ∉ Submodule.span (bounded_degree_set (FinitePlace.mk P)) (M0 : Set K) := by
  have one_not_in_prime : (1 : 𝓞 E) ∉ P.asIdeal := fun h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have key : ∀ x ∈ Submodule.span (bounded_degree_set (FinitePlace.mk P)) (M0 : Set K),
      ∃ d : 𝓞 E, d ∉ P.asIdeal ∧ d • x ∈ M0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨1, one_not_in_prime, by simpa using hx⟩
    | zero => exact ⟨1, one_not_in_prime, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨d1, moller_column_decomposition, h1⟩ := hx
      obtain ⟨d2, modular_difference_expression_derivative, h2⟩ := hy
      refine ⟨d1 * d2, fun h => (P.isPrime.mem_or_mem h).elim moller_column_decomposition modular_difference_expression_derivative, ?_⟩
      have e : (d1 * d2) • (x + y) = d2 • (d1 • x) + d1 • (d2 • y) := by
        rw [smul_add, mul_smul, mul_smul, smul_comm d1 d2 x]
      rw [e]; exact M0.add_mem (M0.smul_mem d2 h1) (M0.smul_mem d1 h2)
    | smul o x _ hx =>
      obtain ⟨d, hd, h1⟩ := hx
      have frame_derivative_formula : P.valuation E (o : E) ≤ 1 := by
        have := o.2
        simpa only [bounded_degree_set, FinitePlace.maximalIdeal_mk, Valuation.mem_valuationSubring_iff] using this
      obtain ⟨n', d', hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer P (o : E) frame_derivative_formula
      refine ⟨(d' : 𝓞 E) * d, fun h => (P.isPrime.mem_or_mem h).elim d'.2 hd, ?_⟩
      have e : ((d' : 𝓞 E) * d) • (o • x) = n' • (d • x) := by
        rw [valuation_ring_smul_coe, integral_smul_eq_algebraMap_smul, integral_smul_eq_algebraMap_smul, integral_smul_eq_algebraMap_smul, smul_smul, smul_smul, map_mul, ← hnd]
        ring_nf
      rw [e]; exact M0.smul_mem n' h1
  intro h
  obtain ⟨d, hd, hdm⟩ := key m h
  obtain ⟨y, i, hi, hyi⟩ := P.isMaximal.exists_inv hd
  apply hm
  have e : m = y • (d • m) + i • m := by rw [smul_smul, ← add_smul, hyi, one_smul]
  rw [e]; exact M0.add_mem (M0.smul_mem y hdm) (hP i hi)

theorem span_invariant_under_m_addition (v : FinitePlace E) (P : HeightOneSpectrum (𝓞 E)) (frame_derivative_formula : v.maximalIdeal ≠ P)
    (M0 : Submodule (𝓞 E) K) (m : K) (hP : ∀ a ∈ P.asIdeal, a • m ∈ M0) :
    Submodule.span (bounded_degree_set v) ((M0 ⊔ Submodule.span (𝓞 E) {m} : Submodule (𝓞 E) K) : Set K) =
      Submodule.span (bounded_degree_set v) (M0 : Set K) := by
  obtain ⟨a, h_in_annihilator, hav⟩ : ∃ a ∈ P.asIdeal, a ∉ v.maximalIdeal.asIdeal := by
    by_contra h
    have hle : P.asIdeal ≤ v.maximalIdeal.asIdeal := fun a ha => by
      by_contra hn
      exact h ⟨a, ha, hn⟩
    exact frame_derivative_formula (HeightOneSpectrum.ext (P.isMaximal.eq_of_le v.maximalIdeal.isPrime.ne_top hle).symm)
  have h1 : v (algebraMap (𝓞 E) E a) = 1 := valuation_unit_has_val_one hav
  have ha0 : algebraMap (𝓞 E) E a ≠ 0 := fun h => by simp [h] at h1
  have hm : m ∈ Submodule.span (bounded_degree_set v) (M0 : Set K) := by
    have h2 : algebraMap (𝓞 E) E a • m ∈ Submodule.span (bounded_degree_set v) (M0 : Set K) := by
      rw [← integral_smul_eq_algebraMap_smul]; exact Submodule.subset_span (hP a h_in_annihilator)
    have h3 := valuation_ring_smul_mem (unit_val_mem_valuation_ring h1) h2
    rwa [smul_smul, inv_mul_cancel₀ ha0, one_smul] at h3
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine add_mem (Submodule.subset_span hy) ?_
    rw [integral_smul_eq_algebraMap_smul]; exact valuation_ring_smul_mem (integral_closure_mem_valuation_ring v r) hm
  · exact Submodule.span_mono (SetLike.coe_subset_coe.mpr le_sup_left)

end matrix_valuation_submodule
end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
