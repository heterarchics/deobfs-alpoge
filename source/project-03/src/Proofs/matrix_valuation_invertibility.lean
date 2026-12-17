module
public import Proofs.schneider_lakserman_estimate_2
public import Proofs.height_inverse_bound
public import Proofs.coefficient_ideal_eval

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

namespace frame_indexing_data

variable {S : frame_indexing_data F K Φ} {E : Submodule F K} {l : HeightOneSpectrum (𝓞 F)}
  {n D k m N₀ : ℕ} {f : Fin m → K}

omit [NumberField F] in
private theorem range_element_in_span (homogeneous_submodule_as_span : Submodule.span F (Set.range f) = E) (a : Fin m) : f a ∈ E :=
  homogeneous_submodule_as_span ▸ Submodule.subset_span ⟨a, rfl⟩

omit [NumberField F] in
private theorem linear_combination_in_span_schneider_lakserman_estimate (homogeneous_submodule_as_span : Submodule.span F (Set.range f) = E) (x : Fin m → F) :
    ∑ a, x a • f a ∈ E :=
  Submodule.sum_mem _ fun a _ => E.smul_mem _ (range_element_in_span homogeneous_submodule_as_span a)

private theorem valuation_bound_on_coefficients_schneider_lakserman_estimate (hli : LinearIndependent F f)
    (homogeneous_submodule_as_span : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.closure_system_sublattice E k)
    (hN : ∀ s ∈ S.closure_system_sublattice E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {x : Fin m → F} (hs : ∑ a, x a • f a ∈ S.valuation_ideal_span E k l) (a : Fin m) :
    l.valuation F (N₀ * x a) ≤ 1 := by
  obtain ⟨c, hc, he⟩ := bounded_coefficient_representation_schneider_lakserman_estimate homogeneous_submodule_as_span hf hN hs
  have h0 : ∑ b, ((N₀ : F) * x b - c b) • f b = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, he, sub_self]
  rw [sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h0 a)]
  exact hc a

theorem matrix_invertibility_with_valuation_bound [Finite Φ] (hE : S.bounded_degree_condition_schneider_lakserman_estimate E k n D) (hli : LinearIndependent F f)
    (homogeneous_submodule_as_span : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.closure_system_sublattice E k) (hN₀ : N₀ ≠ 0)
    (hN : ∀ s ∈ S.closure_system_sublattice E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {r : F} (hr0 : r ≠ 0) (hr : l.valuation F r < 1) :
    ∃ (c : Fin m → Φ) (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F),
      (∀ e, c e ∈ S.spectrum_to_set l ∧ ∑ a, γ e a < n ∧ i e ≤ n * D) ∧
      M * (Matrix.of fun e a => (S.frame (c e)).frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k f (γ e) (i e) (f a)) = 1 ∧
      ∀ a e, l.valuation F (n.factorial * (N₀ : F) ^ n * r ^ (n - 1) * M a e) ≤ 1 := by
  have hfE := range_element_in_span homogeneous_submodule_as_span
  have hreg : ∀ c a, (S.frame c).is_integral_over_adjoin ((S.frame c).triv k (f a)) :=
    fun c a => (hE.isBounded c _ (hfE a)).1
  obtain ⟨c₀, hc₀⟩ := S.indexing_nonempty l
  have hn : 1 ≤ n := (S.frame c₀).degree_positive_Frame.trans_le (hE.degree_le c₀)
  let A : Matrix (S.spectrum_to_set l × Frame.frame_index_type_Frame m n D) (Fin m) F :=
    Matrix.of fun p b => (S.frame p.1).frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds k f p.2.1.1 p.2.1.2 (f b)
  have hA : LinearIndependent F A.col := by
    refine LinearIndependent.of_comp
      (LinearMap.funLeft F F fun p => ((⟨c₀, hc₀⟩ : S.spectrum_to_set l), p)) ?_
    exact Frame.frame_linear_independence_preservation (hE.degree_le c₀)
      (fun a => hE.isBounded c₀ _ (hfE a)) hli fun b => Submodule.subset_span ⟨b, rfl⟩
  obtain ⟨I, M, h_in_z_a, hM⟩ := exists_invertible_submatrix_with_val_bound (FinitePlace.mk l).1 A hA
  refine ⟨fun e => (I e).1, fun e => (I e).2.1.1, fun e => (I e).2.1.2, M,
    fun e => ⟨(I e).1.2, (I e).2.2.1, (I e).2.2.2⟩, h_in_z_a, fun a e => ?_⟩
  set t : F := (n.factorial : F) * (N₀ : F) ^ (n - 1) * r ^ (n - 1) with ht
  have hmem : ∑ b, (t * M b e) • f b ∈ S.valuation_ideal_span E k l := by
    have key := schneider_lakserman_main_estimate hE homogeneous_submodule_as_span hf hN₀ hN hr0 hr
      (linear_combination_in_span_schneider_lakserman_estimate homogeneous_submodule_as_span fun b => M b e) ?_
    · simpa only [Finset.smul_sum, smul_smul] using key
    intro c hc γ hγ i hi
    rw [Frame.frame_map_linear_in_sum (hreg c) (hreg c)]
    have := (finite_place_mk_le_one_iff_valuation_le_one l _).1 (hM (⟨c, hc⟩, ⟨(γ, i), hγ, hi⟩) e)
    simpa only [Matrix.mul_apply, A, Matrix.of_apply, mul_comm] using this
  have h := valuation_bound_on_coefficients_schneider_lakserman_estimate hli homogeneous_submodule_as_span hf hN hmem a
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  convert h using 2
  simp only [ht, Nat.add_sub_cancel, pow_succ]
  ring

private theorem coefficient_valuation_implies_membership (hE : S.bounded_degree_condition_schneider_lakserman_estimate E k n D) {c : Φ} (hc : S.spectrum_to_set l = {c})
    {W : ValuationSubring K} {y : K} {G : F[X][Y]} (hW : (S.frame c).valuation_subring_condition_Frame l W y G)
    (hy : (S.frame c).frame_condition_D 1 y) {s : K} (hs : s ∈ E)
    (h : ∀ j < (S.frame c).intermediate_bound, ∀ i ≤ D + n,
      l.valuation F (((S.frame c).trace_polynomial ((S.frame c).triv k s * y ^ j)).coeff i) ≤ 1) :
    s ∈ S.valuation_ideal_span E k l := by
  refine ⟨hs, fun c' hc' => ?_⟩
  have hcc : c' = c := by rw [hc] at hc'; exact hc'
  rw [hcc]
  have hb := hE.isBounded c s hs
  refine hW.element_in_module_from_coefficient_condition hb.1 fun j hj i => ?_
  by_cases hi : i ≤ D + n
  · exact h j hj i hi
  rw [coeff_eq_zero_of_natDegree_lt, map_zero]
  · exact zero_le_one
  have h1 := (hb.mul (hy.pow j)).poly_degree_bound_Frame
  have h2 := hE.degree_le c
  omega

theorem matrix_invertibility_via_polynomial (hE : S.bounded_degree_condition_schneider_lakserman_estimate E k n D) (hli : LinearIndependent F f)
    (homogeneous_submodule_as_span : Submodule.span F (Set.range f) = E) (hf : ∀ a, f a ∈ S.closure_system_sublattice E k) (hN₀ : N₀ ≠ 0)
    (hN : ∀ s ∈ S.closure_system_sublattice E k, ∃ c : Fin m → 𝓞 F, (N₀ : F) • s = ∑ a, (c a : F) • f a)
    {c : Φ} (hc : S.spectrum_to_set l = {c}) {W : ValuationSubring K} {y : K} {G : F[X][Y]}
    (hW : (S.frame c).valuation_subring_condition_Frame l W y G) (hy : (S.frame c).frame_condition_D 1 y) :
    ∃ (j i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F), (∀ e, j e < (S.frame c).intermediate_bound ∧ i e ≤ D + n) ∧
      M * (Matrix.of fun e a => ((S.frame c).trace_polynomial ((S.frame c).triv k (f a) * y ^ j e)).coeff (i e)) = 1 ∧
      ∀ a e, l.valuation F (N₀ * M a e) ≤ 1 := by
  have hfE := range_element_in_span homogeneous_submodule_as_span
  have h_linear_map_3 : ∀ (x : Fin m → F) (j i : ℕ),
      ((S.frame c).trace_polynomial ((S.frame c).triv k (∑ a, x a • f a) * y ^ j)).coeff i =
        ∑ a, x a * ((S.frame c).trace_polynomial ((S.frame c).triv k (f a) * y ^ j)).coeff i := by
    intro x j i
    rw [map_sum, Finset.sum_mul]
    simp_rw [map_smul, smul_mul_assoc]
    rw [Frame.poly_map_finite_sum _ _ fun a _ => ((hE.isBounded c _ (hfE a)).mul (hy.pow j)).1,
      finsetSum_coeff]
    simp only [coeff_smul, smul_eq_mul]
  let A : Matrix ((Fin (S.frame c).intermediate_bound) × Fin (D + n + 1)) (Fin m) F :=
    Matrix.of fun p a => ((S.frame c).trace_polynomial ((S.frame c).triv k (f a) * y ^ (p.1 : ℕ))).coeff p.2
  have hA : LinearIndependent F A.col := by
    rw [Fintype.linearIndependent_iff]
    intro x hx a
    by_contra hxa
    have hz : ∀ z : F, ∑ b, (z * x b) • f b ∈ S.valuation_ideal_span E k l := by
      intro z
      refine coefficient_valuation_implies_membership hE hc hW hy (linear_combination_in_span_schneider_lakserman_estimate homogeneous_submodule_as_span _) fun j hj i hi => ?_
      have h0 := congrFun hx (⟨j, hj⟩, ⟨i, by omega⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col, Matrix.transpose_apply, A,
        Matrix.of_apply, Pi.zero_apply] at h0
      rw [h_linear_map_3]
      simp_rw [mul_assoc, ← Finset.mul_sum, h0, mul_zero, map_zero]
      exact zero_le_one
    obtain ⟨π, hπ⟩ := l.valuation_exists_uniformizer F
    have pi_ne_zero_2 : π ≠ 0 := by
      rintro rfl
      rw [map_zero] at hπ
      exact WithZero.exp_ne_zero hπ.symm
    have h := valuation_bound_on_coefficients_schneider_lakserman_estimate hli homogeneous_submodule_as_span hf hN (hz ((N₀ * x a * π)⁻¹)) a
    have valuation_bound_submodule_2 : (N₀ : F) ≠ 0 := Nat.cast_ne_zero.2 hN₀
    rw [show (N₀ : F) * ((N₀ * x a * π)⁻¹ * x a) = π⁻¹ by field_simp, map_inv₀, hπ] at h
    simp at h
  obtain ⟨I, M, h_in_z_a, hM⟩ := exists_invertible_submatrix_with_val_bound (FinitePlace.mk l).1 A hA
  refine ⟨fun e => (I e).1, fun e => (I e).2, M, fun e => ⟨(I e).1.2, Nat.le_of_lt_succ (I e).2.2⟩, h_in_z_a,
    fun a e => valuation_bound_on_coefficients_schneider_lakserman_estimate hli homogeneous_submodule_as_span hf hN
      (coefficient_valuation_implies_membership hE hc hW hy (linear_combination_in_span_schneider_lakserman_estimate homogeneous_submodule_as_span fun b => M b e) fun j hj i hi => ?_) a⟩
  rw [h_linear_map_3]
  have := (finite_place_mk_le_one_iff_valuation_le_one l _).1 (hM (⟨j, hj⟩, ⟨i, by omega⟩) e)
  simpa only [Matrix.mul_apply, A, Matrix.of_apply, mul_comm] using this

end frame_indexing_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
