module
public import Proofs.iterated_growth_bound
public import Proofs.resultant_valuation_ratio
public import Proofs.poly_coeff_height_bounds_2
public import Proofs.local_valuation_factorization
public import Proofs.derivation_nonsingular_matrix

@[expose] public section

noncomputable section
namespace bounded_height_framework.derivation_valuation_main.gaussian_space_structure
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_counting_lift.resultant_valuation_derivations

theorem sum_prod_div_distrib {K : Type*} [Field K] {t m : ℕ} (c : Fin t → K) (w : Fin t → Fin m → K) (J : K) :
    (∑ a, c a * ∏ e, w a e) / J ^ m = ∑ a, c a * ∏ e, (w a e / J) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]

theorem aeval_ratio_in_spec_pullback_ring (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) :
    aeval (fun i => P.x i / P.x b) p ∈ P.local_deriv_bound b := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact intCast_mem _ a
  | add p p' hp hp' => rw [map_add]; exact add_mem hp hp'
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

theorem valuation_unit_product_pair_derivation_vandermonde (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) (q : PrimeSpectrum (P.local_deriv_bound b))
    (hq : ∀ s : P.local_deriv_bound b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1) {j : Fin P.r}
    (hj : O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) {u : P.K} (hu : P.unit_condition b q u) :
    O.valuation u = 1 ∧ ∃ s ∈ P.local_deriv_bound b, O.valuation s = 1 ∧ s * u ∈ P.local_deriv_bound b := by
  obtain ⟨hu0, hreg⟩ := hu
  obtain ⟨N, h1, h2⟩ := hreg j
  have hle := (O.valuation_le_one_iff _).2 (element_in_subring_from_local_valuation_condition P O b hQ hx q hq h1)
  have hle' := (O.valuation_le_one_iff _).2 (element_in_subring_from_local_valuation_condition P O b hQ hx q hq h2)
  rw [map_mul, map_pow, hj, one_pow, one_mul] at hle hle'
  have hmul : O.valuation u * O.valuation u⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hu0, map_one]
  refine ⟨le_antisymm hle ?_, ?_⟩
  · calc (1 : _) = O.valuation u * O.valuation u⁻¹ := hmul.symm
      _ ≤ O.valuation u * 1 := by gcongr
      _ = O.valuation u := mul_one _
  · obtain ⟨s, hs, transcendence_basis_implies_intermediate_field_generation⟩ := h1
    refine ⟨s * aeval (fun i => P.x i / P.x b) (P.g j) ^ N,
      mul_mem s.2 (pow_mem (aeval_ratio_in_spec_pullback_ring P b (P.g j)) N), ?_, ?_⟩
    · rw [map_mul, map_pow, hj, one_pow, mul_one, hq s hs]
    · rw [mul_assoc]
      exact transcendence_basis_implies_intermediate_field_generation

theorem valuation_one_generator (P : Pair) (O : ValuationSubring P.K) (b i : Fin (P.M + 1))
    (hi : P.x i / P.x b ∈ O) :
    ∃ e : Fin 2, O.valuation (pair_key_from_index P (pair_index_equiv P.M (e, b, i))) = 1 ∧
      ∀ j, P.shift_deriv j (pair_key_from_index P (pair_index_equiv P.M (e, b, i))) = P.shift_deriv j (P.x i / P.x b) := by
  by_cases h : O.valuation (P.x i / P.x b) = 1
  · exact ⟨0, by rw [pair_ratio_case_zero]; exact ⟨h, fun _ => rfl⟩⟩
  · refine ⟨1, ?_⟩
    rw [pair_ratio_case_one]
    refine ⟨Valuation.map_one_add_of_lt _
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr hi) h), fun j => ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add]

theorem denominator_clearing_pair_derivation_vandermonde (P : Pair) {t : ℕ} (u : Fin t → P.K) (ι : Fin (2 * (P.M + 1) ^ 2) → Fin t)
    (hι : ∀ l, u (ι l) = pair_key_from_index P l) {m k N : ℕ} (f : Fin N → P.K) (hf : ∀ i, P.decomposition_property m k (f i))
    (O : ValuationSubring P.K) (b : Fin (P.M + 1)) (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O)
    {j : Fin P.r} (hj : O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) :
    ∃ I : Fin P.n → Fin t, P.determinant_ratio (u ∘ I) ≠ 0 ∧ (∀ i, f i / (P.x b ^ k * P.determinant_ratio (u ∘ I) ^ m) ∈ O) ∧
      ∀ l, O.valuation (u (I l)) = 1 := by
  obtain ⟨q, hq⟩ := grid_element_is_image P O b hQ hx
  obtain ⟨σ₁, h₁⟩ := pair_matrix_nonsingular_det P b
  obtain ⟨σ₀, h_convolution⟩ := Finite.exists_max fun σ : Fin P.n → Fin (P.M + 1) =>
    O.valuation (Matrix.of fun i j => P.shift_deriv j (P.x (σ i) / P.x b)).det
  have h₀ : (Matrix.of fun i j => P.shift_deriv j (P.x (σ₀ i) / P.x b)).det ≠ 0 := by
    intro h
    have h' := h_convolution σ₁
    simp only [h, map_zero] at h'
    exact h₁ ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  choose e he using fun i => valuation_one_generator P O b (σ₀ i) (hx _)
  let I₀ : Fin P.n → Fin (2 * (P.M + 1) ^ 2) := fun i => pair_index_equiv P.M (e i, b, σ₀ i)
  have hI : u ∘ (ι ∘ I₀) = pair_key_from_index P ∘ I₀ := funext fun i => hι (I₀ i)
  have hu : ∀ i, O.valuation ((pair_key_from_index P ∘ I₀) i) = 1 := fun i => (he i).1
  have hdu : ∀ i j, P.shift_deriv j ((pair_key_from_index P ∘ I₀) i) = P.shift_deriv j (P.x (σ₀ i) / P.x b) :=
    fun i => (he i).2
  refine ⟨ι ∘ I₀, ?_, fun i => ?_, fun l => ?_⟩
  · rw [hI]
    exact resultant_nonzero_under_valuation P O b σ₀ h₀ _ hu hdu
  · obtain ⟨t', c, w, hc, hw, heq⟩ := hf i b q
    rw [hI, ← div_div, heq, sum_prod_div_distrib]
    refine sum_mem fun a _ =>
      mul_mem (element_in_subring_from_local_valuation_condition P O b hQ hx q hq (hc a)) (prod_mem fun l _ => ?_)
    have hw' := fun i => valuation_unit_product_pair_derivation_vandermonde P O b hQ hx q hq hj (hw a l i)
    exact resultant_ratio_in_valuation_ring P O b hQ hx σ₀ h_convolution h₀ _ hu hdu (w a l) (fun i => (hw' i).1)
      fun i => (hw' i).2
  · show O.valuation (u (ι (I₀ l))) = 1
    rw [hι]
    exact hu l

end bounded_height_framework.derivation_valuation_main.gaussian_space_structure
