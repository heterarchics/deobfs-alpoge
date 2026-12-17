module
public import Proofs.ramification_kahler_derivations

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler
open Finset

namespace subring_coefficient_closure

section Coeffs
variable {E M : Type} [CommRing E]

def all_coefficients_in_subring (A : Subring E) (g : MvPolynomial M E) : Prop := ∀ β, g.coeff β ∈ A

variable {A : Subring E}

theorem mem_poly_add {g h : MvPolynomial M E} (hg : all_coefficients_in_subring A g) (hh : all_coefficients_in_subring A h) :
    all_coefficients_in_subring A (g + h) :=
  fun β => by simpa using A.add_mem (hg β) (hh β)

theorem mem_poly_mul {g h : MvPolynomial M E} (hg : all_coefficients_in_subring A g) (hh : all_coefficients_in_subring A h) :
    all_coefficients_in_subring A (g * h) := by
  classical
  intro β
  rw [MvPolynomial.coeff_mul]
  exact A.sum_mem fun x _ => A.mul_mem (hg _) (hh _)

theorem mem_poly_const {a : E} (ha : a ∈ A) : all_coefficients_in_subring A (MvPolynomial.C a : MvPolynomial M E) := by
  classical
  intro β
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact ha
  · exact A.zero_mem

theorem mem_poly_one : all_coefficients_in_subring A (1 : MvPolynomial M E) := by
  rw [← MvPolynomial.C_1]
  exact mem_poly_const A.one_mem

theorem mem_poly_X_mul {g : MvPolynomial M E} (i : M) (hg : all_coefficients_in_subring A g) :
    all_coefficients_in_subring A (MvPolynomial.X i * g) := by
  classical
  intro β
  rw [MvPolynomial.coeff_X_mul']
  split_ifs
  · exact hg _
  · exact A.zero_mem

theorem mem_poly_finset_sum {N : Type} {s : Finset N} {g : N → MvPolynomial M E}
    (h : ∀ x ∈ s, all_coefficients_in_subring A (g x)) : all_coefficients_in_subring A (∑ x ∈ s, g x) := by
  intro β
  rw [MvPolynomial.coeff_sum]
  exact A.sum_mem fun x hx => h x hx β

theorem mem_poly_rational_smul [Algebra ℚ E] (hq : ∀ (q : ℚ), ∀ a ∈ A, q • a ∈ A) (q : ℚ) {g : MvPolynomial M E}
    (hg : all_coefficients_in_subring A g) : all_coefficients_in_subring A (q • g) := by
  intro β
  rw [MvPolynomial.coeff_smul]
  exact hq q _ (hg β)

theorem mem_poly_derivative [Fintype M] {D : M → E → E} (hD : ∀ i, ∀ a ∈ A, D i a ∈ A)
    {g : MvPolynomial M E} (hg : all_coefficients_in_subring A g) : all_coefficients_in_subring A (derivation_lift_to_mv_polynomial D g) := by
  classical
  unfold derivation_lift_to_mv_polynomial
  refine mem_poly_finset_sum fun i _ => mem_poly_X_mul i (mem_poly_finset_sum fun β _ => ?_)
  intro γ
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact hD i _ (hg β)
  · exact A.zero_mem

theorem mem_poly_iterate_map {δ : MvPolynomial M E → MvPolynomial M E}
    (hδ : ∀ g, all_coefficients_in_subring A g → all_coefficients_in_subring A (δ g)) (m : ℕ) {g : MvPolynomial M E} (hg : all_coefficients_in_subring A g) :
    all_coefficients_in_subring A (δ^[m] g) := by
  induction m with
  | zero => exact hg
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact hδ _ ih

theorem mem_poly_power_series_coeff [Algebra ℚ E] (hq : ∀ (q : ℚ), ∀ a ∈ A, q • a ∈ A) {δ : MvPolynomial M E → MvPolynomial M E}
    (hδ : ∀ g, all_coefficients_in_subring A g → all_coefficients_in_subring A (δ g)) {f : MvPolynomial M E} (hf : all_coefficients_in_subring A f) (m : ℕ) :
    all_coefficients_in_subring A (PowerSeries.coeff m (scale_lattice_mod_M δ f)) := by
  unfold scale_lattice_mod_M
  rw [PowerSeries.coeff_mk]
  exact mem_poly_rational_smul hq _
    (mem_poly_iterate_map (fun g hg => mem_poly_add (hδ g hg) (mem_poly_mul hf hg)) m mem_poly_one)

theorem derivative_coeff_zero [Fintype M] {D : M → E → E} {g : MvPolynomial M E}
    (h : ∀ i β, D i (g.coeff β) = 0) : derivation_lift_to_mv_polynomial D g = 0 := by
  unfold derivation_lift_to_mv_polynomial
  simp [h]

theorem derivative_const_formula [Fintype M] {D : M → E → E} (hD : ∀ i, D i 0 = 0) (a : E) :
    derivation_lift_to_mv_polynomial D (MvPolynomial.C a) = ∑ i, MvPolynomial.X i * MvPolynomial.C (D i a) := by
  classical
  unfold derivation_lift_to_mv_polynomial
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : a = 0
  · subst ha
    simp [hD]
  · rw [MvPolynomial.C_apply, MvPolynomial.support_monomial]
    simp only [ha, ↓reduceIte, sum_singleton, MvPolynomial.coeff_monomial]
    rfl

end Coeffs

section step_function_structure_matrix_step_filtration_foundations
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type}
  [DecidableEq ι] {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} (Y : ramification_data_heights_valuations_kahler P)

theorem pd_inl_inl_formula (j j' : 𝓑.witt_polynomial_data_index_type) :
    Y.pd (.inl j') (Y.uniformizer_x (.inl j)) = -(if j' = j then 1 else 0) := by
  rw [ramification_data_heights_valuations_kahler.uniformizer_x, map_sub, Y.pd_vanishes, Y.pd_commutes_algebra_map, P.pd_diagonal]
  split_ifs with h h' h'
  · rw [𝓑.det_t_eq_one, map_one, map_one, zero_sub]
  · exact absurd (Sum.inl_injective h) h'
  · subst h'
    exact absurd rfl h
  · simp

theorem pd_inl_inr_zero (j : 𝓑.witt_polynomial_data_index_type) (l : ι) : Y.pd (.inl j) (Y.uniformizer_x (.inr l))⁻¹ = 0 := by
  rw [Derivation.leibniz_inv, ramification_data_heights_valuations_kahler.uniformizer_x, map_sub, Y.pd_vanishes, Y.pd_commutes_algebra_map, P.pd_diagonal]
  simp

theorem subalgebra_rational_smul (S : Subalgebra P.L Y.E) (q : ℚ) {a : Y.E} (ha : a ∈ S) : q • a ∈ S := by
  rw [Rat.smul_def, ← map_ratCast (algebraMap P.L Y.E)]
  exact S.mul_mem (S.algebraMap_mem _) ha

variable {M : Type} [Fintype M]

theorem mem_ideal_from_order (𝒪 : ramification_filtration Y) (p : M ↪ ι)
    (hreg : ∀ l n i, Y.corrected_derivative l n i ∈ 𝒪.O (𝒪.pt (.inr i)))
    (hoff : ∀ l n v, v ∉ Set.range 𝒪.pt → Y.derivative_element l n ∈ 𝒪.O v) (v : 𝒪.Λ)
    (hj : ∀ j, v ≠ 𝒪.pt (.inl j)) (hi : ∀ i, v ≠ 𝒪.pt (.inr (p i))) :
    all_coefficients_in_subring (𝒪.O v).toSubring (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.derivative_element (p i) 0)) := by
  refine mem_poly_finset_sum fun i _ => mem_poly_X_mul i (mem_poly_const ?_)
  by_cases boolean_component_weight : v ∈ Set.range 𝒪.pt
  · obtain ⟨q, rfl⟩ := boolean_component_weight
    cases q with
    | inl j => exact absurd rfl (hj j)
    | inr l =>
      have kernel_nonzero : p i ≠ l := fun h => hi i (h ▸ rfl)
      simpa [ramification_data_heights_valuations_kahler.corrected_derivative, kernel_nonzero] using hreg (p i) 0 l
  · exact hoff _ _ _ boolean_component_weight

variable [CharZero k]

def pd_sum_derivation (s : 𝓑.witt_polynomial_data_index_type → P.L) : Derivation ℚ Y.E Y.E :=
  (∑ j, algebraMap P.L Y.E (s j) • Y.pd (.inl j)).restrictScalars ℚ

theorem pd_sum_derivation_apply (s : 𝓑.witt_polynomial_data_index_type → P.L) (g : Y.E) :
    pd_sum_derivation Y s g = ∑ j, s j • Y.pd (.inl j) g := by
  simp [pd_sum_derivation, Algebra.smul_def]

theorem pd_sum_preserves_ideal (𝒪 : ramification_filtration Y) (s : 𝓑.witt_polynomial_data_index_type → P.L) (l : 𝒪.Λ) {a : Y.E} (ha : a ∈ 𝒪.O l) :
    pd_sum_derivation Y s a ∈ 𝒪.O l := by
  rw [pd_sum_derivation_apply]
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (𝒪.upper_range_set_is_closed _ l a ha) _

theorem eq_derivation_image (p : M → ι) {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = derivation_lift_to_mv_polynomial (fun i => ⇑(pd_sum_derivation Y (transition_coefficient_heights_valuations_kahler P (p i)))) g) :
    Y.ramification_power_series p = scale_lattice_mod_M δ (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.derivative_element (p i) 0)) := by
  unfold ramification_data_heights_valuations_kahler.ramification_power_series
  congr 1
  funext g
  rw [hδ]
  congr 1
  funext i a
  rw [pd_sum_derivation_apply]

theorem derivation_coeff_preserves_ideal (𝒪 : ramification_filtration Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = derivation_lift_to_mv_polynomial (fun i => ⇑(pd_sum_derivation Y (transition_coefficient_heights_valuations_kahler P (p i)))) g) (l : 𝒪.Λ)
    {f : MvPolynomial M Y.E} (hf : all_coefficients_in_subring (𝒪.O l).toSubring f) (m : ℕ) :
    all_coefficients_in_subring (𝒪.O l).toSubring (PowerSeries.coeff m (scale_lattice_mod_M δ f)) :=
  mem_poly_power_series_coeff (fun q _ ha => subalgebra_rational_smul Y _ q ha)
    (fun g hg => (hδ g).symm ▸ mem_poly_derivative (fun _ _ ha => pd_sum_preserves_ideal Y 𝒪 _ l ha) hg) hf m

theorem iterated_derivation_preserves_ideal (𝒪 : ramification_filtration Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = derivation_lift_to_mv_polynomial (fun i => ⇑(pd_sum_derivation Y (transition_coefficient_heights_valuations_kahler P (p i)))) g) (l : 𝒪.Λ) (m : ℕ)
    {g : MvPolynomial M Y.E} (hg : all_coefficients_in_subring (𝒪.O l).toSubring g) :
    all_coefficients_in_subring (𝒪.O l).toSubring ((⇑δ)^[m] g) :=
  mem_poly_iterate_map
    (fun g hg => (hδ g).symm ▸ mem_poly_derivative (fun _ _ ha => pd_sum_preserves_ideal Y 𝒪 _ l ha) hg) m hg

theorem coeff_times_variable_in_ideal (hT : determinant_trace_identity) (𝒪 : ramification_filtration Y) (p : M → ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = derivation_lift_to_mv_polynomial (fun i => ⇑(pd_sum_derivation Y (transition_coefficient_heights_valuations_kahler P (p i)))) g)
    (hq : ∀ l j, Y.derivative_element l 0 + transition_coefficient_heights_valuations_kahler P l j • (Y.uniformizer_x (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j)))
    (j : 𝓑.witt_polynomial_data_index_type) (m : ℕ) (β : M →₀ ℕ) :
    Y.uniformizer_x (.inl j) * (PowerSeries.coeff m
      (scale_lattice_mod_M δ (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.derivative_element (p i) 0)))).coeff β ∈ 𝒪.O (𝒪.pt (.inl j)) := by
  set z := Y.uniformizer_x (.inl j)
  set f : MvPolynomial M Y.E := ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.derivative_element (p i) 0)
  set g : MvPolynomial M Y.E := ∑ i, MvPolynomial.X i * MvPolynomial.C (-(transition_coefficient_heights_valuations_kahler P (p i) j • z⁻¹))
  have hz : z ≠ 0 := 𝒪.uniformizer_nonzero _
  have hij_result : δ (MvPolynomial.C z) = g * MvPolynomial.C z := by
    rw [hδ, derivative_const_formula (fun i => map_zero _), Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← map_mul, pd_sum_derivation_apply]
    congr 2
    simp only [z, pd_inl_inl_formula, smul_neg, smul_ite, smul_zero, sum_neg_distrib, sum_ite_eq', mem_univ,
      ↓reduceIte, neg_mul, smul_mul_assoc, inv_mul_cancel₀ hz]
  have hfg : f - g = ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.derivative_element (p i) 0 + transition_coefficient_heights_valuations_kahler P (p i) j • z⁻¹) := by
    simp only [f, g, ← sum_sub_distrib, map_add, map_neg]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hA : all_coefficients_in_subring (𝒪.O (𝒪.pt (.inl j))).toSubring (f - g) := by
    rw [hfg]
    exact mem_poly_finset_sum fun i _ => mem_poly_X_mul i (mem_poly_const (hq (p i) j))
  rw [← MvPolynomial.coeff_C_mul, show f = g + (f - g) by ring, (hT (MvPolynomial M Y.E) δ).1, PowerSeries.coeff_mul, mul_sum]
  refine mem_poly_finset_sum (A := (𝒪.O (𝒪.pt (.inl j))).toSubring) (fun x _ => ?_) β
  rw [← mul_assoc, (hT (MvPolynomial M Y.E) δ).2.2.1 g (MvPolynomial.C z) x.1 hij_result]
  exact mem_poly_mul (mem_poly_rational_smul (fun q _ ha => subalgebra_rational_smul Y _ q ha) _
    (iterated_derivation_preserves_ideal Y 𝒪 p hδ _ _ (mem_poly_const (𝒪.y_in_ring_derivation_localization_and_maximal_ideal _))))
    (derivation_coeff_preserves_ideal Y 𝒪 p hδ _ hA _)

theorem exp_derivation_factorization (hT : determinant_trace_identity) (𝒪 : ramification_filtration Y) (p : M ↪ ι)
    {δ : Derivation ℚ (MvPolynomial M Y.E) (MvPolynomial M Y.E)}
    (hδ : ∀ g, δ g = derivation_lift_to_mv_polynomial (fun i => ⇑(pd_sum_derivation Y (transition_coefficient_heights_valuations_kahler P (p i)))) g)
    (hreg : ∀ l n i, Y.corrected_derivative l n i ∈ 𝒪.O (𝒪.pt (.inr i))) (i : M) :
    ∃ χ : PowerSeries (MvPolynomial M Y.E),
      (∀ m β, (PowerSeries.coeff m χ).coeff β ∈ 𝒪.O (𝒪.pt (.inr (p i)))) ∧
      scale_lattice_mod_M δ (∑ l, MvPolynomial.X l * MvPolynomial.C (Y.derivative_element (p l) 0)) =
        exponential_power_series_heights_valuations_kahler (MvPolynomial.X i * MvPolynomial.C (Y.uniformizer_x (.inr (p i)))⁻¹) * χ := by
  classical
  set w := (Y.uniformizer_x (.inr (p i)))⁻¹
  set f : MvPolynomial M Y.E := ∑ l, MvPolynomial.X l * MvPolynomial.C (Y.derivative_element (p l) 0)
  have hr : f - MvPolynomial.X i * MvPolynomial.C w =
      ∑ l, MvPolynomial.X l * MvPolynomial.C (Y.corrected_derivative (p l) 0 (p i)) := by
    simp only [f, ramification_data_heights_valuations_kahler.corrected_derivative, map_sub, mul_sub, sum_sub_distrib, p.injective.eq_iff, zero_add,
      pow_one, apply_ite MvPolynomial.C, map_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, w]
  have h0 : δ (MvPolynomial.X i * MvPolynomial.C w) = 0 := by
    rw [hδ]
    refine derivative_coeff_zero fun l β => ?_
    rw [mul_comm, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs
    · rw [pd_sum_derivation_apply]
      simp [w, pd_inl_inr_zero]
    · exact map_zero _
  refine ⟨scale_lattice_mod_M δ (f - MvPolynomial.X i * MvPolynomial.C w), fun m β => ?_, ?_⟩
  · refine derivation_coeff_preserves_ideal Y 𝒪 p hδ _ ?_ m β
    rw [hr]
    exact mem_poly_finset_sum fun l _ => mem_poly_X_mul l (mem_poly_const (hreg _ _ _))
  · rw [← (hT (MvPolynomial M Y.E) δ).2.1 _ h0, ← (hT (MvPolynomial M Y.E) δ).1, add_sub_cancel]

end step_function_structure_matrix_step_filtration_foundations

end subring_coefficient_closure

open subring_coefficient_closure in
theorem main_result_60 : subring_coefficient_closure := by
  intro hT hP h_closed_ball_prop k K _ _ _ _ 𝓑 ι M _ _ P Y 𝒪 p
  obtain ⟨hreg, hoff, hq, -⟩ := h_closed_ball_prop k K 𝓑 ι P Y 𝒪
  obtain ⟨δ, hδ⟩ := (hP Y.E M fun i => pd_sum_derivation Y (transition_coefficient_heights_valuations_kahler P (p i))).1
  rw [eq_derivation_image Y p hδ]
  exact ⟨fun m β v hj hi => derivation_coeff_preserves_ideal Y 𝒪 p hδ v (mem_ideal_from_order Y 𝒪 p hreg hoff v hj hi) m β,
    fun m β j => coeff_times_variable_in_ideal Y hT 𝒪 p hδ hq j m β, exp_derivation_factorization Y hT 𝒪 p hδ hreg⟩

end valuation_height_bounds_3.heights_valuations_kahler
