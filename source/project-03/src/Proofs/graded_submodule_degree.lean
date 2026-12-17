module
public import Proofs.graded_complex_homotopy

@[expose] public section

universe u

namespace bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι B : Type*} [CommRing B]

private lemma homogeneous_component_mul_homogeneous_left {φ ψ : MvPolynomial ι B} {n m : ℕ}
    (hφ : φ.IsHomogeneous n) (h : n ≤ m) :
    homogeneousComponent m (φ * ψ) = φ * homogeneousComponent (m - n) ψ := by
  rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_le (homogeneousSubmodule ι B) hφ h

private lemma homogeneous_component_mul_vanishes {φ ψ : MvPolynomial ι B} {n m : ℕ}
    (hφ : φ.IsHomogeneous n) (h : m < n) : homogeneousComponent m (φ * ψ) = 0 := by
  rw [← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le (homogeneousSubmodule ι B) hφ
    (not_le.2 h)

private noncomputable def graded_submodule_by_integer_degree (e : ℤ) : Submodule B (MvPolynomial ι B) :=
  if 0 ≤ e then homogeneousSubmodule ι B e.toNat else ⊥

private lemma graded_piece_iff_homogeneous_aeval (C : graded_complex ι B) {j : ℕ} {d : ℤ}
    {v : Fin (C.rank j) → MvPolynomial ι B} :
    v ∈ C.span_power j d ↔ ∀ l, v l ∈ graded_submodule_by_integer_degree (d - C.twist j l) := by
  simp [graded_complex.span_power, graded_submodule_by_integer_degree, Submodule.mem_pi]

private lemma mem_nonneg_degree_implies_homogeneous {e : ℤ} {p : MvPolynomial ι B}
    (hp : p ∈ graded_submodule_by_integer_degree e) (he : 0 ≤ e) : p.IsHomogeneous e.toNat := by
  simpa [graded_submodule_by_integer_degree, he] using hp

private lemma mem_neg_degree_implies_zero {e : ℤ} {p : MvPolynomial ι B}
    (hp : p ∈ graded_submodule_by_integer_degree e) (he : e < 0) : p = 0 := by
  simpa [graded_submodule_by_integer_degree, not_le.2 he] using hp

private lemma mul_preserves_graded_shift {a p : MvPolynomial ι B} {s t d : ℤ}
    (ha : a ≠ 0 → ∃ n : ℕ, (n : ℤ) = s - t ∧ a.IsHomogeneous n)
    (hp : p ∈ graded_submodule_by_integer_degree (d - s)) : a * p ∈ graded_submodule_by_integer_degree (d - t) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  obtain ⟨n, hn, hna⟩ := ha ha0
  rcases lt_or_ge (d - s) 0 with hs | hs
  · simp [mem_neg_degree_implies_zero hp hs]
  have hpe := mem_nonneg_degree_implies_homogeneous hp hs
  have ht : 0 ≤ d - t := by omega
  simp only [graded_submodule_by_integer_degree, ht, ↓reduceIte, mem_homogeneousSubmodule]
  convert hna.mul hpe using 1
  omega

private lemma diff_maps_into_submodule (C : graded_complex ι B) (j : ℕ) {d : ℤ}
    {v : Fin (C.rank (j + 1)) → MvPolynomial ι B} (boolean_component_weight : v ∈ C.span_power (j + 1) d) :
    (C.diff j).mulVec v ∈ C.span_power j d := by
  rw [graded_piece_iff_homogeneous_aeval] at boolean_component_weight ⊢
  intro k
  rw [Matrix.mulVec, dotProduct]
  exact Submodule.sum_mem _ fun l _ ↦ mul_preserves_graded_shift (C.homogeneous j k l) (boolean_component_weight l)

private lemma lift_graded_element_via_diff (C : graded_complex ι B) (j : ℕ) {d : ℤ}
    {v : Fin (C.rank (j + 1)) → MvPolynomial ι B} (boolean_component_weight : v ∈ C.span_power (j + 1) d)
    {u : Fin (C.rank (j + 2)) → MvPolynomial ι B} (hu : (C.diff (j + 1)).mulVec u = v) :
    ∃ u' ∈ C.span_power (j + 2) d, (C.diff (j + 1)).mulVec u' = v := by
  classical
  set u' : Fin (C.rank (j + 2)) → MvPolynomial ι B := fun l ↦
    if 0 ≤ d - C.twist (j + 2) l then homogeneousComponent (d - C.twist (j + 2) l).toNat (u l)
    else 0
  have hmem : u' ∈ C.span_power (j + 2) d := by
    rw [graded_piece_iff_homogeneous_aeval]
    intro l
    by_cases hl : 0 ≤ d - C.twist (j + 2) l
    · simp only [u', hl, ↓reduceIte, graded_submodule_by_integer_degree, mem_homogeneousSubmodule]
      exact homogeneousComponent_isHomogeneous _ _
    · simp only [u', hl, ↓reduceIte]
      exact zero_mem _
  refine ⟨u', hmem, funext fun k ↦ ?_⟩
  have h_val_lt_one_5 := (graded_piece_iff_homogeneous_aeval C).1 boolean_component_weight k
  have hwk := (graded_piece_iff_homogeneous_aeval C).1 (diff_maps_into_submodule C (j + 1) hmem) k
  rcases lt_or_ge (d - C.twist (j + 1) k) 0 with hk | hk
  · rw [mem_neg_degree_implies_zero hwk hk, mem_neg_degree_implies_zero h_val_lt_one_5 hk]
  rw [← homogeneousComponent_eq_self (mem_nonneg_degree_implies_homogeneous h_val_lt_one_5 hk), ← hu]
  simp only [Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rcases eq_or_ne (C.diff (j + 1) k l) 0 with h0 | h0
  · simp [h0]
  obtain ⟨n, hn, exists_compatible_beta⟩ := C.homogeneous (j + 1) k l h0
  replace hn : (n : ℤ) = C.twist (j + 2) l - C.twist (j + 1) k := hn
  rcases lt_or_ge (d - C.twist (j + 1) k).toNat n with hlt | hle
  · have hl : ¬0 ≤ d - C.twist (j + 2) l := by omega
    rw [homogeneous_component_mul_vanishes exists_compatible_beta hlt]
    simp only [u', hl, ↓reduceIte, mul_zero]
  · have hl : 0 ≤ d - C.twist (j + 2) l := by omega
    rw [homogeneous_component_mul_homogeneous_left exists_compatible_beta hle]
    simp only [u', hl, ↓reduceIte]
    congr 3
    omega

theorem differential_exactness_property_instance : differential_exactness_property.{u} := by
  intro ι B _ _ C j
  refine ⟨fun d v boolean_component_weight ↦ diff_maps_into_submodule C j boolean_component_weight, fun d₀ ↦ ⟨fun h d hd v boolean_component_weight cons_le_sum_pairs ↦ ?_, ?_⟩⟩
  · obtain ⟨u, hu⟩ := h d hd v boolean_component_weight cons_le_sum_pairs
    exact lift_graded_element_via_diff C j boolean_component_weight hu
  · intro h d hd v boolean_component_weight cons_le_sum_pairs
    obtain ⟨u, -, hu⟩ := h d hd v boolean_component_weight cons_le_sum_pairs
    exact ⟨u, hu⟩

end bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous
