module
public import Proofs.graded_complex_homotopy

public section

namespace bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial graded_complex

variable {ι B : Type*} [CommRing B]

private lemma coeff_support_of_finset_sum {κ : Type*} {s : Finset κ}
    {g : κ → add_monoid_algebra_int_indexed ι B} {a : ι → ℤ} (ha : a ∈ (∑ l ∈ s, g l).coeff.support) :
    ∃ l ∈ s, a ∈ (g l).coeff.support := by
  classical
  rw [AddMonoidAlgebra.coeff_sum] at ha
  simpa using Finsupp.support_finsetSum ha

private lemma coeff_support_maps_to_integer_exponent {p : MvPolynomial ι B}
    {a : ι → ℤ} (ha : a ∈ (mv_polynomial_to_add_monoid_algebra_hom ι B p).coeff.support) :
    ∃ e ∈ p.support, finsupp_to_int_function_hom ι e = a := by
  classical
  simpa [mv_polynomial_to_add_monoid_algebra_hom] using Finsupp.mapDomain_support ha

private lemma coeff_support_of_product {p : MvPolynomial ι B} {f : add_monoid_algebra_int_indexed ι B}
    {a : ι → ℤ} (ha : a ∈ (mv_polynomial_to_add_monoid_algebra_hom ι B p * f).coeff.support) :
    ∃ e ∈ p.support, ∃ b ∈ f.coeff.support, finsupp_to_int_function_hom ι e + b = a := by
  classical
  obtain ⟨c, hc, b, hb, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset _ _ ha)
  obtain ⟨e, he, rfl⟩ := coeff_support_maps_to_integer_exponent hc
  exact ⟨e, he, b, hb, rfl⟩

private lemma variable_disjoint_mul_right {J : Finset ι} (p : MvPolynomial ι B) {f : add_monoid_algebra_int_indexed ι B}
    (hf : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J f) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (mv_polynomial_to_add_monoid_algebra_hom ι B p * f) := by
  intro a ha i hi
  obtain ⟨e, -, b, hb, rfl⟩ := coeff_support_of_product ha
  exact add_nonneg (Int.natCast_nonneg (e i)) (hf b hb i hi)

private lemma total_degree_mul_homogeneous [Fintype ι] {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) {f : add_monoid_algebra_int_indexed ι B} {d : ℤ} (hf : coeff_support_sum_eq d f) :
    coeff_support_sum_eq (n + d) (mv_polynomial_to_add_monoid_algebra_hom ι B p * f) := by
  intro a ha
  obtain ⟨e, he, b, hb, rfl⟩ := coeff_support_of_product ha
  have hn : ∑ i, e i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.1 he)
  simp only [Pi.add_apply, Finset.sum_add_distrib, hf b hb, ← hn]
  simp [finsupp_to_int_function_hom]

namespace graded_complex

variable (C : graded_complex ι B)

private lemma rank_coefficient_expansion_via_difference (j : ℕ) (c : Finset ι → Fin (C.rank (j + 1)) → add_monoid_algebra_int_indexed ι B)
    (J : Finset ι) (k : Fin (C.rank j)) :
    C.apply_diff_matrix j c J k = ∑ l, mv_polynomial_to_add_monoid_algebra_hom ι B (C.diff j k l) * c J l := by
  simp [apply_diff_matrix, Matrix.mulVec, dotProduct]

end graded_complex

theorem complex_boundary_preserves_degree_weight_graded_flatness_complex_3 : complex_boundary_preserves_degree_weight_graded_flatness_complex_2 := by
  intro ι B _ _ _ C j n m c
  refine ⟨fun hc => ⟨fun J left_kernel_of_one_minus_eps => hc.card_eq J fun h0 => left_kernel_of_one_minus_eps ?_, fun J k => ?_⟩, fun hc J k => ?_⟩
  · simp [apply_diff_matrix, h0]
  · intro a ha i hi
    rw [C.rank_coefficient_expansion_via_difference] at ha
    obtain ⟨l, -, hl⟩ := coeff_support_of_finset_sum ha
    exact variable_disjoint_mul_right _ (hc.atom_in_empty_support J l) a hl i hi
  · intro a ha
    rw [C.rank_coefficient_expansion_via_difference] at ha
    obtain ⟨l, -, hl⟩ := coeff_support_of_finset_sum ha
    by_cases h0 : C.diff j k l = 0
    · simp [h0] at hl
    obtain ⟨d, hd, hh⟩ := C.homogeneous j k l h0
    have := total_degree_mul_homogeneous hh (hc J l) a hl
    simp only [graded_complex.twist_shift] at this ⊢
    omega

end bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous
