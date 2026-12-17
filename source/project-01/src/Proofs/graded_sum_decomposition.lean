module
public import Proofs.graded_complex_homotopy
import Mathlib.Algebra.MonoidAlgebra.Grading

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

open graded_complex DirectSum

variable {ι B : Type*} [Fintype ι] [CommRing B]

private def sum_degree_hom (ι : Type*) [Fintype ι] : (ι → ℤ) →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

private lemma gradeBy_sum_iff {m : ℤ} {f : add_monoid_algebra_int_indexed ι B} :
    f ∈ AddMonoidAlgebra.gradeBy B (sum_degree_hom ι) m ↔ coeff_support_sum_eq m f :=
  Iff.rfl

private lemma decompose_coeff_of_gradeBy_sum (f : add_monoid_algebra_int_indexed ι B) (d : ℤ) (a : ι → ℤ) :
    (decompose (AddMonoidAlgebra.gradeBy B (sum_degree_hom ι)) f d : add_monoid_algebra_int_indexed ι B).coeff a =
      if sum_degree_hom ι a = d then f.coeff a else 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [decompose_add, add_apply, Submodule.coe_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hf, hg]
    split_ifs <;> simp
  | single b r =>
    rw [AddMonoidAlgebra.GradesBy.decompose_single, of_apply]
    by_cases hb : sum_degree_hom ι b = d
    · subst hb
      by_cases hab : b = a
      · subst hab
        simp
      · simp [hab]
    · simp only [hb, dite_false, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with ha
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with h
        · exact absurd (h ▸ ha) hb
        · rfl
      · rfl

private lemma support_preserved_under_decompose {J : Finset ι} {f : add_monoid_algebra_int_indexed ι B} (hf : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J f) (d : ℤ) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J
      (decompose (AddMonoidAlgebra.gradeBy B (sum_degree_hom ι)) f d : add_monoid_algebra_int_indexed ι B) := by
  intro a ha
  rw [Finsupp.mem_support_iff, decompose_coeff_of_gradeBy_sum] at ha
  split_ifs at ha
  · exact hf a (Finsupp.mem_support_iff.2 ha)
  · exact absurd rfl ha

private lemma homogeneous_implies_graded {p : MvPolynomial ι B} {n : ℕ} (hp : p.IsHomogeneous n) :
    coeff_support_sum_eq n (mv_polynomial_to_add_monoid_algebra_hom ι B p) := by
  intro a ha
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  have hn : (e.degree : ℤ) = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact_mod_cast hp (Finsupp.mem_support_iff.1 he)
  rw [Finsupp.degree_eq_sum] at hn
  simpa [finsupp_to_int_function_hom] using hn

theorem lifting_with_support_and_weight_graded_flatness_complex_3 : lifting_with_support_and_weight_graded_flatness_complex_2 := by
  intro ι B _ _ C j J m u hu hw
  set 𝒢 := AddMonoidAlgebra.gradeBy B (sum_degree_hom ι)
  set D := (C.diff j).map (mv_polynomial_to_add_monoid_algebra_hom ι B)
  have hD : ∀ k l, D k l ∈ 𝒢 (C.twist (j + 1) l - C.twist j k) := by
    intro k l
    by_cases h0 : C.diff j k l = 0
    · simp [D, h0]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l h0
    rw [← hn]
    exact homogeneous_implies_graded hh
  refine ⟨fun l => decompose 𝒢 (u l) (C.twist_shift (j + 1) m l),
    fun l => support_preserved_under_decompose (hu l) _, fun l => (decompose 𝒢 (u l) _).2, ?_⟩
  ext k : 1
  have key : ∀ l, (decompose 𝒢 (D k l * u l) (C.twist_shift j m k) : add_monoid_algebra_int_indexed ι B) =
      D k l * decompose 𝒢 (u l) (C.twist_shift (j + 1) m l) := by
    intro l
    have total_coeff_degree : C.twist_shift j m k = (C.twist (j + 1) l - C.twist j k) + C.twist_shift (j + 1) m l := by
      simp only [twist_shift]
      ring
    rw [total_coeff_degree, coe_decompose_mul_add_of_left_mem 𝒢 (hD k l)]
  rw [← decompose_of_mem_same 𝒢 (gradeBy_sum_iff.2 (hw k))]
  simp only [Matrix.mulVec, dotProduct, decompose_sum, DirectSum.sum_apply,
    Submodule.coe_sum, key]

end bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous
