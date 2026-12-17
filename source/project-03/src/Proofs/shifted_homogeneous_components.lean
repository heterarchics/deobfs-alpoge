module
public import Proofs.graded_complex_homotopy

public section

universe u

namespace bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial

variable {ι B : Type*} [CommRing B]

private noncomputable def homogeneous_component_of_int (m : ℤ) : MvPolynomial ι B →ₗ[B] MvPolynomial ι B :=
  if 0 ≤ m then homogeneousComponent m.toNat else 0

private theorem coeff_homogeneous_component_of_int (m : ℤ) (p : MvPolynomial ι B) (e : ι →₀ ℕ) :
    (homogeneous_component_of_int m p).coeff e = if (e.degree : ℤ) = m then p.coeff e else 0 := by
  by_cases hm : 0 ≤ m
  · simp only [homogeneous_component_of_int, hm, ite_true, coeff_homogeneousComponent]
    congr 1
    exact propext (by omega)
  · rw [ite_eq_right (by omega)]
    simp [homogeneous_component_of_int, hm]

private theorem integer_homogeneous_component_is_homogeneous {m : ℤ} {p : MvPolynomial ι B}
    (h : homogeneous_component_of_int m p ≠ 0) :
    ∃ n : ℕ, (n : ℤ) = m ∧ (homogeneous_component_of_int m p).IsHomogeneous n := by
  by_cases hm : 0 ≤ m
  · refine ⟨m.toNat, by omega, ?_⟩
    simpa only [homogeneous_component_of_int, hm, ite_true] using homogeneousComponent_isHomogeneous m.toNat p
  · simp [homogeneous_component_of_int, hm] at h

private theorem integer_homogeneous_component_mul_homogeneous {f : MvPolynomial ι B} {n : ℕ} (hf : f.IsHomogeneous n)
    (m : ℤ) (q : MvPolynomial ι B) :
    homogeneous_component_of_int (n + m) (f * q) = f * homogeneous_component_of_int m q := by
  classical
  ext e
  rw [coeff_homogeneous_component_of_int, coeff_mul, coeff_mul]
  simp only [coeff_homogeneous_component_of_int]
  split_ifs with he
  · refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.mem_antidiagonal.1 hx]
      rw [ite_eq_left (by omega)]
    · simp [hf.coeff_eq_zero hd]
  · refine (Finset.sum_eq_zero fun x hx => ?_).symm
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.mem_antidiagonal.1 hx]
      rw [ite_eq_right (by omega), mul_zero]
    · simp [hf.coeff_eq_zero hd]

variable {a b : ℕ}

private noncomputable def shifted_homogeneous_components (t : Fin b → ℤ) (d : ℤ) (v : Fin b → MvPolynomial ι B) :
    Fin b → MvPolynomial ι B :=
  fun l => homogeneous_component_of_int (d - t l) (v l)

private def shifted_degree_support (t : Fin b → ℤ) (v : Fin b → MvPolynomial ι B) : Finset ℤ :=
  Finset.univ.biUnion fun l => (v l).support.image fun e => (e.degree : ℤ) + t l

private theorem sum_shifted_components_recover (t : Fin b → ℤ) (v : Fin b → MvPolynomial ι B) :
    ∑ d ∈ shifted_degree_support t v, shifted_homogeneous_components t d v = v := by
  funext l
  ext e
  have h_nilpotent_5 : ∀ d : ℤ, (e.degree : ℤ) = d - t l ↔ e.degree + t l = d := fun d => by omega
  simp only [Finset.sum_apply, coeff_sum, shifted_homogeneous_components, coeff_homogeneous_component_of_int, h_nilpotent_5,
    Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · by_contra kernel_nonzero
    exact h (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _,
      Finset.mem_image.2 ⟨e, mem_support_iff.2 (Ne.symm kernel_nonzero), rfl⟩⟩)

private theorem matrix_vec_mul_weighted_component {D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)}
    {ta : Fin a → ℤ} {tb : Fin b → ℤ}
    (hD : ∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n)
    (d : ℤ) (v : Fin b → MvPolynomial ι B) :
    D.mulVec (shifted_homogeneous_components tb d v) = shifted_homogeneous_components ta d (D.mulVec v) := by
  funext k
  simp only [shifted_homogeneous_components, Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : D k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := hD k l h
  rw [show d - ta k = n + (d - tb l) by omega, integer_homogeneous_component_mul_homogeneous hh]

theorem graded_matrix_kernel_factorization_holds : graded_matrix_kernel_factorization.{u} := by
  intro ι B _ _ _ a b D ta tb hD
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (LinearMap.ker D.mulVecLin)
  have existence_of_differentiable_determinant_function : ∀ v ∈ s, D.mulVec v = 0 := fun v boolean_component_weight => by
    simpa using (hs ▸ Submodule.subset_span boolean_component_weight : v ∈ LinearMap.ker D.mulVecLin)
  let P := s.sigma fun v => shifted_degree_support tb v
  let e := P.equivFin
  let col : Fin P.card → Fin b → MvPolynomial ι B :=
    fun j => shifted_homogeneous_components tb (e.symm j).1.2 (e.symm j).1.1
  have hcol : ∀ j, D.mulVec (col j) = 0 := fun j => by
    have boolean_component_weight : (e.symm j).1.1 ∈ s := (Finset.mem_sigma.1 (e.symm j).2).1
    simp only [col, matrix_vec_mul_weighted_component hD, existence_of_differentiable_determinant_function _ boolean_component_weight]
    funext k
    simp [shifted_homogeneous_components]
  refine ⟨P.card, fun j => (e.symm j).1.2, Matrix.of fun l j => col j l, ?_, ?_, ?_⟩
  · intro k j h
    obtain ⟨n, hn, hh⟩ := integer_homogeneous_component_is_homogeneous h
    exact ⟨n, hn, hh⟩
  · refine Matrix.ext fun k j => ?_
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hcol j) k
  · intro v boolean_component_weight
    have hmem : v ∈ Submodule.span (MvPolynomial ι B) (s : Set (Fin b → MvPolynomial ι B)) := by
      rw [hs]
      simpa using boolean_component_weight
    obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.1 hmem
    refine ⟨fun j => f (e.symm j).1.1, ?_⟩
    have hsum : ∑ x ∈ s, f x • x = ∑ j, f (e.symm j).1.1 • col j := by
      calc ∑ x ∈ s, f x • x = ∑ x ∈ P, f x.1 • shifted_homogeneous_components tb x.2 x.1 := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun x _ => ?_
            dsimp only
            rw [← Finset.smul_sum, sum_shifted_components_recover]
        _ = ∑ j, f (e.symm j).1.1 • col j := by
            rw [← Finset.sum_coe_sort P]
            exact (e.symm.sum_comp fun x => f x.1.1 • shifted_homogeneous_components tb x.1.2 x.1.1).symm
    rw [hsum]
    funext l
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, col, mul_comm]

end bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous
