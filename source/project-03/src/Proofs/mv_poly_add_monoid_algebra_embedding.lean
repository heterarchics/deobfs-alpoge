module
public import Proofs.add_monoid_algebra_resultant
public import Mathlib.Algebra.MonoidAlgebra.Grading

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous.mv_poly_nonneg_support_embedding

open MvPolynomial

variable {ι B : Type*} [CommRing B]

section Laurent

theorem finsupp_to_laurent_injective : Function.Injective (finsupp_to_int_function_hom ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [finsupp_to_int_function_hom] using congrFun h i

theorem coeff_support_nonneg {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (mv_polynomial_to_add_monoid_algebra_hom ι B p).coeff.support) (i : ι) : 0 ≤ a i := by
  classical
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  exact Int.natCast_nonneg (d i)

theorem nonneg_laurent_is_polynomial [Finite ι] (f : add_monoid_algebra_int_indexed ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, mv_polynomial_to_add_monoid_algebra_hom ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ finsupp_to_laurent_injective f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [finsupp_to_int_function_hom, hf a ha i]

theorem single_mul_coeff_support {b a : ι → ℤ} {f : add_monoid_algebra_int_indexed ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

theorem monomial_image_eq_single (d : ι →₀ ℕ) (r : B) :
    mv_polynomial_to_add_monoid_algebra_hom ι B (monomial d r) = AddMonoidAlgebra.single (finsupp_to_int_function_hom ι d) r := by
  simp only [mv_polynomial_to_add_monoid_algebra_hom, AddMonoidAlgebra.mapDomainRingHom_apply]
  exact AddMonoidAlgebra.mapDomain_single

def nonneg_outside_J_submodule (J : Finset ι) : Submodule B (add_monoid_algebra_int_indexed ι B) :=
  AddMonoidAlgebra.supported B B {a | ∀ i ∉ J, 0 ≤ a i}

theorem submodule_membership_iff {J : Finset ι} {f : add_monoid_algebra_int_indexed ι B} :
    f ∈ nonneg_outside_J_submodule J ↔ renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J f := by
  simp [nonneg_outside_J_submodule, AddMonoidAlgebra.mem_supported, Set.subset_def, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2]

theorem image_has_finite_support_subset (J : Finset ι) (p : MvPolynomial ι B) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (mv_polynomial_to_add_monoid_algebra_hom ι B p) :=
  fun _ ha i _ => coeff_support_nonneg ha i

theorem single_satisfies_predicate {J : Finset ι} {b : ι → ℤ} (hb : ∀ i ∉ J, 0 ≤ b i) (r : B) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (AddMonoidAlgebra.single b r) := fun a ha i hi => by
  rw [AddMonoidAlgebra.coeff_single] at ha
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha)]
  exact hb i hi

theorem mul_single_nonneg_preserves_support {J : Finset ι} {b : ι → ℤ} (hb : ∀ i ∉ J, 0 ≤ b i)
    {f : add_monoid_algebra_int_indexed ι B} (hf : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J f) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (AddMonoidAlgebra.single b 1 * f) :=
  fun a ha i hi => by
    have h1 := hf _ (single_mul_coeff_support ha) i hi
    have h2 := hb i hi
    simp only [Pi.add_apply, Pi.neg_apply] at h1
    omega

variable [DecidableEq ι]

def indicator_const_x (J : Finset ι) (N : ℤ) : ι → ℤ := fun i => if i ∈ J then N else 0

theorem neg_indicator_const_nonneg_outside {J : Finset ι} (N : ℤ) : ∀ i ∉ J, 0 ≤ (-indicator_const_x J N) i :=
  fun i hi => by simp [indicator_const_x, hi]

omit [DecidableEq ι] in
theorem coeff_components_bounded_below [Finite ι] (f : add_monoid_algebra_int_indexed ι B) :
    ∃ N : ℕ, ∀ a ∈ f.coeff.support, ∀ i, -a i ≤ N := by
  have := Fintype.ofFinite ι
  exact ⟨f.coeff.support.sup fun a => Finset.univ.sup fun i => (-a i).toNat, fun a ha i => by
    have h1 : (-a i).toNat ≤ Finset.univ.sup fun i => (-a i).toNat :=
      Finset.le_sup (f := fun i => (-a i).toNat) (Finset.mem_univ i)
    have h2 := Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat) ha
    omega⟩

theorem factor_as_single_times_multivariate [Finite ι] {J : Finset ι} {f : add_monoid_algebra_int_indexed ι B}
    (hf : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J f) {N : ℕ} (hN : ∀ a ∈ f.coeff.support, ∀ i, -a i ≤ N) :
    ∃ p, f = AddMonoidAlgebra.single (-indicator_const_x J N) 1 * mv_polynomial_to_add_monoid_algebra_hom ι B p := by
  have house_nonneg_house_function_and_theta_polynomials : ∀ a ∈ (AddMonoidAlgebra.single (indicator_const_x J N) 1 * f).coeff.support, ∀ i,
      0 ≤ a i := by
    intro a ha i
    have ha' := single_mul_coeff_support ha
    by_cases hi : i ∈ J
    · have := hN _ ha' i
      simp only [Pi.add_apply, Pi.neg_apply, indicator_const_x, hi, ite_true] at this
      omega
    · have := hf _ ha' i hi
      simpa [indicator_const_x, hi] using this
  obtain ⟨p, hp⟩ := nonneg_laurent_is_polynomial _ house_nonneg_house_function_and_theta_polynomials
  refine ⟨p, ?_⟩
  rw [hp, ← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
    ← AddMonoidAlgebra.one_def, one_mul]

theorem uniform_factorization_of_family [Finite ι] {n : ℕ} {J : Finset ι} (v : Fin n → add_monoid_algebra_int_indexed ι B)
    (boolean_component_weight : ∀ l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (v l)) : ∃ (N : ℕ) (p : Fin n → MvPolynomial ι B),
      v = AddMonoidAlgebra.single (-indicator_const_x J N) (1 : B) • (mv_polynomial_to_add_monoid_algebra_hom ι B ∘ p) := by
  choose N hN using fun l => coeff_components_bounded_below (v l)
  have hle : ∀ l, ∀ a ∈ (v l).coeff.support, ∀ i, -a i ≤ ((∑ l, N l : ℕ) : ℤ) :=
    fun l a ha i => (hN l a ha i).trans (by
      exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  choose p hp using fun l => factor_as_single_times_multivariate (boolean_component_weight l) (hle l)
  exact ⟨_, p, funext hp⟩

end Laurent

section Grading

variable [Fintype ι]

def sum_degree_hom : (ι → ℤ) →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

abbrev gradeBy_2 (m : ℤ) : Submodule B (add_monoid_algebra_int_indexed ι B) :=
  AddMonoidAlgebra.gradeBy B (sum_degree_hom (ι := ι)) m

theorem gradeBy_iff_degree_ge {m : ℤ} {f : add_monoid_algebra_int_indexed ι B} :
    coeff_support_sum_eq m f ↔ f ∈ gradeBy_2 m := by
  simp [coeff_support_sum_eq, AddMonoidAlgebra.mem_gradeBy_iff, Set.subset_def, sum_degree_hom]

def gradeBy_projection (m : ℤ) : add_monoid_algebra_int_indexed ι B →ₗ[B] add_monoid_algebra_int_indexed ι B :=
  (gradeBy_2 m).subtype ∘ₗ DirectSum.component B ℤ (fun i => gradeBy_2 (B := B) i) m ∘ₗ
    (DirectSum.decomposeLinearEquiv (gradeBy_2 (ι := ι) (B := B))).toLinearMap

theorem gradeBy_projection_eq_decompose (m : ℤ) (f : add_monoid_algebra_int_indexed ι B) :
    gradeBy_projection m f =
      (DirectSum.decompose (gradeBy_2 (ι := ι) (B := B)) f m : add_monoid_algebra_int_indexed ι B) :=
  rfl

theorem gradeBy_projection_mem (m : ℤ) (f : add_monoid_algebra_int_indexed ι B) : gradeBy_projection m f ∈ gradeBy_2 m := by
  rw [gradeBy_projection_eq_decompose]
  exact SetLike.coe_mem _

theorem gradeBy_projection_id_on_mem {m : ℤ} {f : add_monoid_algebra_int_indexed ι B} (h : f ∈ gradeBy_2 m) :
    gradeBy_projection m f = f := by
  rw [gradeBy_projection_eq_decompose, DirectSum.decompose_of_mem_same _ h]

theorem gradeBy_projection_mul {n m : ℤ} {a : add_monoid_algebra_int_indexed ι B} (f : add_monoid_algebra_int_indexed ι B)
    (ha : a ∈ gradeBy_2 n) : gradeBy_projection (n + m) (a * f) = a * gradeBy_projection m f := by
  rw [gradeBy_projection_eq_decompose, gradeBy_projection_eq_decompose,
    DirectSum.coe_decompose_mul_add_of_left_mem _ ha]

theorem gradeBy_projection_preserves_support {J : Finset ι} (m : ℤ) {f : add_monoid_algebra_int_indexed ι B} (hf : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J f) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (gradeBy_projection m f) := by
  have key : nonneg_outside_J_submodule J ≤ (nonneg_outside_J_submodule J).comap (gradeBy_projection (B := B) m) := by
    conv_lhs => rw [nonneg_outside_J_submodule, AddMonoidAlgebra.supported_eq_span_single]
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have hs : AddMonoidAlgebra.single a (1 : B) ∈ gradeBy_2 (sum_degree_hom a) :=
      AddMonoidAlgebra.single_mem_gradeBy _ _ _
    rw [SetLike.mem_coe, Submodule.mem_comap]
    by_cases h : sum_degree_hom a = m
    · subst h
      rw [gradeBy_projection_id_on_mem hs]
      exact submodule_membership_iff.2 (single_satisfies_predicate ha 1)
    · rw [gradeBy_projection_eq_decompose, DirectSum.decompose_of_mem_ne _ hs h]
      exact zero_mem _
  exact submodule_membership_iff.1 (key (submodule_membership_iff.2 hf))

theorem homogeneous_mem_gradeBy {p : MvPolynomial ι B} {n : ℕ}
    (h : p.IsHomogeneous n) : mv_polynomial_to_add_monoid_algebra_hom ι B p ∈ gradeBy_2 n := by
  classical
  rw [← gradeBy_iff_degree_ge]
  intro a ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  have hw : Finsupp.degree d = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact h (Finsupp.mem_support_iff.1 hd)
  rw [← hw, Finsupp.degree_eq_sum]
  simp [finsupp_to_int_function_hom]

end Grading

end bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous.mv_poly_nonneg_support_embedding
