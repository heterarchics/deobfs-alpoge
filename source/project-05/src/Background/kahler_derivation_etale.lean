import Mathlib
import Background.kahler_differential_basis
import Background.differential_ideal_closure

namespace ideal_sheaf_smooth_resolution
namespace integral_closure_kahler_differential

private def restrict_derivation_to_subalgebra_integral_closure_kahler_differential (k : Type*) [CommRing k] (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T] (D : Derivation k T T) :
    Derivation k S T :=
  Derivation.mk' (D.toLinearMap.comp (IsScalarTower.toAlgHom k S T).toLinearMap) (by
    intro a b
    show D (algebraMap S T (a * b)) = a • D (algebraMap S T b) + b • D (algebraMap S T a)
    rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def])

private theorem restrict_derivation_evaluates_on_element (k : Type*) [CommRing k] (S : Type*) [CommRing S]
    (T : Type*) [CommRing T] [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
    (D : Derivation k T T) (s : S) :
    restrict_derivation_to_subalgebra_integral_closure_kahler_differential k S T D s = D (algebraMap S T s) := rfl

private def derivation_extend_integral_closure_kahler_differential (k : Type*) [CommRing k] (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T] (D : Derivation k S S) :
    Derivation k S T :=
  Derivation.mk' ((IsScalarTower.toAlgHom k S T).toLinearMap.comp D.toLinearMap) (by
    intro a b
    show algebraMap S T (D (a * b)) = a • algebraMap S T (D b) + b • algebraMap S T (D a)
    rw [D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, Algebra.smul_def,
      Algebra.smul_def])

private theorem derivation_extend_apply (k : Type*) [CommRing k] (S : Type*) [CommRing S]
    (T : Type*) [CommRing T] [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
    (D : Derivation k S S) (s : S) :
    derivation_extend_integral_closure_kahler_differential k S T D s = algebraMap S T (D s) := rfl

theorem derivation_unique_formally_etale (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
    [Algebra (MvPolynomial ι k) S] [Algebra k S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (M : Type*) [AddCommGroup M] [Module k M] [Module S M] [IsScalarTower k S M]
    (D₁ D₂ : Derivation k S M)
    (h : ∀ i : ι, D₁ (mv_polynomial_var_image k ι S i) = D₂ (mv_polynomial_var_image k ι S i)) : D₁ = D₂ := by
  have key : D₁.liftKaehlerDifferential = D₂.liftKaehlerDifferential := by
    refine (kaehler_differential_basis_integral_closure_kahler_differential k ι S).ext ?_
    intro i
    rw [kaehler_differential_basis_apply, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D]
    exact h i
  refine Derivation.ext fun x => ?_
  rw [← Derivation.liftKaehlerDifferential_comp_D D₁ x,
    ← Derivation.liftKaehlerDifferential_comp_D D₂ x, key]

theorem alg_map_generator_compat (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
    (T : Type*) [CommRing T]
    [Algebra (MvPolynomial ι k) S] [Algebra (MvPolynomial ι k) T] [Algebra S T]
    [IsScalarTower (MvPolynomial ι k) S T] (i : ι) :
    algebraMap S T (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k ι T i := by
  rw [eq_algebraMap_X, eq_algebraMap_X, ← IsScalarTower.algebraMap_apply]

theorem kaehler_derivation_commutes_with_algebra_map (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial ι k) T] [IsScalarTower k (MvPolynomial ι k) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) T]
    [Algebra S T] [IsScalarTower (MvPolynomial ι k) S T] [IsScalarTower k S T]
    (i : ι) (s : S) :
    kaehler_differential_derivation k ι T i (algebraMap S T s) = algebraMap S T (kaehler_differential_derivation k ι S i s) := by
  have key : restrict_derivation_to_subalgebra_integral_closure_kahler_differential k S T (kaehler_differential_derivation k ι T i) = derivation_extend_integral_closure_kahler_differential k S T (kaehler_differential_derivation k ι S i) := by
    refine derivation_unique_formally_etale k ι S T _ _ ?_
    intro j
    rw [restrict_derivation_evaluates_on_element, derivation_extend_apply, alg_map_generator_compat k ι S T j]
    by_cases hij : i = j
    · subst hij
      rw [kaehler_differential_derivation_diagonal, kaehler_differential_derivation_diagonal, map_one]
    · rw [kaehler_differential_derivation_off_diagonal k ι T i j hij, kaehler_differential_derivation_off_diagonal k ι S i j hij, map_zero]
  have h2 := DFunLike.congr_fun key s
  rw [restrict_derivation_evaluates_on_element, derivation_extend_apply] at h2
  exact h2

theorem jacobian_ideal_map_equality (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial ι k) T] [IsScalarTower k (MvPolynomial ι k) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) T]
    [Algebra S T] [IsScalarTower (MvPolynomial ι k) S T] [IsScalarTower k S T]
    (J : Ideal S) :
    Ideal.map (algebraMap S T) (derivation_closure_ideal k J) = derivation_closure_ideal k (Ideal.map (algebraMap S T) J) := by
  have cross_product_proportionality : ∀ (D : Derivation k S S) (y : S), y ∈ J →
      algebraMap S T (D y) ∈ derivation_closure_ideal k (Ideal.map (algebraMap S T) J) := by
    intro D y hy
    have homogeneous_submodule_as_span : D ∈ Submodule.span S (Set.range (kaehler_differential_derivation k ι S)) := by
      rw [derivations_spanned_by_basis]
      exact Submodule.mem_top
    induction homogeneous_submodule_as_span using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨i, rfl⟩ := hD
        rw [← kaehler_derivation_commutes_with_algebra_map k ι S T i y]
        exact derivation_maps_into_differential_ideal k _ _ (Ideal.mem_map_of_mem _ hy)
    | zero =>
        have h0 : ((0 : Derivation k S S)) y = 0 := rfl
        rw [h0, map_zero]
        exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        have h0 : (a + b) y = a y + b y := rfl
        rw [h0, map_add]
        exact Ideal.add_mem _ ha hb
    | smul c a _ ha =>
        have h0 : (c • a) y = c * a y := rfl
        rw [h0, map_mul]
        exact Ideal.mul_mem_left _ _ ha
  have graded_eigenvector_fixed : ∀ (D' : Derivation k T T) (y : S), y ∈ J →
      D' (algebraMap S T y) ∈ Ideal.map (algebraMap S T) (derivation_closure_ideal k J) := by
    intro D' y hy
    have homogeneous_submodule_as_span : D' ∈ Submodule.span T (Set.range (kaehler_differential_derivation k ι T)) := by
      rw [derivations_spanned_by_basis]
      exact Submodule.mem_top
    induction homogeneous_submodule_as_span using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨i, rfl⟩ := hD
        rw [kaehler_derivation_commutes_with_algebra_map k ι S T i y]
        exact Ideal.mem_map_of_mem _
          (derivation_maps_into_differential_ideal k J (kaehler_differential_derivation k ι S i) hy)
    | zero =>
        have h0 : ((0 : Derivation k T T)) (algebraMap S T y) = 0 := rfl
        rw [h0]
        exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        have h0 : (a + b) (algebraMap S T y)
            = a (algebraMap S T y) + b (algebraMap S T y) := rfl
        rw [h0]
        exact Ideal.add_mem _ ha hb
    | smul c a _ ha =>
        have h0 : (c • a) (algebraMap S T y) = c * a (algebraMap S T y) := rfl
        rw [h0]
        exact Ideal.mul_mem_left _ _ ha
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, differential_ideal_le_iff]
    refine ⟨fun y hy => Ideal.mem_comap.mpr (differential_ideal_contains_original k _ (Ideal.mem_map_of_mem _ hy)), ?_⟩
    intro D y hy
    exact Ideal.mem_comap.mpr (cross_product_proportionality D y hy)
  · rw [differential_ideal_le_iff]
    refine ⟨Ideal.map_mono (differential_ideal_contains_original k J), ?_⟩
    intro D' z hz
    have h_deformation : Ideal.map (algebraMap S T) J
        = Ideal.span ((algebraMap S T) '' (J : Set S)) := by
      rw [← Ideal.map_span, Ideal.span_eq]
    rw [h_deformation] at hz
    refine derivation_span_membership_ideal_sheaf_smooth_resolution D' ?_ ?_ hz
    · rw [← h_deformation]
      exact Ideal.map_mono (differential_ideal_contains_original k J)
    · rintro g ⟨y, hy, rfl⟩
      exact graded_eigenvector_fixed D' y hy

theorem jacobian_power_ideal_map_equality (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial ι k) T] [IsScalarTower k (MvPolynomial ι k) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) T]
    [Algebra S T] [IsScalarTower (MvPolynomial ι k) S T] [IsScalarTower k S T]
    (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S T) (jacobic_iterate k r J)
      = jacobic_iterate k r (Ideal.map (algebraMap S T) J) := by
  induction r with
  | zero => rw [jacobic_iterate_zero, jacobic_iterate_zero]
  | succ r ih =>
      rw [jacobic_iterate_succ, jacobic_iterate_succ, ← ih]
      exact jacobian_ideal_map_equality k ι S T _

theorem kaehler_derivation_extra_variables_vanish (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (hypothesis_name : ∀ i : ι, algebraMap S T (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k (ι ⊕ κ) T (Sum.inl i))
    (j : κ) (s : S) :
    kaehler_differential_derivation k (ι ⊕ κ) T (Sum.inr j) (algebraMap S T s) = 0 := by
  have key : restrict_derivation_to_subalgebra_integral_closure_kahler_differential k S T (kaehler_differential_derivation k (ι ⊕ κ) T (Sum.inr j)) = 0 := by
    refine derivation_unique_formally_etale k ι S T _ _ ?_
    intro i
    rw [restrict_derivation_evaluates_on_element, hypothesis_name i,
      kaehler_differential_derivation_off_diagonal k (ι ⊕ κ) T (Sum.inr j) (Sum.inl i) (by simp)]
    have h0 : ((0 : Derivation k S T)) (mv_polynomial_var_image k ι S i) = 0 := rfl
    rw [h0]
  have h2 := DFunLike.congr_fun key s
  rw [restrict_derivation_evaluates_on_element] at h2
  have h0 : ((0 : Derivation k S T)) s = 0 := rfl
  rw [h0] at h2
  exact h2

theorem inl_commutes_alg_map (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    [DecidableEq ι] [DecidableEq κ]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (hypothesis_name : ∀ i : ι, algebraMap S T (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k (ι ⊕ κ) T (Sum.inl i))
    (i : ι) (s : S) :
    kaehler_differential_derivation k (ι ⊕ κ) T (Sum.inl i) (algebraMap S T s)
      = algebraMap S T (kaehler_differential_derivation k ι S i s) := by
  have key : restrict_derivation_to_subalgebra_integral_closure_kahler_differential k S T (kaehler_differential_derivation k (ι ⊕ κ) T (Sum.inl i))
      = derivation_extend_integral_closure_kahler_differential k S T (kaehler_differential_derivation k ι S i) := by
    refine derivation_unique_formally_etale k ι S T _ _ ?_
    intro j
    rw [restrict_derivation_evaluates_on_element, derivation_extend_apply, hypothesis_name j]
    by_cases hij : i = j
    · subst hij
      rw [kaehler_differential_derivation_diagonal, kaehler_differential_derivation_diagonal, map_one]
    · rw [kaehler_differential_derivation_off_diagonal k (ι ⊕ κ) T (Sum.inl i) (Sum.inl j) (by simpa using hij),
        kaehler_differential_derivation_off_diagonal k ι S i j hij, map_zero]
  have h2 := DFunLike.congr_fun key s
  rw [restrict_derivation_evaluates_on_element, derivation_extend_apply] at h2
  exact h2

theorem jacobian_ideal_commutes_with_algebra_map_extended_vars (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (hypothesis_name : ∀ i : ι, algebraMap S T (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k (ι ⊕ κ) T (Sum.inl i))
    (J : Ideal S) :
    Ideal.map (algebraMap S T) (derivation_closure_ideal k J) = derivation_closure_ideal k (Ideal.map (algebraMap S T) J) := by
  have cross_product_proportionality : ∀ (D : Derivation k S S) (y : S), y ∈ J →
      algebraMap S T (D y) ∈ derivation_closure_ideal k (Ideal.map (algebraMap S T) J) := by
    intro D y hy
    have homogeneous_submodule_as_span : D ∈ Submodule.span S (Set.range (kaehler_differential_derivation k ι S)) := by
      rw [derivations_spanned_by_basis]
      exact Submodule.mem_top
    induction homogeneous_submodule_as_span using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨i, rfl⟩ := hD
        rw [← inl_commutes_alg_map k ι κ S T hypothesis_name i y]
        exact derivation_maps_into_differential_ideal k _ _ (Ideal.mem_map_of_mem _ hy)
    | zero =>
        have h0 : ((0 : Derivation k S S)) y = 0 := rfl
        rw [h0, map_zero]
        exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        have h0 : (a + b) y = a y + b y := rfl
        rw [h0, map_add]
        exact Ideal.add_mem _ ha hb
    | smul c a _ ha =>
        have h0 : (c • a) y = c * a y := rfl
        rw [h0, map_mul]
        exact Ideal.mul_mem_left _ _ ha
  have graded_eigenvector_fixed : ∀ (D' : Derivation k T T) (y : S), y ∈ J →
      D' (algebraMap S T y) ∈ Ideal.map (algebraMap S T) (derivation_closure_ideal k J) := by
    intro D' y hy
    have homogeneous_submodule_as_span : D' ∈ Submodule.span T (Set.range (kaehler_differential_derivation k (ι ⊕ κ) T)) := by
      rw [derivations_spanned_by_basis]
      exact Submodule.mem_top
    induction homogeneous_submodule_as_span using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨x, rfl⟩ := hD
        cases x with
        | inl i =>
            rw [inl_commutes_alg_map k ι κ S T hypothesis_name i y]
            exact Ideal.mem_map_of_mem _
              (derivation_maps_into_differential_ideal k J (kaehler_differential_derivation k ι S i) hy)
        | inr j =>
            rw [kaehler_derivation_extra_variables_vanish k ι κ S T hypothesis_name j y]
            exact Submodule.zero_mem _
    | zero =>
        have h0 : ((0 : Derivation k T T)) (algebraMap S T y) = 0 := rfl
        rw [h0]
        exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        have h0 : (a + b) (algebraMap S T y)
            = a (algebraMap S T y) + b (algebraMap S T y) := rfl
        rw [h0]
        exact Ideal.add_mem _ ha hb
    | smul c a _ ha =>
        have h0 : (c • a) (algebraMap S T y) = c * a (algebraMap S T y) := rfl
        rw [h0]
        exact Ideal.mul_mem_left _ _ ha
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, differential_ideal_le_iff]
    refine ⟨fun y hy => Ideal.mem_comap.mpr (differential_ideal_contains_original k _ (Ideal.mem_map_of_mem _ hy)), ?_⟩
    intro D y hy
    exact Ideal.mem_comap.mpr (cross_product_proportionality D y hy)
  · rw [differential_ideal_le_iff]
    refine ⟨Ideal.map_mono (differential_ideal_contains_original k J), ?_⟩
    intro D' z hz
    have h_deformation : Ideal.map (algebraMap S T) J
        = Ideal.span ((algebraMap S T) '' (J : Set S)) := by
      rw [← Ideal.map_span, Ideal.span_eq]
    rw [h_deformation] at hz
    refine derivation_span_membership_ideal_sheaf_smooth_resolution D' ?_ ?_ hz
    · rw [← h_deformation]
      exact Ideal.map_mono (differential_ideal_contains_original k J)
    · rintro g ⟨y, hy, rfl⟩
      exact graded_eigenvector_fixed D' y hy

theorem map_ideal_sum_commutes (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (hypothesis_name : ∀ i : ι, algebraMap S T (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image k (ι ⊕ κ) T (Sum.inl i))
    (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S T) (jacobic_iterate k r J)
      = jacobic_iterate k r (Ideal.map (algebraMap S T) J) := by
  induction r with
  | zero => rw [jacobic_iterate_zero, jacobic_iterate_zero]
  | succ r ih =>
      rw [jacobic_iterate_succ, jacobic_iterate_succ, ← ih]
      exact jacobian_ideal_commutes_with_algebra_map_extended_vars k ι κ S T hypothesis_name _

end integral_closure_kahler_differential
end ideal_sheaf_smooth_resolution
