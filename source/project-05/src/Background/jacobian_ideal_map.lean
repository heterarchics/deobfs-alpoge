import Mathlib
import Background.kahler_differential_basis
import Background.differential_ideal_closure
import Background.kahler_derivation_etale

namespace ideal_sheaf_smooth_resolution
namespace jacobian_ideal_map

open integral_closure_kahler_differential

private theorem derivation_preserves_ideal_from_jacobian {k : Type*} [CommRing k] {ι : Type*} [Finite ι]
    {S : Type*} [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (X : Set S) (K : Ideal S)
    (h : ∀ i : ι, ∀ x ∈ X, kaehler_differential_derivation k ι S i x ∈ K)
    (D : Derivation k S S) {x : S} (hx : x ∈ X) : D x ∈ K := by
  classical
  let N : Submodule S (Derivation k S S) :=
    { carrier := {D : Derivation k S S | ∀ y ∈ X, D y ∈ K}
      add_mem' := by
        intro a b ha hb
        show ∀ y ∈ X, (a + b) y ∈ K
        intro y hy
        have hab : (a + b) y = a y + b y := rfl
        rw [hab]
        exact Ideal.add_mem K (ha y hy) (hb y hy)
      zero_mem' := by
        show ∀ y ∈ X, (0 : Derivation k S S) y ∈ K
        intro y _
        have h0 : (0 : Derivation k S S) y = 0 := rfl
        rw [h0]
        exact Ideal.zero_mem K
      smul_mem' := by
        intro c a ha
        show ∀ y ∈ X, (c • a) y ∈ K
        intro y hy
        have hc : (c • a) y = c * a y := rfl
        rw [hc]
        exact Ideal.mul_mem_left K _ (ha y hy) }
  have h_deformation : (⊤ : Submodule S (Derivation k S S)) ≤ N := by
    rw [← derivations_spanned_by_basis k ι S, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  have hDN : D ∈ N := h_deformation Submodule.mem_top
  exact hDN x hx

section

variable (k : Type*) [CommRing k] (L : Type*) [CommRing L] [Algebra k L]
  (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S' : Type*) [CommRing S'] [Algebra L S'] [Algebra (MvPolynomial ι L) S']
  [IsScalarTower L (MvPolynomial ι L) S'] [Algebra.FormallyEtale (MvPolynomial ι L) S']
  [Algebra k S'] [IsScalarTower k L S']

theorem jacobian_commutes_with_alg_hom (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image L ι S' i) (i : ι) (f : S) :
    kaehler_differential_derivation L ι S' i (φ f) = φ (kaehler_differential_derivation k ι S i f) := by
  let _ : Algebra S S' := φ.toRingHom.toAlgebra
  have h_fiber_product : IsScalarTower k S S' := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (s : S) (x : S'), s • x = φ s * x := fun _ _ => rfl
  have phi_smul_linear : ∀ (c : k) (x : S), φ (c • x) = c • φ x := by
    intro c x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, φ.commutes]
  have hcomp : ∀ (c : k) (y : S'), c • y = (algebraMap k L c) • y := by
    intro c y
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k L S']
  have h_kahler_additive : ∀ x y : S', kaehler_differential_derivation L ι S' i (x + y)
      = kaehler_differential_derivation L ι S' i x + kaehler_differential_derivation L ι S' i y :=
    fun x y => (kaehler_differential_derivation L ι S' i).toLinearMap.map_add x y
  have h_trdeg_eq : ∀ x y : S, kaehler_differential_derivation k ι S i (x + y)
      = kaehler_differential_derivation k ι S i x + kaehler_differential_derivation k ι S i y :=
    fun x y => (kaehler_differential_derivation k ι S i).toLinearMap.map_add x y
  have h_smooth_cover_2 : ∀ (c : L) (y : S'), kaehler_differential_derivation L ι S' i (c • y) = c • kaehler_differential_derivation L ι S' i y :=
    fun c y => (kaehler_differential_derivation L ι S' i).toLinearMap.map_smul c y
  have h_t_n_sq_le_p : ∀ (c : k) (x : S), kaehler_differential_derivation k ι S i (c • x) = c • kaehler_differential_derivation k ι S i x :=
    fun c x => (kaehler_differential_derivation k ι S i).toLinearMap.map_smul c x
  have h_forall_c_y : ∀ (c : k) (y : S'),
      kaehler_differential_derivation L ι S' i (c • y) = c • kaehler_differential_derivation L ι S' i y := by
    intro c y
    rw [hcomp c y, h_smooth_cover_2, ← hcomp]
  let F₁ : S →ₗ[k] S' :=
    { toFun := fun s => kaehler_differential_derivation L ι S' i (φ s)
      map_add' := by
        intro x y
        show kaehler_differential_derivation L ι S' i (φ (x + y))
            = kaehler_differential_derivation L ι S' i (φ x) + kaehler_differential_derivation L ι S' i (φ y)
        rw [map_add, h_kahler_additive]
      map_smul' := by
        intro c x
        show kaehler_differential_derivation L ι S' i (φ (c • x)) = c • kaehler_differential_derivation L ι S' i (φ x)
        rw [phi_smul_linear, h_forall_c_y] }
  let F₂ : S →ₗ[k] S' :=
    { toFun := fun s => φ (kaehler_differential_derivation k ι S i s)
      map_add' := by
        intro x y
        show φ (kaehler_differential_derivation k ι S i (x + y))
            = φ (kaehler_differential_derivation k ι S i x) + φ (kaehler_differential_derivation k ι S i y)
        rw [h_trdeg_eq, map_add]
      map_smul' := by
        intro c x
        show φ (kaehler_differential_derivation k ι S i (c • x)) = c • φ (kaehler_differential_derivation k ι S i x)
        rw [h_t_n_sq_le_p, phi_smul_linear] }
  let D₁ : Derivation k S S' := Derivation.mk' F₁ (by
    intro a b
    show kaehler_differential_derivation L ι S' i (φ (a * b))
        = a • kaehler_differential_derivation L ι S' i (φ b) + b • kaehler_differential_derivation L ι S' i (φ a)
    rw [map_mul, (kaehler_differential_derivation L ι S' i).leibniz]
    simp only [aeval_scaling_homogeneous_norm_and_integral_dependence, smul_eq_mul])
  let D₂ : Derivation k S S' := Derivation.mk' F₂ (by
    intro a b
    show φ (kaehler_differential_derivation k ι S i (a * b))
        = a • φ (kaehler_differential_derivation k ι S i b) + b • φ (kaehler_differential_derivation k ι S i a)
    rw [(kaehler_differential_derivation k ι S i).leibniz]
    simp only [aeval_scaling_homogeneous_norm_and_integral_dependence, smul_eq_mul, map_add, map_mul])
  have h_analytic_at_2 : ∀ j : ι, D₁ (mv_polynomial_var_image k ι S j) = D₂ (mv_polynomial_var_image k ι S j) := by
    intro j
    show kaehler_differential_derivation L ι S' i (φ (mv_polynomial_var_image k ι S j)) = φ (kaehler_differential_derivation k ι S i (mv_polynomial_var_image k ι S j))
    rw [hφ j, kaehler_differential_derivation_on_generators, kaehler_differential_derivation_on_generators]
    split_ifs with hij
    · exact (map_one φ).symm
    · exact (map_zero φ).symm
  have hD : D₁ = D₂ := derivation_unique_formally_etale k ι S S' D₁ D₂ h_analytic_at_2
  exact DFunLike.congr_fun hD f

theorem jacobi_radical_map_inequality_one [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image L ι S' i) (J : Ideal S) :
    Ideal.map φ (derivation_closure_ideal k J) ≤ derivation_closure_ideal L (Ideal.map φ J) := by
  rw [Ideal.map_le_iff_le_comap, differential_ideal_le_iff]
  constructor
  · intro y hy
    rw [Ideal.mem_comap]
    exact differential_ideal_contains_original L (Ideal.map φ J) (Ideal.mem_map_of_mem φ hy)
  · intro D x hx
    have key : ∀ i : ι, ∀ y ∈ (J : Set S),
        kaehler_differential_derivation k ι S i y ∈ Ideal.comap φ (derivation_closure_ideal L (Ideal.map φ J)) := by
      intro i y hy
      rw [Ideal.mem_comap,
        ← jacobian_commutes_with_alg_hom (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ i y]
      exact derivation_maps_into_differential_ideal L (Ideal.map φ J) (kaehler_differential_derivation L ι S' i)
        (Ideal.mem_map_of_mem φ (show y ∈ J from hy))
    exact derivation_preserves_ideal_from_jacobian (ι := ι) (J : Set S)
      (Ideal.comap φ (derivation_closure_ideal L (Ideal.map φ J))) key D (show x ∈ (J : Set S) from hx)

theorem jacobian_ideal_map_element_membership (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image L ι S' i) (i : ι) (J : Ideal S)
    {g : S'} (hg : g ∈ Ideal.map φ J) :
    kaehler_differential_derivation L ι S' i g ∈ Ideal.map φ (derivation_closure_ideal k J) := by
  have hle : Ideal.map φ J ≤ Ideal.span (⇑φ '' (J : Set S)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap]
    exact Ideal.subset_span ⟨y, hy, rfl⟩
  have subordinate_pair_2 : Ideal.span (⇑φ '' (J : Set S)) ≤ Ideal.map φ (derivation_closure_ideal k J) := by
    rw [Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact Ideal.mem_map_of_mem φ (differential_ideal_contains_original k J (show y ∈ J from hy))
  have hD : ∀ z ∈ (⇑φ '' (J : Set S)),
      kaehler_differential_derivation L ι S' i z ∈ Ideal.map φ (derivation_closure_ideal k J) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [jacobian_commutes_with_alg_hom (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ i y]
    exact Ideal.mem_map_of_mem φ
      (derivation_maps_into_differential_ideal k J (kaehler_differential_derivation k ι S i) (show y ∈ J from hy))
  exact derivation_span_membership_ideal_sheaf_smooth_resolution (kaehler_differential_derivation L ι S' i) subordinate_pair_2 hD (hle hg)

theorem jacobi_radical_map_inequality_two [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image L ι S' i) (J : Ideal S) :
    derivation_closure_ideal L (Ideal.map φ J) ≤ Ideal.map φ (derivation_closure_ideal k J) := by
  rw [differential_ideal_le_iff]
  refine ⟨Ideal.map_mono (differential_ideal_contains_original k J), ?_⟩
  intro D g hg
  have key : ∀ i : ι, ∀ y ∈ ((Ideal.map φ J : Ideal S') : Set S'),
      kaehler_differential_derivation L ι S' i y ∈ Ideal.map φ (derivation_closure_ideal k J) := by
    intro i y hy
    exact jacobian_ideal_map_element_membership (k := k) (L := L) (ι := ι) (S := S) (S' := S')
      φ hφ i J (show y ∈ Ideal.map φ J from hy)
  exact derivation_preserves_ideal_from_jacobian (ι := ι) ((Ideal.map φ J : Ideal S') : Set S')
    (Ideal.map φ (derivation_closure_ideal k J)) key D
    (show g ∈ ((Ideal.map φ J : Ideal S') : Set S') from hg)

theorem jacobian_ideal_map_equality [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image L ι S' i) (J : Ideal S) :
    Ideal.map φ (derivation_closure_ideal k J) = derivation_closure_ideal L (Ideal.map φ J) :=
  le_antisymm
    (jacobi_radical_map_inequality_one (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ J)
    (jacobi_radical_map_inequality_two (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ J)

theorem jacobian_power_ideal_map_equality [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (mv_polynomial_var_image k ι S i) = mv_polynomial_var_image L ι S' i) (r : ℕ) (J : Ideal S) :
    Ideal.map φ (jacobic_iterate k r J) = jacobic_iterate L r (Ideal.map φ J) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [jacobic_iterate_succ, jacobic_iterate_succ, ← ih,
        jacobian_ideal_map.jacobian_ideal_map_equality (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ]

end

end jacobian_ideal_map
end ideal_sheaf_smooth_resolution
