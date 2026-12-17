module
public import Proofs.kahler_differential_basis
import Mathlib.Tactic.Module

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

private theorem derivation_cubic_identity {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [Module B M] [Algebra B A] (D : Derivation B A M) (s u v : A) :
    (s ^ 3 * u) • D v = (s * (s * u)) • D (s * v) - (s * u * (s * v)) • D s := by
  rw [D.leibniz]
  module

private def is_special_element_valuation_ring_division_transfer (y : ι → K) (c : ι) (s : K) : Prop :=
  s ∈ adjoin_subalgebra B y c ∧ s ≠ 0 ∧ s⁻¹ ∈ normalized_weyl_element B y

private theorem is_special_element_valuation_ring_division_transfer.mul {y : ι → K} {c : ι} {s t : K} (hs : is_special_element_valuation_ring_division_transfer (B := B) y c s)
    (ht : is_special_element_valuation_ring_division_transfer (B := B) y c t) : is_special_element_valuation_ring_division_transfer (B := B) y c (s * t) :=
  ⟨mul_mem hs.1 ht.1, mul_ne_zero hs.2.1 ht.2.1, mul_inv s t ▸ mul_mem hs.2.2 ht.2.2⟩

private theorem unit_is_in_module (y : ι → K) (c : ι) : is_special_element_valuation_ring_division_transfer (B := B) y c 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

private theorem exists_scalar_mul_in_module {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) {t : K}
    (ht : t ∈ normalized_weyl_element B y) : ∃ s, is_special_element_valuation_ring_division_transfer (B := B) y c s ∧ s * t ∈ adjoin_subalgebra B y c := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    refine ⟨y b / y c, ⟨ratio_in_valuation_ring_graded_localization_algebra y b c, div_ne_zero (hy b) (hy c), ?_⟩, ?_⟩
    · rw [inv_div]
      exact ratio_in_subalgebra B y c b
    · rw [mul_comm, div_mul_div_cancel₀ (hy b)]
      exact ratio_in_valuation_ring_graded_localization_algebra y a c
  | algebraMap r =>
    exact ⟨1, unit_is_in_module y c, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add t t' _ _ ht ht' =>
    obtain ⟨s, hs, hst⟩ := ht
    obtain ⟨s', hs', hst'⟩ := ht'
    refine ⟨s * s', hs.mul hs', ?_⟩
    rw [show s * s' * (t + t') = s' * (s * t) + s * (s' * t') by ring]
    exact add_mem (mul_mem hs'.1 hst) (mul_mem hs.1 hst')
  | mul t t' _ _ ht ht' =>
    obtain ⟨s, hs, hst⟩ := ht
    obtain ⟨s', hs', hst'⟩ := ht'
    refine ⟨s * s', hs.mul hs', ?_⟩
    rw [mul_mul_mul_comm]
    exact mul_mem hst hst'

private theorem exists_uniform_scalar_mul_finset {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι)
    (F : Finset K) (hF : ∀ t ∈ F, t ∈ normalized_weyl_element B y) :
    ∃ s, is_special_element_valuation_ring_division_transfer (B := B) y c s ∧ ∀ t ∈ F, s * t ∈ adjoin_subalgebra B y c := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, unit_is_in_module y c, by simp⟩
  | insert t F _ ih =>
    obtain ⟨s, hs, hst⟩ := exists_scalar_mul_in_module hy c (hF t (Finset.mem_insert_self t F))
    obtain ⟨s', hs', h_digit_weighted_eq⟩ := ih fun t' ht' => hF t' (Finset.mem_insert_of_mem ht')
    refine ⟨s * s', hs.mul hs', fun t' ht' => ?_⟩
    rcases Finset.mem_insert.1 ht' with rfl | ht'
    · rw [mul_right_comm]
      exact mul_mem hst hs'.1
    · rw [mul_assoc]
      exact mul_mem hs.1 (h_digit_weighted_eq t' ht')

private theorem derivation_cubic_scalar_identity {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [Module B M] [Algebra B A] (D : Derivation B A M) (s : A) {m : ℕ} (u v : Fin m → A) :
    s ^ 3 • ∑ i, u i • D (v i) =
      ∑ i, (s * (s * u i)) • D (s * v i) - (∑ i, s * u i * (s * v i)) • D s := by
  simp_rw [Finset.smul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib, smul_smul,
    derivation_cubic_identity]

theorem main_result_12 : nonzero_y_implies_kahler_vanishing := by
  intro B K ι ν _ _ _ g y P c hy hP m u v h
  classical
  obtain ⟨s, ⟨hsC, hs0, h_mul_le_13⟩, hsF⟩ := exists_uniform_scalar_mul_finset (B := B) hy c
    (Finset.univ.image (fun i => (u i : K)) ∪ Finset.univ.image fun i => (v i : K)) (by
      intro t ht
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [(u i).2, (v i).2])
  let gaussian_sum : adjoin_subalgebra B y c := ⟨s, hsC⟩
  let r i : adjoin_subalgebra B y c := ⟨s * u i, hsF _ (by simp)⟩
  let x i : adjoin_subalgebra B y c := ⟨s * v i, hsF _ (by simp)⟩
  have hC := hP (m + 1) (Fin.cons (-∑ i, r i * x i) fun i => gaussian_sum * r i) (Fin.cons gaussian_sum x) fun j => by
    have hK := derivation_cubic_scalar_identity (P.deriv j) s (fun i => (u i : K)) fun i => (v i : K)
    simp only [smul_eq_mul] at hK
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, r, x, gaussian_sum, Subalgebra.coe_mul,
      Subalgebra.coe_neg, AddSubmonoidClass.coe_finsetSum]
    linear_combination s ^ 3 * h j - hK
  let _ : Algebra (adjoin_subalgebra B y c) (normalized_weyl_element B y) := (gen_algebra_inclusion_hom B y c).toAlgebra
  have : IsScalarTower B (adjoin_subalgebra B y c) (normalized_weyl_element B y) := .of_algebraMap_eq fun _ => rfl
  let subspace_family_trivial : normalized_weyl_element B y := ⟨s, localized_subalgebra_le_ratio B y c hsC⟩
  have hunit : IsUnit subspace_family_trivial := isUnit_iff_exists_inv.2 ⟨⟨s⁻¹, h_mul_le_13⟩, Subtype.ext (mul_inv_cancel₀ hs0)⟩
  have aeval_scaling_homogeneous_norm_and_integral_dependence (a : adjoin_subalgebra B y c) (ω : Ω[normalized_weyl_element B y⁄B]) :
      a • ω = algebraMap (adjoin_subalgebra B y c) (normalized_weyl_element B y) a • ω :=
    (algebraMap_smul _ a ω).symm
  have hs : algebraMap (adjoin_subalgebra B y c) (normalized_weyl_element B y) gaussian_sum = subspace_family_trivial := rfl
  have hr i : algebraMap (adjoin_subalgebra B y c) (normalized_weyl_element B y) (r i) = subspace_family_trivial * u i := rfl
  have hx i : algebraMap (adjoin_subalgebra B y c) (normalized_weyl_element B y) (x i) = subspace_family_trivial * v i := rfl
  have hT := congrArg (KaehlerDifferential.map B B (adjoin_subalgebra B y c) (normalized_weyl_element B y)) hC
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_add, map_sum, map_zero,
    LinearMap.map_smul, KaehlerDifferential.map_D, aeval_scaling_homogeneous_norm_and_integral_dependence, map_neg, map_mul, hs, hr, hx] at hT
  rw [← (hunit.pow 3).smul_eq_zero, derivation_cubic_scalar_identity, ← hT, neg_smul]
  abel

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
