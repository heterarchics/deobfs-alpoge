import Mathlib
import Proofs.analytic_growth_lattice

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

variable {g : ℕ}

private lemma primitive_element_characterization {J a : matrix_over g ℝ} : a ∈ pp J ↔ a * J + J * a = 0 := by
  simp [pp]

private lemma commutator_jacobi_expansion (x p q : matrix_over g ℝ) :
    x * (p * q - q * p) - (p * q - q * p) * x =
      ((x * p - p * x) * q - q * (x * p - p * x)) + (p * (x * q - q * x) - (x * q - q * x) * p) := by
  noncomm_ring

private lemma centralizer_submodule_closure (P : Submodule ℝ (matrix_over g ℝ)) (x : matrix_over g ℝ)
    (h1 : ∀ p ∈ P, x * p - p * x ∈ P ⊔ commutator_span (P : Set (matrix_over g ℝ)))
    (h2 : ∀ p ∈ P, ∀ q ∈ P, x * (p * q - q * p) - (p * q - q * p) * x ∈ P ⊔ commutator_span (P : Set (matrix_over g ℝ))) :
    sub_equiv_mapped_inductive x (P ⊔ commutator_span (P : Set (matrix_over g ℝ))) := by
  intro a ha
  let D : matrix_over g ℝ →ₗ[ℝ] matrix_over g ℝ := LinearMap.mulLeft ℝ x - LinearMap.mulRight ℝ x
  have hle : P ⊔ commutator_span (P : Set (matrix_over g ℝ)) ≤ (P ⊔ commutator_span (P : Set (matrix_over g ℝ))).comap D := by
    refine sup_le (fun p hp => by simpa [D] using h1 p hp) (Submodule.span_le.2 ?_)
    rintro _ ⟨p, hp, q, hq, rfl⟩
    simpa [D] using h2 p hp q hq
  simpa [D] using hle ha

private lemma central_element_preserves_primitive {J c p : matrix_over g ℝ} (hc : J * c - c * J = 0) (hp : p ∈ pp J) :
    c * p - p * c ∈ pp J := by
  rw [primitive_element_characterization] at hp ⊢
  have e : (c * p - p * c) * J + J * (c * p - p * c) =
      c * (p * J + J * p) - (p * J + J * p) * c + (J * c - c * J) * p + p * (J * c - c * J) := by
    noncomm_ring
  rw [e, hp, hc]
  simp

private lemma primitive_elements_commutator_vanishes {J d p : matrix_over g ℝ} (hd : d ∈ pp J) (hp : p ∈ pp J) :
    J * (d * p - p * d) - (d * p - p * d) * J = 0 := by
  rw [primitive_element_characterization] at hd hp
  have e : J * (d * p - p * d) - (d * p - p * d) * J =
      (d * J + J * d) * p - d * (p * J + J * p) - (p * J + J * p) * d + p * (d * J + J * d) := by
    noncomm_ring
  rw [e, hd, hp]
  simp

private lemma central_element_intersection_closure {J c : matrix_over g ℝ} {L : Submodule ℝ (matrix_over g ℝ)}
    (hc : J * c - c * J = 0) (supported_by_k_3 : ∀ p ∈ L ⊓ pp J, c * p - p * c ∈ L) :
    sub_equiv_mapped_inductive c ((L ⊓ pp J) ⊔ commutator_span ((L ⊓ pp J : Submodule ℝ _) : Set (matrix_over g ℝ))) := by
  have hP : ∀ p ∈ L ⊓ pp J, c * p - p * c ∈ L ⊓ pp J := fun p hp =>
    ⟨supported_by_k_3 p hp, central_element_preserves_primitive hc hp.2⟩
  refine centralizer_submodule_closure _ c (fun p hp => Submodule.mem_sup_left (hP p hp)) ?_
  intro p hp q hq
  rw [commutator_jacobi_expansion]
  exact Submodule.mem_sup_right (add_mem (Submodule.subset_span ⟨_, hP p hp, q, hq, rfl⟩)
    (Submodule.subset_span ⟨p, hp, _, hP q hq, rfl⟩))

private lemma lie_ideal_intersection_centralizer {J d : matrix_over g ℝ} {L : Submodule ℝ (matrix_over g ℝ)}
    (hL : ∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) (hd : d ∈ L ⊓ pp J) :
    sub_equiv_mapped_inductive d ((L ⊓ pp J) ⊔ commutator_span ((L ⊓ pp J : Submodule ℝ _) : Set (matrix_over g ℝ))) := by
  have hP : ∀ p ∈ L ⊓ pp J, ∀ q ∈ L ⊓ pp J,
      (d * p - p * d) * q - q * (d * p - p * d) ∈ L ⊓ pp J := fun p hp q hq =>
    ⟨hL _ (hL d hd.1 p hp.1) q hq.1, central_element_preserves_primitive (primitive_elements_commutator_vanishes hd.2 hp.2) hq.2⟩
  refine centralizer_submodule_closure _ d
    (fun p hp => Submodule.mem_sup_right (Submodule.subset_span ⟨d, hd, p, hp, rfl⟩)) ?_
  intro p hp q hq
  rw [commutator_jacobi_expansion, ← neg_sub ((d * q - q * d) * p)]
  exact Submodule.mem_sup_left (sub_mem (hP p hp q hq) (hP q hq p hp))

theorem approximation_transfer_to_covering_holds : etale_subring_valuation := by
  intro g J L left_kernel_of_one_minus_eps hL hN
  constructor
  · exact central_element_intersection_closure (sub_self _) (fun p hp => hN p hp.1)
  · intro b hb
    have h1 : J * (J * b) = -b := by rw [← mul_assoc, left_kernel_of_one_minus_eps, neg_one_mul]
    have h2 : b * J * J = -b := by rw [mul_assoc, left_kernel_of_one_minus_eps, mul_neg_one]
    have h3 : J * b * J * J = -(J * b) := by rw [mul_assoc, left_kernel_of_one_minus_eps, mul_neg_one]
    have h4 : J * (J * b * J) = -(b * J) := by
      rw [← mul_assoc, ← mul_assoc, left_kernel_of_one_minus_eps, neg_one_mul, neg_mul]
    have h_cast_ne_zero : b + J * b * J ∈ L := by
      have e : b + J * b * J = (-2⁻¹ : ℝ) • (J * (J * b - b * J) - (J * b - b * J) * J) := by
        rw [mul_sub, sub_mul, h1, h2, ← mul_assoc]
        module
      rw [e]
      exact L.smul_mem _ (hN _ (hN b hb))
    have h_ramification_bound : b + J * b * J ∈ L ⊓ pp J := by
      refine ⟨h_cast_ne_zero, primitive_element_characterization.2 ?_⟩
      rw [add_mul, mul_add, h3, h4]
      abel
    have supported_by_k_3 : b - J * b * J ∈ L := by
      have e : b - J * b * J = b + b - (b + J * b * J) := by abel
      rw [e]
      exact sub_mem (add_mem hb hb) h_cast_ne_zero
    have h_extra_7 : J * (b - J * b * J) - (b - J * b * J) * J = 0 := by
      rw [mul_sub, sub_mul, h3, h4]
      abel
    have hc := central_element_intersection_closure h_extra_7 (fun p hp => hL _ supported_by_k_3 p hp.1)
    have he := lie_ideal_intersection_centralizer hL h_ramification_bound
    intro a ha
    have e : b * a - a * b = (2⁻¹ : ℝ) • (((b - J * b * J) * a - a * (b - J * b * J)) +
        ((b + J * b * J) * a - a * (b + J * b * J))) := by
      simp only [sub_mul, add_mul, mul_sub, mul_add]
      module
    rw [e]
    exact Submodule.smul_mem _ _ (add_mem (hc a ha) (he a ha))

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
