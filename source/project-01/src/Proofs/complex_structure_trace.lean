import Mathlib
import Proofs.analytic_growth_lattice

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

variable {g : ℕ}

private def complex_structure_map_symmetric_matrix_foundation (J : real_matrix g ℝ) : real_matrix g ℝ →ₗ[ℝ] real_matrix g ℝ :=
  (1 / 2 : ℝ) • (LinearMap.id + LinearMap.mulLeft ℝ J ∘ₗ LinearMap.mulRight ℝ J)

private lemma complex_structure_map_apply (J a : real_matrix g ℝ) :
    complex_structure_map_symmetric_matrix_foundation J a = (1 / 2 : ℝ) • (a + J * a * J) := by
  simp [complex_structure_map_symmetric_matrix_foundation, mul_assoc]

private lemma complex_structure_map_preserves_submodule {J : real_matrix g ℝ} {L : Submodule ℝ (real_matrix g ℝ)} (left_kernel_of_one_minus_eps : J * J = -1)
    (hN : sub_equiv_mapped_inductive J L) {a : real_matrix g ℝ} (ha : a ∈ L) : complex_structure_map_symmetric_matrix_foundation J a ∈ L := by
  have hc := hN _ (hN a ha)
  have h1 : J * J * a = -a := by rw [left_kernel_of_one_minus_eps, neg_one_mul]
  have h2 : a * J * J = -a := by rw [mul_assoc, left_kernel_of_one_minus_eps, mul_neg_one]
  have key : complex_structure_map_symmetric_matrix_foundation J a = (-(1 / 4 : ℝ)) • (J * (J * a - a * J) - (J * a - a * J) * J) := by
    rw [complex_structure_map_apply]
    simp only [mul_sub, sub_mul, ← mul_assoc, h1, h2]
    module
  rw [key]
  exact L.smul_mem _ hc

private lemma complex_structure_map_mem_pp {J : real_matrix g ℝ} (left_kernel_of_one_minus_eps : J * J = -1) (a : real_matrix g ℝ) :
    complex_structure_map_symmetric_matrix_foundation J a ∈ pp J := by
  have h3 : J * a * J * J = -(J * a) := by rw [mul_assoc, left_kernel_of_one_minus_eps, mul_neg_one]
  have h4 : J * (J * a * J) = -(a * J) := by
    rw [← mul_assoc, ← mul_assoc, left_kernel_of_one_minus_eps, neg_one_mul, neg_mul]
  simp only [pp, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, complex_structure_map_apply, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
    h3, h4]
  module

private lemma complex_structure_map_id_on_pp {J a : real_matrix g ℝ} (left_kernel_of_one_minus_eps : J * J = -1) (ha : a ∈ pp J) :
    complex_structure_map_symmetric_matrix_foundation J a = a := by
  have ha' : a * J + J * a = 0 := by simpa [pp] using ha
  have h : J * a * J = a := by
    rw [mul_assoc, eq_neg_of_add_eq_zero_left ha', mul_neg, ← mul_assoc, left_kernel_of_one_minus_eps, neg_one_mul, neg_neg]
  rw [complex_structure_map_apply, h]
  module

private lemma finrank_eq_trace_complex_structure {J : real_matrix g ℝ} {L : Submodule ℝ (real_matrix g ℝ)} (left_kernel_of_one_minus_eps : J * J = -1)
    (hN : sub_equiv_mapped_inductive J L) :
    (Module.finrank ℝ ↥(L ⊓ pp J) : ℝ) =
      LinearMap.trace ℝ L ((complex_structure_map_symmetric_matrix_foundation J).restrict fun _ ha => complex_structure_map_preserves_submodule left_kernel_of_one_minus_eps hN ha) := by
  have hp : LinearMap.IsProj ((L ⊓ pp J).comap L.subtype)
      ((complex_structure_map_symmetric_matrix_foundation J).restrict fun _ ha => complex_structure_map_preserves_submodule left_kernel_of_one_minus_eps hN ha) :=
    { map_mem := fun x => ⟨complex_structure_map_preserves_submodule left_kernel_of_one_minus_eps hN x.2, complex_structure_map_mem_pp left_kernel_of_one_minus_eps x⟩
      map_id := fun x hx => Subtype.ext (complex_structure_map_id_on_pp left_kernel_of_one_minus_eps hx.2) }
  rw [hp.trace, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq]

private lemma trace_eq_sum_embeddings_2 {J : real_matrix g ℝ} {L : Submodule ℝ (real_matrix g ℝ)} (π : real_matrix g ℝ →ₗ[ℝ] L)
    (hπ : ∀ a : L, π a = a) (hL : ∀ a ∈ L, complex_structure_map_symmetric_matrix_foundation J a ∈ L) :
    LinearMap.trace ℝ L ((complex_structure_map_symmetric_matrix_foundation J).restrict hL) =
      ∑ i, (Module.finBasis ℝ L).coord i (π (complex_structure_map_symmetric_matrix_foundation J (Module.finBasis ℝ L i))) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ L), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply, ← hπ ((complex_structure_map_symmetric_matrix_foundation J).restrict hL _)]
  rfl

theorem constant_prime_factor_dimension_on_preconnected_set : constant_prime_factor_dim_on_preconnected_set := by
  intro g X _ s J L hs height_sum_bound_4 left_kernel_of_one_minus_eps x hx y hy
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl L
  let π := Submodule.projectionOnto L q hq
  have hπ : ∀ a : L, π a = a := fun a => Submodule.projectionOnto_apply_left hq a
  let b := Module.finBasis ℝ L
  let f : X → ℝ := fun z => ∑ i, ((b.coord i).comp π) (complex_structure_map_symmetric_matrix_foundation (J z) (b i))
  have hf : ContinuousOn f s := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine (LinearMap.continuous_of_finiteDimensional ((b.coord i).comp π)).comp_continuousOn ?_
    simp only [complex_structure_map_apply]
    exact ((continuous_const.add ((continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_id)).const_smul (1 / 2 : ℝ)).comp_continuousOn height_sum_bound_4
  have key : ∀ z ∈ s, (Module.finrank ℝ ↥(L ⊓ pp (J z)) : ℝ) = f z := fun z hz => by
    rw [finrank_eq_trace_complex_structure (left_kernel_of_one_minus_eps z hz).1 (left_kernel_of_one_minus_eps z hz).2, trace_eq_sum_embeddings_2 π hπ]
    rfl
  have hc : ContinuousOn (fun z => Module.finrank ℝ ↥(L ⊓ pp (J z))) s := by
    rw [Nat.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
    exact hf.congr fun z hz => key z hz
  exact hs.constant hc hx hy

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
