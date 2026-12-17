module
public import Proofs.step_function_transforms
public import Proofs.mass_distribution_step_fn
import Proofs.submodule_convolution_bound

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

def Indep (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι S → matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰' κ T →
    finite_strict_complete_distance.theta_log_map (M := M) (S.pair_map_from_product T) = finite_strict_complete_distance.theta_log_map S * finite_strict_complete_distance.theta_log_map T
theorem add [Infinite K] {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') (E E' E'' : matrix_step_function_data_structure M k)
    (hE : ∀ v a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 Unit ((E.z v).step a)) (h_k_exists_3 : ∀ v a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰' Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : K × K) (hp : p ≠ 0) :
    E''.prime_power_vanishing.box_sum_over_finite_set p = E.prime_power_vanishing.box_sum_over_finite_set p ⊞₂ E'.prime_power_vanishing.box_sum_over_finite_set p := by
  let D : matrix_step_function_data_structure M k := ⟨E''.g, E''.det, E''.reduced_matrix_construction, E''.z, fun v => E.R v + E'.R v,
    fun v => by rw [hz v]; exact (E.int v).box (E'.int v)⟩
  have hs : tensor_product_vandermonde_submodule.torsion_valuation_setup 𝒰 𝒰' E E' D :=
    { prod := fun _ _ _ _ S T hS hT => h S T hS hT, word := hE, submodule_closure := h_k_exists_3, g' := hg.1, g'' := hg.2,
      z := hz, R := fun _ => rfl }
  simpa [hs.add hp] using shift_under_embedding D E'' (.refl _) 0 (fun _ => ⟨1, by simp [D]⟩) (fun _ => by simp [D])
    (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
