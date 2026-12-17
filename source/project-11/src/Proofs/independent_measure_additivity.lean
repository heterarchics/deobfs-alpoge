module

public import Proofs.step_filtration_morphism
public import Proofs.mass_distribution_step_fn
import Proofs.diophantine_valuation_depth

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ}

def Indep (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι S → matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰' κ T →
    finite_strict_complete_distance.log_cubed_bound (M := M) (S.rel_prod_x T) = finite_strict_complete_distance.log_cubed_bound S * finite_strict_complete_distance.log_cubed_bound T
theorem add [Infinite K] {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') (E E' E'' : matrix_step_function_data_structure M k)
    (hE : ∀ v a, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 Unit ((E.z v).step a)) (h_k_exists : ∀ v a, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰' Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : K × K) (hp : p ≠ 0) :
    E''.mk_step_function_data.support_pair p = E.mk_step_function_data.support_pair p ⊞₂ E'.mk_step_function_data.support_pair p := by
  let D : matrix_step_function_data_structure M k :=
    { E'' with R := fun v => E.R v + E'.R v, int := fun v => hz v ▸ (E.int v).box (E'.int v) }
  have ranges : E''.mk_step_function_data.support_pair p = D.mk_step_function_data.support_pair p := by
    simpa [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps] using scaling_under_embedding_shift D E'' (.refl _) 0 (fun v => ⟨1, (one_smul K _).symm⟩)
      (fun v => by simp [D, step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps]) (by simp) p 1 one_ne_zero
  exact ranges.trans (tensor_product_vandermonde_submodule.diophantine_approximation_triple.add (D := E) (D' := E') (D'' := D) ⟨@h, hE, h_k_exists, hg.1, hg.2, hz, fun _ => rfl⟩ hp)
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
