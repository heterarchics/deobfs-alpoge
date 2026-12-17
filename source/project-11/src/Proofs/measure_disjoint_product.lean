module

public import Proofs.valuation_model_lift
import Proofs.feasible_set_support_lift
import Proofs.weight_product_limit

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space finite_strict_complete_distance

namespace mass_distribution_structure_entropy_decomposition_determinant_3
variable {m : mass_distribution_structure_entropy_decomposition_determinant_3 pair_index_type_entropy_decomposition_determinant} {J : functional_on_states_type pair_index_type_entropy_decomposition_determinant} {Δ : ℕ → functional_on_states_type pair_index_type_entropy_decomposition_determinant} (left_kernel_of_one_minus_eps : m.tendsto_lift_limit J) (h : entropy_axioms_full path_x.is_admissible_path_admissible_path_inner_product J Δ)
  {M : finite_strict_complete_distance.{0} ℚ} {F : path_x pair_index_type_entropy_decomposition_determinant → M.F} (r : homogeneous_eval_membership_relation path_x.is_admissible_path_admissible_path_inner_product J M F)
include left_kernel_of_one_minus_eps h r

theorem tendsto_lift_limit.measure_mul_disjoint_union {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') (hI : I.Nonempty) (hI' : I'.Nonempty)
    {ι κ : Type} [Fintype ι] [Fintype κ] {S : M.Sub ι} {T : M.Sub κ} (hS : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product F I) ι S)
    (hT : matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product F I') κ T) : log_cubed_bound (M := M) (S.rel_prod_x T) = log_cubed_bound S * log_cubed_bound T := by
  have B : ∀ n : ℕ, transfer_structure_matroid_filtration_valuation (m.feasible_set_def I) (m.feasible_set_def I') (m.top I) (m.top I') n (1 / (n + 1)) := fun n =>
    (transfer_structure_exists m.mass (m.prod.indep_pair_indep hd) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _) (m.top_in_feasible_set I)
      (m.top_in_feasible_set I') (m.measure_of_indicator_vanishes I) (m.measure_of_indicator_vanishes I') (m.top_singleton_eval_zero hI) (m.top_singleton_eval_zero hI') n (by positivity)).some
  let Q : path_x pair_index_type_entropy_decomposition_determinant → Prop := fun x => x.is_valid_path I ∨ x.is_valid_path I'
  have chain : ∀ {x : path_x pair_index_type_entropy_decomposition_determinant} {I₀}, x.is_valid_path I₀ → ∀ᶠ n : ℕ in atTop, (x.lift (n : ℝ≥0) I₀).chain_of_boxes :=
    fun hx => tendsto_natCast_atTop_atTop.eventually hx.lift_eventually_satisfies
  refine limit_of_weighted_submodule_product (l := atTop) (U := fun n => step_of_pair Q (approx (B n))) (V := step_of_pair Q F)
    (r.polynomial_eval_tendsto is_closed_entropy_decomposition_determinant_3 h atTop Q (fun x hx => hx.elim (⟨I, ·⟩) (⟨I', ·⟩)) (.inl path_x.is_mono)
      (fun n => (B n).N) (fun n => (B n).mass) (fun n => approx (B n)) (fun n => approx_special_is_zero (B n))
      (left_kernel_of_one_minus_eps.tendsto_approx_to_J hd B))
    (fun n => (B n).closed) (fun n => (B n).closed') (fun n => (B n).indep)
    (p := fun a => a.1.1.is_valid_path I) (p' := fun a => a.1.1.is_valid_path I')
    (fun a ha => (chain ha).mono fun n hn => approx_in_V_for_I (B n) ha hn a.2)
    (fun a ha => (chain ha).mono fun n hn => approx_in_V_for_I_prime (B n) hd ha hn a.2) (hS.mono ?_) (hT.mono ?_)
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inl hx⟩, a), hx⟩, rfl⟩
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inr hx⟩, a), hx⟩, rfl⟩

theorem tendsto_lift_limit.measure_extension_exists : product_multiplicativity_entropy_decomposition_determinant path_x.is_admissible_path_admissible_path_inner_product F := by
  intro I I' hd ι κ _ _ S T hS hT
  have : Infinite pair_index_type_entropy_decomposition_determinant := inferInstanceAs (Infinite (ℕ × ℕ))
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (I ∪ I')
  obtain ⟨n', hn'⟩ := Infinite.exists_notMem_finset (insert n (I ∪ I'))
  have bound_sq : ∀ (I : Finset pair_index_type_entropy_decomposition_determinant) (n : pair_index_type_entropy_decomposition_determinant), ∀ U ∈ step_function_set path_x.is_admissible_path_admissible_path_inner_product F I,
      matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product F (insert n I)) Unit U := by
    rintro I n _ ⟨x, a, hx, hI, rfl⟩
    exact .gen ⟨x, a, hx, hI.support_monotone_admissible_path_inner_product (Finset.subset_insert n I), rfl⟩
  refine left_kernel_of_one_minus_eps.measure_mul_disjoint_union h r ?_ (Finset.insert_nonempty n I) (Finset.insert_nonempty n' I')
    (hS.mono (bound_sq I n)) (hT.mono (bound_sq I' n'))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hn hn'
  simp [hd, hn.2, hn'.1, hn'.2.1]

end mass_distribution_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
