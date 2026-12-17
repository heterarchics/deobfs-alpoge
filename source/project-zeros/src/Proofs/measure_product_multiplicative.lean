module
public import Proofs.valuation_model_lift
import Proofs.feasible_set_lift
import Proofs.weight_evaluation_maps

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

theorem tendsto_lift_limit.measure_multiplicative_on_disjoint_product {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') (hI : I.Nonempty) (hI' : I'.Nonempty)
    {ι κ : Type} [Fintype ι] [Fintype κ] {S : M.Sub ι} {T : M.Sub κ} (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product F I) ι S)
    (hT : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product F I') κ T) : is_pow_of_succ (M := M) (S.equiv_prod T) = is_pow_of_succ S * is_pow_of_succ T := by
  have B : ∀ n : ℕ, transfer_structure_matroid_filtration_valuation (m.feasible_set_def I) (m.feasible_set_def I') (m.top I) (m.top I') n (1 / (n + 1)) := fun n =>
    Classical.choice <| nonempty_approximation_existence m.mass (m.prod.indep_2 hd) (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _) (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _)
      (m.top_in_feasible_set I) (m.top_in_feasible_set I') (m.top_of_finset_is_zero I) (m.top_of_finset_is_zero I') (m.top_singleton_eval_zero hI) (m.top_singleton_eval_zero hI') n
      (by positivity)
  refine independent_limit_measure_mul (l := atTop) (p := fun a => a.1.1.is_valid_path I) (p' := fun a => a.1.1.is_valid_path I')
    (fun w => r.tendsto_eval_convergence is_entropy_decomposition_determinant_3 h atTop (fun x => x.is_valid_path I ∨ x.is_valid_path I')
      (fun x hx => hx.elim (fun hx => ⟨I, hx⟩) (fun hx => ⟨I', hx⟩)) (.inl path_x.monotone_on_empty)
      (fun n => (B n).N) (fun n => (B n).mass) (fun n => approx (B n)) (fun n => approx_of_default_is_zero (B n))
      (fun s hs => left_kernel_of_one_minus_eps.approx_sum_tendsto_to_integral hd B s hs) w)
    (fun n => (B n).closed) (fun n => (B n).closed') (fun n => (B n).indep) ?_ ?_ ?_ ?_
  · rintro ⟨⟨x, -⟩, b⟩ (hx : x.is_valid_path I)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hx.lift_eventually_has_property] with n hn
    exact approx_in_vball (B n) hx (by simpa using hn) b
  · rintro ⟨⟨x, -⟩, b⟩ (hx : x.is_valid_path I')
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hx.lift_eventually_has_property] with n hn
    exact approx_in_wball_disjoint (B n) hd hx (by simpa using hn) b
  · refine matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.mono ?_ hS
    rintro _ ⟨x, b, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inl hx⟩, b), hx⟩, rfl⟩
  · refine matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.mono ?_ hT
    rintro _ ⟨x, b, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inr hx⟩, b), hx⟩, rfl⟩

theorem tendsto_lift_limit.admissible_path_product_multiplicativity_holds : product_multiplicativity_entropy_decomposition_determinant path_x.is_admissible_path_admissible_path_inner_product F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨a, ha⟩ : ∃ a : pair_index_type_entropy_decomposition_determinant, a ∉ I ∪ I' := Infinite.exists_notMem_finset (α := ℕ × ℕ) _
  obtain ⟨b, hb⟩ : ∃ b : pair_index_type_entropy_decomposition_determinant, b ∉ insert a (I ∪ I') := Infinite.exists_notMem_finset (α := ℕ × ℕ) _
  have up : ∀ {K : Finset pair_index_type_entropy_decomposition_determinant} (c : pair_index_type_entropy_decomposition_determinant) {μ : Type} [Fintype μ] {X : M.Sub μ},
      matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product F K) μ X → matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product F (insert c K)) μ X :=
    fun c => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.mono <| by
      rintro _ ⟨x, t, hx, hK, rfl⟩
      exact .gen ⟨x, t, hx, hK.support_mono_union (Finset.subset_insert c _), rfl⟩
  refine tendsto_lift_limit.measure_multiplicative_on_disjoint_product left_kernel_of_one_minus_eps h r ?_ (Finset.insert_nonempty a I) (Finset.insert_nonempty b I')
    (up a hS) (up b hT)
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at ha hb
  rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.mem_insert, not_or]
  exact ⟨⟨Ne.symm hb.1, ha.2⟩, hb.2.1, hd⟩

end mass_distribution_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
