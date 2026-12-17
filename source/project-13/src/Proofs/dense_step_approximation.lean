module

public import Proofs.metric_space_step_function

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities
variable {L : Type*} [valued_complete_lattice L]
open valued_lattice

theorem dense_step_approximation_inner_product_integral_identities_2 (x : step_function_structure_entropy_decomposition_determinant L) {D : Set ℝ} (hD : Dense D) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ D, join_meet_val_diff (x.step a) (x.step b) < ε := by
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b := (x.anti.comp_monotone (Subtype.mono_coe _)).directed_ge
  have neighborhood_property_conclusion := valued_complete_lattice.val_iInf_is_glb dir
  rw [show ⨅ b : Iio a, x.step b = x.step a from ((x.left a).trans iInf_subtype').symm] at neighborhood_property_conclusion
  obtain ⟨_, ⟨b₀, rfl⟩, -, h₀⟩ := neighborhood_property_conclusion.exists_between (lt_add_of_pos_right _ hε)
  obtain ⟨b, hb, h₁, h₂⟩ := hD.exists_between (show b₀.1 < a from b₀.2)
  refine ⟨b, hb, ?_⟩
  have := val_monotone_modular_lattice_metric_2 (x.anti h₁.le)
  rw [dist_eq_rank_sub (x.anti h₂.le)]
  linarith

theorem closed_step_preimage {S : Set L} (hS : epsilon_closure S ⊆ S) : IsClosed {x : step_function_structure_entropy_decomposition_determinant L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun x y hx lim a => ?_
  obtain ⟨k, -, conv⟩ := convergence_subsequence_step_values lim
  have mem : ∀ᵐ b, y.step b ∈ S := by
    filter_upwards [conv] with b hb
    refine hS fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hb.eventually (gt_mem_nhds hε)).exists
    exact ⟨_, hx (k n) b, by rwa [dist_comm_modular_lattice_metric_2]⟩
  refine hS fun ε hε => ?_
  obtain ⟨b, hb, of_target⟩ := dense_step_approximation_inner_product_integral_identities_2 y (Measure.dense_of_ae mem) a hε
  exact ⟨_, hb, of_target⟩

theorem closed_le_relation : IsClosed {p : step_function_structure_entropy_decomposition_determinant L × step_function_structure_entropy_decomposition_determinant L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun p q hp lim => ?_
  obtain ⟨k, hk, subseq_convergence⟩ := convergence_subsequence_step_values lim.fst_nhds
  obtain ⟨m, hm, h_conv⟩ := convergence_subsequence_step_values (lim.snd_nhds.comp hk.tendsto_atTop)
  have le : ∀ᵐ a, q.1.step a ≤ q.2.step a := by
    filter_upwards [subseq_convergence, h_conv] with a h₁ h₂
    exact tendsto_le_of_eventually_le_modular_lattice_metric_2 (h₁.comp hm.tendsto_atTop) h₂ (.of_forall fun n => hp (k (m n)) a)
  exact le_of_step_le_on_dense (Measure.dense_of_ae le) fun _ h => h

end step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities
end entropy_decomposition_determinant
