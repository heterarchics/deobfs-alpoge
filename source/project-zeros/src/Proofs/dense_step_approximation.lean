module

public import Proofs.metric_space_integral_dist

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities
variable {L : Type*} [valued_complete_lattice L]
open valued_lattice

theorem dense_step_approximation_inner_product_integral_identities_3 (x : step_function_structure_entropy_decomposition_determinant L) {D : Set ℝ} (hD : Dense D) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ D, D1_lt_d (x.step a) (x.step b) < ε := by
  have e : ⨅ b : Iio a, x.step b = x.step a := by rw [x.left, iInf_subtype']
  have hT := valued_complete_lattice.antitone_val_tendsto_iInf (a := fun b : Iio a => x.step b) fun b c h => x.anti h
  rw [e] at hT
  obtain ⟨⟨b₀, h₀⟩, hb⟩ := eventually_atTop.1 (hT.eventually_lt_const (lt_add_of_pos_right _ hε))
  obtain ⟨b, h_derivative_2, h1, h2⟩ := hD.exists_between h₀
  refine ⟨b, h_derivative_2, ?_⟩
  rw [dist_of_le (x.anti h2.le)]
  linarith [hb ⟨b, h2⟩ h1.le]

theorem step_membership_closed_set {S : Set L} (hS : epsilon_closure S ⊆ S) :
    IsClosed {x : step_function_structure_entropy_decomposition_determinant L | ∀ a, x.step a ∈ S} := by
  refine IsSeqClosed.isClosed fun u p hu hp => ?_
  obtain ⟨k, -, hk⟩ := subsequence_convergence_ae hp
  have good : ∀ᵐ a, p.step a ∈ S := hk.mono fun a ha => hS fun ε hε => by
    obtain ⟨n, hn⟩ := (ha.eventually_lt_const hε).exists
    exact ⟨_, hu (k n) a, by rwa [dist_comm_modular_lattice_metric_3]⟩
  refine fun a => hS fun ε hε => ?_
  obtain ⟨b, hb, hab⟩ := dense_step_approximation_inner_product_integral_identities_3 p (Measure.dense_of_ae good) a hε
  exact ⟨_, hb, hab⟩

theorem le_relation_closed : IsClosed {p : step_function_structure_entropy_decomposition_determinant L × step_function_structure_entropy_decomposition_determinant L | p.1 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun u p hu hp => ?_
  obtain ⟨k, hk, h1⟩ := subsequence_convergence_ae ((continuous_fst.tendsto p).comp hp)
  obtain ⟨k', hk', h2⟩ :=
    subsequence_convergence_ae (((continuous_snd.tendsto p).comp hp).comp hk.tendsto_atTop)
  have good : ∀ᵐ t, p.1.step t ≤ p.2.step t := by
    filter_upwards [h1, h2] with t ha hb
    exact tendsto_le_of_eventually_le_modular_lattice_metric_3 (ha.comp hk'.tendsto_atTop) hb (.of_forall fun n => hu (k (k' n)) t)
  intro t
  rw [p.2.left t]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc⟩ := (Measure.dense_of_ae good).exists_between hb
  exact (p.1.anti hbc.2.le).trans (hc.trans (p.2.anti hbc.1.le))

end step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities
end entropy_decomposition_determinant
