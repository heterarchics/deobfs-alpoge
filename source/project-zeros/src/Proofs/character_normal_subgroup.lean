module

public import Proofs.induced_char_irreducible_rep
public import Proofs.representation_block_decomposition
public import Proofs.joint_eigenspace_semisimple

@[expose] public section

namespace spectral_character_approximation

open scoped Classical

open Module

theorem character_decomposition_normal_subgroup {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) (hirr : is_irreducible_representation τ) (h_faithful_smul : Function.Injective τ)
    (A : Subgroup H) (hA : A.Normal) (h_chart_def : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hnc : ¬ A ≤ Subgroup.center H) :
    ∃ (S : Subgroup H) (W' : Type) (_ : AddCommGroup W') (_ : Module ℂ W')
      (_ : FiniteDimensional ℂ W') (τ' : Representation ℂ S W'),
      S ≠ ⊤ ∧ ∀ h : H, τ.character h = induced_function S τ'.character h := by
  haveI := hirr.1
  have hind : iSupIndep (joint_eigenspace_semisimple_decomposition.joint_eigenspace τ A) := joint_eigenspace_semisimple_decomposition.iSupIndep_of_commuting_set τ h_chart_def
  have htop : ⨆ χ, joint_eigenspace_semisimple_decomposition.joint_eigenspace τ A χ = ⊤ := joint_eigenspace_semisimple_decomposition.iSup_eq_top_of_commuting_set τ h_chart_def
  letI : Fintype {χ : A → ℂ // joint_eigenspace_semisimple_decomposition.joint_eigenspace τ A χ ≠ ⊥} :=
    hind.fintypeNeBotOfFiniteDimensional
  letI : MulAction H {χ : A → ℂ // joint_eigenspace_semisimple_decomposition.joint_eigenspace τ A χ ≠ ⊥} := joint_eigenspace_semisimple_decomposition.mulAction_on_nonzero_eigenspace_chars τ hA
  set V : {χ : A → ℂ // joint_eigenspace_semisimple_decomposition.joint_eigenspace τ A χ ≠ ⊥} → Submodule ℂ W :=
    fun i => joint_eigenspace_semisimple_decomposition.joint_eigenspace τ A i.1
  have h_isup_indep : iSupIndep V := hind.comp Subtype.val_injective
  have h_sup_eq_top : ⨆ i, V i = ⊤ := by
    rw [← htop]
    exact iSup_ne_bot_subtype (joint_eigenspace_semisimple_decomposition.joint_eigenspace τ A)
  have h_degree_a_map : ∀ (g : H) (i : {χ : A → ℂ // joint_eigenspace_semisimple_decomposition.joint_eigenspace τ A χ ≠ ⊥}),
      ∀ v ∈ V i, τ g v ∈ V (g • i) :=
    fun g i v boolean_component_weight => joint_eigenspace_semisimple_decomposition.tau_maps_eigenspace_to_twisted τ hA g i.1 v boolean_component_weight
  obtain ⟨i₀⟩ : Nonempty {χ : A → ℂ // joint_eigenspace_semisimple_decomposition.joint_eigenspace τ A χ ≠ ⊥} := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hb : ⨆ i, V i = ⊥ := iSup_of_empty _
    exact bot_ne_top (hb.symm.trans h_sup_eq_top)
  have pred_trace : ∀ i, ∃ x : H, x • i₀ = i :=
    representation_decomposition.irreducible_implies_transitive V h_isup_indep τ h_degree_a_map i₀ hirr (fun i => i.2)
  refine ⟨MulAction.stabilizer H i₀, V i₀, inferInstance, inferInstance, inferInstance,
    representation_decomposition.stabilizer_representation V τ h_degree_a_map i₀, ?_,
    representation_decomposition.character_induction_transitive V h_isup_indep h_sup_eq_top τ h_degree_a_map i₀ pred_trace⟩
  intro hS
  apply hnc
  have cubic_diophantine_bound_for_helper_fn : ∀ i, i = i₀ := fun i => by
    obtain ⟨x, rfl⟩ := pred_trace i
    have hx : x ∈ MulAction.stabilizer H i₀ := by
      rw [hS]
      exact Subgroup.mem_top x
    exact MulAction.mem_stabilizer_iff.mp hx
  have hV : ∀ v : W, v ∈ V i₀ := fun v => by
    have boolean_component_weight : v ∈ ⨆ i, V i := h_sup_eq_top ▸ Submodule.mem_top
    rwa [show (⨆ i, V i) = V i₀ from
      le_antisymm (iSup_le fun i => by rw [cubic_diophantine_bound_for_helper_fn i]) (le_iSup V i₀)] at boolean_component_weight
  intro a ha
  rw [Subgroup.mem_center_iff]
  intro g
  apply h_faithful_smul
  refine LinearMap.ext fun v => ?_
  have h1 : ∀ w : W, τ a w = i₀.1 ⟨a, ha⟩ • w := fun w =>
    (joint_eigenspace_semisimple_decomposition.joint_eigenspace_characterization τ A).mp (hV w) ⟨a, ha⟩
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, h1, map_smul]

end spectral_character_approximation
