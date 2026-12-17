module
public import Proofs.galois_twist_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.independence_via_disjoint_supports
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

theorem loc_of_local_dependence {ν : Type} {G : ν → Type} {X : ∀ γ, saturation_set → G γ} (hX : Loc fun o γ => X γ o)
    {Γ : Type} {Z : saturation_set → Γ} (S : Finset ν) (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z (fun o (γ : S) => X γ o)) : Loc Z := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hX
  exact ⟨J, fun ω ω' h => one_point_weighted_sum_probabilistic_independence_bounds ω ω' (funext fun γ => congrFun (left_kernel_of_one_minus_eps h) γ.1)⟩

theorem depends_on_biUnion [DecidableEq pair_index_type_entropy_decomposition_determinant] {ν : Type} {G : ν → Type} {X : ∀ γ, saturation_set → G γ} (g : equiv_relabeling_as_monodromy_matrix)
    (I : ν → Finset pair_index_type_entropy_decomposition_determinant) (hI : ∀ γ, DependsOn (loc_action g (X γ)) (I γ : Set pair_index_type_entropy_decomposition_determinant)) {Γ : Type} {Z : saturation_set → Γ}
    (S : Finset ν) (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z (fun o (γ : S) => X γ o)) :
    DependsOn (loc_action g Z) ((S.biUnion I : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
  intro ω ω' h
  apply one_point_weighted_sum_probabilistic_independence_bounds
  funext γ
  apply hI γ.1
  intro n hn
  exact h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨γ.1, γ.2, hn⟩))

theorem disjoint_biUnion_pairwise [DecidableEq pair_index_type_entropy_decomposition_determinant] {ν : Type} {I : ν → Finset pair_index_type_entropy_decomposition_determinant}
    (hIp : Pairwise fun a b => Disjoint (I a) (I b)) {S S' : Finset ν} (hS : Disjoint S S') :
    Disjoint (S.biUnion I) (S'.biUnion I) := by
  rw [Finset.disjoint_biUnion_left]
  intro γ hγ
  rw [Finset.disjoint_biUnion_right]
  intro δ hδ
  exact hIp fun e => Finset.disjoint_left.mp hS hγ (e ▸ hδ)

theorem mutually_independent_via_disjoint_supports {ν : Type} [Fintype ν] [DecidableEq ν] {G : ν → Type} [∀ γ, Fintype (G γ)]
    {X : ∀ γ, saturation_set → G γ} (hX : proper_analytic_action_data fun o γ => X γ o) {κ : Type} [Fintype κ] {Γ : κ → Type}
    (Z : ∀ α, saturation_set → Γ α) (S : κ → Finset ν) (hS : Pairwise fun α β => Disjoint (S α) (S β))
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ α, measurable_wrt (Z α) (fun o (γ : S α) => X γ o)) : mutually_independent Z := by
  classical
  obtain ⟨g, I, hIp, hI⟩ := (indep_pi_iff.mp hX).2.exists_disjoint_pair
  have hloc : ∀ α, Loc (Z α) := fun α => loc_of_local_dependence hX.1 (S α) (one_point_weighted_sum_probabilistic_independence_bounds α)
  have hg : mutually_independent fun α => loc_action g (Z α) :=
    independent_family_measure.mutually_indep_of_disjoint_supports (I := fun α => (S α).biUnion I)
      (fun α => depends_on_biUnion g I hI (S α) (one_point_weighted_sum_probabilistic_independence_bounds α))
      (fun a b hab => disjoint_biUnion_pairwise hIp (hS hab))
  have ht : Loc (fun o α => Z α o) := by
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hX.1
    exact ⟨J, fun ω ω' h => funext fun α => one_point_weighted_sum_probabilistic_independence_bounds α _ _ (funext fun γ => congrFun (left_kernel_of_one_minus_eps h) γ.1)⟩
  refine ⟨hloc, fun c => ?_⟩
  have e1 := independent_family_measure.loc_implies_measurable_transform ht g c
  have h1 : (fun ω => ∀ α, Z α ω = c α) = fun ω => (fun o α => Z α o) ω = c :=
    funext fun ω => propext ⟨fun h => funext h, fun h α => congrFun h α⟩
  have h2 : (fun ω => ∀ α, loc_action g (Z α) ω = c α) = fun ω => loc_action g (fun o α => Z α o) ω = c :=
    funext fun ω => propext ⟨fun h => funext h, fun h α => congrFun h α⟩
  rw [h1, ← e1, ← h2, hg.2 c]
  exact Finset.prod_congr rfl fun α _ => independent_family_measure.loc_implies_measurable_transform (hloc α) g (c α)

theorem indep_of_disjoint_supports_independence_via_disjoint_supports {ν : Type} [Fintype ν] [DecidableEq ν] {G : ν → Type} [∀ γ, Fintype (G γ)]
    {X : ∀ γ, saturation_set → G γ} (hX : proper_analytic_action_data fun o γ => X γ o) {Γ Δ : Type} {Z : saturation_set → Γ} {Z' : saturation_set → Δ}
    {S S' : Finset ν} (hS : Disjoint S S') (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z (fun o (γ : S) => X γ o))
    (hZ' : measurable_wrt Z' (fun o (γ : S') => X γ o)) : Indep Z Z' := by
  classical
  obtain ⟨g, I, hIp, hI⟩ := (indep_pi_iff.mp hX).2.exists_disjoint_pair
  have h := (indep_of_disjoint_index_sets (depends_on_biUnion g I hI S one_point_weighted_sum_probabilistic_independence_bounds) (depends_on_biUnion g I hI S' hZ')
    (disjoint_biUnion_pairwise hIp hS)).loc_action g⁻¹
  have hinv : ∀ {T : Type} (Y : saturation_set → T), loc_action g⁻¹ (loc_action g Y) = Y := fun Y => by
    funext ω
    show Y (g.1.symm ((g⁻¹).1.symm ω)) = Y ω
    congr 1
    simp [Equiv.Perm.inv_def]
  rwa [hinv, hinv] at h

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.independence_via_disjoint_supports
