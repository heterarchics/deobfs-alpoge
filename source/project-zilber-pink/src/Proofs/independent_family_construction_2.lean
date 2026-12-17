module
public import Proofs.basis_repr_zmod_quotient
public import Proofs.family_independence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

namespace independent_family_construction

theorem exists_disjoint_dependent_family {D Γ : Type} [DecidableEq D] {V : saturation_set → Γ} (hV : Loc V) (J : Finset pair_index_type_entropy_decomposition_determinant)
    (s : Finset D) : ∃ (h : D → equiv_relabeling_as_monodromy_matrix) (I : D → Finset pair_index_type_entropy_decomposition_determinant), (∀ j ∈ s, DependsOn (loc_action (h j) V) (I j : Set pair_index_type_entropy_decomposition_determinant)) ∧
      (∀ j ∈ s, Disjoint J (I j)) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => ∅, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, I, h1, h2, h3⟩ := ih
    obtain ⟨g, I', hd, hg⟩ := local_implies_disjoint_dependent hV (J ∪ s.biUnion I)
    have left_kernel_of_one_minus_eps : Disjoint J I' := (Finset.disjoint_union_left.1 hd).1
    have hs : ∀ j ∈ s, Disjoint (I j) I' := (Finset.disjoint_biUnion_left _ _ _).1 (Finset.disjoint_union_left.1 hd).2
    have kernel_nonzero : ∀ j ∈ s, j ≠ a := fun j hj e => ha (e ▸ hj)
    refine ⟨Function.update h a g, Function.update I a I', ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp only [Function.update_self]
        exact hg
      · simp only [Function.update_of_ne (kernel_nonzero j hj)]
        exact h1 j hj
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp only [Function.update_self]
        exact left_kernel_of_one_minus_eps
      · simp only [Function.update_of_ne (kernel_nonzero j hj)]
        exact h2 j hj
    · intro i hi j hj hij
      rcases Finset.mem_insert.1 hi with hia | his
      · subst hia
        rcases Finset.mem_insert.1 hj with h_val_lt_one_2 | hjs
        · exact absurd h_val_lt_one_2.symm hij
        · simp only [Function.update_self, Function.update_of_ne (kernel_nonzero j hjs)]
          exact (hs j hjs).symm
      · rcases Finset.mem_insert.1 hj with h_val_lt_one_2 | hjs
        · subst h_val_lt_one_2
          simp only [Function.update_self, Function.update_of_ne (kernel_nonzero i his)]
          exact hs i his
        · simp only [Function.update_of_ne (kernel_nonzero i his), Function.update_of_ne (kernel_nonzero j hjs)]
          exact h3 i his j hjs hij

theorem depends_on_union_biUnion {D : Type} [Fintype D] {Γ : D → Type} {Y : ∀ j, saturation_set → Γ j} {I : D → Finset pair_index_type_entropy_decomposition_determinant}
    (h : ∀ j, DependsOn (Y j) (I j : Set pair_index_type_entropy_decomposition_determinant)) :
    DependsOn (fun ω j => Y j ω) ((Finset.univ.biUnion I : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
  intro x y hxy
  funext j
  exact h j fun n hn => hxy n (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hn⟩))

theorem independent_preserved_under_map {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, saturation_set → Γ α} (h : mutually_independent Z) (g : equiv_relabeling_as_monodromy_matrix) :
    mutually_independent fun α => loc_action g (Z α) := by
  refine ⟨fun α => (h.1 α).loc_action g, fun c => ?_⟩
  have hl : Loc fun ω => ∀ α, Z α ω = c α := (Loc.iInf_mem_x h.1).comp (fun z => ∀ α, z α = c α)
  rw [show (fun ω => ∀ α, loc_action g (Z α) ω = c α) = loc_action g (fun ω => ∀ α, Z α ω = c α) from rfl, prob_action_invariant g hl,
    h.2 c]
  refine Finset.prod_congr rfl fun α _ => ?_
  have hl' : Loc fun ω => Z α ω = c α := (h.1 α).comp (fun z => z = c α)
  rw [show (fun ω => loc_action g (Z α) ω = c α) = loc_action g (fun ω => Z α ω = c α) from rfl, prob_action_invariant g hl']

end independent_family_construction

theorem independent_of_pointwise_independent {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {A : ∀ α, saturation_set → Γ α} {B : ∀ α, saturation_set → Δ α}
    (h : mutually_independent fun α => pair_height_add (A α) (B α)) (h' : ∀ α, Indep (A α) (B α)) :
    Indep (fun ω α => A α ω) (fun ω α => B α ω) := by
  classical
  haveI : ∀ α, Fintype (Set.range (pair_height_add (A α) (B α))) := fun α => (h.1 α).step_property_implies_finite_step_range.fintype
  let T : ∀ α, saturation_set → Set.range (pair_height_add (A α) (B α)) := fun α ω => ⟨pair_height_add (A α) (B α) ω, ω, rfl⟩
  have hT : mutually_independent T := by
    refine ⟨fun α => (h.1 α).pair_relation_base fun ω ω' e => Subtype.ext e, fun c => ?_⟩
    have e1 : probability_x (fun ω => ∀ α, T α ω = c α) = probability_x (fun ω => ∀ α, pair_height_add (A α) (B α) ω = (c α).1) :=
      probability_congr fun ω => forall_congr' fun α => ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    rw [e1, h.2 fun α => (c α).1]
    exact Finset.prod_congr rfl fun α _ => probability_congr fun ω => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  exact additive_combinatorics_sieve.independence_of_independent_families hT (A := A) (B := B) (fun α ω ω' e => congrArg Prod.fst (congrArg Subtype.val e))
    (fun α ω ω' e => congrArg Prod.snd (congrArg Subtype.val e)) h'

theorem exists_measurable_extension_independent {D Γ Δ Θ : Type} [Fintype D] [DecidableEq D] [Fintype Γ] {L : D → saturation_set → Γ}
    (hL : proper_analytic_action_data fun ω j => L j ω) {Z : saturation_set → Θ} (hi : Indep (fun ω j => L j ω) Z) {ℓ : saturation_set → Γ} (hℓ : proper_analytic_action_data ℓ)
    {W : saturation_set → Δ} (hW : Loc W) :
    ∃ g : D → equiv_relabeling_as_monodromy_matrix, (∀ j, loc_action (g j) ℓ = L j) ∧ mutually_independent (fun j => pair_height_add (L j) (loc_action (g j) W)) ∧
      Indep (fun ω j => (L j ω, loc_action (g j) W ω)) Z := by
  obtain ⟨eisenstein_lambert_series, j_squared_eq_neg_one⟩ := hi.2.1
  obtain ⟨h, I, h1, h2, h3⟩ := independent_family_construction.exists_disjoint_dependent_family (hℓ.1.pair_height_add hW) eisenstein_lambert_series (Finset.univ : Finset D)
  let C : D → saturation_set → Γ × Δ := fun j => loc_action (h j) (pair_height_add ℓ W)
  have h_depends_on_9 : ∀ j, DependsOn (C j) (I j : Set pair_index_type_entropy_decomposition_determinant) := fun j => h1 j (Finset.mem_univ _)
  have h_submodule_pow_le : Pairwise fun i j => Disjoint (I i) (I j) := fun i j hij =>
    h3 i (Finset.mem_univ _) j (Finset.mem_univ _) hij
  have hdis : Disjoint (Finset.univ.biUnion I) eisenstein_lambert_series :=
    (Finset.disjoint_biUnion_left _ _ _).2 fun j _ => (h2 j (Finset.mem_univ _)).symm
  have h_depends_on_5 : ∀ j, DependsOn (loc_action (h j) ℓ) (I j : Set pair_index_type_entropy_decomposition_determinant) := fun j =>
    depends_on_rename (h_depends_on_9 j) fun ω ω' e => congrArg Prod.fst e
  have h_mem_filter : proper_analytic_action_data fun ω j => loc_action (h j) ℓ ω :=
    indep_pi_iff.2 ⟨fun j => hℓ.loc_action (h j), mutually_indep_of_disjoint_supports h_depends_on_5 h_submodule_pow_le⟩
  have h_torus : Indep (fun ω j => loc_action (h j) ℓ ω) Z := indep_of_disjoint_index_sets (independent_family_construction.depends_on_union_biUnion h_depends_on_5) j_squared_eq_neg_one hdis
  obtain ⟨k, from_membership, transfer_prop_a⟩ := exists_equiv_pair (h_torus.1.pair_height_add h_torus.2.1) (hi.1.pair_height_add hi.2.1)
    (measurable_pair_preservation h_torus hi (independent_implies h_mem_filter hL) fun _ => rfl)
  have c1 : ∀ j, loc_action (k * h j) ℓ = L j := by
    intro j
    rw [group_action_composition_probabilistic_independence_bounds]
    funext ω
    exact congrFun (congrFun from_membership ω) j
  have c2 : ∀ j, pair_height_add (L j) (loc_action (k * h j) W) = loc_action k (C j) := by
    intro j
    rw [← c1 j, group_action_composition_probabilistic_independence_bounds, group_action_composition_probabilistic_independence_bounds]
    rfl
  refine ⟨fun j => k * h j, c1, ?_, ?_⟩
  · rw [show (fun j => pair_height_add (L j) (loc_action (k * h j) W)) = fun j => loc_action k (C j) from funext c2]
    exact independent_family_construction.independent_preserved_under_map (mutually_indep_of_disjoint_supports h_depends_on_9 h_submodule_pow_le) k
  · have e : (fun ω j => (L j ω, loc_action (k * h j) W ω)) = loc_action k (fun ω j => C j ω) := by
      funext ω j
      exact congrFun (c2 j) ω
    have h_param_23 : Indep (fun ω j => C j ω) Z := indep_of_disjoint_index_sets (independent_family_construction.depends_on_union_biUnion h_depends_on_9) j_squared_eq_neg_one hdis
    have := h_param_23.loc_action k
    rw [transfer_prop_a] at this
    rw [e]
    exact this

end additive_combinatorics_sieve.Field
