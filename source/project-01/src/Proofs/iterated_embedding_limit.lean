module

public import Proofs.ultraproduct_module_limits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.ultraproduct_module_limits
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {G : Type} [Group G]

theorem upper_set_in_hyperfilter (n : ℕ) : Set.Ici n ∈ hyperfilter ℕ := Nat.hyperfilter_le_atTop (mem_atTop n)

section submodule_morphism
variable {O : ℕ → equivariant_module K G} (d : ∀ n, equivariant_matroid_morphism (O n).a (O (n + 1)).a)
def subexponential_growth_iterate {n m : ℕ} (h : n ≤ m) : equivariant_matroid_morphism (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ => equivariant_matroid_morphism (O n).a (O m).a) (group_compatible_matroid_morphism.Le_refl _).map_gen_x (fun k _ D => D.trans (d k)) h
theorem identity_embedding_is_identity (n : ℕ) (x) : (subexponential_growth_iterate d (le_refl n)).to_module_map x = x := by
  rw [subexponential_growth_iterate, Nat.leRec_self]; rfl
theorem successor_embedding_decomposition {n m : ℕ} (h : n ≤ m) (x) :
    (subexponential_growth_iterate d (h.trans m.le_succ)).to_module_map x = (d m).to_module_map ((subexponential_growth_iterate d h).to_module_map x) := by
  rw [subexponential_growth_iterate, Nat.leRec_succ (h1 := h)]; rfl
theorem recursive_sequence_via_embedding {n : ℕ} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) = (d m).to_module_map (x m)) {m : ℕ} (h : n ≤ m) :
    x m = (subexponential_growth_iterate d h).to_module_map (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [identity_embedding_is_identity]
  | succ m h ih => rw [successor_embedding_decomposition d h, ← ih, hx m h]
theorem embedding_shift_lemma {n m : ℕ} (h : n + 1 ≤ m) (x) :
    (subexponential_growth_iterate d (n.le_succ.trans h)).to_module_map x = (subexponential_growth_iterate d h).to_module_map ((d n).to_module_map x) := by
  induction m, h using Nat.le_induction with
  | base => rw [identity_embedding_is_identity, successor_embedding_decomposition d (le_refl n), identity_embedding_is_identity]
  | succ m h ih => rw [successor_embedding_decomposition d h, ← ih, successor_embedding_decomposition d (n.le_succ.trans h)]
end submodule_morphism

theorem inverse_limit_existence (O : ℕ → equivariant_module K G) (d : ∀ n, equivariant_matroid_morphism (O n).a (O (n + 1)).a) :
    ∃ (Ω : equivariant_module K G) (l : ∀ n, equivariant_matroid_morphism (O n).a Ω.a), (∀ n x, (l (n + 1)).to_module_map ((d n).to_module_map x) = (l n).to_module_map x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).to_module_map (x m) ∧ y (m + 1) = (d m).to_module_map (y m) ∧ inner_product_def (x m) (y m) = t) →
        inner_product_def ((l n).to_module_map (x n)) ((l n).to_module_map (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := ultraproduct_module_exists (hyperfilter ℕ) O
  choose l hl using fun n => U.ultraproduct_morphism_limit_compatibility (upper_set_in_hyperfilter n) fun m (h : n ≤ m) => subexponential_growth_iterate d h
  refine ⟨Ω, l, fun n x => ?_, fun n x y t h => ?_⟩
  · obtain ⟨y, hy⟩ := extend_algebra_map (α := fun m => (O m).M.F) (Set.Ici n) fun m h => (subexponential_growth_iterate d h).to_module_map x
    rw [(hl n x y hy).2]
    exact (hl (n + 1) _ y fun m h => (hy m (n.le_succ.trans h)).trans (embedding_shift_lemma d h x)).2
  · obtain ⟨commutator_defect_with_ab, ex⟩ := hl n (x n) x fun m => recursive_sequence_via_embedding d fun k hk => (h k hk).1
    obtain ⟨ty, eval_mv_poly_map⟩ := hl n (y n) y fun m => recursive_sequence_via_embedding d fun k hk => (h k hk).2.1
    rw [ex, eval_mv_poly_map]
    refine tendsto_nhds_unique (U.toultrafilter_limit_structure_probabilistic_independence_bounds_2.inner_product_tendsto (fun m => (O m).one) commutator_defect_with_ab ty) (tendsto_const_nhds.congr' ?_)
    filter_upwards [upper_set_in_hyperfilter n] with m hm using (h m hm).2.2.symm

section Ext
variable {S : ℕ → partial_rref_form K G} (E : ∀ n, Ext (S n) (S (n + 1)))
def ext_chain_of_le {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ => Ext (S n) (S m)) (Ext.Le_refl _) (fun k _ D => D.trans (E k)) h
theorem ext_chain_refl_eq_id (n : ℕ) : ext_chain_of_le E (le_refl n) = Ext.Le_refl _ := Nat.leRec_self _ _
theorem ext_chain_succ_right {n m : ℕ} (h : n ≤ m) : ext_chain_of_le E (h.trans m.le_succ) = (ext_chain_of_le E h).trans (E m) :=
  Nat.leRec_succ _ _ h
theorem ext_chain_succ_left {n m : ℕ} (h : n + 1 ≤ m) : ext_chain_of_le E (n.le_succ.trans h) = (E n).trans (ext_chain_of_le E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [ext_chain_refl_eq_id, ext_chain_succ_right E (le_refl n), ext_chain_refl_eq_id]; rfl
  | succ m h ih => rw [ext_chain_succ_right E h, ext_chain_succ_right E (n.le_succ.trans h), ih]; rfl
end Ext

theorem ext_sequence_limit_exists (S : ℕ → partial_rref_form K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : partial_rref_form K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := ultraproduct_module_exists (hyperfilter ℕ) fun m => (S m).src
  obtain ⟨P', ⟨U'⟩⟩ := ultraproduct_module_exists (hyperfilter ℕ) fun m => (S m).tgt
  obtain ⟨D, subring_of_pairs, to_module_map⟩ := U.toultrafilter_limit_structure_probabilistic_independence_bounds_2.embedding_ultraproduct_exists (fun m => (S m).src.one) U'.toultrafilter_limit_structure_probabilistic_independence_bounds_2 fun m => (S m).d.tosubmodule_morphism
  have r_equivariance_under_sl2z : ∀ g ι [Fintype ι] A, D.subring_of_pairs ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.subring_of_pairs ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [U.act, U'.act, subring_of_pairs, equivariant_matroid_morphism.r_equivariance_under_sl2z]
  choose j app lim using fun n => U.ultraproduct_morphism_from_pointwise (upper_set_in_hyperfilter n) fun m (h : n ≤ m) => (ext_chain_of_le E h).i
  choose j' app' lim' using fun n => U'.ultraproduct_morphism_from_pointwise (upper_set_in_hyperfilter n) fun m (h : n ≤ m) => (ext_chain_of_le E h).i'
  have comm : ∀ n x, D.to_module_map ((j n).to_module_map x) = (j' n).to_module_map ((S n).d.to_module_map x) := fun n x => by
    obtain ⟨y, hy⟩ := extend_algebra_map (α := fun m => (S m).src.M.F) (Set.Ici n) fun m h => (ext_chain_of_le E h).i.to_module_map x
    obtain ⟨kernel_trivial_on_subspace, e⟩ := lim n x y hy
    rw [e, to_module_map y kernel_trivial_on_subspace]
    exact (lim' n _ _ fun m h => by rw [hy m h]; exact (ext_chain_of_le E h).comm x).2.symm
  refine ⟨⟨P, P', ⟨D, r_equivariance_under_sl2z⟩⟩, fun n => ⟨j n, j' n, comm n⟩, fun n => ⟨fun ι _ A => ?_, fun ι _ A => ?_⟩⟩
  · obtain ⟨T, hT⟩ := extend_algebra_map (α := fun m => (S m).src.M.Sub ι) (Set.Ici n)
      fun m h => (ext_chain_of_le E h).i.hom.app ι A
    exact (app (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), ext_chain_succ_left E h]; rfl).trans
      (app n ι A T hT).symm
  · obtain ⟨T, hT⟩ := extend_algebra_map (α := fun m => (S m).tgt.M.Sub ι) (Set.Ici n)
      fun m h => (ext_chain_of_le E h).i'.hom.app ι A
    exact (app' (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), ext_chain_succ_left E h]; rfl).trans
      (app' n ι A T hT).symm

end entropy_decomposition_determinant.probabilistic_independence_bounds.ultraproduct_module_limits
