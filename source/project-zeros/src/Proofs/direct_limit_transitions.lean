module

public import Proofs.ultraproduct_action

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.ultraproduct_module_limits
open normed_smul_metric_space katet_metric_space
variable {K : Type} [Field K] {G : Type} [Group G]
theorem ici_mem_hyperfilter (n : ℕ) : Set.Ici n ∈ hyperfilter ℕ :=
  mem_hyperfilter_of_finite_compl (by simp [Set.finite_Iio n])

section chain_transfer_class
variable {O : ℕ → equivariant_module K G} (d : ∀ n, equivariant_matroid_morphism (O n).a (O (n + 1)).a)
def ultrafilter_prod {n m : ℕ} (h : n ≤ m) : equivariant_matroid_morphism (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ => equivariant_matroid_morphism (O n).a (O m).a) (equivariant_morphism_structure.norm_self_le _).map_gen_x
    (fun k _ D => D.trans (d k)) h
theorem transition_composite_refl_id (n : ℕ) (x) : (ultrafilter_prod d (le_refl n)).to_module_map x = x := by
  simp [ultrafilter_prod, Nat.leRec_self]
theorem transition_succ_decompose {n m : ℕ} (h : n ≤ m) (x) :
    (ultrafilter_prod d (h.trans m.le_succ)).to_module_map x = (d m).to_module_map ((ultrafilter_prod d h).to_module_map x) := by
  simp only [ultrafilter_prod, Nat.leRec_succ _ _ h]; rfl
theorem coherent_sequence_eval {n : ℕ} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) = (d m).to_module_map (x m)) {m : ℕ}
    (h : n ≤ m) : x m = (ultrafilter_prod d h).to_module_map (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [transition_composite_refl_id]
  | succ m h ih => rw [transition_succ_decompose, hx m h, ih]
theorem transition_succ_source_decompose {n m : ℕ} (h : n + 1 ≤ m) (x) :
    (ultrafilter_prod d (n.le_succ.trans h)).to_module_map x = (ultrafilter_prod d h).to_module_map ((d n).to_module_map x) := by
  induction m, h using Nat.le_induction with
  | base => rw [transition_succ_decompose d le_rfl, transition_composite_refl_id, transition_composite_refl_id]
  | succ m h ih => rw [transition_succ_decompose d (n.le_succ.trans h), transition_succ_decompose d h, ih]

end chain_transfer_class

theorem direct_limit_exists (O : ℕ → equivariant_module K G) (d : ∀ n, equivariant_matroid_morphism (O n).a (O (n + 1)).a) :
    ∃ (Ω : equivariant_module K G) (l : ∀ n, equivariant_matroid_morphism (O n).a Ω.a),
      (∀ n x, (l (n + 1)).to_module_map ((d n).to_module_map x) = (l n).to_module_map x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).to_module_map (x m) ∧ y (m + 1) = (d m).to_module_map (y m) ∧ inner_product_form (x m) (y m) = t) →
        inner_product_form ((l n).to_module_map (x n)) ((l n).to_module_map (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := ultraproduct_action_exists (hyperfilter ℕ) O
  choose l hl using fun n => U.ultraproduct_limit_via_morphism (ici_mem_hyperfilter n) fun m hm => ultrafilter_prod d (Set.mem_Ici.1 hm)
  refine ⟨Ω, l, fun n x => ?_, fun n x y t h => ?_⟩
  · let z : ∀ m, (O m).M.F := fun m => if hm : n ≤ m then (ultrafilter_prod d hm).to_module_map x else 0
    rw [(hl n x z fun m hm => dite_eq_left hm).2, (hl (n + 1) _ z fun m hm => ?_).2]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (transition_succ_source_decompose d hm x)
  · obtain ⟨commutator_defect_with_ab, hx⟩ := hl n (x n) x fun m hm => coherent_sequence_eval d (fun k hk => (h k hk).1) hm
    obtain ⟨ty, hy⟩ := hl n (y n) y fun m hm => coherent_sequence_eval d (fun k hk => (h k hk).2.1) hm
    rw [hx, hy]
    refine tendsto_nhds_unique (U.toultrafilter_limit_structure_probabilistic_independence_bounds_3.tendsto_midpoint (fun m => (O m).one) commutator_defect_with_ab ty)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [ici_mem_hyperfilter n] with m hm using ((h m hm).2.2).symm

section Ext
variable {S : ℕ → partial_rref_form K G} (E : ∀ n, Ext (S n) (S (n + 1)))
def ext_chain_of_le {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ => Ext (S n) (S m)) (Ext.norm_self_le _) (fun k _ D => D.trans (E k)) h
theorem ext_composite_refl_id (n : ℕ) : ext_chain_of_le E (le_refl n) = Ext.norm_self_le _ := by
  simp [ext_chain_of_le, Nat.leRec_self]
theorem ext_composite_succ_target {n m : ℕ} (h : n ≤ m) :
    ext_chain_of_le E (h.trans m.le_succ) = (ext_chain_of_le E h).trans (E m) := by
  simp only [ext_chain_of_le, Nat.leRec_succ _ _ h]
theorem ext_composite_succ_source {n m : ℕ} (h : n + 1 ≤ m) :
    ext_chain_of_le E (n.le_succ.trans h) = (E n).trans (ext_chain_of_le E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [ext_composite_succ_target E le_rfl, ext_composite_refl_id, ext_composite_refl_id]; rfl
  | succ m h ih => rw [ext_composite_succ_target E (n.le_succ.trans h), ext_composite_succ_target E h, ih]; rfl

end Ext

theorem graded_colimit_exists (S : ℕ → partial_rref_form K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : partial_rref_form K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A,
        (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := ultraproduct_action_exists (hyperfilter ℕ) fun n => (S n).src
  obtain ⟨P', ⟨U'⟩⟩ := ultraproduct_action_exists (hyperfilter ℕ) fun n => (S n).tgt
  obtain ⟨D, hgr, h_filter_eq⟩ :=
    U.toultrafilter_limit_structure_probabilistic_independence_bounds_3.exists_morphism_commuting_with_limits (fun n => (S n).src.one) U'.toultrafilter_limit_structure_probabilistic_independence_bounds_3 fun n => (S n).d.tochain_transfer_class
  have r_equivariance_under_sl2z : ∀ g ι [Fintype ι] A,
      D.to_onnf_abbrev ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.to_onnf_abbrev ι A) := by
    intro g ι _ A
    obtain ⟨B, rfl⟩ := U.surj ι A
    rw [U.act, hgr, hgr, U'.act]
    exact congrArg _ (funext fun n => (S n).d.r_equivariance_under_sl2z g ι (B n))
  let T : partial_rref_form K G := ⟨P, P', { D with r_equivariance_under_sl2z }⟩
  choose J left_kernel_of_one_minus_eps using fun n => U.ultraproduct_morphism_transfer (ici_mem_hyperfilter n) fun m hm => (ext_chain_of_le E hm).i
  choose J' hJ' using fun n => U'.ultraproduct_morphism_transfer (ici_mem_hyperfilter n) fun m hm => (ext_chain_of_le E hm).i'
  refine ⟨T, fun n => ⟨J n, J' n, fun x => ?_⟩, fun n => ⟨fun ι _ A => ?_, fun ι _ A => ?_⟩⟩
  · let y : ∀ m, (S m).src.M.F := fun m => if hm : n ≤ m then (ext_chain_of_le E hm).i.to_module_map x else 0
    obtain ⟨ty, hy⟩ := (left_kernel_of_one_minus_eps n).2 x y fun m hm => dite_eq_left hm
    refine (congrArg D.to_module_map hy).trans ((h_filter_eq y ty).trans ((hJ' n).2 _ _ fun m hm => ?_).2.symm)
    exact (congrArg _ (dite_eq_left hm)).trans ((ext_chain_of_le E hm).comm x)
  · rw [(left_kernel_of_one_minus_eps n).1 ι A _ fun m hm => dite_eq_left (c := n ≤ m) (e := fun _ => ⊤) hm,
      (left_kernel_of_one_minus_eps (n + 1)).1 ι _ _ fun m hm => ?_]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (by rw [ext_composite_succ_source]; rfl)
  · rw [(hJ' n).1 ι A _ fun m hm => dite_eq_left (c := n ≤ m) (e := fun _ => ⊤) hm,
      (hJ' (n + 1)).1 ι _ _ fun m hm => ?_]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (by rw [ext_composite_succ_source]; rfl)

end entropy_decomposition_determinant.probabilistic_independence_bounds.ultraproduct_module_limits
