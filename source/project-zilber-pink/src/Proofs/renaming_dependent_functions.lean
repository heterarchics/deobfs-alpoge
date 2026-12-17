module

public import Proofs.independent_family_props

import Proofs.agreement_on_index_sets
import Proofs.entropy_dependence_restriction

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

variable {Γ Δ Θ : Type}

theorem conj {Z Z' : saturation_set → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant))
    (h' : DependsOn Z' (I : Set pair_index_type_entropy_decomposition_determinant))
    (hl : vector_disagreement_negligible Z Z') : ∃ g : equiv_relabeling_as_monodromy_matrix, Renaming g.1 I ∧ loc_action g Z = Z' := by
  classical
  obtain ⟨g, hg, h_u_mem_2⟩ :=
    equiv_basis_exists I Z Z' (depends_on_iff_ker_partition.1 h) (depends_on_iff_ker_partition.1 h') fun c => by
    have h := (independent_family_measure.probability_depends_on_restriction h (· = c)).symm.trans
      ((hl c).trans (independent_family_measure.probability_depends_on_restriction h' (· = c)))
    rw [holomorphic_function.probability_x, holomorphic_function.probability_x, div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
      Nat.cast_inj] at h
    exact h
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω => (h_u_mem_2 _).symm.trans (congrArg Z' (g.apply_symm_apply ω))⟩

theorem conj' {Z Z' : saturation_set → Γ} (h : Loc Z) (h' : Loc Z') (hl : vector_disagreement_negligible Z Z') :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g Z = Z' :=
  (independent_family_measure.two_loc_share_finite_set h h').elim fun _ ⟨hI, hI'⟩ =>
    (conj hI hI' hl).imp fun _ => And.right

namespace independent_family_measure

theorem exists_equiv_pair {Z Y : saturation_set → Γ} {Z' Y' : saturation_set → Δ} (h : Loc (pair_height_add Z Z')) (h' : Loc (pair_height_add Y Y'))
    (hl : vector_disagreement_negligible (pair_height_add Z Z') (pair_height_add Y Y')) : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g Z = Y ∧ loc_action g Z' = Y' :=
  (conj' h h' hl).imp fun _ hg => ⟨funext fun ω => congrArg Prod.fst (congrFun hg ω),
    funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩

open Classical in
theorem perm_disagreement_measure {X : Type} [Fintype X] (f f' : X → Γ) : ∃ (e : Equiv.Perm X) (A : Set Γ),
    holomorphic_function.probability_x (fun x => f x ≠ f' (e x)) = holomorphic_function.probability_x (fun x => f x ∈ A) - holomorphic_function.probability_x fun x => f' x ∈ A := by
  classical
  obtain ⟨e, -, he⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm X))
    (fun e => (Finset.univ.filter fun x => f x ≠ f' (e x)).card) Finset.univ_nonempty
  have key : ∀ x y, f x ≠ f' (e x) → f y ≠ f' (e y) → f' (e x) ≠ f y := by
    intro x y hx hy hxy
    refine (he _ (Finset.mem_univ (e * Equiv.swap x y))).not_gt ((Finset.card_le_card
      (t := (Finset.univ.filter fun x => f x ≠ f' (e x)).erase y) fun z hz => ?_).trans_lt
      (Finset.card_erase_lt_of_mem (by simpa using hy)))
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [Equiv.Perm.mul_apply] at hz
    rcases eq_or_ne z y with rfl | hzy
    · simp [hxy] at hz
    by_cases hzx : z = x
    · exact ⟨hzy, hzx ▸ hx⟩
    · exact ⟨hzy, by rwa [Equiv.swap_apply_of_ne_of_ne hzx hzy] at hz⟩
  refine ⟨e, f '' {x | f x ≠ f' (e x)}, ?_⟩
  rw [← card_invariant_under_equiv_independent_family_measure e (fun x => f' x ∈ f '' _)]
  simp only [holomorphic_function.probability_x, ← sub_div, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : f x = f' (e x)
  · simp [hx]
  · have hA : f' (e x) ∉ f '' {x | f x ≠ f' (e x)} := fun ⟨y, hy, hyx⟩ => key x y hx hy hyx.symm
    simp [hx, hA]
    exact ⟨x, hx, rfl⟩

end independent_family_measure

theorem approximate_renaming_dependent {Z Z' : saturation_set → Γ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant))
    (h' : DependsOn Z' (I : Set pair_index_type_entropy_decomposition_determinant)) {ε : ℝ}
    (hl : ∀ A : Set Γ, probability_x (fun ω => Z ω ∈ A) - probability_x (fun ω => Z' ω ∈ A) ≤ ε) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, Renaming g.1 I ∧ probability_x (fun ω => loc_action g Z ω ≠ Z' ω) ≤ ε := by
  obtain ⟨e, A, he⟩ := independent_family_measure.perm_disagreement_measure
    (fun b : independent_family_measure.dependent_fin_family_type I => Z (extend_2 I b)) (fun b => Z' (extend_2 I b))
  obtain ⟨g, hg, independent_on_Z⟩ := frame_sum_equiv_move I e
  refine ⟨⟨g, I, hg⟩, hg, ?_⟩
  have h_mem_t_2 : ∀ ω, coordinate_projection_probabilistic_independence_bounds I (g.symm ω) = e.symm (coordinate_projection_probabilistic_independence_bounds I ω) := fun ω => e.eq_symm_apply.2 <|
    funext fun n => (independent_on_Z _ n).symm.trans (congrFun (g.apply_symm_apply ω) ↑n)
  have hpr : (probability_x fun ω => loc_action ⟨g, I, hg⟩ Z ω ≠ Z' ω) =
      probability_x fun ω => Z (extend_2 I (e.symm (coordinate_projection_probabilistic_independence_bounds I ω))) ≠ Z' (extend_2 I (coordinate_projection_probabilistic_independence_bounds I ω)) :=
    independent_family_measure.probability_congr fun ω => by
      rw [← h_mem_t_2, independent_family_measure.depends_on_preserved_under h, independent_family_measure.depends_on_preserved_under h']
      exact Iff.rfl
  have hA := hl A
  rw [independent_family_measure.probability_depends_on_restriction h (· ∈ A), independent_family_measure.probability_depends_on_restriction h' (· ∈ A), ← he,
    ← independent_family_measure.card_invariant_under_equiv_independent_family_measure e.symm] at hA
  simp only [Equiv.apply_symm_apply] at hA
  rwa [hpr, independent_family_measure.probability_of_preimage (indep_finset_family I)
    (fun b => Z (extend_2 I (e.symm b)) ≠ Z' (extend_2 I b))]

theorem exists_adjusted_element [Fintype Γ] {E : saturation_set → Γ} {Z : saturation_set → Δ} (hE : proper_analytic_action_data E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g E = (fun ω => e (Z ω) (E ω)) ∧ loc_action g Z = Z :=
  let ⟨h_k_exists_3, h_surj_5⟩ := Indep.apply_equiv_x hE h e
  independent_family_measure.exists_equiv_pair (Loc.pair_height_add h.1 h.2.1) (Loc.pair_height_add h_surj_5.1 h_surj_5.2.1)
    (independent_family_measure.measurable_pair_preservation h h_surj_5 (independent_family_measure.independent_implies hE h_k_exists_3) fun _ => rfl)

theorem Renaming.renaming_fixes_independent_probabilistic_independence_bounds {g : equiv_relabeling_as_monodromy_matrix} {I J : Finset pair_index_type_entropy_decomposition_determinant} (h : Renaming g.1 I) (hd : Disjoint I J)
    {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : DependsOn Z (J : Set pair_index_type_entropy_decomposition_determinant)) : loc_action g Z = Z :=
  funext fun ω => one_point_weighted_sum_probabilistic_independence_bounds fun n hn =>
    congrFun (show _ = _ from h.action_preserves_membership.1 ω) ⟨n, Finset.disjoint_right.1 hd hn⟩

namespace independent_family_measure

theorem perm_symm_apply_eq (τ : ℕ → Equiv.Perm ℕ) (ω : saturation_set) (n : pair_index_type_entropy_decomposition_determinant) :
    (perm_of_family_perms τ).symm ω n = ω (apply_perm_at_index τ n) := rfl

theorem perm_self_inverse_independent_family_measure_3 {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, apply_perm_at_index τ (apply_perm_at_index τ n) = n) :
    (perm_of_family_perms τ).symm = perm_of_family_perms τ := by
  refine Equiv.ext fun ω => funext fun n => ?_
  rw [perm_symm_apply_eq]
  exact congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m)))
    ((Equiv.symm_apply_eq _).2 (congrArg Prod.snd (inv ((n.1, n.2) : pair_index_type_entropy_decomposition_determinant))).symm).symm

theorem perm_renaming_from_involution {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, apply_perm_at_index τ (apply_perm_at_index τ n) = n)
    {S : Finset pair_index_type_entropy_decomposition_determinant} (fix : ∀ n ∉ S, apply_perm_at_index τ n = n) : Renaming (perm_of_family_perms τ) S := by
  rw [← perm_self_inverse_independent_family_measure_3 inv]
  refine ⟨fun ω => ?_, fun ω ω' h => ?_⟩
  · unfold entropy_decomposition_determinant.identity_lift_in_equivalence_class
    rw [Setoid.ker_def]
    funext n
    rw [perm_symm_apply_eq]
    exact eq_of_heq (congr_arg_heq ω (fix n n.2))
  · unfold entropy_decomposition_determinant.submodule_family_from_aux at h ⊢
    rw [Setoid.ker_def] at h ⊢
    funext n
    have hmem : apply_perm_at_index τ n ∈ S := by_contra fun hm => hm ((inv n).symm.trans (fix _ hm) ▸ n.2)
    rw [perm_symm_apply_eq, perm_symm_apply_eq]
    exact congrFun h ⟨_, hmem⟩

end independent_family_measure

private theorem inverse_error_bounded (I : Finset pair_index_type_entropy_decomposition_determinant) : ∃ N, 0 < N ∧ ∀ n ∈ I, n.2 < N :=
  ⟨I.sup (fun n : pair_index_type_entropy_decomposition_determinant => n.2) + 1, Nat.succ_pos _,
    fun _ hn => Nat.lt_succ_of_le (Finset.le_sup (f := fun n : pair_index_type_entropy_decomposition_determinant => n.2) hn)⟩

private noncomputable def shift_index_pair_probabilistic_independence_bounds (I : Finset pair_index_type_entropy_decomposition_determinant) (d k m : ℕ) : ℕ :=
  open Classical in if (k, m) ∈ I then m + d else if d ≤ m ∧ (k, m - d) ∈ I then m - d else m

private theorem exists_renaming_shift (I : Finset pair_index_type_entropy_decomposition_determinant) {d : ℕ} (hI : ∀ n ∈ I, n.2 < d) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, related_by_perm_on_finset g I (I.image (fun n : pair_index_type_entropy_decomposition_determinant => (n.1, n.2 + d))) := by
  have inv : ∀ k, Function.Involutive (shift_index_pair_probabilistic_independence_bounds I d k) := fun k m => by
    by_cases h1 : (k, m) ∈ I
    · have h2 : (k, m + d) ∉ I := fun h => absurd (hI _ h) (Nat.not_lt.2 (Nat.le_add_left d m))
      simp [shift_index_pair_probabilistic_independence_bounds, h1, h2]
    · by_cases h2 : d ≤ m ∧ (k, m - d) ∈ I <;> simp [shift_index_pair_probabilistic_independence_bounds, h1, h2]
  let τ : ℕ → Equiv.Perm ℕ := fun k => (inv k).toPerm _
  have hτ : ∀ n : pair_index_type_entropy_decomposition_determinant, apply_perm_at_index τ (apply_perm_at_index τ n) = n := fun n => Prod.ext rfl (inv n.1 n.2)
  have hoff : ∀ n, n ∉ I → n ∉ I.image (fun n : pair_index_type_entropy_decomposition_determinant => (n.1, n.2 + d)) → apply_perm_at_index τ n = n :=
    fun n h1 h2 => Prod.ext rfl <| show shift_index_pair_probabilistic_independence_bounds I d n.1 n.2 = n.2 by
    have h3 : ¬ (d ≤ n.2 ∧ (n.1, n.2 - d) ∈ I) := fun ⟨hle, hmem⟩ =>
      h2 (Finset.mem_image.2 ⟨_, hmem, Prod.ext rfl (Nat.sub_add_cancel hle)⟩)
    simp only [shift_index_pair_probabilistic_independence_bounds, show ((n.1, n.2) : pair_index_type_entropy_decomposition_determinant) ∉ I from h1, h3, ite_false]
  refine ⟨⟨perm_of_family_perms τ, ⟨_, independent_family_measure.perm_renaming_from_involution hτ fun n hn =>
    (Finset.notMem_union.1 hn).elim (hoff n)⟩⟩, τ, rfl, hτ,
    Finset.image_congr fun n hn => Prod.ext rfl ?_, hoff⟩
  show shift_index_pair_probabilistic_independence_bounds I d n.1 n.2 = n.2 + d
  simp only [shift_index_pair_probabilistic_independence_bounds, show ((n.1, n.2) : pair_index_type_entropy_decomposition_determinant) ∈ I from hn, ite_true]

theorem related_by_perm_on_finset.renaming {g : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (h : related_by_perm_on_finset g I I') :
    Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, hτ, -, hoff⟩ := h
  refine ⟨hg ▸ independent_family_measure.perm_renaming_from_involution hτ fun n hn =>
    (Finset.notMem_union.1 hn).elim (hoff n), Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, hg, OneMemClass.coe_one, mul_eq_one_iff_eq_inv, Equiv.Perm.inv_def,
    independent_family_measure.perm_self_inverse_independent_family_measure_3 hτ]

theorem exists_disjoint_extension (I J : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (g : equiv_relabeling_as_monodromy_matrix) (I' : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I' (I ∪ J) ∧ related_by_perm_on_finset g I I' := by
  obtain ⟨N, -, hlt⟩ := inverse_error_bounded (I ∪ J)
  obtain ⟨g, hg⟩ := exists_renaming_shift I (d := N) fun n hn => hlt n (Finset.mem_union_left _ hn)
  refine ⟨g, _, Finset.disjoint_left.2 fun n hn hn' => ?_, hg⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  exact Nat.not_lt.2 (Nat.le_add_left N m.2) (hlt _ hn')

theorem related_by_perm_on_finset.depends_on_transfer_disjoint {g : equiv_relabeling_as_monodromy_matrix} {I I' J : Finset pair_index_type_entropy_decomposition_determinant} (h : related_by_perm_on_finset g I I') (left_kernel_of_one_minus_eps : Disjoint J (I ∪ I'))
    {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : DependsOn Z ((J ∪ I : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant)) :
    DependsOn (loc_action g Z) ((J ∪ I' : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
  obtain ⟨τ, hg, -, h_zero_locus_prop, hoff⟩ := h
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hg]
  refine one_point_weighted_sum_probabilistic_independence_bounds fun n hn => ?_
  rw [independent_family_measure.perm_symm_apply_eq, independent_family_measure.perm_symm_apply_eq]
  refine hω _ ?_
  rcases Finset.mem_union.1 hn with hn | hn
  · rw [(Finset.notMem_union.1 (Finset.disjoint_left.1 left_kernel_of_one_minus_eps hn)).elim (hoff n)]
    exact Finset.mem_union_left _ hn
  · exact Finset.mem_union_right _ (h_zero_locus_prop ▸ Finset.mem_image_of_mem _ hn)

private theorem depends_on_transfer_probabilistic_independence_bounds {g : equiv_relabeling_as_monodromy_matrix} {I I' : Finset pair_index_type_entropy_decomposition_determinant} (h : related_by_perm_on_finset g I I')
    {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : DependsOn Z ↑I) : DependsOn (loc_action g Z) ↑I' := by
  simpa using related_by_perm_on_finset.depends_on_transfer_disjoint h (J := ∅) (by simp) (by simpa using one_point_weighted_sum_probabilistic_independence_bounds)

theorem independent_family_measure.local_implies_disjoint_dependent {Z : saturation_set → Γ} (h : Loc Z) (J : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (g : equiv_relabeling_as_monodromy_matrix) (I' : Finset pair_index_type_entropy_decomposition_determinant), Disjoint J I' ∧ DependsOn (loc_action g Z) (I' : Set pair_index_type_entropy_decomposition_determinant) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := exists_disjoint_extension I J
  exact ⟨g, I', (Disjoint.mono_right Finset.subset_union_right hd).symm,
    depends_on_transfer_probabilistic_independence_bounds hg hI⟩

theorem mutually_independent.exists_disjoint_pair {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, saturation_set → Γ α}
    (h : mutually_independent Z) : ∃ (g : equiv_relabeling_as_monodromy_matrix) (I : σ → Finset pair_index_type_entropy_decomposition_determinant), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (loc_action g (Z α)) (I α : Set pair_index_type_entropy_decomposition_determinant) := by
  classical
  choose K hK using h.1
  obtain ⟨N, hN, hlt⟩ := inverse_error_bounded (Finset.univ.biUnion K)
  let idx := Fintype.equivFin σ
  let I : σ → Finset pair_index_type_entropy_decomposition_determinant := fun α =>
    (Finset.univ.biUnion K).image fun n : pair_index_type_entropy_decomposition_determinant => (n.1, n.2 + ((idx α : ℕ) + 1) * N)
  choose g' hg' using fun α => exists_renaming_shift (Finset.univ.biUnion K)
    (d := ((idx α : ℕ) + 1) * N) fun n hn =>
      (hlt n hn).trans_le (Nat.le_mul_of_pos_left N (by omega))
  have not_indep_x : ∀ α, DependsOn (loc_action (g' α) (Z α)) ↑(I α) := fun α => depends_on_transfer_probabilistic_independence_bounds (hg' α)
    ((hK α).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem K (Finset.mem_univ α))))
  have hdisj : Pairwise fun α β => Disjoint (I α) (I β) := fun α β kernel_nonzero =>
    Finset.disjoint_left.2 fun x hα hβ => kernel_nonzero (idx.injective (Fin.ext (by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hα
      obtain ⟨m, hm, he⟩ := Finset.mem_image.1 hβ
      have h2 := congrArg (· / N) (congrArg Prod.snd he)
      simp only [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (hlt n hn),
        Nat.div_eq_of_lt (hlt m hm)] at h2
      omega)))
  have hindep := independent_family_measure.mutually_indep_of_disjoint_supports not_indep_x hdisj
  have h_c_prime_2 : vector_disagreement_negligible (fun ω α => Z α ω) (fun ω α => loc_action (g' α) (Z α) ω) := fun c => by
    simp only [funext_iff, h.2 c, hindep.2 c,
      fun α => independent_family_measure.loc_implies_measurable_transform (h.1 α) (g' α) (c α)]
  obtain ⟨g, hg⟩ := conj' (Loc.iInf_mem_x h.1) (Loc.iInf_mem_x hindep.1) h_c_prime_2
  exact ⟨g, I, hdisj, fun α =>
    (funext fun ω => congrFun (congrFun hg ω) α : loc_action g (Z α) = loc_action (g' α) (Z α)) ▸ not_indep_x α⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
