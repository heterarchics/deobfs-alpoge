module

public import Proofs.zmod_p_pow_embeddings

import Proofs.agreement_on_index_sets

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure (perm_renaming_from_involution independent_implies)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (eval_depends_on_finite_support apply_perm_at_index perm_of_family_perms renaming_finite_support_renaming)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter

open scoped BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

variable {q : ℕ} {Γ Δ : Type}

private theorem eval_eq_iff_pointwise_eq {hq : 2 ≤ q} {l : ℕ} {ω ω' : saturation_set} :
    submodule_finite_support_basis q l ω = submodule_finite_support_basis q l ω' ↔ ω (trace_JAJA q l) = ω' (trace_JAJA q l) := by
  have lt : ∀ ω : saturation_set, (ω (trace_JAJA q l) : ℕ) < q := fun ω =>
    (ω (trace_JAJA q l)).2.trans_eq (Nat.sub_add_cancel hq)
  rw [submodule_finite_support_basis, submodule_finite_support_basis, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt
      (lt ω'), Fin.val_inj]

theorem group_action_composition_probabilistic_independence_bounds (g g' : equiv_relabeling_as_monodromy_matrix) (Z : saturation_set → Γ) : loc_action (g * g') Z = loc_action g (loc_action g' Z) := rfl

theorem injective_character_orthogonality_independence_3 {a b : ℕ} : trace_JAJA q a = trace_JAJA q b ↔ a = b := ⟨congrArg Prod.snd, congrArg _⟩

theorem ne_character_orthogonality_independence_3 (a b : ℕ) : even_embedding a ≠ odd_embedding b := by change 2 * a ≠ 2 * b + 1; omega

theorem mem_iff_exists_lt {ι : ℕ ↪ ℕ} {d : ℕ} {n : pair_index_type_entropy_decomposition_determinant} :
    n ∈ character_set_range q ι d ↔ ∃ l < d, trace_JAJA q (ι l) = n := by
  simp [character_set_range, Finset.mem_image, Finset.mem_range]

theorem notin (d l : ℕ) : trace_JAJA q (odd_embedding l) ∉ character_set_range q even_embedding d := fun h => by
  obtain ⟨m, -, e⟩ := mem_iff_exists_lt.1 h; exact ne_character_orthogonality_independence_3 m l (injective_character_orthogonality_independence_3.1 e)

private theorem even_odd_index_disjoint (d l : ℕ) : trace_JAJA q (even_embedding l) ∉ character_set_range q odd_embedding d := fun h => by
  obtain ⟨m, -, e⟩ := mem_iff_exists_lt.1 h; exact ne_character_orthogonality_independence_3 l m (injective_character_orthogonality_independence_3.1 e).symm

theorem disjoint_of_avoiding {ι : ℕ ↪ ℕ} {I : Finset pair_index_type_entropy_decomposition_determinant} (h : ∀ l, trace_JAJA q (ι l) ∉ I) (d : ℕ) :
    Disjoint I (character_set_range q ι d) :=
  Finset.disjoint_right.2 fun _ hn => by obtain ⟨l, -, rfl⟩ := mem_iff_exists_lt.1 hn; exact h l

theorem even_odd_sets_disjoint (d d' : ℕ) : Disjoint (character_set_range q even_embedding d) (character_set_range q odd_embedding d') :=
  disjoint_of_avoiding (fun l => notin d l) d'

theorem member_depends_on {I : Finset pair_index_type_entropy_decomposition_determinant} {l : ℕ} (h : trace_JAJA q l ∈ I) : DependsOn (submodule_finite_support_basis q l)
    (I : Set pair_index_type_entropy_decomposition_determinant) :=
  fun _ _ e => by simp only [submodule_finite_support_basis, e _ h]

theorem renaming_unique_on_index_set_character_orthogonality_independence_3 (hq : 2 ≤ q) {g g' : equiv_relabeling_as_monodromy_matrix} {I : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I)
    (hg' : Renaming g'.1 I)
    (h : ∀ n ∈ I, ∃ l, trace_JAJA q l = n ∧ loc_action g (submodule_finite_support_basis q l) = loc_action g' (submodule_finite_support_basis q l)) : g = g' := by
  have off : ∀ {k : equiv_relabeling_as_monodromy_matrix}, Renaming k.1 I → ∀ ω, ∀ n ∉ I, k.1.symm ω n = ω n :=
    fun {k} hk ω n hn =>
    congrFun (Renaming.renaming_fixes_independent_probabilistic_independence_bounds hk (Finset.disjoint_singleton_right.2 hn) (Z := fun ω : saturation_set => ω n)
      (fun x y hxy => hxy n (by simp))) ω
  have e : g.1.symm = g'.1.symm := by
    refine Equiv.ext fun ω => funext fun n => ?_
    by_cases hn : n ∈ I
    · obtain ⟨l, rfl, hl⟩ := h n hn
      exact (eval_eq_iff_pointwise_eq (hq := hq)).1 (congrFun hl ω)
    · rw [off hg ω n hn, off hg' ω n hn]
  exact Subtype.ext (by simpa using congrArg Equiv.symm e)

theorem renaming_of_finsupp_sum {ι : ℕ ↪ ℕ} {g : equiv_relabeling_as_monodromy_matrix} {a : ℕ →₀ ZMod q} {f : ℕ → saturation_set → ZMod q}
    (h : ∀ l ∈ a.support, loc_action g (submodule_finite_support_basis q (ι l)) = f l) :
    loc_action g (four_point_cayley_matrix q ι a) = fun ω => a.sum fun l c => c * f l ω :=
  funext fun ω => show (a.sum fun l c => c * submodule_finite_support_basis q (ι l) (g.1.symm ω)) = _ from
    Finsupp.sum_congr fun l hl => by rw [← h l hl]; rfl

theorem pairwise_indep_symm [Fintype Γ] [Fintype Δ] {A : saturation_set → Γ} {B : saturation_set → Δ}
    (h : proper_analytic_action_data (pair_height_add A B)) : proper_analytic_action_data (pair_height_add B A) :=
  independent_family_measure.equiv_preserves_valid_config h (Equiv.prodComm Γ Δ)

theorem independence_add_right [Fintype Γ] [AddCommGroup Γ] {A B : saturation_set → Γ} (h : proper_analytic_action_data (pair_height_add A B)) :
    proper_analytic_action_data (pair_height_add (fun ω => A ω + B ω) B) :=
  independent_family_measure.equiv_preserves_valid_config h
    ⟨fun x => (x.1 + x.2, x.2), fun x => (x.1 - x.2, x.2), fun x => by simp, fun x => by simp⟩

theorem independent_implies [Fintype Γ] {A B : saturation_set → Γ} (hA : proper_analytic_action_data A) (hB : proper_analytic_action_data B) : vector_disagreement_negligible A B :=
  independent_family_measure.independent_implies hA hB

def both (q : ℕ) (s : Finset ℕ) : Finset pair_index_type_entropy_decomposition_determinant :=
  (s.image fun l => trace_JAJA q (even_embedding l)) ∪ s.image fun l => trace_JAJA q (odd_embedding l)

theorem mem_both_iff_character_orthogonality_independence {s : Finset ℕ} {n : pair_index_type_entropy_decomposition_determinant} :
    n ∈ both q s ↔ ∃ l ∈ s, trace_JAJA q (even_embedding l) = n ∨ trace_JAJA q (odd_embedding l) = n := by
  simp only [both, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]

theorem renaming_fixes_outside {g : equiv_relabeling_as_monodromy_matrix} {I : Finset pair_index_type_entropy_decomposition_determinant} (hg : Renaming g.1 I) {l : ℕ}
    (h : trace_JAJA q l ∉ I) :
    loc_action g (submodule_finite_support_basis q l) = submodule_finite_support_basis q l :=
  Renaming.renaming_fixes_independent_probabilistic_independence_bounds hg (Finset.disjoint_singleton_right.2 h)
      (member_depends_on (Finset.mem_singleton_self _))

private theorem indexed_sets_subset_both (d : ℕ) :
    character_set_range q even_embedding d ⊆ both q (Finset.range d) ∧ character_set_range q odd_embedding d ⊆ both q (Finset.range d) := by
  constructor <;> intro _ hn <;> obtain ⟨l, hl, rfl⟩ := mem_iff_exists_lt.1 hn <;>
    exact mem_both_iff_character_orthogonality_independence.2 ⟨l, by simpa using hl, by simp⟩

def splitting_condition_character_orthogonality_independence (q : ℕ) (s : Finset ℕ) (σ : equiv_relabeling_as_monodromy_matrix) : Prop :=
  Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  loc_action σ (submodule_finite_support_basis q (even_embedding l)) = (fun ω => submodule_finite_support_basis q (even_embedding l) ω + submodule_finite_support_basis q (odd_embedding l) ω) ∧
    loc_action σ (submodule_finite_support_basis q (odd_embedding l)) = submodule_finite_support_basis q (odd_embedding l)

theorem iff_splitting_condition {p j d : ℕ} {σ : equiv_relabeling_as_monodromy_matrix} :
    algebra_map_weight_structure p j d σ ↔ splitting_condition_character_orthogonality_independence (p ^ (j + 1)) (Finset.range d) σ := by
  have e : character_set_range (p ^ (j + 1)) even_embedding d ∪ character_set_range (p ^ (j + 1)) odd_embedding d =
      both (p ^ (j + 1)) (Finset.range d) := by
    ext n; simp only [Finset.mem_union, mem_iff_exists_lt, mem_both_iff_character_orthogonality_independence, Finset.mem_range]; grind
  simp only [algebra_map_weight_structure, splitting_condition_character_orthogonality_independence, e, Finset.mem_range]

theorem independence_of_indexed_families_character_orthogonality_independence_3 [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) :
    proper_analytic_action_data (pair_height_add (fun ω (l : s) => submodule_finite_support_basis q (even_embedding l) ω) fun ω (l : s) => submodule_finite_support_basis q (odd_embedding l) ω) := by
  let i : s ⊕ s ↪ ℕ := ⟨Sum.elim (fun l => even_embedding l) fun l => odd_embedding l,
    (even_embedding.injective.comp Subtype.val_injective).sumElim (odd_embedding.injective.comp Subtype.val_injective)
      fun a b => ne_character_orthogonality_independence_3 a b⟩
  exact independent_family_measure.equiv_preserves_valid_config (slice_preserves_validity hq i) (Equiv.sumArrowEquivProdArrow _ _ _)

private def shift_odd_indexed_linear_map (q : ℕ) (s : Finset ℕ) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ℕ →₀ ZMod q :=
  ∑ l ∈ s, (Finsupp.lapply (2 * l)).smulRight (Finsupp.single (2 * l + 1) 1)

private theorem shift_odd_indexed_linear_map_apply {s : Finset ℕ} (x : ℕ →₀ ZMod q) :
    shift_odd_indexed_linear_map q s x = ∑ l ∈ s, x (2 * l) • Finsupp.single (2 * l + 1) (1 : ZMod q) := by
  simp [shift_odd_indexed_linear_map]

private theorem shift_odd_indexed_nilpotent {s : Finset ℕ} (x : ℕ →₀ ZMod q) : shift_odd_indexed_linear_map q s (shift_odd_indexed_linear_map q s x) = 0 := by
  have h : ∀ a b : ℕ, (2 * a + 1 = 2 * b) ↔ False := fun a b => iff_false_intro (by omega)
  simp [shift_odd_indexed_linear_map_apply, h]

private theorem shift_odd_indexed_vanishes_on_odd {s : Finset ℕ} {m : ℕ} (h : ∀ l ∈ s, m ≠ 2 * l) :
    shift_odd_indexed_linear_map q s (Finsupp.single m 1) = 0 := by
  rw [shift_odd_indexed_linear_map_apply]; exact Finset.sum_eq_zero fun l hl => by simp [h l hl]

private theorem shift_odd_indexed_on_even_basis {s : Finset ℕ} {l : ℕ} (hl : l ∈ s) :
    shift_odd_indexed_linear_map q s (Finsupp.single (2 * l) 1) = Finsupp.single (2 * l + 1) 1 := by
  rw [shift_odd_indexed_linear_map_apply,
    Finset.sum_eq_single l (fun b _ hb => by simp [Finsupp.single_apply]; omega) (absurd hl)]
  simp

private def involution_from_shift (q : ℕ) (s : Finset ℕ) : eventually_identity_linear_equiv_subgroup (ZMod q) :=
  ⟨LinearEquiv.ofLinearMap (1 + shift_odd_indexed_linear_map q s) (1 - shift_odd_indexed_linear_map q s)
    (LinearMap.ext fun x => by simp [shift_odd_indexed_nilpotent]) (LinearMap.ext fun x => by simp [shift_odd_indexed_nilpotent]),
    Filter.eventually_atTop.2 ⟨2 * s.sup id + 1, fun n hn => by
      have h : ∀ l ∈ s, n ≠ 2 * l := fun l hl => by
        have := Finset.le_sup (f := id) hl; simp only [id] at this; omega
      simp [shift_odd_indexed_vanishes_on_odd h]⟩⟩

private theorem involution_from_shift_apply {s : Finset ℕ} (x : ℕ →₀ ZMod q) :
    (involution_from_shift q s).1 x = x + shift_odd_indexed_linear_map q s x := rfl

theorem exists_special_permutation [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) : ∃ σ, splitting_condition_character_orthogonality_independence q s σ := by
  let ι := Function.Embedding.refl ℕ
  let g := involution_from_shift q s
  let T := s.image (fun l => 2 * l) ∪ s.image (fun l => 2 * l + 1)
  have hc : ∀ m, submodule_finite_support_basis q m = four_point_cayley_matrix q ι (Finsupp.single m 1) := fun m => (eval_single_probabilistic_independence_bounds ι m).symm
  have hfix : ∀ m ∉ T, g.1 (Finsupp.single m 1) = Finsupp.single m 1 := fun m hm => by
    rw [involution_from_shift_apply, shift_odd_indexed_vanishes_on_odd fun l hl e => hm (by simp [T, e, hl]), add_zero]
  have hsupp : ∀ m ∈ T, (g.1 (Finsupp.single m 1)).support ⊆ T := fun m hm => by
    rcases Finset.mem_union.1 hm with h | h <;> obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
    · rw [involution_from_shift_apply, shift_odd_indexed_on_even_basis hl]
      refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_) <;>
        refine Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 ?_)
      all_goals simp [T, hl]
    · rw [involution_from_shift_apply, shift_odd_indexed_vanishes_on_odd (m := 2 * l + 1) fun l' _ => by omega, add_zero]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hm)
  have hT : T.image (fun m => trace_JAJA q (ι m)) ⊆ both q s := by
    simp only [T, Finset.image_union, Finset.image_image]; exact subset_rfl
  refine ⟨t_pow_r_eq q ι g, Renaming.mono (renaming_finite_support_renaming ι hq hfix) (Finset.union_subset hT
    ((Finset.image_subset_image (Finset.biUnion_subset.2 hsupp)).trans hT)),
    fun l hl => ⟨?_, ?_⟩⟩
  · rw [hc (even_embedding l), renaming_hom_eval ι hq, show even_embedding l = 2 * l from rfl, involution_from_shift_apply,
      shift_odd_indexed_on_even_basis hl, binary_form_additive,
      eval_single_probabilistic_independence_bounds, eval_single_probabilistic_independence_bounds]
    rfl
  · rw [hc (odd_embedding l), renaming_hom_eval ι hq, show odd_embedding l = 2 * l + 1 from rfl, involution_from_shift_apply,
      shift_odd_indexed_vanishes_on_odd (m := 2 * l + 1) fun l' _ => by omega, add_zero, eval_single_probabilistic_independence_bounds]

namespace splitting_condition_character_orthogonality_independence

variable {s t : Finset ℕ} {σ σ' : equiv_relabeling_as_monodromy_matrix}

theorem special_perm_decomposition_sum (h : splitting_condition_character_orthogonality_independence q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    loc_action σ (four_point_cayley_matrix q even_embedding a) = fun ω => four_point_cayley_matrix q even_embedding a ω + four_point_cayley_matrix q odd_embedding a ω := by
  funext ω
  simp only [loc_action, Function.comp, four_point_cayley_matrix, Finsupp.sum, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h.2 l (ha hl)).1 ω)

theorem special_perm_fixes_second_component (h : splitting_condition_character_orthogonality_independence q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    loc_action σ (four_point_cayley_matrix q odd_embedding a) = four_point_cayley_matrix q odd_embedding a := by
  funext ω
  simp only [loc_action, Function.comp, four_point_cayley_matrix, Finsupp.sum]
  exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h.2 l (ha hl)).2 ω)

end splitting_condition_character_orthogonality_independence

theorem perm_composition_evaluation (hq : 2 ≤ q) (ι : ℕ ↪ ℕ) (g : eventually_identity_linear_equiv_subgroup (ZMod q)) (l : ℕ) :
    loc_action (t_pow_r_eq q ι g) (submodule_finite_support_basis q (ι l)) = four_point_cayley_matrix q ι (g.1 (Finsupp.single l 1)) := by
  rw [← eval_single_probabilistic_independence_bounds ι l, renaming_hom_eval ι hq]

theorem splitting_condition_character_orthogonality_independence.special_perm_commutes_with_product (hq : 2 ≤ q) {d : ℕ} {σ : equiv_relabeling_as_monodromy_matrix} (h : splitting_condition_character_orthogonality_independence q (Finset.range d) σ)
    {g : eventually_identity_linear_equiv_subgroup (ZMod q)}
    (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) : σ * (t_pow_r_eq q even_embedding g * t_pow_r_eq q odd_embedding g) = t_pow_r_eq q even_embedding g * t_pow_r_eq q odd_embedding g * σ := by
  have hE := renaming_hom_preserves_renaming even_embedding hq hg
  have hO := renaming_hom_preserves_renaming odd_embedding hq hg
  have h_reindexed_eq_3 : ∀ l, loc_action (t_pow_r_eq q odd_embedding g) (submodule_finite_support_basis q (even_embedding l)) = submodule_finite_support_basis q (even_embedding l) :=
    fun l => renaming_fixes_outside hO (even_odd_index_disjoint d l)
  have h_fixed_2 : ∀ l, loc_action (t_pow_r_eq q even_embedding g) (submodule_finite_support_basis q (odd_embedding l)) = submodule_finite_support_basis q (odd_embedding l) :=
    fun l => renaming_fixes_outside hE (notin d l)
  have h_reindexed_2 : ∀ l < d, loc_action (t_pow_r_eq q even_embedding g) (four_point_cayley_matrix q odd_embedding (g.1 (Finsupp.single l 1))) =
      four_point_cayley_matrix q odd_embedding (g.1 (Finsupp.single l 1)) := fun l hl =>
    Renaming.renaming_fixes_independent_probabilistic_independence_bounds hE (even_odd_sets_disjoint d d) (eval_depends_on_finite_support odd_embedding (hg.2 l hl))
  have sub := indexed_sets_subset_both (q := q) d
  have h_renaming_mul := Renaming.mul (hE.mono sub.1) (hO.mono sub.2)
  refine renaming_unique_on_index_set_character_orthogonality_independence_3 hq (Renaming.mul h.1 h_renaming_mul) (Renaming.mul h_renaming_mul h.1) fun n hn => ?_
  obtain ⟨l, hl, rfl | rfl⟩ := mem_both_iff_character_orthogonality_independence.1 hn <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [group_action_composition_probabilistic_independence_bounds] <;>
    have hl' := Finset.mem_range.1 hl
  · have vadd : ∀ (k : equiv_relabeling_as_monodromy_matrix) (Z Z' : saturation_set → ZMod q),
        loc_action k (fun ω => Z ω + Z' ω) = fun ω => loc_action k Z ω + loc_action k Z' ω :=
      fun _ _ _ => rfl
    rw [h_reindexed_eq_3, perm_composition_evaluation hq, h.special_perm_decomposition_sum (hg.2 l hl'), (h.2 l hl).1, vadd, vadd, h_reindexed_eq_3, perm_composition_evaluation
        hq, perm_composition_evaluation hq,
      h_reindexed_2 l hl']
  · rw [perm_composition_evaluation hq, h_reindexed_2 l hl', h.special_perm_fixes_second_component (hg.2 l hl'), (h.2 l hl).2, perm_composition_evaluation hq,
      h_reindexed_2 l hl']

def swap_parity_below_bound (q d : ℕ) (n : pair_index_type_entropy_decomposition_determinant) : pair_index_type_entropy_decomposition_determinant :=
  if n.1 = q - 2 ∧ n.2 < 2 * d then (n.1, if n.2 % 2 = 0 then n.2 + 1 else n.2 - 1) else n

theorem swap_parity_maps_first_to_second {d l : ℕ} (h : l < d) : swap_parity_below_bound q d (trace_JAJA q (even_embedding l)) = trace_JAJA q (odd_embedding l) := by
  simp only [swap_parity_below_bound, trace_JAJA, show even_embedding l = 2 * l from rfl, show odd_embedding l = 2 * l + 1 from rfl]
  simp [show 2 * l < 2 * d by omega]; rfl

theorem swap_parity_maps_second_to_first {d l : ℕ} (h : l < d) : swap_parity_below_bound q d (trace_JAJA q (odd_embedding l)) = trace_JAJA q (even_embedding l) := by
  simp only [swap_parity_below_bound, trace_JAJA, show even_embedding l = 2 * l from rfl, show odd_embedding l = 2 * l + 1 from rfl]
  simp [show 2 * l + 1 < 2 * d by omega, show (2 * l + 1) % 2 = 1 by omega]; rfl

theorem swap_parity_preserves_first_component (d : ℕ) (n : pair_index_type_entropy_decomposition_determinant) : (swap_parity_below_bound q d n).1 = n.1 := by
  unfold swap_parity_below_bound
  by_cases h : n.1 = q - 2 ∧ n.2 < 2 * d <;> simp [h]

theorem involution_fixes_outside_range {d : ℕ} {n : pair_index_type_entropy_decomposition_determinant} (h : n ∉ both q (Finset.range d)) :
    swap_parity_below_bound q d n = n := by
  obtain ⟨a, b⟩ := n
  refine if_neg fun hab => h (mem_both_iff_character_orthogonality_independence.2 ?_)
  obtain ⟨ha, hb⟩ : a = q - 2 ∧ b < 2 * d := hab
  subst ha
  refine ⟨b / 2, Finset.mem_range.2 (by omega), ?_⟩
  rcases Nat.mod_two_eq_zero_or_one b with e | e
  exacts [.inl (Prod.ext rfl (show 2 * (b / 2) = b by omega)),
    .inr (Prod.ext rfl (show 2 * (b / 2) + 1 = b by omega))]

theorem involution_is_involutive_character_orthogonality_independence (q d : ℕ) : Function.Involutive (swap_parity_below_bound q d) := by
  rintro ⟨a, b⟩
  by_cases h1 : a = q - 2
  · by_cases h2 : b < 2 * d
    · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · have : b + 1 < 2 * d := by omega
        have : (b + 1) % 2 = 1 := by omega
        simp [swap_parity_below_bound, h1, h2, hb, *]; rfl
      · have : b - 1 < 2 * d := by omega
        have : (b - 1) % 2 = 0 := by omega
        have : b - 1 + 1 = b := by omega
        simp [swap_parity_below_bound, h1, h2, hb, *]; rfl
    · simp [swap_parity_below_bound, h2]; rfl
  · simp [swap_parity_below_bound, h1]; rfl

theorem zmod_conjugating_element_exists (hq : 2 ≤ q) (d : ℕ) : ∃ τ : equiv_relabeling_as_monodromy_matrix,
    (∀ g : eventually_identity_linear_equiv_subgroup (ZMod q), eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d → τ * t_pow_r_eq q even_embedding g = t_pow_r_eq q odd_embedding g * τ) ∧ ∀ l < d,
      (submodule_family_from_aux {trace_JAJA q (even_embedding l)}).move τ.1 = submodule_family_from_aux {trace_JAJA q (odd_embedding l)} ∧
        (identity_lift_in_equivalence_class {trace_JAJA q (even_embedding l)}).move τ.1 = identity_lift_in_equivalence_class {trace_JAJA q (odd_embedding l)} := by
  let t : ℕ → Equiv.Perm ℕ := fun k =>
    Function.Involutive.toPerm (fun m => (swap_parity_below_bound q d (k, m)).2) fun m => by
    change (swap_parity_below_bound q d (k, (swap_parity_below_bound q d (k, m)).2)).2 = m
    rw [show ((k, (swap_parity_below_bound q d (k, m)).2) : pair_index_type_entropy_decomposition_determinant) = swap_parity_below_bound q d (k, m) from Prod.ext
        (swap_parity_preserves_first_component (q := q) d (k, m)).symm rfl]
    exact congrArg Prod.snd (involution_is_involutive_character_orthogonality_independence q d ((k, m) : pair_index_type_entropy_decomposition_determinant))
  have ht : apply_perm_at_index t = swap_parity_below_bound q d := funext fun n => Prod.ext (swap_parity_preserves_first_component (q := q) d n).symm rfl
  have inv : ∀ n, apply_perm_at_index t (apply_perm_at_index t n) = n := fun n => by rw [ht]; exact involution_is_involutive_character_orthogonality_independence q d n
  have hτ : Renaming (perm_of_family_perms t) (both q (Finset.range d)) :=
    independent_family_measure.perm_renaming_from_involution inv fun n hn => ht ▸ involution_fixes_outside_range hn
  let τ : equiv_relabeling_as_monodromy_matrix := ⟨perm_of_family_perms t, _, hτ⟩
  have hc : ∀ m, loc_action τ (submodule_finite_support_basis q m) = submodule_finite_support_basis q (swap_parity_below_bound q d (trace_JAJA q m)).2 := fun m => rfl
  have c_i_in_E : ∀ l < d, loc_action τ (submodule_finite_support_basis q (even_embedding l)) = submodule_finite_support_basis q (odd_embedding l) := fun l hl => by
    rw [hc, swap_parity_maps_first_to_second hl]; rfl
  have c_in_o : ∀ l < d, loc_action τ (submodule_finite_support_basis q (odd_embedding l)) = submodule_finite_support_basis q (even_embedding l) := fun l hl => by
    rw [hc, swap_parity_maps_second_to_first hl]; rfl
  refine ⟨τ, fun g hg => ?_, fun l hl => ⟨?_, ?_⟩⟩
  · have hE := renaming_hom_preserves_renaming even_embedding hq hg
    have hO := renaming_hom_preserves_renaming odd_embedding hq hg
    have sub := indexed_sets_subset_both (q := q) d
    refine renaming_unique_on_index_set_character_orthogonality_independence_3 hq (Renaming.mul hτ (hE.mono sub.1)) (Renaming.mul (hO.mono sub.2) hτ)
      fun n hn => ?_
    obtain ⟨l, hl, rfl | rfl⟩ := mem_both_iff_character_orthogonality_independence.1 hn <;> refine ⟨_, rfl, ?_⟩ <;>
      simp only [group_action_composition_probabilistic_independence_bounds] <;>
      have hl' := Finset.mem_range.1 hl
    · rw [c_i_in_E l hl', perm_composition_evaluation hq, perm_composition_evaluation hq,
        renaming_of_finsupp_sum fun m hm => c_i_in_E m (Finset.mem_range.1 (hg.2 l hl' hm))]
      rfl
    · rw [c_in_o l hl', renaming_fixes_outside hE (notin d l), c_in_o l hl',
        renaming_fixes_outside hO (even_odd_index_disjoint d l)]
  · ext a b
    simp only [nonzero_eval_subtype.move_iff_symm, nonzero_eval_subtype.agree_on_set_iff, Finset.mem_singleton, forall_eq]
    have key : ∀ {x y : pair_index_type_entropy_decomposition_determinant}, x = y → (a x = b x ↔ a y = b y) := by rintro x y rfl; rfl
    exact key (show apply_perm_at_index t (trace_JAJA q (even_embedding l)) = trace_JAJA q (odd_embedding l) by rw [ht, swap_parity_maps_first_to_second hl])
  · ext a b
    simp only [nonzero_eval_subtype.move_iff_symm, nonzero_eval_subtype.mask_eq_zero_iff, Finset.mem_singleton]
    have e : ∀ n, apply_perm_at_index t n = trace_JAJA q (even_embedding l) ↔ n = trace_JAJA q (odd_embedding l) := fun n =>
      ⟨fun h' => (inv n).symm.trans (by rw [show apply_perm_at_index t n = _ from h', ht, swap_parity_maps_first_to_second hl]),
        fun h' => by rw [show n = _ from h', ht, swap_parity_maps_second_to_first hl]⟩
    constructor
    · intro H n hn
      have := H (apply_perm_at_index t n) fun h' => hn ((e n).1 h')
      have key : ∀ {x y : pair_index_type_entropy_decomposition_determinant}, x = y → (a x = b x → a y = b y) := by
        rintro x y rfl; exact id
      exact key (inv n) this
    · intro H n hn
      exact H _ fun h' =>
        hn ((inv n).symm.trans (by rw [show apply_perm_at_index t n = _ from h', ht, swap_parity_maps_second_to_first hl]))

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
