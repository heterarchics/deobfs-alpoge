module

public import Proofs.renaming_agreement_sets

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.divisor_weight_renamings
set_option warn.classDefReducibility false

section Sum
variable {A A' : Type} (s : Finset A) (y : A → path_x pair_index_type_entropy_decomposition_determinant)

theorem finsum_apply_eq {ξ : ℝ} (hξ : 0 < ξ) : (path_x.eval_finset_sum_valuation_height_bounds_5 s y).loc_scale ξ = path_x.eval_finset_sum_valuation_height_bounds_5 s fun a => (y a).loc_scale ξ := by
  funext t
  simp only [path_x.loc_scale, path_x.eval_finset_sum_valuation_height_bounds_5, div_le_iff₀ hξ, zero_mul]

theorem finsum_move_eq (g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) : (path_x.eval_finset_sum_valuation_height_bounds_5 s y).move g = path_x.eval_finset_sum_valuation_height_bounds_5 s fun a => (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [path_x.sup_inf_empty_eq_zero, path_x.sup_inf_empty_eq_zero, path_x.move_zero_eq_zero]
  | insert a s _ ih => rw [path_x.sup_inf_insert_eq_add, path_x.sup_inf_insert_eq_add, path_x.move_add, ih]

theorem sup_inf_congr {s : Finset A} {y y' : A → path_x pair_index_type_entropy_decomposition_determinant} (h : ∀ a ∈ s, y a = y' a) :
    path_x.eval_finset_sum_valuation_height_bounds_5 s y = path_x.eval_finset_sum_valuation_height_bounds_5 s y' := by
  funext t
  rw [path_x.eval_finset_sum_valuation_height_bounds_5, path_x.eval_finset_sum_valuation_height_bounds_5, sup_congr rfl fun a ha => congrFun (h a ha) t,
    inf_congr rfl fun a ha => congrFun (h a ha) t]

theorem finsum_union [DecidableEq A] (s' : Finset A) :
    path_x.eval_finset_sum_valuation_height_bounds_5 (s ∪ s') y = (path_x.eval_finset_sum_valuation_height_bounds_5 s y).add (path_x.eval_finset_sum_valuation_height_bounds_5 s' y) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp only [path_x.eval_finset_sum_valuation_height_bounds_5, path_x.add, ht, ite_true, ite_false, sup_union, inf_union]

theorem finsum_image [DecidableEq A'] (e : A → A') (y : A' → path_x pair_index_type_entropy_decomposition_determinant) :
    path_x.eval_finset_sum_valuation_height_bounds_5 (s.image e) y = path_x.eval_finset_sum_valuation_height_bounds_5 s fun a => y (e a) := by
  funext t
  simp only [path_x.eval_finset_sum_valuation_height_bounds_5, sup_image, inf_image, Function.comp_def]

theorem finsum_sigma {T : A → Type} (t : ∀ a, Finset (T a)) (y : Sigma T → path_x pair_index_type_entropy_decomposition_determinant) :
    path_x.eval_finset_sum_valuation_height_bounds_5 (s.sigma t) y = path_x.eval_finset_sum_valuation_height_bounds_5 s fun a => path_x.eval_finset_sum_valuation_height_bounds_5 (t a) fun b => y ⟨a, b⟩ := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [path_x.eval_finset_sum_valuation_height_bounds_5, hr, ite_true, ite_false, sup_sigma, inf_sigma]

theorem finsum_prod (t : Finset A') (y : A × A' → path_x pair_index_type_entropy_decomposition_determinant) :
    path_x.eval_finset_sum_valuation_height_bounds_5 (s ×ˢ t) y = path_x.eval_finset_sum_valuation_height_bounds_5 s fun a => path_x.eval_finset_sum_valuation_height_bounds_5 t fun b => y (a, b) := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [path_x.eval_finset_sum_valuation_height_bounds_5, hr, ite_true, ite_false, sup_product_left, inf_product_left]

variable {s y} {B : A → Finset pair_index_type_entropy_decomposition_determinant}

private theorem finsum_induction_disjoint [DecidableEq A] (h : ∀ a ∈ s, (y a).is_valid_path (B a)) (hd : (s : Set A).PairwiseDisjoint B)
    {p : Finset A → Prop} (empty : p ∅) (step : ∀ a s I I', a ∉ s → (y a).is_valid_path I → (path_x.eval_finset_sum_valuation_height_bounds_5 s y).is_valid_path I' →
      Disjoint I I' → p s → p (insert a s)) : p s := by
  induction s using Finset.induction_on with
  | empty => exact empty
  | insert a s ha ih =>
    have h' := fun b hb => h b (mem_insert_of_mem hb)
    have hd' : (s : Set A).PairwiseDisjoint B := hd.subset (by simp)
    exact step a s _ _ ha (h a (mem_insert_self _ _)) (path_x.sup_inf_support_union s y B h' hd')
      ((disjoint_biUnion_right _ _ _).2 fun b hb => hd (by simp) (by simp [hb]) fun e => ha (e ▸ hb)) (ih h' hd')

theorem finsum_norm_sq_disjoint (h : ∀ a ∈ s, (y a).is_valid_path (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    (path_x.eval_finset_sum_valuation_height_bounds_5 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2 := by
  classical
  refine finsum_induction_disjoint h hd (p := fun s => (path_x.eval_finset_sum_valuation_height_bounds_5 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2) ?_ ?_
  · rw [path_x.sup_inf_empty_eq_zero, (path_x.exact_normal_structure.val_norm_eq_zero_iff ⟨∅, path_x.is_mono⟩).2 rfl]
    simp
  · intro a s I I' ha on h_valid_index hd ih
    rw [path_x.sup_inf_insert_eq_add, path_x.norm_add_disjoint_pythagorean on h_valid_index hd, ih, sum_insert ha]

theorem finsum_linear_map_disjoint (W : weighted_finset_structure) (h : ∀ a ∈ s, (y a).is_valid_path (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    W.frame_sum (path_x.eval_finset_sum_valuation_height_bounds_5 s y) = path_x.eval_finset_sum_valuation_height_bounds_5 s fun a => W.frame_sum (y a) := by
  classical
  refine finsum_induction_disjoint h hd (p := fun s => W.frame_sum (path_x.eval_finset_sum_valuation_height_bounds_5 s y) = path_x.eval_finset_sum_valuation_height_bounds_5 s fun a => W.frame_sum (y a)) ?_ ?_
  · rw [path_x.sup_inf_empty_eq_zero, path_x.sup_inf_empty_eq_zero, W.weighted_identity_is_identity]
  · intro a s I I' _ on h_valid_index hd ih
    rw [path_x.sup_inf_insert_eq_add, path_x.sup_inf_insert_eq_add, W.weighted_additive_on_disjoint_supports on h_valid_index hd, ih]
end Sum

variable {m : ℕ}

structure decomposition_data_divisor_weight_renamings (I : Fin m → Finset pair_index_type_entropy_decomposition_determinant) (A : Type) where
  s : Finset A
  j : A → Fin m
  w : A → ℝ
  φ : A → path_x pair_index_type_entropy_decomposition_determinant → path_x pair_index_type_entropy_decomposition_determinant
  B : A → Finset pair_index_type_entropy_decomposition_determinant
  pos : ∀ a ∈ s, 0 < w a
  copy : ∀ a ∈ s, is_renaming_on (φ a) (I (j a)) (B a)
  disjoint_spans_preserved : (s : Set A).PairwiseDisjoint B

namespace decomposition_data_divisor_weight_renamings
variable {I : Fin m → Finset pair_index_type_entropy_decomposition_determinant} {A A' : Type} (𝓕 : decomposition_data_divisor_weight_renamings I A) {t : Finset A} {x : Fin m → path_x pair_index_type_entropy_decomposition_determinant}

def frame_sum (t : Finset A) (x : Fin m → path_x pair_index_type_entropy_decomposition_determinant) : path_x pair_index_type_entropy_decomposition_determinant :=
  path_x.eval_finset_sum_valuation_height_bounds_5 t fun a => (𝓕.φ a (x (𝓕.j a))).loc_scale (𝓕.w a)

private theorem frame_term_support (hx : ∀ j, (x j).is_valid_path (I j)) {a : A} (ha : a ∈ 𝓕.s) :
    ((𝓕.φ a (x (𝓕.j a))).loc_scale (𝓕.w a)).is_valid_path (𝓕.B a) := ((𝓕.copy a ha).simple_adapted_is_adapted (hx _)).loc_scale (𝓕.pos a ha)

theorem frame_sum_support (hx : ∀ j, (x j).is_valid_path (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.frame_sum t x).is_valid_path (t.biUnion 𝓕.B) :=
  path_x.sup_inf_support_union t _ _ (fun _ ha => 𝓕.frame_term_support hx (ht ha)) (𝓕.disjoint_spans_preserved.subset ht)

theorem frame_sum_norm_sq_frame_sum_constructions_2 (hx : ∀ j, (x j).is_valid_path (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.frame_sum t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  rw [frame_sum, finsum_norm_sq_disjoint (fun _ ha => 𝓕.frame_term_support hx (ht ha)) (𝓕.disjoint_spans_preserved.subset ht)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [path_x.exact_normal_structure.norm_smul_admissible_path_inner_product_2 ⟨_, (𝓕.copy a (ht ha)).simple_adapted_is_adapted (hx _)⟩ (𝓕.pos a (ht ha)), (𝓕.copy a (ht ha)).norm (hx _),
    mul_pow]

theorem frame_sum_additivity [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → path_x pair_index_type_entropy_decomposition_determinant) :
    𝓕.frame_sum 𝓕.s x = (𝓕.frame_sum t x).add (𝓕.frame_sum (𝓕.s \ t) x) := by
  rw [frame_sum, frame_sum, frame_sum, ← finsum_union, union_sdiff_of_subset ht]

theorem frame_blocks_disjoint [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) :=
  (disjoint_biUnion_left _ _ _).2 fun _ ha => (disjoint_biUnion_right _ _ _).2 fun _ hb =>
    𝓕.disjoint_spans_preserved (ht ha) (mem_sdiff.1 hb).1 fun e => (mem_sdiff.1 hb).2 (e ▸ ha)

theorem renaming_exists_move [DecidableEq A'] (𝓖 : decomposition_data_divisor_weight_renamings I A') (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, is_renaming_perm g ∧ ∀ x : Fin m → path_x pair_index_type_entropy_decomposition_determinant, (∀ j, (x j).is_valid_path (I j)) →
      (𝓕.frame_sum t x).move g = 𝓖.frame_sum (t.image e) x := by
  have mem' : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha => mem (mem_image_of_mem e ha)
  obtain ⟨g, multi_poly_index_map, hg⟩ := exists_global_move_for_pairwise_disjoint (I := fun a => I (𝓕.j a)) (φ' := fun a => 𝓖.φ (e a))
    (B' := fun a => 𝓖.B (e a)) (fun a ha => 𝓕.copy a (ht ha)) (fun a ha => hj a ha ▸ 𝓖.copy _ (mem' a ha))
    (𝓕.disjoint_spans_preserved.subset ht) fun a ha b hb ne => 𝓖.disjoint_spans_preserved (mem' a ha) (mem' b hb) (inj.ne ne)
  refine ⟨g, multi_poly_index_map, fun x hx => ?_⟩
  rw [frame_sum, frame_sum, finsum_move_eq, finsum_image]
  exact sup_inf_congr fun a ha => by rw [path_x.move_commutes_with_scaling, hg a ha _ (hx _), hj a ha, hw a ha]
end decomposition_data_divisor_weight_renamings

private theorem scaled_image_disjoint {I I' : Finset pair_index_type_entropy_decomposition_determinant} {c c' : ℕ} (h : Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) (I'.image (pair_index_type_entropy_decomposition_determinant.pair_shift c')) := by
  simp only [disjoint_left, mem_image]
  rintro _ ⟨n, hn, rfl⟩ ⟨n', hn', e⟩
  obtain ⟨rfl, rfl⟩ := pair_index_type_entropy_decomposition_determinant.pair_shift_injective e
  exact h.elim (fun h => disjoint_left.1 h hn hn') fun h => h rfl

variable (W : weighted_finset_structure) (c : decomposition_data_entropy_decomposition_determinant m) {x : Fin m → path_x pair_index_type_entropy_decomposition_determinant}

theorem product_pairwise_disjoint : ((univ ×ˢ W.s : Finset (Fin m × ℕ)) : Set (Fin m × ℕ)).PairwiseDisjoint
    fun a => (c.I a.1).image (pair_index_type_entropy_decomposition_determinant.pair_shift a.2) := by
  rintro ⟨j, n⟩ - ⟨j', n'⟩ - ne
  exact scaled_image_disjoint (or_iff_not_imp_right.2 fun e => c.disjoint_spans_preserved fun e' => ne (Prod.ext e' (not_not.1 e)))

def delta_family : decomposition_data_divisor_weight_renamings c.I (Fin m × ℕ) where
  s := univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2
  φ a := path_x.indicator_embed a.2
  B a := (c.I a.1).image (pair_index_type_entropy_decomposition_determinant.pair_shift a.2)
  pos _ ha := W.pos _ (mem_product.1 ha).2
  copy _ _ := shift_is_renaming _ _
  disjoint_spans_preserved := product_pairwise_disjoint W c

theorem product_frame_sum_eq (hx : ∀ j, (x j).is_valid_path (c.I j)) :
    W.frame_sum (path_x.list_sum_admissible_path_inner_product (List.ofFn x)) = (delta_family W c).frame_sum (delta_family W c).s x := by
  rw [path_x.list_sum_eq_finset_sum_admissible_path_inner_product, finsum_linear_map_disjoint W (fun j _ => hx j) fun _ _ _ _ ne => c.disjoint_spans_preserved ne]
  exact (finsum_prod univ W.s fun a => ((x a.1).indicator_embed a.2).loc_scale (W.w a.2)).symm

theorem sigma_pairwise_disjoint (s : Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a => (c.I' a.1 a.2.1).image (pair_index_type_entropy_decomposition_determinant.pair_shift a.2.2) := by
  rintro ⟨j, k, n⟩ - ⟨j', k', n'⟩ - ne
  refine scaled_image_disjoint (or_iff_not_imp_right.2 fun e => c.places_coprime (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e' => ne ?_)
  cases e'
  cases not_not.1 e
  rfl

theorem inv_sqrt_q_pos_divisor_weight_renamings_2 (j : Fin m) : 0 < 1 / √(c.q j) := one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def shift_instance : decomposition_data_divisor_weight_renamings c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ => univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).indicator_embed a.2.2
  B a := (c.I' a.1 a.2.1).image (pair_index_type_entropy_decomposition_determinant.pair_shift a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (inv_sqrt_q_pos_divisor_weight_renamings_2 c _)
  copy _ _ := (shift_is_renaming _ _).comp (move_preserves_relation c _ _)
  disjoint_spans_preserved := sigma_pairwise_disjoint c _

theorem sigma_frame_sum_eq (hx : ∀ j, (x j).is_valid_path (c.I j)) : W.frame_sum (c.pow x) = (shift_instance W c).frame_sum (shift_instance W c).s x := by
  have on : ∀ j k, ((x j).move (c.g j k).1).is_valid_path (c.I' j k) := fun j k => (move_preserves_relation c j k).simple_adapted_is_adapted (hx j)
  have disjoint_spans_preserved : ∀ j, ((univ : Finset (Fin (c.q j))) : Set (Fin (c.q j))).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => c.places_coprime (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by cases e; rfl)
  have places_coprime : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fun j => univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (disjoint_biUnion_left _ _ _).2 fun k _ => (disjoint_biUnion_right _ _ _).2 fun k' _ =>
      c.places_coprime (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
  simp only [decomposition_data_entropy_decomposition_determinant.pow, path_x.list_sum_eq_finset_sum_admissible_path_inner_product]
  rw [finsum_linear_map_disjoint W (fun j _ => (path_x.sup_inf_support_union _ _ _ (fun k _ => on j k) (disjoint_spans_preserved j)).loc_scale (inv_sqrt_q_pos_divisor_weight_renamings_2 c j)) places_coprime]
  refine Eq.trans (sup_inf_congr fun j _ => ?_) (finsum_sigma _ _ _).symm
  rw [W.weighted_commutes_with_scaling (inv_sqrt_q_pos_divisor_weight_renamings_2 c j), finsum_linear_map_disjoint W (fun k _ => on j k) (disjoint_spans_preserved j), finsum_apply_eq _ _ (inv_sqrt_q_pos_divisor_weight_renamings_2 c j),
    finsum_prod]
  refine sup_inf_congr fun k _ => ?_
  rw [weighted_finset_structure.frame_sum, finsum_apply_eq _ _ (inv_sqrt_q_pos_divisor_weight_renamings_2 c j)]
  exact sup_inf_congr fun n _ => by rw [path_x.scale_scale_mul, mul_comm]; rfl

end entropy_decomposition_determinant.divisor_weight_renamings
