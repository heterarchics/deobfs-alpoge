module
public import Proofs.permutation_agreement_sets

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.divisor_weight_renamings
set_option warn.classDefReducibility false

section Sum
variable {A A' : Type} (s : Finset A) (y : A → path_x pair_index_type_entropy_decomposition_determinant)

theorem bind_commute {ξ : ℝ} (hξ : 0 < ξ) : (path_x.height_sum_le_bounded_arithmetic_instances_3 s y).scaling ξ = path_x.height_sum_le_bounded_arithmetic_instances_3 s fun a => (y a).scaling ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [path_x.bind_empty_eq_zero, path_x.bind_empty_eq_zero, path_x.scale_zero_fixed hξ]
  | @insert a s ha ih => rw [path_x.bind_insert_eq_add, path_x.bind_insert_eq_add, path_x.scale_add_distrib hξ, ih]

theorem finsum_support_move (g : Equiv.Perm (coordinate_function_space pair_index_type_entropy_decomposition_determinant)) : (path_x.height_sum_le_bounded_arithmetic_instances_3 s y).move g = path_x.height_sum_le_bounded_arithmetic_instances_3 s fun a => (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [path_x.bind_empty_eq_zero, path_x.bind_empty_eq_zero, path_x.move_zero_fixed]
  | @insert a s ha ih => rw [path_x.bind_insert_eq_add, path_x.bind_insert_eq_add, path_x.move_add, ih]

theorem bind_congr_x {s : Finset A} {y y' : A → path_x pair_index_type_entropy_decomposition_determinant} (h : ∀ a ∈ s, y a = y' a) :
    path_x.height_sum_le_bounded_arithmetic_instances_3 s y = path_x.height_sum_le_bounded_arithmetic_instances_3 s y' := by
  funext τ
  simp only [path_x.height_sum_le_bounded_arithmetic_instances_3]
  rw [Finset.sup_congr rfl fun a ha => congrFun (h a ha) τ, Finset.inf_congr rfl fun a ha => congrFun (h a ha) τ]

theorem finsum_support_union [DecidableEq A] (s' : Finset A) :
    path_x.height_sum_le_bounded_arithmetic_instances_3 (s ∪ s') y = (path_x.height_sum_le_bounded_arithmetic_instances_3 s y).add (path_x.height_sum_le_bounded_arithmetic_instances_3 s' y) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [path_x.height_sum_le_bounded_arithmetic_instances_3, path_x.add, hτ, Finset.sup_union, Finset.inf_union]

theorem finsum_support_image [DecidableEq A'] (e : A → A') (y : A' → path_x pair_index_type_entropy_decomposition_determinant) :
    path_x.height_sum_le_bounded_arithmetic_instances_3 (s.image e) y = path_x.height_sum_le_bounded_arithmetic_instances_3 s fun a => y (e a) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [path_x.height_sum_le_bounded_arithmetic_instances_3, hτ, Finset.sup_image, Finset.inf_image, Function.comp_def]

theorem finsum_support_sigma {T : A → Type} (t : ∀ a, Finset (T a)) (y : Sigma T → path_x pair_index_type_entropy_decomposition_determinant) :
    path_x.height_sum_le_bounded_arithmetic_instances_3 (s.sigma t) y = path_x.height_sum_le_bounded_arithmetic_instances_3 s fun a => path_x.height_sum_le_bounded_arithmetic_instances_3 (t a) fun b => y ⟨a, b⟩ := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [path_x.height_sum_le_bounded_arithmetic_instances_3, hτ, Finset.sup_sigma, Finset.inf_sigma]

theorem finsum_support_product (t : Finset A') (y : A × A' → path_x pair_index_type_entropy_decomposition_determinant) :
    path_x.height_sum_le_bounded_arithmetic_instances_3 (s ×ˢ t) y = path_x.height_sum_le_bounded_arithmetic_instances_3 s fun a => path_x.height_sum_le_bounded_arithmetic_instances_3 t fun b => y (a, b) := by
  funext τ
  by_cases hτ : τ ≤ 0 <;> simp [path_x.height_sum_le_bounded_arithmetic_instances_3, hτ, Finset.sup_product_left, Finset.inf_product_left]

variable {s y} {B : A → Finset pair_index_type_entropy_decomposition_determinant}

theorem finsum_support_norm_sq_pairwise_disjoint (h : ∀ a ∈ s, (y a).is_valid_path (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    (path_x.height_sum_le_bounded_arithmetic_instances_3 s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2 := path_x.finsum_support_norm_sq_pairwise_disjoint s y B h hd

theorem finsum_support_linear_map (W : weighted_finset_structure) (h : ∀ a ∈ s, (y a).is_valid_path (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    W.cauchy_approximation (path_x.height_sum_le_bounded_arithmetic_instances_3 s y) = path_x.height_sum_le_bounded_arithmetic_instances_3 s fun a => W.cauchy_approximation (y a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [path_x.bind_empty_eq_zero, path_x.bind_empty_eq_zero, W.vec_mat_zero]
  | @insert a s ha ih =>
    have h' : ∀ b ∈ s, (y b).is_valid_path (B b) := fun b hb => h b (mem_insert_of_mem hb)
    have hd' : (s : Set A).PairwiseDisjoint B := hd.subset (by simp)
    have hdis : Disjoint (B a) (s.biUnion B) := (disjoint_biUnion_right _ _ _).2 fun b hb =>
      hd (by simp) (by simp [hb]) fun hab => ha (hab ▸ hb)
    rw [path_x.bind_insert_eq_add, path_x.bind_insert_eq_add, W.cylinder_map_add_of_disjoint (h a (mem_insert_self a s)) (path_x.bind_support_subset s y B h' hd') hdis,
      ih h' hd']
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

def cauchy_approximation (t : Finset A) (x : Fin m → path_x pair_index_type_entropy_decomposition_determinant) : path_x pair_index_type_entropy_decomposition_determinant :=
  path_x.height_sum_le_bounded_arithmetic_instances_3 t fun a => (𝓕.φ a (x (𝓕.j a))).scaling (𝓕.w a)

private theorem frame_scaled_element_in_ball (hx : ∀ j, (x j).is_valid_path (I j)) {a : A} (ha : a ∈ 𝓕.s) :
    ((𝓕.φ a (x (𝓕.j a))).scaling (𝓕.w a)).is_valid_path (𝓕.B a) :=
  ((𝓕.copy a ha).step_eval_is_monotone (hx _)).scaling (𝓕.pos a ha)

theorem cylinder_map_support (hx : ∀ j, (x j).is_valid_path (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.cauchy_approximation t x).is_valid_path (t.biUnion 𝓕.B) :=
  path_x.bind_support_subset t _ 𝓕.B (fun _ ha => 𝓕.frame_scaled_element_in_ball hx (ht ha)) (𝓕.disjoint_spans_preserved.subset (coe_subset.2 ht))

theorem frame_sum_norm_sq_frame_sum_constructions_3 (hx : ∀ j, (x j).is_valid_path (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.cauchy_approximation t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  unfold cauchy_approximation
  rw [finsum_support_norm_sq_pairwise_disjoint (fun _ ha => 𝓕.frame_scaled_element_in_ball hx (ht ha)) (𝓕.disjoint_spans_preserved.subset (coe_subset.2 ht))]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hc := 𝓕.copy a (ht ha)
  rw [path_x.exact_normal_structure.norm_smul_admissible_path_inner_product_3 ⟨_, hc.step_eval_is_monotone (hx _)⟩ (𝓕.pos a (ht ha)), hc.norm (hx _), mul_pow]

theorem frame_sum_split [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → path_x pair_index_type_entropy_decomposition_determinant) :
    𝓕.cauchy_approximation 𝓕.s x = (𝓕.cauchy_approximation t x).add (𝓕.cauchy_approximation (𝓕.s \ t) x) := by
  unfold cauchy_approximation
  rw [← divisor_weight_renamings.finsum_support_union, union_sdiff_of_subset ht]

theorem frame_sum_disjoint_complement [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) := by
  refine (disjoint_biUnion_left _ _ _).2 fun a ha => (disjoint_biUnion_right _ _ _).2 fun b hb => ?_
  have hb' := mem_sdiff.1 hb
  exact 𝓕.disjoint_spans_preserved (ht ha) hb'.1 fun hab => hb'.2 (hab ▸ ha)

theorem frame_sum_equiv_move [DecidableEq A'] (𝓖 : decomposition_data_divisor_weight_renamings I A') (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, is_renaming_perm g ∧ ∀ x : Fin m → path_x pair_index_type_entropy_decomposition_determinant, (∀ j, (x j).is_valid_path (I j)) →
      (𝓕.cauchy_approximation t x).move g = 𝓖.cauchy_approximation (t.image e) x := by
  have he : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha => mem (mem_image_of_mem e ha)
  obtain ⟨g, hg, hφ⟩ := exists_renaming_matching_isos (s := t) (I := fun a => I (𝓕.j a)) (φ := 𝓕.φ)
    (φ' := fun a => 𝓖.φ (e a)) (B := 𝓕.B) (B' := fun a => 𝓖.B (e a))
    (fun a ha => 𝓕.copy a (ht ha))
    (fun a ha => by rw [← hj a ha]; exact 𝓖.copy (e a) (he a ha))
    (𝓕.disjoint_spans_preserved.subset (coe_subset.2 ht))
    (fun a ha b hb hab => 𝓖.disjoint_spans_preserved (he a ha) (he b hb) (inj.ne hab))
  refine ⟨g, hg, fun x hx => ?_⟩
  unfold cauchy_approximation
  rw [finsum_support_move, divisor_weight_renamings.finsum_support_image]
  refine divisor_weight_renamings.bind_congr_x fun a ha => ?_
  rw [path_x.move_commutes_with_scaling, hφ a ha _ (hx _), hj a ha, hw a ha]
end decomposition_data_divisor_weight_renamings

private theorem disjoint_scaled_images {I I' : Finset pair_index_type_entropy_decomposition_determinant} {c c' : ℕ} (h : Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) (I'.image (pair_index_type_entropy_decomposition_determinant.pair_shift c')) := by
  rw [disjoint_left]
  rintro _ hz hz'
  obtain ⟨n, hn, rfl⟩ := mem_image.1 hz
  obtain ⟨n', hn', he⟩ := mem_image.1 hz'
  have coroot_commutes_with_other_e : ((n'.1, Nat.pair c' n'.2) : ℕ × ℕ) = (n.1, Nat.pair c n.2) := he
  obtain ⟨h1, h2⟩ := Prod.mk.inj coroot_commutes_with_other_e
  obtain ⟨rfl, h3⟩ := Nat.pair_eq_pair.1 h2
  obtain rfl : n' = n := @Prod.ext ℕ ℕ n' n h1 h3
  rcases h with h | h
  · exact disjoint_left.1 h hn hn'
  · exact h rfl

variable (W : weighted_finset_structure) (c : decomposition_data_entropy_decomposition_determinant m) {x : Fin m → path_x pair_index_type_entropy_decomposition_determinant}

theorem pairwise_disjoint_scaled_product : ((univ ×ˢ W.s : Finset (Fin m × ℕ)) : Set (Fin m × ℕ)).PairwiseDisjoint
    fun a => (c.I a.1).image (pair_index_type_entropy_decomposition_determinant.pair_shift a.2) := by
  intro a _ b _ hab
  by_cases h : a.2 = b.2
  · exact disjoint_scaled_images (Or.inl (c.disjoint_spans_preserved fun h1 => hab (Prod.ext h1 h)))
  · exact disjoint_scaled_images (Or.inr h)

def pair_bounded : decomposition_data_divisor_weight_renamings c.I (Fin m × ℕ) where
  s := univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2
  φ a := path_x.support_image a.2
  B a := (c.I a.1).image (pair_index_type_entropy_decomposition_determinant.pair_shift a.2)
  pos _ ha := W.pos _ (mem_product.1 ha).2
  copy _ _ := shift_is_isomorphism _ _
  disjoint_spans_preserved := pairwise_disjoint_scaled_product W c

theorem eval_pow_eq_scaled_eval (hx : ∀ j, (x j).is_valid_path (c.I j)) :
    W.cauchy_approximation (path_x.list_sum_admissible_path_inner_product (List.ofFn x)) = (pair_bounded W c).cauchy_approximation (pair_bounded W c).s x := by
  rw [path_x.list_ofFn_bind_eq_finset_bind, finsum_support_linear_map W (B := c.I) (fun j _ => hx j) (fun _ _ _ _ hab => c.disjoint_spans_preserved hab)]
  unfold decomposition_data_divisor_weight_renamings.cauchy_approximation
  rw [show (pair_bounded W c).s = univ ×ˢ W.s from rfl, divisor_weight_renamings.finsum_support_product]
  rfl

theorem pairwise_disjoint_sigma_scaled (s : Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a => (c.I' a.1 a.2.1).image (pair_index_type_entropy_decomposition_determinant.pair_shift a.2.2) := by
  rintro ⟨j, k, n⟩ _ ⟨j', k', n'⟩ _ hab
  by_cases hn : n = n'
  · subst hn
    refine disjoint_scaled_images (Or.inl (@c.places_coprime ⟨j, k⟩ ⟨j', k'⟩ ?_))
    rintro ⟨⟩
    exact hab rfl
  · exact disjoint_scaled_images (Or.inr hn)

theorem inv_sqrt_q_pos_divisor_weight_renamings_3 (j : Fin m) : 0 < 1 / √(c.q j) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def exists_homomorphism_with_evaluation_property : decomposition_data_divisor_weight_renamings c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ => univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).support_image a.2.2
  B a := (c.I' a.1 a.2.1).image (pair_index_type_entropy_decomposition_determinant.pair_shift a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (inv_sqrt_q_pos_divisor_weight_renamings_3 c _)
  copy a _ := (shift_is_isomorphism a.2.2 _).comp (move_preserves_relation c a.1 a.2.1)
  disjoint_spans_preserved := pairwise_disjoint_sigma_scaled c _

theorem eval_scaled_config_pow (hx : ∀ j, (x j).is_valid_path (c.I j)) : W.cauchy_approximation (c.pow x) = (exists_homomorphism_with_evaluation_property W c).cauchy_approximation (exists_homomorphism_with_evaluation_property W c).s x := by
  have hy : ∀ a ∈ (univ : Finset (Σ j, Fin (c.q j))),
      (((x a.1).move (c.g a.1 a.2).1).scaling (1 / √(c.q a.1))).is_valid_path (c.I' a.1 a.2) :=
    fun a _ => ((move_preserves_relation c a.1 a.2).step_eval_is_monotone (hx a.1)).scaling (inv_sqrt_q_pos_divisor_weight_renamings_3 c a.1)
  have house_pow_le_pow_house : c.pow x = path_x.height_sum_le_bounded_arithmetic_instances_3 univ fun a : Σ j, Fin (c.q j) =>
      ((x a.1).move (c.g a.1 a.2).1).scaling (1 / √(c.q a.1)) := by
    unfold decomposition_data_entropy_decomposition_determinant.pow
    rw [path_x.list_ofFn_bind_eq_finset_bind, ← univ_sigma_univ, divisor_weight_renamings.finsum_support_sigma]
    refine divisor_weight_renamings.bind_congr_x fun j _ => ?_
    rw [path_x.list_ofFn_bind_eq_finset_bind, bind_commute _ _ (inv_sqrt_q_pos_divisor_weight_renamings_3 c j)]
  rw [house_pow_le_pow_house, finsum_support_linear_map W hy fun _ _ _ _ hab => c.places_coprime hab]
  unfold decomposition_data_divisor_weight_renamings.cauchy_approximation
  rw [show (exists_homomorphism_with_evaluation_property W c).s = univ.sigma fun _ => univ ×ˢ W.s from rfl, divisor_weight_renamings.finsum_support_sigma, ← univ_sigma_univ,
    divisor_weight_renamings.finsum_support_sigma]
  refine divisor_weight_renamings.bind_congr_x fun j _ => ?_
  rw [divisor_weight_renamings.finsum_support_product]
  refine divisor_weight_renamings.bind_congr_x fun k _ => ?_
  rw [W.cylinder_map_smul_commute (inv_sqrt_q_pos_divisor_weight_renamings_3 c j), weighted_finset_structure.cauchy_approximation, bind_commute _ _ (inv_sqrt_q_pos_divisor_weight_renamings_3 c j)]
  refine divisor_weight_renamings.bind_congr_x fun n _ => ?_
  rw [path_x.scale_mul, mul_comm]
  rfl

end entropy_decomposition_determinant.divisor_weight_renamings
