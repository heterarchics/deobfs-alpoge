module

public import Proofs.bounded_moments_approximation
public import Proofs.valuation_cover_embedding

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_relation_transfer_bounds
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section section_start_5
variable {Z X' Y' : V → Type} [∀ v, Fintype (Z v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

theorem relation_symm_equivalence_relation_transfer_bounds (h : equiv_relation_entropy_decomposition_determinant S T) : equiv_relation_entropy_decomposition_determinant T S := ⟨h.2, h.1⟩

theorem equiv_relation_transitive {U : (∀ v, Z v) → ℚ} (h : equiv_relation_entropy_decomposition_determinant S T) (h' : equiv_relation_entropy_decomposition_determinant T U) : equiv_relation_entropy_decomposition_determinant S U :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem relation_product_compat {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : equiv_relation_entropy_decomposition_determinant S T) (h' : equiv_relation_entropy_decomposition_determinant S' T') :
    equiv_relation_entropy_decomposition_determinant (add_params S S') (add_params T T') := ⟨h.1.add_params h'.1, h.2.add_params h'.2⟩

theorem relation_nonzero_left (h : equiv_relation_entropy_decomposition_determinant S T) (hT : T ≠ 0) : S ≠ 0 := h.2.project_x.ne_zero_of_equiv hT

theorem relation_equiv_transfer (e : ∀ v, X v ≃ Y v) (h : ∀ x, S x = T fun v => e v (x v)) {G : Flat} {y : V → euclidean_plane} {c : ℝ}
    (hT : flat_submodular_inequality G T y c) : flat_submodular_inequality G S y c :=
  (flat_submodular_inequality.embedding_difference_extension (fun v => e v) (fun v => (e v).injective) (fun x => (h x).symm)
    fun x _ v => (e v).surjective (x v)).1 hT

end section_start_5

def log_card_sum_2 (Wo : V → Type) [∀ v, Fintype (Wo v)] : ℝ := ∑ v, Real.log (Fintype.card (Wo v))

def decomposition_existence_equivalence_relation_transfer_bounds (T : (∀ v, X v) → ℚ) (y : V → euclidean_plane) (ord : V → ℕ) (h j : ℝ) (𝒢 : Set Flat) : Prop :=
  ∃ (is_integer_matrix_integer_matrix_properties Wo : V → Type) (_ : ∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)) (_ : ∀ v, Fintype (Wo v)) (O : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ),
    equiv_relation_entropy_decomposition_determinant O T ∧ has_bounded_moments O ord h ∧ ∀ G ∈ 𝒢, flat_submodular_inequality G O y (log_card_sum_2 Wo - j)

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → euclidean_plane} {ord : V → ℕ} {h h' j j' : ℝ} {𝒢 : Set Flat}

theorem decomposition_existence_equivalence_relation_transfer_bounds.congr (hS : decomposition_existence_equivalence_relation_transfer_bounds S y ord h j 𝒢) (e : equiv_relation_entropy_decomposition_determinant S T) : decomposition_existence_equivalence_relation_transfer_bounds T y ord h j 𝒢 :=
  let ⟨is_integer_matrix_integer_matrix_properties, Wo, i₁, i₂, O, hO, hc⟩ := hS
  ⟨is_integer_matrix_integer_matrix_properties, Wo, i₁, i₂, O, equiv_relation_transitive hO e, hc⟩

omit [DecidableEq V] in
private theorem card_prod_eq_sum {Wo v_family : V → Type} [∀ v, Fintype (Wo v)] [∀ v, Fintype (v_family v)]
    (w : ∀ v, Wo v) (w' : ∀ v, v_family v) : log_card_sum_2 (fun v => Wo v × v_family v) = log_card_sum_2 Wo + log_card_sum_2 v_family := by
  rw [log_card_sum_2, log_card_sum_2, log_card_sum_2, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul]
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w v⟩).ne'
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w' v⟩).ne'

theorem decomposition_existence_equivalence_relation_transfer_bounds.add_params (hS : decomposition_existence_equivalence_relation_transfer_bounds S y ord h j 𝒢) (hT : decomposition_existence_equivalence_relation_transfer_bounds T y ord h' j' 𝒢) (hS0 : S ≠ 0) (valuation_subring_integral_2 : T ≠ 0) :
    decomposition_existence_equivalence_relation_transfer_bounds (add_params S T) y ord (h + h') (j + j') 𝒢 := by
  obtain ⟨is_integer_matrix_integer_matrix_properties, Wo, _, _, O, hO, hc, h_log_height_bound_4⟩ := hS
  obtain ⟨h_destructured, v_family, _, _, O', h_comap_bound, hc', log_height_from_proj⟩ := hT
  have h0 := relation_nonzero_left hO hS0
  have k_nonneg := relation_nonzero_left h_comap_bound valuation_subring_integral_2
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨x', -⟩ := Function.ne_iff.1 k_nonneg
  have he : ∀ z, product_split_function O O' z = entropy_decomposition_determinant.add_params O O' fun v => Equiv.prodProdProdComm _ _ _ _ (z v) := fun _ => rfl
  refine ⟨_, _, inferInstance, inferInstance, product_split_function O O', equiv_relation_transitive (equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv _ he) (relation_product_compat hO h_comap_bound),
    hc.product_split_function hc', fun G hG => relation_equiv_transfer _ he ?_⟩
  rw [card_prod_eq_sum (fun v => (x v).2) fun v => (x' v).2, add_sub_add_comm]
  exact (h_log_height_bound_4 G hG).add_params h0 k_nonneg (log_height_from_proj G hG)

def ite_equiv (p : Prop) [Decidable p] (M : Type) : (¬p → M) × (p → M) ≃ M where
  toFun x := if h : p then x.2 h else x.1 h
  invFun a := (fun _ => a, fun _ => a)
  left_inv x := by
    by_cases h : p
    · exact Prod.ext (funext fun h' => absurd h h') (funext fun _ => dite_eq_left h)
    · exact Prod.ext (funext fun _ => dite_eq_right h) (funext fun h' => absurd h' h)
  right_inv a := by simp

theorem ite_equiv_false_case {p : Prop} [Decidable p] {M : Type} (h : ¬p) (x : (¬p → M) × (p → M)) :
    ite_equiv p M x = x.1 h := dite_eq_right h

instance fintype_arrow_of_fintype (p : Prop) (M : Type) [Fintype M] : Fintype (p → M) := Fintype.ofFinite _

theorem card_arrow_true {p : Prop} (h : p) (M : Type) [Fintype M] : Fintype.card (p → M) = Fintype.card M :=
  Fintype.card_congr ⟨fun f => f h, fun a _ => a, fun _ => rfl, fun _ => rfl⟩

theorem subsingleton_arrow_false {p : Prop} (h : ¬p) (M : Type) : Subsingleton (p → M) :=
  ⟨fun _ _ => funext fun h' => absurd h' h⟩

theorem card_arrow_false {p : Prop} (h : ¬p) (M : Type) [Fintype M] : Fintype.card (p → M) = 1 :=
  have := subsingleton_arrow_false h M
  Fintype.card_eq_one_iff.2 ⟨fun h' => absurd h' h, fun _ => Subsingleton.elim ..⟩

omit [DecidableEq V] in
theorem card_outside_sum_log (out : V → Prop) [DecidablePred out] :
    log_card_sum_2 (fun v => out v → X v) = ∑ v with out v, Real.log (Fintype.card (X v)) := by
  rw [log_card_sum_2, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with boolean_component_weight
  · rw [card_arrow_true boolean_component_weight]
  · simp [card_arrow_false boolean_component_weight]

section unit
variable {M : Type} [Fintype M] [DecidableEq M]

private theorem reindex_min_vertex {U : Finset V} {s : V} (hs : s ∈ U) (add_order_eq_n : ∀ v ∈ U, v ≠ s → ord s < ord v) :
    has_bounded_moments (fun x : ∀ v, (¬(v = s ∨ v ∉ U) → M) × ((v = s ∨ v ∉ U) → M) => constant_on_finset_indicator U fun v => ite_equiv _ M (x v))
      ord 0 := by
  refine ⟨fun v x => if v = s ∨ v ∉ U then 1 else if ite_equiv _ M (x v) = ite_equiv _ M (x s) then 1 else 0,
    fun v x => by positivity, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases boolean_component_weight : v = s ∨ v ∉ U
    · simp only [boolean_component_weight, ite_true]
    · obtain ⟨hvs, hvU⟩ := not_or.1 boolean_component_weight
      simp only [ite_equiv_false_case boolean_component_weight, h1, h2 s (add_order_eq_n v (not_not.1 hvU) hvs)]
  · by_cases boolean_component_weight : v = s ∨ v ∉ U
    · simp only [ite_eq_left boolean_component_weight, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [card_arrow_false (not_not.2 boolean_component_weight), Nat.cast_one]
    · simp only [ite_eq_right boolean_component_weight, Function.update_self, Function.update_of_ne (Ne.symm (not_or.1 boolean_component_weight).1),
        ite_equiv_false_case boolean_component_weight, sum_boole, Nat.cast_le_one, card_le_one, mem_filter, mem_univ, true_and]
      exact fun a ha b hb => funext fun _ => ha.trans hb.symm
  · simp only [Real.exp_zero, one_mul, constant_on_finset_indicator]
    split_ifs with hx
    · rw [Rat.cast_one, abs_one]
      refine (prod_eq_one fun v _ => ?_).ge
      by_cases boolean_component_weight : v = s ∨ v ∉ U
      · exact ite_eq_left boolean_component_weight
      · rw [ite_eq_right boolean_component_weight, ite_eq_left (hx v (not_not.1 (not_or.1 boolean_component_weight).2) s hs)]
    · rw [Rat.cast_zero, abs_zero]
      positivity

theorem predicate_base_product [Nonempty V] [Nonempty M] (add_order_eq_n : Function.Injective ord) (U : Finset V) :
    decomposition_existence_equivalence_relation_transfer_bounds (constant_on_finset_indicator (A := M) U) y ord 0 0 𝒢 := by
  wlog hU : U.Nonempty
  · obtain ⟨t⟩ := ‹Nonempty V›
    have he : constant_on_finset_indicator (A := M) U = constant_on_finset_indicator {t} := funext fun z => by simp [constant_on_finset_indicator, not_nonempty_iff_eq_empty.1 hU]
    exact he ▸ this add_order_eq_n {t} (singleton_nonempty t)
  obtain ⟨s, hs, exists_orthogonal_nilpotent_element⟩ := exists_min_image U ord hU
  refine ⟨_, _, inferInstance, inferInstance, _, equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun v => ite_equiv _ M) fun _ => rfl,
    reindex_min_vertex hs fun v boolean_component_weight hvs => (exists_orthogonal_nilpotent_element v boolean_component_weight).lt_of_ne fun h => hvs (add_order_eq_n h).symm,
    fun G _ => relation_equiv_transfer (fun v => ite_equiv _ M) (fun _ => rfl) ?_⟩
  have hout : (univ.filter fun v => v = s ∨ v ∉ U) = insert s Uᶜ := by ext; simp
  rw [sub_zero, card_outside_sum_log (X := fun _ => M), hout, sum_const, card_insert_of_notMem (by simpa), nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, add_comm]
  exact flat_weight_complement_bound G hU y

end unit

private theorem predicate_prod_finite [Nonempty V] (add_order_eq_n : Function.Injective ord) {m : ℕ} {X : Fin m → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h0 : ∀ i, T i ≠ 0)
    (hT : ∀ i, decomposition_existence_equivalence_relation_transfer_bounds (T i) y ord 0 0 𝒢) : decomposition_existence_equivalence_relation_transfer_bounds (indexed_mul T) y ord 0 0 𝒢 := by
  induction m with
  | zero =>
    refine (predicate_base_product (M := Unit) add_order_eq_n ∅).congr (equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun v => Equiv.ofUnique _ _) fun _ => ?_)
    simp [constant_on_finset_indicator, indexed_mul]
  | succ m ih =>
    have h := (hT 0).add_params (ih (fun i => h0 i.succ) fun i => hT i.succ) (h0 0) (tensor_product_nonzero_entropy_decomposition_determinant fun i => h0 i.succ)
    rw [add_zero] at h
    refine h.congr (relation_symm_equivalence_relation_transfer_bounds (equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun v => (Fin.consEquiv fun i => X i v).symm) fun _ => ?_))
    exact Fin.prod_univ_succ _

theorem predicate_of [Nonempty V] (add_order_eq_n : Function.Injective ord) (z : finite_cover_data V) : decomposition_existence_equivalence_relation_transfer_bounds z.to_function y ord 0 0 𝒢 :=
  predicate_prod_finite add_order_eq_n (fun _ => basis_element_nonzero_entropy_decomposition_determinant _) fun _ => predicate_base_product add_order_eq_n _

theorem exists_injective_ordering_at (t : V) : ∃ ord : V → ℕ, Function.Injective ord ∧ ∀ v ≠ t, ord t < ord v := by
  refine ⟨fun v => if v = t then 0 else Fintype.equivFin V v + 1, fun u v h => ?_, fun v boolean_component_weight => by simp [boolean_component_weight]⟩
  by_cases hu : u = t <;> by_cases boolean_component_weight : v = t <;> simp_all [Fin.ext_iff.symm]

theorem predicate_main_bound (add_order_eq_n : Function.Injective ord) {t : V} (ht : ∀ v ≠ t, ord t < ord v) (A : Finset (X t))
    (hA : ∀ x, S x ≠ 0 → x t ∈ A) (h_log_height_bound_4 : ∀ G ∈ 𝒢, flat_submodular_inequality G S y (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(S x : ℝ)| ≤ Real.exp h) : decomposition_existence_equivalence_relation_transfer_bounds S y ord h j 𝒢 := by
  classical
  let B : ∀ v, Finset (X v) := Function.update (fun _ => univ) t A
  let e : ∀ v, (¬v = t → B v) × (v = t → B v) → X v := fun v a => (ite_equiv (v = t) (B v) a).1
  have he : ∀ v, Function.Injective (e v) := fun v => Subtype.val_injective.comp (ite_equiv _ _).injective
  have hrange : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v) := fun x hx v => by
    have hB : x v ∈ B v := by
      by_cases boolean_component_weight : v = t
      · subst boolean_component_weight
        simpa [B] using hA x hx
      · simp [B, boolean_component_weight]
    exact ⟨(ite_equiv _ _).symm ⟨x v, hB⟩, by simp [e]⟩
  have _ := subsingleton_arrow_false (not_not.2 (rfl : t = t)) (B t)
  refine ⟨_, _, inferInstance, inferInstance, fun z => S fun v => e v (z v),
    ⟨integer_representable.sub' e fun _ => rfl, integer_representable.embedding_difference_extension e he (fun _ => rfl) hrange⟩,
    single_valuation add_order_eq_n t ht (fun v boolean_component_weight => subsingleton_arrow_false boolean_component_weight _) fun a => le_trans ?_ (hh (e t a)),
    fun G hG => (flat_submodular_inequality.embedding_difference_extension e he (fun _ => rfl) hrange).1 ?_⟩
  · have hinj : Function.Injective fun (z : ∀ v, (¬v = t → B v) × (v = t → B v)) v => e v (z v) :=
      fun z z' h => funext fun v => he v (congrFun h v)
    rw [← sum_image (f := fun x => |(S x : ℝ)|) hinj.injOn]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => abs_nonneg _
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [hz]
  · rw [card_outside_sum_log (X := fun v => B v), filter_eq', ite_eq_left (mem_univ t), sum_singleton, Fintype.card_coe]
    simpa only [B, Function.update_self] using h_log_height_bound_4 G hG

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_relation_transfer_bounds
