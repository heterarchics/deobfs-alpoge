module

public import Proofs.integral_approximation_height
public import Proofs.epsilon_closure_properties

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_relation_transfer_bounds
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section section_start_11
variable {Z X' Y' : V → Type} [∀ v, Fintype (Z v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

theorem equiv_relation_is_symmetric (h : equiv_relation_entropy_decomposition_determinant S T) : equiv_relation_entropy_decomposition_determinant T S :=
  ⟨h.2, h.1⟩

theorem relation_trans_equivalence_relation_transfer_bounds {U : (∀ v, Z v) → ℚ} (h : equiv_relation_entropy_decomposition_determinant S T) (h' : equiv_relation_entropy_decomposition_determinant T U) : equiv_relation_entropy_decomposition_determinant S U :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem relation_respects_product {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : equiv_relation_entropy_decomposition_determinant S T)
    (h' : equiv_relation_entropy_decomposition_determinant S' T') :
    equiv_relation_entropy_decomposition_determinant (proj_second_component S S') (proj_second_component T T') :=
  ⟨h.1.proj_second_component h'.1, h.2.proj_second_component h'.2⟩

theorem relation_nonzero_transfer (h : equiv_relation_entropy_decomposition_determinant S T) (hT : T ≠ 0) : S ≠ 0 :=
  h.2.lift_zmod_equidistribution_approximation.equiv_nonzero_T hT

theorem flat_bound_transport (e : ∀ v, X v ≃ Y v) (h : ∀ x, S x = T fun v => e v (x v)) {G : Flat}
    {y : V → grid_pair} {c : ℝ}
    (hT : flat_submodular_inequality G T y c) : flat_submodular_inequality G S y c :=
  (flat_submodular_inequality.extend_2 (fun v => (e v).symm) (fun v => (e v).symm.injective) (by simp [h])
    fun x _ v => (e v).symm.surjective _).2 hT

end section_start_11

def log_card_sum (Wo : V → Type) [∀ v, Fintype (Wo v)] : ℝ := ∑ v, Real.log (Fintype.card (Wo v))

def exists_good_decomposition_equivalence_relation_transfer_bounds (T : (∀ v, X v) → ℚ) (y : V → grid_pair) (ord : V → ℕ) (h j : ℝ) (𝒢 : Set Flat) : Prop :=
  ∃ (is_integer_matrix_integer_matrix_properties Wo : V → Type) (_ : ∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)) (_ : ∀ v, Fintype (Wo v))
    (O : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ),
    equiv_relation_entropy_decomposition_determinant O T ∧ has_bounded_moments O ord h ∧ ∀ G ∈ 𝒢, flat_submodular_inequality G O y (log_card_sum Wo - j)

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → grid_pair} {ord : V → ℕ} {h h' j j' : ℝ}
  {𝒢 : Set Flat}

theorem exists_good_decomposition_equivalence_relation_transfer_bounds.congr (hS : exists_good_decomposition_equivalence_relation_transfer_bounds S y ord h j 𝒢) (e : equiv_relation_entropy_decomposition_determinant S T) : exists_good_decomposition_equivalence_relation_transfer_bounds T y ord h j 𝒢 := by
  obtain ⟨is_integer_matrix_integer_matrix_properties, Wo, _, _, O, hO, ht⟩ := hS
  exact ⟨is_integer_matrix_integer_matrix_properties, Wo, _, _, O, relation_trans_equivalence_relation_transfer_bounds hO e, ht⟩

omit [DecidableEq V] in
private theorem card_product_additive_equivalence_relation_transfer_bounds {Wo v_family : V → Type} [∀ v, Fintype (Wo v)] [∀ v, Fintype (v_family v)]
    (w : ∀ v, Wo v) (w' : ∀ v, v_family v) :
    log_card_sum (fun v => Wo v × v_family v) = log_card_sum Wo + log_card_sum v_family := by
  simp only [log_card_sum, Fintype.card_prod, Nat.cast_mul, ← sum_add_distrib]
  exact sum_congr rfl fun v _ =>
    Real.log_mul (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w v⟩).ne')
    (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w' v⟩).ne')

theorem exists_good_decomposition_equivalence_relation_transfer_bounds.proj_second_component (hS : exists_good_decomposition_equivalence_relation_transfer_bounds S y ord h j 𝒢) (hT : exists_good_decomposition_equivalence_relation_transfer_bounds T y ord h' j' 𝒢) (hS0 : S ≠ 0)
    (valuation_subring_integral : T ≠ 0) :
    exists_good_decomposition_equivalence_relation_transfer_bounds (proj_second_component S T) y ord (h + h') (j + j') 𝒢 := by
  obtain ⟨is_integer_matrix_integer_matrix_properties, Wo, _, _, O, hO, hc, ht⟩ := hS
  obtain ⟨h_destructured, v_family, _, _, O', h_comap_bound, hc', ht'⟩ := hT
  have h0 := relation_nonzero_transfer hO hS0
  have k_nonneg := relation_nonzero_transfer h_comap_bound valuation_subring_integral
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨x', -⟩ := Function.ne_iff.1 k_nonneg
  let e v := Equiv.prodProdProdComm (is_integer_matrix_integer_matrix_properties v) (h_destructured v) (Wo v) (v_family v)
  refine ⟨fun v => is_integer_matrix_integer_matrix_properties v × h_destructured v, fun v => Wo v × v_family v, inferInstance, inferInstance, product_split_function O O',
    relation_trans_equivalence_relation_transfer_bounds (equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv e fun _ => rfl) (relation_respects_product hO h_comap_bound),
    hc.product_split_function hc', fun G hG => ?_⟩
  convert flat_bound_transport (S := product_split_function O O') e (fun _ => rfl) ((ht G hG).proj_second_component h0 k_nonneg (ht' G hG)) using 1
  rw [card_product_additive_equivalence_relation_transfer_bounds (fun v => (x v).2) fun v => (x' v).2]
  ring

def ite_equiv (p : Prop) [Decidable p] (M : Type) : (¬p → M) × (p → M) ≃ M where
  toFun x := if h : p then x.2 h else x.1 h
  invFun a := (fun _ => a, fun _ => a)
  left_inv x := by
    by_cases h : p
    · exact Prod.ext (funext fun h' => absurd h h') (funext fun _ => dite_eq_left h)
    · exact Prod.ext (funext fun _ => dite_eq_right h) (funext fun h' => absurd h' h)
  right_inv a := by simp

theorem dependent_if_neg {p : Prop} [Decidable p] {M : Type} (h : ¬p) (x : (¬p → M) × (p → M)) :
    ite_equiv p M x = x.1 h :=
  dif_neg h

instance fintype_arrow_of_fintype (p : Prop) (M : Type) [Fintype M] : Fintype (p → M) := Fintype.ofFinite _

theorem false_implies_subsingleton {p : Prop} (h : ¬p) (M : Type) : Subsingleton (p → M) :=
  ⟨fun _ _ => funext fun hp => (h hp).elim⟩

theorem false_implies_card_one {p : Prop} (h : ¬p) (M : Type) [Fintype M] : Fintype.card (p → M) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨h.elim, fun _ => funext fun hp => (h hp).elim⟩

omit [DecidableEq V] in
theorem weight_of_implication_type (out : V → Prop) [DecidablePred out] :
    log_card_sum (fun v => out v → X v) = ∑ v with out v, Real.log (Fintype.card (X v)) := by
  rw [log_card_sum, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with boolean_component_weight
  · haveI := uniqueProp boolean_component_weight
    rw [Fintype.card_congr (Equiv.piUnique fun _ => X v)]
  · rw [false_implies_card_one boolean_component_weight, Nat.cast_one, Real.log_one]

section unit
variable {M : Type} [Fintype M] [DecidableEq M]

private theorem weight_of_minimal_element_decomposition {U : Finset V} {s : V} (hs : s ∈ U)
    (add_order_eq_n_2 : ∀ v ∈ U, v ≠ s → ord s < ord v) :
    has_bounded_moments (fun x : ∀ v, (¬(v = s ∨ v ∉ U) → M) × ((v = s ∨ v ∉ U) → M) =>
      of_finset_x U fun v => ite_equiv _ M (x v))
      ord 0 := by
  refine ⟨fun v x =>
    if v = s ∨ v ∉ U then 1 else if ite_equiv _ M (x v) = ite_equiv _ M (x s) then 1 else 0,
    fun v x => by dsimp only; split_ifs <;> norm_num, fun v x x' h1 h2 => ?_, fun v x => ?_,
    fun x => ?_⟩
  · by_cases boolean_component_weight : v = s ∨ v ∉ U
    · simp [boolean_component_weight]
    · simp only [if_neg boolean_component_weight, dependent_if_neg boolean_component_weight, h1, h2 s (add_order_eq_n_2 v (by tauto) (by tauto))]
  · by_cases boolean_component_weight : v = s ∨ v ∉ U
    · simp only [boolean_component_weight, if_true, sum_const, nsmul_eq_mul, mul_one, card_univ]
      exact Nat.cast_le_one.2
        (Fintype.card_le_one_iff_subsingleton.2 ⟨fun _ _ => funext fun h => absurd trivial h⟩)
    · simp only [boolean_component_weight, if_false, Function.update_self,
        Function.update_of_ne (Ne.symm (not_or.1 boolean_component_weight).1), dependent_if_neg boolean_component_weight, sum_boole,
        Nat.cast_le_one]
      exact card_le_one.2 fun a ha b hb =>
        funext fun _ => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
  · dsimp only
    rw [Real.exp_zero, one_mul]
    unfold of_finset_x
    split_ifs with cubic_diophantine_bound_for_helper_fn
    · rw [Rat.cast_one, abs_one]
      exact (prod_eq_one fun v _ => by
        split_ifs with boolean_component_weight h2 <;> first | rfl | exact absurd (cubic_diophantine_bound_for_helper_fn v (by tauto) s hs) h2).ge
    · rw [Rat.cast_zero, abs_zero]
      exact prod_nonneg fun v _ => by split_ifs <;> norm_num

theorem base_case_valuation_bound [Nonempty V] [Nonempty M] (add_order_eq_n_2 : Function.Injective ord) (U : Finset V) :
    exists_good_decomposition_equivalence_relation_transfer_bounds (of_finset_x (A := M) U) y ord 0 0 𝒢 := by
  wlog hU : U.Nonempty generalizing U
  · convert this {Classical.arbitrary V} (by simp) using 1
    ext
    simp [not_nonempty_iff_eq_empty.1 hU, of_finset_x]
  obtain ⟨s, hs, exists_orthogonal_nilpotent_element⟩ := U.exists_min_image ord hU
  have hc : #({v | v = s ∨ v ∉ U} : Finset V) = 1 + #Uᶜ := by
    rw [show ({v | v = s ∨ v ∉ U} : Finset V) = insert s Uᶜ by ext; simp,
      card_insert_of_notMem (by simpa using hs), add_comm]
  refine ⟨fun v => ¬(v = s ∨ v ∉ U) → M, fun v => (v = s ∨ v ∉ U) → M, inferInstance,
    inferInstance, fun x => of_finset_x U fun v => ite_equiv _ M (x v),
    equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun v => ite_equiv _ M) fun _ => rfl,
    weight_of_minimal_element_decomposition hs fun v boolean_component_weight hvs => (exists_orthogonal_nilpotent_element v boolean_component_weight).lt_of_ne fun h => hvs (add_order_eq_n_2 h).symm, fun G _ => ?_⟩
  convert flat_bound_transport (fun v => ite_equiv (v = s ∨ v ∉ U) M) (fun _ => rfl)
    (flat_card_bound G hU y) using 1
  rw [weight_of_implication_type (X := fun _ => M), sub_zero, sum_const, nsmul_eq_mul, hc, Nat.cast_add,
    Nat.cast_one]

end unit

private theorem product_preserves_valuation_bound [Nonempty V] (add_order_eq_n_2 : Function.Injective ord) {m : ℕ}
    {X : Fin m → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h0 : ∀ i, T i ≠ 0)
    (hT : ∀ i, exists_good_decomposition_equivalence_relation_transfer_bounds (T i) y ord 0 0 𝒢) : exists_good_decomposition_equivalence_relation_transfer_bounds (indexed_mul T) y ord 0 0 𝒢 := by
  induction m with
  | zero =>
    refine exists_good_decomposition_equivalence_relation_transfer_bounds.congr (base_case_valuation_bound (M := Unit) add_order_eq_n_2 ∅)
      (equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun v => Equiv.ofUnique _ _) fun _ => ?_)
    simp [of_finset_x, indexed_mul]
  | succ m ih =>
    have := (hT 0).proj_second_component (ih (fun i => h0 i.succ) fun i => hT i.succ) (h0 0)
      (tensor_product_nonzero_entropy_decomposition_determinant fun i => h0 i.succ)
    simp only [add_zero] at this
    exact this.congr (equiv_relation_is_symmetric (equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun v => (Fin.consEquiv fun i => X i v).symm)
      fun _ => Fin.prod_univ_succ _))

theorem finite_cover_valuation_bound [Nonempty V] (add_order_eq_n_2 : Function.Injective ord) (z : finite_cover_data V) :
    exists_good_decomposition_equivalence_relation_transfer_bounds z.to_function y ord 0 0 𝒢 :=
  product_preserves_valuation_bound add_order_eq_n_2 (fun _ => basis_element_nonzero_entropy_decomposition_determinant _) fun _ => base_case_valuation_bound add_order_eq_n_2 _

theorem exists_injective_ordering_with_minimum (t : V) : ∃ ord : V → ℕ, Function.Injective ord ∧ ∀ v ≠ t, ord t < ord v := by
  refine ⟨fun v => if v = t then 0 else (Fintype.equivFin V v : ℕ) + 1, fun a b hab => ?_,
    fun v boolean_component_weight => by simp [boolean_component_weight]⟩
  by_cases ha : a = t <;> by_cases hb : b = t <;> simp_all [Fin.val_inj]

theorem inductive_valuation_bound_step (add_order_eq_n_2 : Function.Injective ord) {t : V} (ht : ∀ v ≠ t, ord t < ord v)
    (A : Finset (X t))
    (hA : ∀ x, S x ≠ 0 → x t ∈ A) (h_log_height_bound_2 : ∀ G ∈ 𝒢, flat_submodular_inequality G S y (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(S x : ℝ)| ≤ Real.exp h) :
    exists_good_decomposition_equivalence_relation_transfer_bounds S y ord h j 𝒢 := by
  let F : ∀ v, Finset (X v) := Function.update (fun v => univ) t A
  let e v (a : (¬v = t → F v) × (v = t → F v)) : X v := (ite_equiv (v = t) (F v) a).1
  have he v : Function.Injective (e v) := Subtype.val_injective.comp (ite_equiv _ _).injective
  have h0 x (hx : S x ≠ 0) v : x v ∈ Set.range (e v) := by
    have : x v ∈ F v := by rcases eq_or_ne v t with rfl | boolean_component_weight <;> simp [F, *]
    exact ⟨(ite_equiv _ _).symm ⟨x v, this⟩, by simp [e]⟩
  refine ⟨fun v => ¬v = t → F v, fun v => v = t → F v, inferInstance, inferInstance,
    fun z => S fun v => e v (z v), ⟨integer_factorizable.sub' e fun _ => rfl, integer_factorizable.extend_2 e he (fun _ => rfl) h0⟩,
    ?_,
    fun G hG => ?_⟩
  · haveI := false_implies_subsingleton (not_not.2 (rfl : t = t)) (F t)
    refine predicate_from_pointwise_bound add_order_eq_n_2 t ht (fun v boolean_component_weight => false_implies_subsingleton boolean_component_weight _) fun a =>
      le_trans ?_ (hh (e t a))
    refine (sum_map _ ⟨fun x v => e v (x v), fun x x' hxx => funext fun v => he v (congr_fun hxx v)⟩
      fun x' => |(S x' : ℝ)|).ge.trans
      (sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _)
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hx'
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact congrArg (e t) hx
  · simpa [weight_of_implication_type fun v => v = t, filter_eq', F]
      using (flat_submodular_inequality.extend_2 e he (fun _ => rfl) h0).1 (h_log_height_bound_2 G hG)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_relation_transfer_bounds
