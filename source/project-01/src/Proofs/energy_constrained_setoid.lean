module

public import Proofs.embedding_entropy_monotonicity
public import Proofs.entropy_weight_construction

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
variable {ρ κ Ω Ω' M : Type} {E : Finset ℝ}

abbrev setoid_family_abbrev (κ : Type) (E : Finset ℝ) (Ω : Type) : Type := Option (κ × E) → Setoid Ω

def extract_energy_or_flag : Option (κ × E) → bool_or_finset_sum E
  | none => .inl true
  | some q => .inr q.2

def subfield_of_limit (R : setoid_family_abbrev κ E Ω) (i : κ) : bool_or_finset_sum E → Setoid Ω
  | .inl false => ⊥
  | .inl true => R none
  | .inr e => R (some (i, e))

def top_index (r : ρ) (i : κ) : bool_or_finset_sum E → κ ⊕ ρ
  | .inl true => .inr r
  | _ => .inl i

def product_setoid_with_energy_constraint (R : setoid_family_abbrev κ E Ω) (S : Finset (bool_or_finset_sum E)) (M : Type) : setoid_family_abbrev κ E (Ω × M) := fun q =>
  ⟨fun a b => R q a.1 b.1 ∧ (extract_energy_or_flag q ∈ S → a.2 = b.2), fun _ => ⟨(R q).refl' _, fun _ => rfl⟩,
    fun h => ⟨(R q).symm' h.1, fun hq => (h.2 hq).symm⟩,
    fun h h' => ⟨(R q).trans' h.1 h'.1, fun hq => (h.2 hq).trans (h'.2 hq)⟩⟩

theorem product_setoid_iff {R : setoid_family_abbrev κ E Ω} {S : Finset (bool_or_finset_sum E)} {q} {a b : Ω × M} :
    product_setoid_with_energy_constraint R S M q a b ↔ R q a.1 b.1 ∧ (extract_energy_or_flag q ∈ S → a.2 = b.2) := Iff.rfl

theorem indexed_product_setoid_iff {R : setoid_family_abbrev κ E Ω} {S : Finset (bool_or_finset_sum E)} (ho : .inl false ∈ S) (i : κ) (p : bool_or_finset_sum E)
    (a b : Ω × M) : subfield_of_limit (product_setoid_with_energy_constraint R S M) i p a b ↔ subfield_of_limit R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | _
  · exact Prod.ext_iff.trans (and_congr_right fun _ => ⟨fun h _ => h, fun h => h ho⟩)
  · rfl
  · rfl

structure growth_data_sorting_network_permutation_bounds (ρ κ : Type) (E : Finset ℝ) : Type 1 where
  φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)
  v : Matrix ρ κ ℤ
  P : embedding_data_embedding_scheme_construction (bool_or_finset_sum E)
  product_over_complement_vars : P.X → ℝ
  ne : (∃ r i, v r i ≠ 0) ∨ ∃ u, P.c u ≠ 0

namespace growth_data_sorting_network_permutation_bounds
variable (C : growth_data_sorting_network_permutation_bounds ρ κ E)

def cone_target_map (R : setoid_family_abbrev κ E Ω) : (ρ × κ × Ω) ⊕ C.P.U → bool_or_finset_sum E → ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  | .inl (r, i, ω), p => .inl (top_index r i p, {ω' | subfield_of_limit R i p ω ω'})
  | .inr u, p => .inr (C.P.l u p)

theorem relation_encoding_inj_iff (R : setoid_family_abbrev κ E Ω) (r r' : ρ) (i i' : κ) (ω ω' : Ω) (p : bool_or_finset_sum E) :
    C.cone_target_map R (.inl (r, i, ω)) p = C.cone_target_map R (.inl (r', i', ω')) p ↔
      top_index r i p = top_index r' i' p ∧ subfield_of_limit R i p ω ω' := by
  have aeval_gen_zero (Y : Setoid Ω) : {a | Y ω a} = {a | Y ω' a} ↔ Y ω ω' :=
    ⟨fun h => (Set.ext_iff.1 h ω').2 (Y.refl' _),
      fun h => Set.ext fun _ => ⟨fun h' => Y.trans' (Y.symm' h) h', fun h' => Y.trans' h h'⟩⟩
  simp only [cone_target_map, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun h => ?_
  have hs : subfield_of_limit R i' p = subfield_of_limit R i p := by
    rcases p with (_ | _) | _
    · rfl
    · rfl
    · rw [show i = i' from Sum.inl.inj h]
  rw [hs, aeval_gen_zero]

theorem relation_encoding_injective (R : setoid_family_abbrev κ E Ω) : Function.Injective (C.cone_target_map R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨h1, h2⟩ := (C.relation_encoding_inj_iff R ..).1 (congrFun h (.inl false))
    obtain ⟨h3, -⟩ := (C.relation_encoding_inj_iff R ..).1 (congrFun h (.inl true))
    rw [show i = i' from Sum.inl.inj h1, show ω = ω' from h2, show r = r' from Sum.inr.inj h3]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · rw [C.P.inj (funext fun p => Sum.inr.inj (congrFun h p))]

variable [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω']

def multivariate_eval (R : setoid_family_abbrev κ E Ω) : embedding_data_embedding_scheme_construction (bool_or_finset_sum E) where
  U := (ρ × κ × Ω) ⊕ C.P.U
  X := ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  c := Sum.elim (fun u => C.v u.1 u.2.1) C.P.c
  l := C.cone_target_map R
  inj := C.relation_encoding_injective R

def wt (R : setoid_family_abbrev κ E Ω) (β : κ → ℝ) : (C.multivariate_eval R).X → ℝ := Sum.elim (fun a => Sum.elim β 0 a.1) C.product_over_complement_vars

def evaluated_function (R : setoid_family_abbrev κ E Ω) (β : κ → ℝ) : ℝ := (C.multivariate_eval R).val C.φ (.inl false) (C.wt R β)

theorem relation_c_nonzero [Nonempty Ω] (R : setoid_family_abbrev κ E Ω) : ∃ u, (C.multivariate_eval R).c u ≠ 0 := by
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  · exact ⟨.inl (r, i, Classical.arbitrary Ω), Int.cast_ne_zero.2 h⟩
  · exact ⟨.inr u, h⟩

theorem relation_val_lipschitz [Nonempty Ω] (R : setoid_family_abbrev κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, β i ≤ β' i + c) :
    C.evaluated_function R β ≤ C.evaluated_function R β' + c := by
  refine embedding_data_embedding_scheme_construction.val_monotone_additive_bound _ _ (C.relation_c_nonzero R) ?_
  rintro (⟨r, i, ω⟩ | u)
  · exact h i
  · exact le_add_of_nonneg_right hc

theorem relation_val_monotone_embedding [Nonempty Ω'] {R' : setoid_family_abbrev κ E Ω'} {R : setoid_family_abbrev κ E Ω} (e : Ω' → Ω) (he : Function.Injective e)
    (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) : C.evaluated_function R' β ≤ C.evaluated_function R β := by
  refine embedding_data_embedding_scheme_construction.valuation_span_power_bound_generic_point_valuation (N := C.multivariate_eval R) (N' := C.multivariate_eval R') _ _ (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id)
    ?_ ?_ ?_ (C.relation_c_nonzero R') ?_
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') p hp
    · obtain ⟨h1, h2⟩ := (C.relation_encoding_inj_iff R ..).1 hp
      refine (C.relation_encoding_inj_iff R' ..).2 ⟨h1, ?_⟩
      rcases p with (_ | _) | _
      exacts [he h2, h _ _ _ h2, h _ _ _ h2]
    · cases hp
    · cases hp
    · exact congrArg Sum.inr (Sum.inr.inj hp)
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', ω'⟩ | u', h'⟩ := hu (.inl false)
      · obtain rfl : e ω' = ω := ((C.relation_encoding_inj_iff R ..).1 h').2
        exact ⟨.inl (r, i, ω'), rfl⟩
      · cases h'
    · exact ⟨.inr u, rfl⟩
  · rintro (_ | _) <;> exact le_rfl

theorem relation_val_equiv_eq [Nonempty Ω'] {R' : setoid_family_abbrev κ E Ω'} {R : setoid_family_abbrev κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.evaluated_function R' β = C.evaluated_function R β :=
  have : Nonempty Ω := ⟨e (Classical.arbitrary Ω')⟩
  le_antisymm (C.relation_val_monotone_embedding e e.injective (fun q a b => (h q a b).1) β)
    (C.relation_val_monotone_embedding e.symm e.symm.injective (fun q a b h' => by simpa using (h q _ _).2 h') β)

theorem relation_val_finite_modification [Nonempty Ω] [Fintype M] [Nonempty M] (R : setoid_family_abbrev κ E Ω) {S : Finset (bool_or_finset_sum E)} (ho : .inl false ∈ S)
    (β : κ → ℝ) : C.evaluated_function (product_setoid_with_energy_constraint R S M) β = C.evaluated_function R fun i => β i + C.φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 := embedding_data_embedding_scheme_construction.cat_val_formula (N := C.multivariate_eval R) (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl) (C.relation_c_nonzero R)
    (C.wt R β)
  refine Eq.trans ?_ (h1.trans (le_antisymm ?_ ?_))
  · refine embedding_data_embedding_scheme_construction.maps_to_val_eq (N := (C.multivariate_eval R).cat Sum.isLeft ho m₀) (N' := C.multivariate_eval (product_setoid_with_energy_constraint R S M)) _ _
      (Sum.elim (fun u => ⟨(.inl (u.1, u.2.1, u.2.2.1), u.2.2.2), .inl rfl⟩) fun u => ⟨(.inr u, m₀), .inr rfl⟩)
      ?_ ?_ ?_ (C.relation_c_nonzero _) ?_
    · rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, h⟩
      · exact ⟨.inl (r, i, ω, m), rfl⟩
      · obtain rfl : m = m₀ := h.resolve_left Bool.false_ne_true
        exact ⟨.inr u, rfl⟩
    · rintro (_ | _) <;> rfl
    · rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') p
      · refine Prod.ext_iff.trans (((C.relation_encoding_inj_iff R ..).and Iff.rfl).trans
          (Iff.trans ?_ (C.relation_encoding_inj_iff (product_setoid_with_energy_constraint R S M) ..).symm))
        rw [indexed_product_setoid_iff ho, and_assoc]
        by_cases hp : p ∈ S <;> simp [embedding_data_embedding_scheme_construction.cat, hp]
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => congrArg Sum.inr (Sum.inr.inj (congrArg Prod.fst h)),
          fun h => Prod.ext (congrArg Sum.inr (Sum.inr.inj h)) rfl⟩
    · rintro (_ | _) <;> rfl
  all_goals
    refine (embedding_data_embedding_scheme_construction.val_monotone_additive_bound _ _ (C.relation_c_nonzero R) (c := 0) ?_).trans_eq (add_zero _)
    rintro (_ | _) <;> simp [multivariate_eval, wt, cone_target_map, top_index]

theorem relation_val_product_fibers [Nonempty Ω] (R : setoid_family_abbrev κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (bool_or_finset_sum E)) (ho : ∀ k, .inl false ∈ S k) {R' : setoid_family_abbrev κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, extract_energy_or_flag p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.evaluated_function R' β = C.evaluated_function R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω β with
  | zero =>
    simp only [univ_eq_empty, sum_empty, add_zero]
    exact C.relation_val_equiv_eq (Equiv.prodUnique _ _) (fun p a b => by simp [h]) β
  | succ q ih =>
    have h0 : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    have hq : Nonempty (∀ k : Fin q, Fin (n k.succ)) := ⟨fun k => ⟨0, hn _⟩⟩
    let e : (Ω × Fin (n 0)) × (∀ k : Fin q, Fin (n k.succ)) ≃ Ω × ∀ k, Fin (n k) :=
      (Equiv.prodAssoc ..).trans ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.relation_val_equiv_eq (R' := fun p => (R' p).comap e) e (fun _ _ _ => Iff.rfl),
      ih (product_setoid_with_energy_constraint R (S 0) (Fin (n 0))) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        fun p a b => (h p _ _).trans (by simp [e, product_setoid_iff, Fin.forall_fin_succ, and_assoc]),
      C.relation_val_finite_modification R (ho 0)]
    congr 1
    funext i
    rw [Fin.sum_univ_succ, Fintype.card_fin]
    ring

end growth_data_sorting_network_permutation_bounds
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
