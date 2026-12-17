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

def indexed_setoid_lookup (R : setoid_family_abbrev κ E Ω) (i : κ) : bool_or_finset_sum E → Setoid Ω
  | .inl false => ⊥
  | .inl true => R none
  | .inr e => R (some (i, e))

def property_R_monotone_with_params (r : ρ) (i : κ) : bool_or_finset_sum E → κ ⊕ ρ
  | .inl true => .inr r
  | _ => .inl i

def product_setoid_with_energy_constraint (R : setoid_family_abbrev κ E Ω) (S : Finset (bool_or_finset_sum E)) (M : Type) : setoid_family_abbrev κ E (Ω × M) := fun q =>
  ⟨fun a b => R q a.1 b.1 ∧ (extract_energy_or_flag q ∈ S → a.2 = b.2), fun _ => ⟨(R q).refl' _, fun _ => rfl⟩,
    fun h => ⟨(R q).symm' h.1, fun hq => (h.2 hq).symm⟩,
    fun h h' => ⟨(R q).trans' h.1 h'.1, fun hq => (h.2 hq).trans (h'.2 hq)⟩⟩

theorem product_setoid_iff {R : setoid_family_abbrev κ E Ω} {S : Finset (bool_or_finset_sum E)} {q} {a b : Ω × M} :
    product_setoid_with_energy_constraint R S M q a b ↔ R q a.1 b.1 ∧ (extract_energy_or_flag q ∈ S → a.2 = b.2) := Iff.rfl

theorem product_relation_iff_embedding_scheme_construction_3 {R : setoid_family_abbrev κ E Ω} {S : Finset (bool_or_finset_sum E)} (ho : .inl false ∈ S) (i : κ)
    (p : bool_or_finset_sum E) (a b : Ω × M) :
    indexed_setoid_lookup (product_setoid_with_energy_constraint R S M) i p a b ↔ indexed_setoid_lookup R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | e
  · change (⊥ : Setoid (Ω × M)) a b ↔ (⊥ : Setoid Ω) a.1 b.1 ∧ _
    simp only [Setoid.bot_def, ho, true_implies]
    exact Prod.ext_iff
  all_goals exact Iff.rfl

structure growth_data_sorting_network_permutation_bounds (ρ κ : Type) (E : Finset ℝ) : Type 1 where
  φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)
  v : Matrix ρ κ ℤ
  P : embedding_data_embedding_scheme_construction (bool_or_finset_sum E)
  product_over_complement_vars : P.X → ℝ
  ne : (∃ r i, v r i ≠ 0) ∨ ∃ u, P.c u ≠ 0

namespace growth_data_sorting_network_permutation_bounds
variable (C : growth_data_sorting_network_permutation_bounds ρ κ E)

def cone_target_map (R : setoid_family_abbrev κ E Ω) : (ρ × κ × Ω) ⊕ C.P.U → bool_or_finset_sum E → ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  | .inl (r, i, ω), p => .inl (property_R_monotone_with_params r i p, {ω' | indexed_setoid_lookup R i p ω ω'})
  | .inr u, p => .inr (C.P.l u p)

theorem encoding_injective_iff (R : setoid_family_abbrev κ E Ω) (r r' : ρ) (i i' : κ) (ω ω' : Ω) (p : bool_or_finset_sum E) :
    C.cone_target_map R (.inl (r, i, ω)) p = C.cone_target_map R (.inl (r', i', ω')) p ↔
      property_R_monotone_with_params r i p = property_R_monotone_with_params r' i' p ∧ indexed_setoid_lookup R i p ω ω' := by
  simp only [cone_target_map, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun hi => ?_
  have hs : indexed_setoid_lookup R i' p = indexed_setoid_lookup R i p := by rcases p with (_ | _) | _ <;> simp_all [indexed_setoid_lookup, property_R_monotone_with_params]
  rw [hs]
  set s := indexed_setoid_lookup R i p
  refine ⟨fun h => ?_, fun h => Set.ext fun x => ⟨s.trans' (s.symm' h), s.trans' h⟩⟩
  have : ω' ∈ {x | s ω' x} := s.refl' ω'
  rwa [← h] at this

theorem encoding_injective_relation_covering_entropy (R : setoid_family_abbrev κ E Ω) : Function.Injective (C.cone_target_map R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨hi : Sum.inl i = .inl i', h0 : (⊥ : Setoid Ω) ω ω'⟩ :=
      (C.encoding_injective_iff R r r' i i' ω ω' _).1 (congrFun h (.inl false))
    obtain ⟨hr : Sum.inr r = .inr r', -⟩ :=
      (C.encoding_injective_iff R r r' i i' ω ω' _).1 (congrFun h (.inl true))
    rw [Setoid.bot_def] at h0
    cases hi; cases hr; rw [h0]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · exact congrArg _ (C.P.inj (funext fun p => Sum.inr_injective (congrFun h p)))

variable [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω']

def multivariate_eval (R : setoid_family_abbrev κ E Ω) : embedding_data_embedding_scheme_construction (bool_or_finset_sum E) where
  U := (ρ × κ × Ω) ⊕ C.P.U
  X := ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  c := Sum.elim (fun u => C.v u.1 u.2.1) C.P.c
  l := C.cone_target_map R
  inj := C.encoding_injective_relation_covering_entropy R

def wt (R : setoid_family_abbrev κ E Ω) (β : κ → ℝ) : (C.multivariate_eval R).X → ℝ := Sum.elim (fun a => Sum.elim β 0 a.1) C.product_over_complement_vars

def evaluated_function (R : setoid_family_abbrev κ E Ω) (β : κ → ℝ) : ℝ := (C.multivariate_eval R).val C.φ (.inl false) (C.wt R β)

theorem nonzero_coefficient_exists_relation_covering_entropy [Nonempty Ω] (R : setoid_family_abbrev κ E Ω) : ∃ u, (C.multivariate_eval R).c u ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  simp only [multivariate_eval]
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  exacts [⟨.inl (r, i, ω), Int.cast_ne_zero.2 h⟩, ⟨.inr u, h⟩]

theorem potential_monotone_shift [Nonempty Ω] (R : setoid_family_abbrev κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, β i ≤ β' i + c) :
    C.evaluated_function R β ≤ C.evaluated_function R β' + c := by
  refine embedding_data_embedding_scheme_construction.val_bound_from_pointwise_bound _ _ (C.nonzero_coefficient_exists_relation_covering_entropy R) ?_
  rintro (⟨r, i, ω⟩ | u)
  exacts [h i, le_add_of_nonneg_right hc]

theorem potential_decreases_under_injection [Nonempty Ω'] {R' : setoid_family_abbrev κ E Ω'} {R : setoid_family_abbrev κ E Ω} (e : Ω' → Ω)
    (he : Function.Injective e) (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) :
    C.evaluated_function R' β ≤ C.evaluated_function R β := by
  have hs : ∀ i p a b, indexed_setoid_lookup R i p (e a) (e b) → indexed_setoid_lookup R' i p a b := by
    rintro i ((_ | _) | _) a b hab
    · change (⊥ : Setoid Ω) (e a) (e b) at hab
      change (⊥ : Setoid Ω') a b
      rw [Setoid.bot_def] at hab ⊢
      exact he hab
    all_goals exact h _ _ _ hab
  refine embedding_data_embedding_scheme_construction.valuation_norm_le_scaled (N := C.multivariate_eval R) (N' := C.multivariate_eval R') _ _
    (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id) (by rintro (_ | _) <;> rfl) ?_ ?_ (C.nonzero_coefficient_exists_relation_covering_entropy R')
    (by rintro (_ | _) <;> exact le_rfl)
  · rintro (⟨r, i, a⟩ | u) (⟨r', i', b⟩ | u') v boolean_component_weight
    · exact (C.encoding_injective_iff R' r r' i i' a b v).2
        (((C.encoding_injective_iff R r r' i i' (e a) (e b) v).1 boolean_component_weight).imp_right (hs _ _ _ _))
    all_goals simp_all [multivariate_eval, cone_target_map]
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', a⟩ | u', hu⟩ := hu (.inl false)
      · obtain ⟨-, rfl⟩ := (C.encoding_injective_iff R r' r i' i (e a) ω _).1 hu
        exact ⟨.inl (r, i, a), rfl⟩
      · cases hu
    · exact ⟨.inr u, rfl⟩

theorem potential_invariant_under_equiv [Nonempty Ω'] {R' : setoid_family_abbrev κ E Ω'} {R : setoid_family_abbrev κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.evaluated_function R' β = C.evaluated_function R β := by
  have : Nonempty Ω := .map e ‹_›
  refine le_antisymm (C.potential_decreases_under_injection e e.injective (fun q a b => (h q a b).1) β)
    (C.potential_decreases_under_injection e.symm e.symm.injective (fun q a b hab => ?_) β)
  simpa using (h q _ _).2 hab

theorem potential_product_formula [Nonempty Ω] [Fintype M] [Nonempty M] (R : setoid_family_abbrev κ E Ω) {S : Finset (bool_or_finset_sum E)}
    (ho : .inl false ∈ S) (β : κ → ℝ) :
    C.evaluated_function (product_setoid_with_energy_constraint R S M) β = C.evaluated_function R fun i => β i + C.φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 : C.evaluated_function (product_setoid_with_energy_constraint R S M) β =
      ((C.multivariate_eval R).cat Sum.isLeft ho m₀).val C.φ _ fun a => C.wt R β a.1 :=
    embedding_data_embedding_scheme_construction.val_eq_real _ _ (Sum.elim (fun x => ⟨(.inl (x.1, x.2.1, x.2.2.1), x.2.2.2), .inl rfl⟩)
      fun u => ⟨(.inr u, m₀), .inr rfl⟩) ?hs (by rintro (_ | _) <;> rfl) ?hl (C.nonzero_coefficient_exists_relation_covering_entropy _)
      (by rintro (_ | _) <;> rfl)
  have h2 := embedding_data_embedding_scheme_construction.cat_valuation_formula (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl)
    (C.nonzero_coefficient_exists_relation_covering_entropy R) (C.wt R β)
  rw [h1, h2]
  unfold evaluated_function
  refine le_antisymm ?_ ?_ <;>
    refine (embedding_data_embedding_scheme_construction.val_bound_from_pointwise_bound (c := 0) _ _ (C.nonzero_coefficient_exists_relation_covering_entropy R) ?_).trans (add_zero _).le <;>
    rintro (_ | _) <;> simp [multivariate_eval, wt, cone_target_map, property_R_monotone_with_params]
  case hs =>
    rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, hm⟩
    · exact ⟨.inl (r, i, ω, m), rfl⟩
    · obtain rfl : m = m₀ := hm.resolve_left (by simp [multivariate_eval, cone_target_map])
      exact ⟨.inr u, rfl⟩
  case hl =>
    rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') v
    · simp only [embedding_data_embedding_scheme_construction.cat, multivariate_eval, Sum.elim_inl, Prod.mk.injEq]
      rw [encoding_injective_iff, encoding_injective_iff, product_relation_iff_embedding_scheme_construction_3 ho]
      by_cases boolean_component_weight : v ∈ S <;> simp [boolean_component_weight, and_assoc]
    all_goals simp [embedding_data_embedding_scheme_construction.cat, multivariate_eval, cone_target_map]

theorem potential_multi_product_formula [Nonempty Ω] (R : setoid_family_abbrev κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (bool_or_finset_sum E)) (ho : ∀ k, .inl false ∈ S k)
    {R' : setoid_family_abbrev κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, extract_energy_or_flag p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.evaluated_function R' β = C.evaluated_function R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω with
  | zero =>
    rw [C.potential_invariant_under_equiv (R := R) (Equiv.prodUnique Ω _) fun p a b => by simp [h]]
    simp
  | succ q ih =>
    have : ∀ k, Nonempty (Fin (n k)) := fun k => ⟨⟨0, hn k⟩⟩
    let e := (Equiv.prodAssoc Ω (Fin (n 0)) (∀ k : Fin q, Fin (n k.succ))).trans
      ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.potential_invariant_under_equiv e (R := R') (R' := fun p => (R' p).comap e) (fun _ _ _ => Iff.rfl),
      ih (product_setoid_with_energy_constraint R (S 0) _) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        ?_,
      potential_product_formula _ _ (ho 0)]
    · congr 1
      funext i
      rw [Fin.sum_univ_succ, Fintype.card_fin]
      ring
    · rintro p ⟨⟨ω, m⟩, f⟩ ⟨⟨ω', m'⟩, f'⟩
      simp [e, h, Setoid.comap_rel, product_setoid_iff, Fin.forall_fin_succ, and_assoc]

end growth_data_sorting_network_permutation_bounds
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
