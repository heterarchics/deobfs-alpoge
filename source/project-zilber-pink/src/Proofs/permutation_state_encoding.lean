module

public import Proofs.forcing_valuation_places
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma perm_constant_on_fibers (α : Type) [Fintype α] : ∃ c : Equiv.Perm α,
    ∀ (β : Type) (f : α → β), (∀ a, f a = f (c a)) →
    ∀ a b, f a = f b := by
  obtain ⟨c, hc, -⟩ := (univ : Finset α).exists_cycleOn
  refine ⟨c, fun β f hf a b => ?_⟩
  obtain ⟨n, -, rfl⟩ := hc.exists_pow_eq (mem_univ a) (mem_univ b)
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hf, ih]

lemma perm_preserves_value_equality {Y Z : Type} [Fintype Y] (v : Y → Z) : ∃ σ : Equiv.Perm Y, (∀ p, v (σ p) = v p) ∧
    ∀ (β : Type) (w : Y → β), (∀ p, w p = w (σ p)) → ∀ p q, v q = v p → w p = w q := by
  choose c hc using fun z : Z => perm_constant_on_fibers {p // v p = z}
  refine ⟨(Equiv.sigmaFiberEquiv v).permCongr (Equiv.Perm.sigmaCongrRight c), fun p => (c _ _).2,
    fun β w hw p q hq => ?_⟩
  have key z (s t : {p // v p = z}) : w s = w t :=
    hc z β (fun s => w s.1) (by rintro ⟨y, rfl⟩; exact hw y) s t
  exact key _ ⟨p, rfl⟩ ⟨q, hq⟩

abbrev state_type_bounded_approximation_arrays (C A Pl U : Type) := C × A ⊕ Option (Pl ⊕ U)

namespace state_type_bounded_approximation_arrays
variable {C A Pl U : Type} {T T' l : ℕ} (ε : bool_vec T' × bool_vec l ≃+ bool_vec T)
  (arg : C → A → bool_vec T × (Pl ⊕ U))

def extract_pl_or_u : state_type_bounded_approximation_arrays C A Pl U → Option (Pl ⊕ U) := Sum.elim (fun p => some (arg p.1 p.2).2) id
def identity_lift_in_equivalence_class : state_type_bounded_approximation_arrays C A Pl U → bool_vec T' := Sum.elim (fun p => (ε.symm (arg p.1 p.2).1).1) 0
def compose_power_map (ρ : Equiv.Perm A) : Equiv.Perm (state_type_bounded_approximation_arrays C A Pl U) :=
  ((Equiv.refl C).prodCongr ρ).sumCongr (.refl _)
def approx_star : state_type_bounded_approximation_arrays C A Pl U × bool_vec T' → Option A → Option (Option (Pl × bool_vec T'))
  | (.inl _, _), _ => some none
  | (.inr (some (.inl o)), g), none => some (some (o, g))
  | (.inr (some (.inr _)), _), none => some none
  | (.inr none, _), none => none
  | (.inr _, _), some _ => none

lemma unique_preimage_under_encoding (o : Pl × bool_vec T') :
    ∃! p : (state_type_bounded_approximation_arrays C A Pl U × bool_vec T') × Option A, approx_star p.1 p.2 = some (some o) := by
  refine ⟨((.inr (some (.inl o.1)), o.2), none), rfl, ?_⟩
  rintro ⟨⟨(_ | (_ | (_ | _))), g⟩, _ | _⟩ h <;> simp [approx_star] at h
  subst h; rfl

variable (x : Pl × bool_vec T' → boolean_formula l)
def log_ratio_expr (u : bool_vec T → U → F) : Option (Pl ⊕ U) → bool_vec T' → boolean_formula l
  | none, _ => 0
  | some (.inl o), g => x (o, g)
  | some (.inr j), g => fun q => u (ε (g, q)) j
def conditional_permutation (u : bool_vec T → U → F) (p : state_type_bounded_approximation_arrays C A Pl U) (g : bool_vec T') : boolean_formula l :=
  log_ratio_expr ε x u (extract_pl_or_u arg p) (g + identity_lift_in_equivalence_class ε arg p)
def combine_functions (u : bool_vec T → U → F) : state_type_bounded_approximation_arrays C A Pl U × bool_vec T' → Option A → boolean_formula l
  | (p, g), none => conditional_permutation ε arg x u p g
  | (.inl c, g), some r => conditional_permutation ε arg x u (.inl (c.1, r)) g
  | (.inr _, _), some _ => 0

structure invariant_function_structure (σ : Equiv.Perm (state_type_bounded_approximation_arrays C A Pl U)) (ρ : Equiv.Perm A)
    (a : state_type_bounded_approximation_arrays C A Pl U × bool_vec T' → Option A → boolean_formula l) :
    Prop where
  sat : ∀ v i, truncation_cone_approximation x (approx_star v i) (a v i)
  own : ∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none
  var : ∀ p g, a (p, g) none = a (σ p, g + (identity_lift_in_equivalence_class ε arg p - identity_lift_in_equivalence_class ε arg (σ p))) none
  fac : ∀ p g r, a (p, g) (some r) = a (compose_power_map ρ p, g) (some r)

variable {σ : Equiv.Perm (state_type_bounded_approximation_arrays C A Pl U)} {ρ : Equiv.Perm A}
lemma arg_map_injective : (combine_functions ε arg x).Injective := by
  intro u u' h
  funext G j
  simpa [combine_functions, conditional_permutation, log_ratio_expr, extract_pl_or_u, identity_lift_in_equivalence_class] using
    congr($h (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2)

lemma constructed_function_satisfies_invariance (s1 : ∀ p, extract_pl_or_u arg (σ p) = extract_pl_or_u arg p) (u : bool_vec T → U → F) :
    invariant_function_structure ε arg x σ ρ (combine_functions ε arg x u) :=
  ⟨by rintro ⟨(_ | (_ | (_ | _))), g⟩ (_ | _) <;> simp [truncation_cone_approximation, approx_star, combine_functions, conditional_permutation, log_ratio_expr, extract_pl_or_u, identity_lift_in_equivalence_class],
    fun _ _ _ => rfl, fun p g => by simp only [combine_functions, conditional_permutation, s1, add_assoc, sub_add_cancel],
    fun p g r => by cases p <;> rfl⟩

variable {ε arg x} in
lemma invariant_function_structure.invariant_function_unique_form {a} (h : invariant_function_structure ε arg x σ ρ a)
    (s2 : ∀ (β : Type) (w : state_type_bounded_approximation_arrays C A Pl U → β), (∀ p, w p = w (σ p)) →
      ∀ p q, extract_pl_or_u arg q = extract_pl_or_u arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') :
    a = combine_functions ε arg x fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2 := by
  set u := fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2
  have boolean_component_weight v g' : a (.inr v, g') none = log_ratio_expr ε x u v g' := by
    have := h.sat (.inr v, g') none
    rcases v with _ | (_ | _) <;> simpa [truncation_cone_approximation, approx_star, log_ratio_expr, u] using this
  have hnone p g : a (p, g) none = state_type_bounded_approximation_arrays.conditional_permutation ε arg x u p g := by
    have e := congrFun (s2 _ (fun q g' => a (q, g' - identity_lift_in_equivalence_class ε arg q) none)
      (fun q => funext fun g' => by rw [h.var q]; congr 3; abel) p (.inr (extract_pl_or_u arg p)) rfl)
      (g + identity_lift_in_equivalence_class ε arg p)
    simp [identity_lift_in_equivalence_class] at e
    rw [e, boolean_component_weight]; rfl
  ext ⟨p, g⟩ (_ | r) : 2
  · exact hnone p g
  rcases p with ⟨c, t⟩ | v
  · rw [r2 _ (fun t' => a (.inl (c, t'), g) (some r)) (fun t' => h.fac _ g r) t r,
      h.own, hnone]; rfl
  · simpa [truncation_cone_approximation, approx_star, combine_functions] using h.sat (.inr v, g) (some r)

variable [Fintype C] [Fintype A] [Fintype Pl] [Fintype U]
lemma sum_over_consistent_maps_decomposition (s1 : ∀ p, extract_pl_or_u arg (σ p) = extract_pl_or_u arg p)
    (s2 : ∀ (β : Type) (w : state_type_bounded_approximation_arrays C A Pl U → β), (∀ p, w p = w (σ p)) →
      ∀ p q, extract_pl_or_u arg q = extract_pl_or_u arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (Φ : (state_type_bounded_approximation_arrays C A Pl U × bool_vec T' → Option A → boolean_formula l) → p_adic_condition) :
    ∑ u, Φ (combine_functions ε arg x u) = ∑ a, lift_equiv (invariant_function_structure ε arg x σ ρ a) * Φ a := by
  refine Fintype.sum_of_injective _ (arg_map_injective ε arg x) _ _
    (fun a ha => by rw [negative_eq_zero fun hc => ha ⟨_, (hc.invariant_function_unique_form s2 r2).symm⟩, zero_mul])
    fun u => by rw [positive_eq_one (constructed_function_satisfies_invariance ε arg x s1 u), one_mul]

lemma product_reindexing_identity_state_evaluation_encoding_3 (φ : C → (A → F) → p_adic_condition) (t₀ : A) (u : bool_vec T → U → F) :
    ∏ g, ∏ c, ∏ q, φ c (fun r => combine_functions ε arg x u (.inl (c, t₀), g) (some r)
      (q + (ε.symm (arg c r).1).2)) =
      ∏ G, ∏ c, φ c fun r =>
        Sum.elim (fun o => x (o, (ε.symm (G + (arg c r).1)).1) (ε.symm (G + (arg c r).1)).2)
        (u (G + (arg c r).1)) (arg c r).2 := by
  rw [← ε.toEquiv.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun q _ => prod_congr rfl fun c _ => ?_
  congr 1; funext r
  have e2 a : ε (g + (ε.symm a).1, q + (ε.symm a).2) = ε (g, q) + a := by simp [← Prod.mk_add_mk]
  rcases hh : (arg c r).2 with o | j <;> simp [combine_functions, conditional_permutation, log_ratio_expr, extract_pl_or_u, identity_lift_in_equivalence_class, hh, map_add, e2]

end state_type_bounded_approximation_arrays
end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
