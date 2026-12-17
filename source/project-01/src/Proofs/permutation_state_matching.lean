module

public import Proofs.module_valuation_condition
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma projection_preserves_submodule (α : Type) [Fintype α] : ∃ c : Equiv.Perm α, ∀ (β : Type) (f : α → β), (∀ a, f a = f (c a)) →
    ∀ a b, f a = f b := by
  obtain ⟨c, h, -⟩ := (univ : Finset α).exists_cycleOn
  refine ⟨c, fun β f hf a b => ?_⟩
  obtain ⟨n, -, rfl⟩ := h.exists_pow_eq (mem_univ a) (mem_univ b)
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hf, ih]

lemma exists_perm_preserving_v {Y Z : Type} [Fintype Y] (v : Y → Z) : ∃ σ : Equiv.Perm Y, (∀ p, v (σ p) = v p) ∧
    ∀ (β : Type) (w : Y → β), (∀ p, w p = w (σ p)) → ∀ p q, v q = v p → w p = w q := by
  choose c hc using fun z => projection_preserves_submodule {p // v p = z}
  refine ⟨(Equiv.sigmaFiberEquiv v).permCongr (Equiv.Perm.sigmaCongrRight c), fun p => (c (v p) ⟨p, rfl⟩).2,
    fun β w h p q e => hc (v p) _ (fun q => w q) (fun ⟨q, e⟩ => ?_) ⟨p, rfl⟩ ⟨q, e⟩⟩
  generalize v p = z at e
  subst e
  exact h q

abbrev good_data_structure_homogeneous_approximation_4 (C A Pl U : Type) := C × A ⊕ Option (Pl ⊕ U)

namespace good_data_structure_homogeneous_approximation_4
variable {C A Pl U : Type} {T T' l : ℕ} (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) (arg : C → A → bool_vec T × (Pl ⊕ U))

def family_restrict_to_inr : good_data_structure_homogeneous_approximation_4 C A Pl U → Option (Pl ⊕ U) := Sum.elim (fun p => some (arg p.1 p.2).2) id
def sqrt_2 : good_data_structure_homogeneous_approximation_4 C A Pl U → bool_vec T' := Sum.elim (fun p => (ε.symm (arg p.1 p.2).1).1) 0
def primrec_mod_three (ρ : Equiv.Perm A) : Equiv.Perm (good_data_structure_homogeneous_approximation_4 C A Pl U) := ((Equiv.refl C).prodCongr ρ).sumCongr (.refl _)
def succ_from_bound : good_data_structure_homogeneous_approximation_4 C A Pl U × bool_vec T' → Option A → Option (Option (Pl × bool_vec T'))
  | (.inl _, _), _ => some none
  | (.inr (some (.inl o)), g), none => some (some (o, g))
  | (.inr (some (.inr _)), _), none => some none
  | (.inr none, _), none => none
  | (.inr _, _), some _ => none

lemma unique_preimage_of_pl_pair (o : Pl × bool_vec T') :
    ∃! p : (good_data_structure_homogeneous_approximation_4 C A Pl U × bool_vec T') × Option A, succ_from_bound p.1 p.2 = some (some o) := by
  refine ⟨((.inr (some (.inl o.1)), o.2), none), rfl, ?_⟩
  rintro ⟨⟨c | _ | p | p, g⟩, _ | i⟩ <;> simp [succ_from_bound]
  rintro rfl
  simp

variable (x : Pl × bool_vec T' → galois_setting l)
def eval_option_pl_u (u : bool_vec T → U → F) : Option (Pl ⊕ U) → bool_vec T' → galois_setting l
  | none, _ => 0
  | some (.inl o), g => x (o, g)
  | some (.inr j), g => fun q => u (ε (g, q)) j
def eval_state_grade (u : bool_vec T → U → F) (p : good_data_structure_homogeneous_approximation_4 C A Pl U) (g : bool_vec T') : galois_setting l := eval_option_pl_u ε x u (family_restrict_to_inr arg p) (g + sqrt_2 ε arg p)
def combine_functions (u : bool_vec T → U → F) : good_data_structure_homogeneous_approximation_4 C A Pl U × bool_vec T' → Option A → galois_setting l
  | (p, g), none => eval_state_grade ε arg x u p g
  | (.inl c, g), some r => eval_state_grade ε arg x u (.inl (c.1, r)) g
  | (.inr _, _), some _ => 0

structure valid_construction (σ : Equiv.Perm (good_data_structure_homogeneous_approximation_4 C A Pl U)) (ρ : Equiv.Perm A) (a : good_data_structure_homogeneous_approximation_4 C A Pl U × bool_vec T' → Option A → galois_setting l) :
    Prop where
  sat : ∀ v i, truncation_cone_approximation x (succ_from_bound v i) (a v i)
  own : ∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none
  var : ∀ p g, a (p, g) none = a (σ p, g + (sqrt_2 ε arg p - sqrt_2 ε arg (σ p))) none
  fac : ∀ p g r, a (p, g) (some r) = a (primrec_mod_three ρ p, g) (some r)

variable {σ : Equiv.Perm (good_data_structure_homogeneous_approximation_4 C A Pl U)} {ρ : Equiv.Perm A}
lemma eval_state_injective : (combine_functions ε arg x).Injective := fun u u' e => by
  ext G j
  simpa [combine_functions, eval_state_grade, eval_option_pl_u, family_restrict_to_inr, sqrt_2] using congrFun₃ e (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2

lemma sat_of_sigma_invariant_arg (s1 : ∀ p, family_restrict_to_inr arg (σ p) = family_restrict_to_inr arg p) (u : bool_vec T → U → F) : valid_construction ε arg x σ ρ (combine_functions ε arg x u) where
  sat := by rintro ⟨c | _ | p | p, g⟩ (_ | i) <;> simp [succ_from_bound, truncation_cone_approximation, combine_functions, eval_state_grade, eval_option_pl_u, family_restrict_to_inr, sqrt_2]
  own c t g := rfl
  var p g := by simp only [combine_functions, eval_state_grade, s1, add_assoc, sub_add_cancel]
  fac := by rintro (c | c) g r <;> rfl

variable {ε arg x} in
lemma valid_construction.sat_unique_fixed_point {a} (h : valid_construction ε arg x σ ρ a)
    (s2 : ∀ (β : Type) (w : good_data_structure_homogeneous_approximation_4 C A Pl U → β), (∀ p, w p = w (σ p)) → ∀ p q, family_restrict_to_inr arg q = family_restrict_to_inr arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') :
    a = combine_functions ε arg x fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2 := by
  generalize hu : (fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2) = u
  have k : ∀ p g, a (p, g) none = good_data_structure_homogeneous_approximation_4.eval_state_grade ε arg x u p g := fun p g => by
    have e1 := s2 _ (fun q => a (q, g + sqrt_2 ε arg p - sqrt_2 ε arg q) none)
      (fun q => by rw [h.var]; congr 2; abel) p (.inr (family_restrict_to_inr arg p)) rfl
    simp only [add_sub_cancel_right, show sqrt_2 ε arg (.inr (family_restrict_to_inr arg p)) = 0 from rfl, sub_zero] at e1
    have e2 := h.sat (.inr (family_restrict_to_inr arg p), g + sqrt_2 ε arg p) none
    rw [e1, good_data_structure_homogeneous_approximation_4.eval_state_grade]
    generalize family_restrict_to_inr arg p = v at e2 ⊢
    rcases v with _ | o | j
    exacts [e2, e2, by ext q; simp [eval_option_pl_u, ← hu]]
  ext1 ⟨p, g⟩
  ext1 i
  rcases i with _ | r
  · exact k p g
  rcases p with ⟨c, t⟩ | v
  · exact (r2 _ (fun t => a (.inl (c, t), g) (some r)) (fun t => h.fac _ g r) t r).trans ((h.own c r g).trans (k _ g))
  · have := h.sat (.inr v, g) (some r)
    rcases v with _ | o | j <;> exact this

variable [Fintype C] [Fintype A] [Fintype Pl] [Fintype U]
lemma sum_reindexing_lemma (s1 : ∀ p, family_restrict_to_inr arg (σ p) = family_restrict_to_inr arg p)
    (s2 : ∀ (β : Type) (w : good_data_structure_homogeneous_approximation_4 C A Pl U → β), (∀ p, w p = w (σ p)) → ∀ p q, family_restrict_to_inr arg q = family_restrict_to_inr arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (Φ : (good_data_structure_homogeneous_approximation_4 C A Pl U × bool_vec T' → Option A → galois_setting l) → weight_data) :
    ∑ u, Φ (combine_functions ε arg x u) = ∑ a, is_unit_of_is_unit_submodule (valid_construction ε arg x σ ρ a) * Φ a :=
  Fintype.sum_of_injective _ (eval_state_injective ε arg x) _ _
    (fun a ha => by rw [indicator_of_false fun h => ha ⟨_, (h.sat_unique_fixed_point s2 r2).symm⟩, zero_mul])
    fun u => by rw [indicator_of_true (sat_of_sigma_invariant_arg ε arg x s1 u), one_mul]

lemma product_reindexing_identity_state_evaluation_encoding_2 (φ : C → (A → F) → weight_data) (t₀ : A) (u : bool_vec T → U → F) :
    ∏ g, ∏ c, ∏ q, φ c (fun r => combine_functions ε arg x u (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2)) =
      ∏ G, ∏ c, φ c fun r => Sum.elim (fun o => x (o, (ε.symm (G + (arg c r).1)).1) (ε.symm (G + (arg c r).1)).2)
        (u (G + (arg c r).1)) (arg c r).2 := by
  rw [← ε.toEquiv.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => prod_comm.trans ?_
  refine prod_congr rfl fun q _ => prod_congr rfl fun c _ => congrArg _ (funext fun r => ?_)
  have : ε (g + (ε.symm (arg c r).1).1, q + (ε.symm (arg c r).1).2) = ε (g, q) + (arg c r).1 := by
    rw [← Prod.mk_add_mk, map_add, ε.apply_symm_apply]
  rcases e : (arg c r).2 with o | o <;> simp [combine_functions, eval_state_grade, eval_option_pl_u, family_restrict_to_inr, sqrt_2, e, this]

end good_data_structure_homogeneous_approximation_4
end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
