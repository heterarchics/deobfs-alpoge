module
public import Proofs.compressed_representation_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.theory_with_continuous_lub
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent

variable {O P Q G J J' : Type}

abbrev map_submodule_by_linear [Fintype O] (φ : O → Option P) (v : O → F) (p : P) : F := exists_structure_with_range_property (fun _ => 1) φ v (some p)

def injective_on_some (φ : O → Option P) : Prop := ∀ a b p, φ a = some p → φ b = some p → a = b

section
variable [Fintype O] {φ : O → Option P} {v : O → F} {p : P}

lemma select_as_sum (φ : O → Option P) (v : O → F) (p : P) : map_submodule_by_linear φ v p = ∑ o, lift_equiv (φ o = some p) * v o := by
  simp [map_submodule_by_linear, exists_structure_with_range_property]

lemma lookup_some_eq_value (h : injective_on_some φ) {o : O} (e : φ o = some p) : map_submodule_by_linear φ v p = v o := by
  rw [select_as_sum, sum_eq_single o (fun b _ hb => by rw [negative_eq_zero (fun e' => hb (h _ _ _ e' e)), zero_mul]) (by simp)]
  rw [positive_eq_one e, one_mul]

lemma lookup_none_eq_zero (e : ∀ o, φ o ≠ some p) : map_submodule_by_linear φ v p = 0 := by
  rw [select_as_sum]
  exact sum_eq_zero fun o _ => by rw [negative_eq_zero (e o), zero_mul]

lemma lookup_one_implies_exists (e : map_submodule_by_linear φ v p = 1) : ∃ o, φ o = some p := by
  by_contra hn
  exact zero_ne_one ((lookup_none_eq_zero fun o ho => hn ⟨o, ho⟩).symm.trans e)

lemma lookup_congr_of_equiv_keys {φ' : O → Option Q} {q : Q} (e : ∀ o, φ o = some p ↔ φ' o = some q) : map_submodule_by_linear φ v p = map_submodule_by_linear φ' v q := by
  rw [select_as_sum, select_as_sum]
  exact sum_congr rfl fun o _ => by rw [prop_to_field_indicator_iff (e o)]

lemma lookup_bind_composition [Fintype P] (φ : O → Option P) (ψ : P → Option Q) (v : O → F) (q : Q) :
    map_submodule_by_linear ψ (map_submodule_by_linear φ v) q = map_submodule_by_linear (fun o => (φ o).bind ψ) v q := by
  simp only [select_as_sum, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [← sum_mul]
  congr 1
  rcases φ o with _ | p₀
  · simp
  · rw [sum_eq_single p₀ (fun b _ hb => by rw [negative_eq_zero (p := some p₀ = some b) (by simpa using Ne.symm hb), mul_zero]) (by simp)]
    simp
end

def complement_mul_mu (Ψ : O → Option (G × (J ⊕ P))) (o : O) : Option (G × J) :=
  (Ψ o).bind fun p => p.2.elim (fun s => some (p.1, s)) fun _ => none

lemma inl_injection_iff {Ψ : O → Option (G × (J ⊕ P))} {o : O} {p : G × J} : complement_mul_mu Ψ o = some p ↔ Ψ o = some (p.1, .inl p.2) := by
  unfold complement_mul_mu
  rcases Ψ o with _ | ⟨g, s | j⟩ <;> simp [Prod.ext_iff]

lemma injective_on_some.complement_mul_mu {Ψ : O → Option (G × (J ⊕ P))} (h : injective_on_some Ψ) : injective_on_some (complement_mul_mu Ψ) := by
  intro a b p ha hb
  rw [inl_injection_iff] at ha hb
  exact h a b _ ha hb

def swap_sum_components (Ψ : O → Option (G × (J ⊕ P))) (ker_cod_restrict : G × J → Option (G × Q)) (o : O) : Option (G × (Q ⊕ P)) :=
  (Ψ o).bind fun p => p.2.elim (fun s => (ker_cod_restrict (p.1, s)).map (Prod.map id .inl)) fun j => some (p.1, .inr j)

section
variable {Ψ : O → Option (G × (J ⊕ P))} {ker_cod_restrict : G × J → Option (G × Q)} {o : O} {g : G}

lemma inl_iff_bind {q : Q} : swap_sum_components Ψ ker_cod_restrict o = some (g, .inl q) ↔ (complement_mul_mu Ψ o).bind ker_cod_restrict = some (g, q) := by
  unfold swap_sum_components complement_mul_mu
  rcases Ψ o with _ | ⟨g', s | j⟩ <;> simp

lemma inr_iff_original {j : P} : swap_sum_components Ψ ker_cod_restrict o = some (g, .inr j) ↔ Ψ o = some (g, .inr j) := by
  unfold swap_sum_components
  rcases Ψ o with _ | ⟨g', s | j'⟩ <;> simp

lemma injective_on_some.swap_sum_components (h : injective_on_some Ψ) (h' : injective_on_some ker_cod_restrict) : injective_on_some (swap_sum_components Ψ ker_cod_restrict) := by
  rintro a b ⟨g, q | j⟩ ha hb
  · rw [inl_iff_bind, Option.bind_eq_some_iff] at ha hb
    obtain ⟨x, hx, hx'⟩ := ha
    obtain ⟨y, hy, hy'⟩ := hb
    obtain rfl := h' _ _ _ hx' hy'
    exact h.complement_mul_mu a b _ hx hy
  · rw [inr_iff_original] at ha hb
    exact h _ _ _ ha hb

lemma ne_none (h : Ψ o ≠ none) (h' : ∀ p, complement_mul_mu Ψ o = some p → ker_cod_restrict p ≠ none) : swap_sum_components Ψ ker_cod_restrict o ≠ none := by
  obtain ⟨⟨g', s | j⟩, e⟩ := Option.ne_none_iff_exists'.mp h
  · obtain ⟨r, scaled_lambda⟩ := Option.ne_none_iff_exists'.mp (h' (g', s) (inl_injection_iff.mpr e))
    simp [swap_sum_components, e, scaled_lambda]
  · simp [swap_sum_components, e]

variable [Fintype O] [Fintype G] [Fintype J] (v : O → F)
lemma lookup_inl (q : Q) : map_submodule_by_linear (swap_sum_components Ψ ker_cod_restrict) v (g, .inl q) = map_submodule_by_linear ker_cod_restrict (map_submodule_by_linear (complement_mul_mu Ψ) v) (g, q) := by
  rw [lookup_bind_composition]
  exact lookup_congr_of_equiv_keys fun o => inl_iff_bind
lemma lookup_inr (j : P) : map_submodule_by_linear (swap_sum_components Ψ ker_cod_restrict) v (g, .inr j) = map_submodule_by_linear Ψ v (g, .inr j) := by
  exact lookup_congr_of_equiv_keys fun o => inr_iff_original
lemma lookup_eq_inl (p : G × J) : map_submodule_by_linear (complement_mul_mu Ψ) v p = map_submodule_by_linear Ψ v (p.1, .inl p.2) := by
  exact lookup_congr_of_equiv_keys fun o => inl_injection_iff
end

def eq_on_X_from_aeq {T : ℕ} (d : P → bool_vec T) (φ : bool_vec T → J → Option P) (o : bool_vec T × J) : Option (bool_vec T × P) :=
  (φ o.1 o.2).map fun p => (o.1 + d p, p)

section
variable {T : ℕ} {d : P → bool_vec T} {φ : bool_vec T → J → Option P}
lemma weierstrass_p_global_equality {o : bool_vec T × J} {p : bool_vec T × P} : eq_on_X_from_aeq d φ o = some p ↔ φ o.1 o.2 = some p.2 ∧ o.1 + d p.2 = p.1 := by
  unfold eq_on_X_from_aeq
  rcases φ o.1 o.2 with _ | r
  · simp
  · simp only [Option.map_some, Option.some.injEq, Prod.ext_iff]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨rfl, h1⟩
    · rintro ⟨rfl, h1⟩
      exact ⟨h1, rfl⟩

lemma injective_on_some.eq_on_X_from_aeq (h : ∀ g, injective_on_some (φ g)) : injective_on_some (eq_on_X_from_aeq d φ) := by
  intro a b p ha hb
  rw [weierstrass_p_global_equality] at ha hb
  have e1 : a.1 = b.1 := add_right_cancel (ha.2.trans hb.2.symm)
  have e2 : a.2 = b.2 := h b.1 _ _ _ (by rw [← e1]; exact ha.1) hb.1
  exact Prod.ext e1 e2

lemma fiber_sum_decomposition_solver_encoding_properties [Fintype J] (v : bool_vec T × J → F) (g : bool_vec T) (p : P) :
    map_submodule_by_linear (eq_on_X_from_aeq d φ) v (g + d p, p) = map_submodule_by_linear (φ g) (fun a => v (g, a)) p := by
  rw [select_as_sum, select_as_sum, Fintype.sum_prod_type, sum_eq_single g]
  · refine sum_congr rfl fun a _ => ?_
    congr 1
    exact prop_to_field_indicator_iff (by rw [weierstrass_p_global_equality]; simp)
  · intro x _ hx
    refine sum_eq_zero fun a _ => ?_
    rw [negative_eq_zero, zero_mul]
    rw [weierstrass_p_global_equality]
    rintro ⟨-, e⟩
    exact hx (by simpa using e)
  · simp
end

end
end entropy_decomposition_determinant.circuit_complexity_encoding.theory_with_continuous_lub
