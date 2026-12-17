module

public import Proofs.witt_filtration_zeta_map

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section Over
variable {Z Z' : Type} {L : Z → filtration_pair M} {L' : Z' → filtration_pair M} {φ φ' : weighted_family M}

def Over (L : Z → filtration_pair M) (φ : weighted_family M) : Prop := ∀ ψ, (∀ z, (L z).commutes_with_all_tovs ψ) → Commute ψ φ

theorem Over.over_of_apply (z : Z) (f : ℝ → K) : Over L ((L z).over_of_apply f) := fun _ h => (h z f).symm
theorem Over.mul (h : Over L φ) (h' : Over L φ') : Over L (φ * φ') := fun ψ hψ => (h ψ hψ).mul_right (h' ψ hψ)
theorem Over.analytic_family_inv {u : (weighted_family M)ˣ} (h : Over L u.1) : Over L u⁻¹.1 := fun ψ hψ => (h ψ hψ).units_inv_right

theorem Over.over_commute (keep : ∀ z z', (L z).good_matrix_predicate (L' z').up ∧ (L z).good_matrix_predicate (L' z').eval_composed_with_w_nonzero) (h : Over L φ)
    (h' : Over L' φ') : Commute φ φ' :=
  h' φ fun z' f => h _ fun z => filtration_pair.mem_of_stab_up_down_and_function (keep z z').1 (keep z z').2 f
end Over

section group_action_on_matroid
variable {p n D : ℕ} [Fact p.Prime] {L : ZMod (p ^ n) → filtration_pair M} {c c' : ℝ}

theorem _root_.entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_data.over (u : unitary_approximation_data L D c) (ξ : WittVector p K) : Over L (u.U ξ).1 :=
  fun ψ h => (u.cond_exp_invariant_under_equivalence ψ h).1 ξ

theorem _root_.entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_data.stab_of_U (u : unitary_approximation_data L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).is_orthogonal_at_level T) : Stab (u.U ξ).1 T := ((u.stab_u T h).1 ξ).1

theorem _root_.entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_data.stab_of_U_inv (u : unitary_approximation_data L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).is_orthogonal_at_level T) : Stab (u.U ξ)⁻¹.1 T := ((u.stab_u T h).1 ξ).2

def _root_.entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_data.mono (u : unitary_approximation_data L D c) (h : c ≤ c') : unitary_approximation_data L D c' :=
  { u with
    conjugation_element_witt_ring_over_predicate_3 := fun ξ ε => (u.conjugation_element_witt_ring_over_predicate_3 ξ ε).mono (by gcongr)
    pt := fun z => (u.pt z).mono (by gcongr) }
end group_action_on_matroid

theorem stab_idempotent_commute {φ e : weighted_family M} (he : e * e = e) (h : Stab φ (sub_of_unit e)) (h' : Stab φ (sub_of_unit (1 - e))) :
    Commute φ e := by
  have h₁ : e * (φ * e) = φ * e := (support_le_idempotent_iff he).1 ((support_mul_anti_mul φ e).trans_le h)
  have h₂ : (1 - e) * (φ * (1 - e)) = φ * (1 - e) :=
    (support_le_idempotent_iff (IsIdempotentElem.one_sub he)).1 ((support_mul_anti_mul φ _).trans_le h')
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, h₁, sub_eq_zero] at h₂
  exact h₂.symm

section Prod
variable {σ : Type}

theorem prod_interleave {A : Type} [Monoid A] {f g : σ → A} (h : ∀ β β', β ≠ β' → Commute (g β) (f β'))
    {l : List σ} (hl : l.Nodup) : (l.map fun β => f β * g β).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have cond_exp_invariant_under_equivalence : Commute (g β) (l.map f).prod := Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      exact h β β' fun e => hβ (e ▸ hβ')
    simp only [List.map_cons, List.prod_cons, ih hl]
    rw [mul_assoc, ← mul_assoc (g β), cond_exp_invariant_under_equivalence.eq, mul_assoc, mul_assoc]

theorem stab_prod_of_list {f : σ → weighted_family M} {S : M.Sub Unit} (h : ∀ β, Stab (f β) S) (l : List σ) :
    Stab (l.map f).prod S := by
  induction l with
  | nil => exact .one_2 S
  | cons β l ih => exact (h β).mul ih

theorem bound_prod_of_list {f : σ → weighted_family M} {x : M.F} {c : ℝ} (h : ∀ β, good_shift_structure (f β) x x c) (l : List σ) :
    good_shift_structure (l.map f).prod x x (l.length * c) := by
  induction l with
  | nil => simpa using good_shift_structure.zero_of_stab fun a => Stab.one_2 (x.step a)
  | cons β l ih => simpa [add_mul, add_comm] using (h β).mul ih

variable [Fintype σ]

def finprod_unitary_approximation_setup {A : Type} [Monoid A] (f : σ → A) : A := (Finset.univ.toList.map f).prod

theorem finprod_one_2 {A : Type} [Monoid A] : finprod_unitary_approximation_setup (fun _ : σ => (1 : A)) = 1 := by simp [finprod_unitary_approximation_setup]

variable {Z : σ → Type} {L : ∀ β, Z β → filtration_pair M}
  (keep : ∀ β β', β ≠ β' → ∀ z z', (L β z).good_matrix_predicate (L β' z').up ∧ (L β z).good_matrix_predicate (L β' z').eval_composed_with_w_nonzero)
include keep

theorem finprod_mul {f g : σ → weighted_family M} (hf : ∀ β, Over (L β) (f β)) (hg : ∀ β, Over (L β) (g β)) :
    finprod_unitary_approximation_setup f * finprod_unitary_approximation_setup g = finprod_unitary_approximation_setup fun β => f β * g β :=
  (prod_interleave (fun β β' h => (hg β).over_commute (keep β β' h) (hf β')) (Finset.nodup_toList _)).symm

def unit_of_over (u : σ → (weighted_family M)ˣ) (hu : ∀ β, Over (L β) (u β).1) : (weighted_family M)ˣ where
  val := finprod_unitary_approximation_setup fun β => (u β).1
  inv := finprod_unitary_approximation_setup fun β => (u β)⁻¹.1
  val_inv := by simp only [finprod_mul keep hu fun β => (hu β).analytic_family_inv, Units.mul_inv, finprod_one_2]
  inv_val := by simp only [finprod_mul keep (fun β => (hu β).analytic_family_inv) hu, Units.inv_mul, finprod_one_2]
end Prod

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
