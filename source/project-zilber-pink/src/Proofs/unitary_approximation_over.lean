module

public import Proofs.teichmuller_filtration_lift

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section Over
variable {Z Z' : Type} {L : Z → filtration_pair M} {L' : Z' → filtration_pair M} {φ φ' : weighted_family M}

def Over (L : Z → filtration_pair M) (φ : weighted_family M) : Prop := ∀ ψ, (∀ z, (L z).commutes_with_all_tovs ψ) → Commute ψ φ

theorem Over.of_Over_pair (z : Z) (f : ℝ → K) : Over L ((L z).of_Over_pair f) := fun _ hψ => (hψ z f).symm
theorem Over.mul (h : Over L φ) (h' : Over L φ') : Over L (φ * φ') := fun ψ hψ =>
  (h ψ hψ).mul_right (h' ψ hψ)
theorem Over.action_preserves_membership {u : (weighted_family M)ˣ} (h : Over L u.1) : Over L u⁻¹.1 := fun ψ hψ =>
  (h ψ hψ).units_inv_right
theorem Over.over_implies_commute (keep : ∀ z z', (L z).good_matrix_predicate (L' z').up ∧ (L z).good_matrix_predicate (L' z').bounded_of_succ)
    (h : Over L φ) (h' : Over L' φ') : Commute φ φ' :=
  h' φ fun z' f => h _ fun z => filtration_pair.of_filtration_pair_tov_chain_2 (keep z z').1 (keep z z').2 f
end Over

section group_action_on_matroid
variable {p n D : ℕ} [Fact p.Prime] {L : ZMod (p ^ n) → filtration_pair M} {c c' : ℝ}

theorem _root_.entropy_decomposition_determinant.module_map_teichmuller.approximate_lift_structure.over (u : approximate_lift_structure L D c) (ξ : WittVector p K) :
    Over L (u.U ξ).1 := fun ψ hψ => (u.mapped_G_satisfies_condition ψ hψ).1 ξ
theorem _root_.entropy_decomposition_determinant.module_map_teichmuller.approximate_lift_structure.stab_of_witt_vector_component (u : approximate_lift_structure L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).is_orthogonal_at_level T) : Stab (u.U ξ).1 T := ((u.lift_matrix_invariance T h).1 ξ).1
theorem _root_.entropy_decomposition_determinant.module_map_teichmuller.approximate_lift_structure.unit_inverse_in_set (u : approximate_lift_structure L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).is_orthogonal_at_level T) : Stab (u.U ξ)⁻¹.1 T := ((u.lift_matrix_invariance T h).1 ξ).2
def _root_.entropy_decomposition_determinant.module_map_teichmuller.approximate_lift_structure.mono (u : approximate_lift_structure L D c) (h : c ≤ c') : approximate_lift_structure L D c' :=
  { u with
    cocycle_property := fun ξ ε => (u.cocycle_property ξ ε).mono (by gcongr)
    pt := fun z => (u.pt z).mono (by gcongr) }
end group_action_on_matroid

theorem stab_commute_of_idempotent {φ e : weighted_family M} (he : e * e = e) (h : Stab φ (proj_first_component e))
    (h' : Stab φ (proj_first_component (1 - e))) :
    Commute φ e := by
  have coroot_commutes_with_other_e : (1 - e) * (1 - e) = 1 - e := by noncomm_ring; rw [he]; abel
  have h1 := (support_le_idempotent_iff he).1 ((support_mul_anti_mul φ e).trans_le h)
  have h2 := (support_le_idempotent_iff coroot_commutes_with_other_e).1 ((support_mul_anti_mul φ _).trans_le h')
  have key : e * φ - e * (φ * e) = 0 := by
    rw [← neg_eq_zero, ← sub_eq_zero.2 h2]; noncomm_ring
  exact ((sub_eq_zero.1 key).trans h1).symm
section Prod
variable {σ : Type}

theorem prod_map_mul_of_commute {A : Type} [Monoid A] {f g : σ → A}
    (h : ∀ β β', β ≠ β' → Commute (g β) (f β'))
    {l : List σ} (hl : l.Nodup) :
    (l.map fun β => f β * g β).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    have hc : Commute (g b) (l.map f).prod :=
      Commute.list_prod_right _ _ (List.forall_mem_map.2 fun β hβ => h b β fun e => hb (e ▸ hβ))
    simp only [List.map_cons, List.prod_cons, ih hl, mul_assoc, hc.left_comm]
theorem stab_prod_of_stab_each {f : σ → weighted_family M} {S : M.Sub Unit} (h : ∀ β, Stab (f β) S) (l : List σ) :
    Stab (l.map f).prod S := by
  induction l with
  | nil => exact Stab.one_2 S
  | cons b l ih => simpa only [List.map_cons, List.prod_cons] using (h b).mul ih
theorem bound_prod_of_bound_each {f : σ → weighted_family M} {x : M.F} {c : ℝ} (h : ∀ β, good_shift_structure (f β) x x c)
    (l : List σ) :
    good_shift_structure (l.map f).prod x x (l.length * c) := by
  induction l with
  | nil => simpa using good_shift_structure.stab_self_zero fun a => Stab.one_2 (x.step a)
  | cons b l ih =>
    simpa [add_mul, add_comm] using (h b).mul ih
variable [Fintype σ]

def finprod_unitary_approximation_setup {A : Type} [Monoid A] (f : σ → A) : A := (Finset.univ.toList.map f).prod

theorem const_one_unitary_approximation_setup {A : Type} [Monoid A] : finprod_unitary_approximation_setup (fun _ : σ => (1 : A)) = 1 := by
  simp [finprod_unitary_approximation_setup]
variable {Z : σ → Type} {L : ∀ β, Z β → filtration_pair M}
  (keep : ∀ β β', β ≠ β' → ∀ z z', (L β z).good_matrix_predicate (L β' z').up ∧ (L β z).good_matrix_predicate (L β' z').bounded_of_succ)
include keep

theorem mul_unitary_approximation_setup {f g : σ → weighted_family M} (hf : ∀ β, Over (L β) (f β)) (hg : ∀ β, Over (L β) (g β)) :
    finprod_unitary_approximation_setup f * finprod_unitary_approximation_setup g = finprod_unitary_approximation_setup fun β => f β * g β :=
  (prod_map_mul_of_commute (fun β β' kernel_nonzero => Over.over_implies_commute (keep β β' kernel_nonzero) (hg β) (hf β'))
    (Finset.nodup_toList _)).symm
def unit_of_over (u : σ → (weighted_family M)ˣ) (hu : ∀ β, Over (L β) (u β).1) : (weighted_family M)ˣ where
  val := finprod_unitary_approximation_setup fun β => (u β).1
  inv := finprod_unitary_approximation_setup fun β => (u β)⁻¹.1
  val_inv := by simp only [mul_unitary_approximation_setup keep hu fun β => (hu β).action_preserves_membership, Units.mul_inv, const_one_unitary_approximation_setup]
  inv_val := by simp only [mul_unitary_approximation_setup keep (fun β => (hu β).action_preserves_membership) hu, Units.inv_mul, const_one_unitary_approximation_setup]
end Prod

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
