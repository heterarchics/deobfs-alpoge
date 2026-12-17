module

public import Proofs.padic_norm_entropy_filtration

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {U : (∀ v, Z v) → ℚ}

def good_element_closure (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : finite_cover_data V, equiv_relation_entropy_decomposition_determinant w.to_function T

namespace good_element_closure

theorem to_function (z : finite_cover_data V) : good_element_closure z.to_function := ⟨z, integer_factorizable.identity_2 _, integer_factorizable.identity_2 _⟩

theorem congr (h : good_element_closure S) (e : equiv_relation_entropy_decomposition_determinant S T) : good_element_closure T :=
  let ⟨w, h₁, h₂⟩ := h; ⟨w, h₁.trans e.1, e.2.trans h₂⟩

theorem equiv_nonzero_T (h : good_element_closure T) : T ≠ 0 :=
  let ⟨w, h₁, _⟩ := h; h₁.lift_zmod_equidistribution_approximation.equiv_nonzero_T w.nonzero_coeff_implies_total_nonzero

theorem filtration_element_integral (h : good_element_closure T) : Integral T := let ⟨w, _, h₂⟩ := h; h₂.filtration_element_integral w.filtration_element_integral

private theorem of_finite_family {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    good_element_closure (indexed_mul (X := fun i _ => Fin (n i + 1)) fun i => of_finset_x (S i)) := by
  let e := Fintype.equivFin ι
  refine ⟨⟨_, S ∘ e.symm, n ∘ e.symm⟩, equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv
    (fun _ => Equiv.piCongrLeft (fun i => Fin (n i + 1)) e.symm) fun x => ?_⟩
  exact Fintype.prod_equiv e.symm _ _ fun j => by simp

protected theorem indexed_mul {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, good_element_closure (T i)) :
    good_element_closure (indexed_mul T) := by
  choose w hw using h
  refine ((of_finite_family (fun p : Σ i, Fin (w i).m => (w p.1).S p.2) fun p => (w p.1).n p.2).congr
    (equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun _ => Equiv.piCurry fun i j => Fin ((w i).n j + 1)) fun _ => ?_)).congr
    ⟨integer_factorizable.indexed_mul fun i => (hw i).1, integer_factorizable.indexed_mul fun i => (hw i).2⟩
  exact Fintype.prod_sigma _

protected theorem nat_poly_bound_growth_bound_predicates (h : good_element_closure T) (n : ℕ) : good_element_closure (nat_poly_bound_growth_bound_predicates n T) :=
  good_element_closure.indexed_mul fun _ => h

protected theorem proj_second_component (hS : good_element_closure S) (hT : good_element_closure T) : good_element_closure (proj_second_component S T) := by
  letI : ∀ b v, Fintype (cond b (X v) (Y v)) := fun b v => by
    cases b <;> dsimp only [cond] <;> infer_instance
  refine (good_element_closure.indexed_mul (X := fun b v => cond b (X v) (Y v))
    (T := fun b => match b with | true => S | false => T) fun b => b.rec hT hS).congr
    ⟨integer_factorizable.sub' (fun _ z => (z true, z false)) fun _ => Fintype.prod_bool _,
      integer_factorizable.sub' (fun v p b => (Bool.rec p.2 p.1 b : cond b (X v) (Y v))) fun _ => by
        simp only [indexed_mul, Fintype.prod_bool]; rfl⟩

protected theorem of_finset_x {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    good_element_closure (of_finset_x (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine ((good_element_closure.to_function ⟨1, fun _ => S, fun _ => n⟩).congr
    (one_in_span (of_finset_x (A := Fin (n + 1)) S))).congr
    ⟨card_mono_eq S ?_, card_mono_eq S ?_⟩ <;> simp [hn]

end good_element_closure
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
