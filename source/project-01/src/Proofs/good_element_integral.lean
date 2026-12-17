module

public import Proofs.finite_cover_cost

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

private theorem equiv_relation_transitive (h : equiv_relation_entropy_decomposition_determinant S T) (h' : equiv_relation_entropy_decomposition_determinant T U) : equiv_relation_entropy_decomposition_determinant S U := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

def good_element_closure (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : finite_cover_data V, equiv_relation_entropy_decomposition_determinant w.to_function T

namespace good_element_closure

theorem to_function (z : finite_cover_data V) : good_element_closure z.to_function := ⟨z, integer_representable.Le_refl _, integer_representable.Le_refl _⟩

theorem congr (h : good_element_closure S) (e : equiv_relation_entropy_decomposition_determinant S T) : good_element_closure T := let ⟨w, hw⟩ := h; ⟨w, equiv_relation_transitive hw e⟩

theorem ne_zero_of_equiv (h : good_element_closure T) : T ≠ 0 := let ⟨w, hw⟩ := h; hw.1.project_x.ne_zero_of_equiv w.to_function_ne_zero

theorem to_function_integral (h : good_element_closure T) : Integral T := let ⟨w, hw⟩ := h; hw.2.to_function_integral w.to_function_integral

private theorem val_top_determinant_bound {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    good_element_closure (indexed_mul (X := fun i _ => Fin (n i + 1)) fun i => constant_on_finset_indicator (S i)) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨_, fun k => S (e k), fun k => n (e k)⟩,
    equiv_relation_entropy_decomposition_determinant.lift_equiv_trans (fun _ => Equiv.piCongrLeft (fun i => Fin (n i + 1)) e) fun x => ?_⟩
  rw [indexed_mul, ← e.prod_comp]
  simp only [Equiv.piCongrLeft_apply_apply]
  rfl

protected theorem indexed_mul {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, good_element_closure (T i)) : good_element_closure (indexed_mul T) := by
  choose z hz using h
  refine good_element_closure.congr ?_ ⟨integer_representable.indexed_mul fun i => (hz i).1, integer_representable.indexed_mul fun i => (hz i).2⟩
  refine (val_top_determinant_bound (fun p : Σ i, Fin (z i).m => (z p.1).S p.2) fun p => (z p.1).n p.2).congr
    (equiv_relation_entropy_decomposition_determinant.lift_equiv_trans (fun _ => Equiv.piCurry fun i j => Fin ((z i).n j + 1)) fun x => ?_)
  rw [indexed_mul, Fintype.prod_sigma]
  rfl

protected theorem power_sum_product_bound (h : good_element_closure T) (n : ℕ) : good_element_closure (power_sum_product_bound n T) := good_element_closure.indexed_mul (X := fun _ : Fin n => Y) fun _ => h

protected theorem kronecker_2 (hS : good_element_closure S) (hT : good_element_closure T) : good_element_closure (kronecker_2 S T) := by
  obtain ⟨z, hz⟩ := hS
  obtain ⟨w, hw⟩ := hT
  refine good_element_closure.congr ?_ ⟨hz.1.kronecker_2 hw.1, hz.2.kronecker_2 hw.2⟩
  exact (good_element_closure.indexed_mul fun b : Bool => to_function (cond b z w)).congr
    ⟨integer_representable.sub' (fun _ x => (x true, x false)) fun x => Fintype.prod_bool _,
      integer_representable.sub' (fun _ x b => match b with | true => x.1 | false => x.2) fun x => by
        rw [entropy_decomposition_determinant.indexed_mul, Fintype.prod_bool]
        rfl⟩

protected theorem constant_on_finset_indicator {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    good_element_closure (constant_on_finset_indicator (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine good_element_closure.congr (S := constant_on_finset_indicator (A := Fin (n + 1)) S) ?_
    ⟨card_mono_eq S (by simp [hn]), card_mono_eq S (by simp [hn])⟩
  exact ⟨⟨1, fun _ => S, fun _ => n⟩, base_case_shift_eq _⟩

end good_element_closure
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
