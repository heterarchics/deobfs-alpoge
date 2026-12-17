module
public import Proofs.iterate_max_approximation_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

private theorem primrec_recursion {σ : Type*} [Primcodable σ] {step : σ → σ} {a : σ → ℕ} {b : σ → ℕ → ℕ}
    {F : ℕ → σ → ℕ} (h0 : ∀ s, F 0 s = a s) (hs : ∀ k s, F (k + 1) s = b s (F k (step s)))
    (reduce_polynomial_identity_to_S : Primrec step) (ha : Primrec a) (hb : Primrec₂ b) : Primrec₂ F := by
  have is_match_at : Primrec fun p : ℕ × σ => step^[p.1] p.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (reduce_polynomial_identity_to_S.comp₂ Primrec₂.right)
  have hg : Primrec₂ fun (p : ℕ × σ) (q : ℕ × ℕ) => b (step^[p.1 - (q.1 + 1)] p.2) q.2 :=
    hb.comp₂ (is_match_at.comp₂ ((Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).pair (Primrec.snd.comp Primrec.fst)).to₂)
      (Primrec.snd.comp Primrec.snd).to₂
  have hG := Primrec.nat_rec (ha.comp is_match_at) hg
  have key : ∀ (k : ℕ) (s : σ) (i : ℕ), i ≤ k →
      i.rec (motive := fun _ => ℕ) (a (step^[k] s)) (fun j acc => b (step^[k - (j + 1)] s) acc) =
        F i (step^[k - i] s) := by
    intro k s i
    induction i with
    | zero => intro _; simp [h0]
    | succ i ih =>
      intro hi
      have hki : k - i = (k - (i + 1)) + 1 := by omega
      simp only [ih (by omega), hs, hki, Function.iterate_succ_apply']
  refine (hG.comp (Primrec.fst.pair Primrec.snd) Primrec.fst).of_eq fun p => ?_
  rw [key p.1 p.2 p.1 le_rfl, Nat.sub_self, Function.iterate_zero, id]

attribute [local irreducible] variable_count_bound_valuation_height_bounds_5 total_complexity_bound square_of_odd aux_bound_d height_bound_formula_def height_bound_composite

private theorem blowup_square_construction_is_primitive_recursive : Primrec triple_step :=
  (square_of_odd_primrec.comp Primrec.fst).pair ((aux_bound_d_primrec2.comp Primrec.fst
    (Primrec.fst.comp Primrec.snd)).pair (Primrec.nat_mul.comp Primrec.fst
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))))

private theorem iterate_max_is_binary_primitive_recursive : Primrec₂ iterate_max :=
  primrec_recursion (fun _ => rfl) (fun _ _ => rfl) blowup_square_construction_is_primitive_recursive primrec_triple_valuation_height_bounds_5_2
    (Primrec.nat_max.comp₂ (primrec_triple_valuation_height_bounds_5_2.comp₂ Primrec₂.left) Primrec₂.right)

private theorem iterate_max_with_increment_is_binary_primitive_recursive : Primrec₂ iterate_max_with_increment := by
  have hc : Primrec fun s : ℕ × ℕ × ℕ => height_bound_formula_def (square_of_odd s.1) (aux_bound_d s.1 s.2.1) +
      height_bound_composite (square_of_odd s.1) (aux_bound_d s.1 s.2.1 + s.2.1) := by
    have hd := square_of_odd_primrec.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ))
    have hC := aux_bound_d_primrec2.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ)) (Primrec.fst.comp Primrec.snd)
    exact Primrec.nat_add.comp (height_bound_primrec_valuation_height_bounds_5_3.comp hd hC)
      (height_bound_primrec_valuation_height_bounds_5_4.comp hd (Primrec.nat_add.comp hC (Primrec.fst.comp Primrec.snd)))
  refine primrec_recursion (b := fun s x => max (total_complexity_bound s.1 s.2.1 s.2.2) (x +
      (height_bound_formula_def (square_of_odd s.1) (aux_bound_d s.1 s.2.1) +
        height_bound_composite (square_of_odd s.1) (aux_bound_d s.1 s.2.1 + s.2.1))))
    (fun _ => rfl) (fun _ _ => by simp only [iterate_max_with_increment, Nat.add_assoc]) blowup_square_construction_is_primitive_recursive primrec_triple_valuation_height_bounds_5_3
    (Primrec.nat_max.comp₂ (primrec_triple_valuation_height_bounds_5_3.comp₂ Primrec₂.left)
      (Primrec.nat_add.comp₂ Primrec₂.right (hc.comp₂ Primrec₂.left)))

private theorem primrec_succ_second_component : Primrec fun t : ℕ × ℕ × ℕ => (t.1, t.2.1 + 1, t.2.2) :=
  Primrec.fst.pair ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))

theorem primrec_opaque_triple_fn_a : Primrec (fun t : ℕ × ℕ × ℕ => def_a_iterate_max_bound t.1 t.2.1 t.2.2) :=
  iterate_max_is_binary_primitive_recursive.comp Primrec.fst primrec_succ_second_component

theorem primrec_opaque_triple_fn_b : Primrec (fun t : ℕ × ℕ × ℕ => def_b_iterate_max_with_increment_bound t.1 t.2.1 t.2.2) :=
  iterate_max_with_increment_is_binary_primitive_recursive.comp Primrec.fst primrec_succ_second_component

end valuation_height_bounds_4
