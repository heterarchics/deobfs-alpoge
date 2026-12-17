import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization
import Proofs.frame_derivative_root
import Proofs.valuation_residue_approximation

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem norm_factorization_implication_valuation_residue_field_approximation_2 : norm_factorization_implication_valuation_residue_field_approximation_3 := by
  intro hP hG hK hD hB L Ω F _ _ _ _ _ _ b S V hb hV f a hf ha
  have k := hK L Ω F b S V hb hV
  have conditional_select := hP L Ω b hb
  have g : ∀ i, valuation_subring_condition_Frame b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have gp := fun i => hG L Ω F b hb _ f (g i)
  have f1 := fun i => (k.val_ev_dominated_by_const i f).1 (g i)
  obtain ⟨d, e, e1, ind, co, iterated_covering_nonvanishing, derivation_expansion⟩ := hB L Ω F b S V hb hV f hf
  have ne : ∀ q, gauss_valuation_poly b q = 1 → q ≠ 0 := fun q h h0 => by simp [(conditional_select.zero q).2 h0] at h
  obtain ⟨p, q, q_bracket_bound, h⟩ := co (Fin d) fun j => a * e j
  have p1 := fun j l => ((h j).2 l).trans (max_valuation_le_iff_all_le.2 fun i => hV.val_mul_le_one (ha i) (e1 i j))
  choose p' hp using fun j l => conditional_select.red _ (p1 j l)
  obtain ⟨q', hq⟩ := conditional_select.red q q_bracket_bound.le
  have q0 : q' ≠ 0 := fun h0 => ((conditional_select.size _ _ hq).2.1 h0).ne q_bracket_bound
  have tr := (gp S.pos.some).2.1
  obtain ⟨P₀, Q₀, u1, primrec_snd_unpair⟩ := hD Ω Unit (fun _ => F) (fun _ => f) (fun _ => a) d (fun j _ => e j)
    (Matrix.of fun l j => p j l) q (fun _ => tr) (fun p h => ind p (h ())) (fun u => by
      obtain ⟨p, q, q_bracket_bound, h⟩ := co Unit u
      exact ⟨p (), q, ne q q_bracket_bound, fun _ => (h ()).1⟩) (ne q q_bracket_bound) fun j _ => by rw [mul_assoc, (h j).1]; rfl
  obtain ⟨P, Q, d1, d2⟩ := hD L S.ι S.K (fun i => V.red i f) (fun i => V.red i a) d (fun j i => V.red i (e j))
    (Matrix.of fun l j => p' j l) q' (fun i => not_in_base_field_implies_transcendental (f1 i).2) iterated_covering_nonvanishing derivation_expansion q0 fun j i => by
      have h1 : ∀ l, V.v i (aeval f (p j l)) ≤ 1 := fun l => ((gp i).1 _).trans_le (p1 j l)
      have := congrArg (V.red i) (h j).1
      rw [hV.cast_zmod_mul _ _ _ (((gp i).1 q).trans q_bracket_bound).le (hV.val_mul_le_one (ha i) (e1 i j)), hV.cast_zmod_mul _ _ _ (ha i) (e1 i j),
        k.poly i f _ _ (f1 i).1 hq, k.sum _ _ _ _ fun l _ => hV.val_mul_le_one (h1 l) (e1 i l), ← mul_assoc] at this
      exact this.trans (Finset.sum_congr rfl fun l _ => by
        rw [hV.cast_zmod_mul _ _ _ (h1 l) (e1 i l), k.poly i f _ _ (f1 i).1 (hp j l)]; rfl)
  have power_2 : ∀ n : ℕ, reduction_data_structure_perturbed_var_map_bounds b (q ^ n) (q' ^ n) := fun n => by
    induction n with
    | zero => simpa using conditional_select.lift 1
    | succ n ih => rw [pow_succ, pow_succ]; exact conditional_select.cast_zmod_mul _ _ _ _ ih hq
  refine ⟨_, _, _, _, P, Q, conditional_select.reduction_mod_N_preserves_det d (Matrix.of fun l j => p j l) _ fun l j => hp j l, power_2 d, pow_ne_zero _ q0, ?_,
    d1, d2⟩
  simp only [Finset.univ_unique, Finset.prod_singleton] at u1
  refine mul_right_cancel₀ (b := aeval f (Q₀ default)) (fun h0 => tr ⟨_, (primrec_snd_unpair _).1, h0⟩) ?_
  rw [← map_mul, u1, map_mul, ← (primrec_snd_unpair _).2]
  ring

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
