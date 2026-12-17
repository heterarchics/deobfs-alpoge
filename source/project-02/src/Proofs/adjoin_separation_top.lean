module
public import Proofs.bivariate_poly_eval

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [transcendence_cone_data k L]

theorem adjoin_eq_top_under_separation {x y : L} (P : place_type_measure_minkowski_constructions k L) {a b : k}
    (hx : P.to_fin_conversion (x - algebraMap k L a) = 1) (hy : P.1 (y - algebraMap k L b) < 1)
    (hsep : ∀ Q : place_type_measure_minkowski_constructions k L, Q.1 (x - algebraMap k L a) < 1 → Q.1 (y - algebraMap k L b) < 1 → Q = P) :
    adjoin k {x, y} = ⊤ := by
  set M := adjoin k {x, y}
  have h_extra_71 : x ∈ M := subset_adjoin k _ (Set.mem_insert x {y})
  have is_step_fn : y ∈ M := subset_adjoin k _ (Set.mem_insert_of_mem x rfl)
  have hM : M ≠ ⊥ := fun h => by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (h ▸ h_extra_71)
    rw [← hc, ← map_sub, P.valuation_complex_scalar_zero] at hx
    exact zero_ne_one hx
  have := transcendence_cone_data.sub_2 M hM
  let m := field_extension_with_base_equiv.valuation_eventually_max (k := k) M.val
  have hφ : ∀ f : M, m.φ f = f := fun _ => rfl
  have last_component_3 : ∀ Q, m.residue_map_abbrev Q = m.residue_map_abbrev P → Q = P := fun Q hQ => by
    have key : ∀ (z : L) (hz : z ∈ M) (c : k), P.1 (z - algebraMap k L c) < 1 →
        Q.1 (z - algebraMap k L c) < 1 := fun z hz c h => by
      have e : z - algebraMap k L c = m.φ (⟨z, hz⟩ - algebraMap k M c) := rfl
      rw [e, valuation_lt_one_iff_pullback_lt_one, hQ, ← valuation_lt_one_iff_pullback_lt_one, ← e] at *
      exact h
    refine hsep Q (key x h_extra_71 a ?_) (key y is_step_fn b hy)
    rw [← P.valuation_of_over_prime_positive (fun h => by simp [h, place_type_measure_minkowski_constructions.to_fin_conversion] at hx), hx]
    exact one_pos
  have hx' : x - algebraMap k L a = m.φ (⟨x, h_extra_71⟩ - algebraMap k M a) := rfl
  have he : m.e P = 1 := by
    have := m.valuation_of_map_formula P (⟨x, h_extra_71⟩ - algebraMap k M a)
    rw [← hx', hx] at this
    exact Int.eq_one_of_mul_eq_one_right (m.e_positive P).le this.symm
  have hs : (m.fiber_set_finite (m.residue_map_abbrev P)).toFinset = {P} :=
    Finset.ext fun Q => by simpa using ⟨last_component_3 Q, fun h => h ▸ rfl⟩
  have total_coeff_degree := ramification_index_sum_valuation_derivation_degree m (m.residue_map_abbrev P)
  rw [hs, Finset.sum_singleton, he] at total_coeff_degree
  have hsurj := (m.ramification_index_eq_one_iff_surjective).1 (by exact_mod_cast total_coeff_degree.symm)
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨w, rfl⟩ := hsurj z
  exact w.2

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
