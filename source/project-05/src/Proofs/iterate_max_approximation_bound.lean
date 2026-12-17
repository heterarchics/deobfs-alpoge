module
public import Proofs.separable_iterated_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

def def_a_iterate_max_bound (e H n : ℕ) : ℕ := iterate_max e (e, H + 1, n)

def def_b_iterate_max_with_increment_bound (e H n : ℕ) : ℕ := iterate_max_with_increment e (e, H + 1, n)

theorem diophantine_approximation_bound_relates_def_a_def_b : diophantine_approximation_bound_valuation_height_bounds_5_2 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound := by
  intro f hf H n hH F _ _ B hB
  have hQ : poly_cleared_bounded (f.map (Int.castRingHom ℚ)) f.natDegree (H + 1) :=
    ((int_poly_map_bounded f hH).mono le_rfl (Nat.le_succ H)).poly_bounded_implies_cleared (Nat.le_add_left 1 H)
  have hk : nonrational_root_count (f.map (Int.castRingHom ℚ)) ≤ f.natDegree :=
    (separable_degree_bound hf).trans (natDegree_map_le)
  exact separable_iterated_bound f.natDegree (f.natDegree, H + 1, n) _ hf hk hQ F B hB

theorem separable_polynomial_property {D C : ℕ → ℕ → ℕ → ℕ} (h : diophantine_approximation_bound_valuation_height_bounds_5_2 D C) (f : ℤ[X])
    (hf : (f.map (Int.castRingHom ℚ)).Separable) : uniform_height_bound_for_polynomial (f.map (Int.castRingHom ℚ)) := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  set H : ℕ := ∑ i ∈ f.support, (f.coeff i).natAbs
  have hH : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    rw [Int.abs_eq_natAbs]
    by_cases hi : i ∈ f.support
    · exact_mod_cast Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _) hi
    · simp only [Polynomial.mem_support_iff, not_not] at hi
      simp [hi]
  refine ⟨1 / ((D f.natDegree H n : ℝ) + 1), by positivity, C f.natDegree H n, ?_⟩
  intro F _ _ B hB
  exact poly_approx_bound_mono_epsilon hn.le (h f hf H n hH F B hB)

end valuation_height_bounds_4
