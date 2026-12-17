import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.strip_local_function_existence_2
open _root_.bounded_height_framework.height_bound_conjectures_2.Order _root_.bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms Complex

variable {k d : ℕ}

private theorem column_index_from_real_interval (Q : main_prop_structure k (d + 2)) (w : good_function_structure_probabilistic_independence_bounds k (d + 2)) (L : ℕ) (a : ℕ → ℝ)
    (col : Fin (d + 2) → ℕ) (t : ℕ) (ha : StrictMono a) (hcol : coordinate_interval_assignment Q.R w L a col) (i : Fin (d + 2))
    (hi : (Q.R.y w.valid_frame_to_embedding i).re ∈ Ioo (a t) (a (t + 1))) : col i = t := by
  obtain ⟨h₁, h₂⟩ := (hcol.2 i).2
  rcases lt_trichotomy (col i) t with hlt | heq | hgt
  · have : a (col i + 1) ≤ a t := ha.monotone (by omega)
    linarith [hi.1]
  · exact heq
  · have : a (t + 1) ≤ a (col i) := ha.monotone (by omega)
    linarith [hi.2]

theorem strip_local_function_existence (valuation_subring_conditions_hold : valuation_subring_conditions) (h_covering_implies_periodic : frame_periodic_function_existence) (Q : main_prop_structure k (d + 2))
    (w : good_function_structure_probabilistic_independence_bounds k (d + 2)) (L : ℕ) (a : ℕ → ℝ) (col : Fin (d + 2) → ℕ) (t : ℕ) (h' : ℝ) (ha : StrictMono a)
    (hcol : coordinate_interval_assignment Q.R w L a col)
    (h_stability : ∀ v, ∀ g ∈ sub_2 {i | col i = t}, ∃ n : ℕ,
      transport_vertex (Q.ε w) v g = transport_vertex (Q.ε w) v (involution_of_finset {i | col i = t} ^ n))
    (hat : Q.R.at w {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < h'} = {i | col i = t})
    (hadm : ext_is_good w.1 (a t) (a (t + 1)) h') (j₀ : Fin k) :
    ∃ e : ℂ × ℂ → ℂ, (∀ z ∈ w.1.def_X {T | T.re ∈ Ioo (a t) (a (t + 1))},
        ‖e z‖ ≤ 1 ∧ ∀ᶠ z' in 𝓝[w.1.def_X univ] z, e z' = e z) ∧
      ∀ x ∈ Ioo (a t) (a (t + 1)), (∀ y, is_wth_power_form w.1 x y) → ∀ y j,
        e (⟨x, y⟩, Q.S.Y j (w.1, x, y)) = if (Q.S.M w.1 (a t) (a (t + 1)) h').SameCycle j₀ j then 1 else 0 := by
  classical
  set σ := Q.S.M w.1 (a t) (a (t + 1)) h' with hσ
  set c : Order.involution_group (d + 2) := involution_of_finset {i | col i = t} with hc
  have hmul : ∀ v g g', transport_vertex (Q.ε w) v (g * g') = transport_vertex (Q.ε w) (transport_vertex (Q.ε w) v g) g' := fun v g g' =>
    (((valuation_subring_conditions_hold.apply_swaps_along_list d (Fin k) (Q.ε w) v).2.2.2.2 g).1 g').1
  have house_one_le_one_house_function_and_theta_polynomials : ∀ v, transport_vertex (Q.ε w) v 1 = v := fun v => (valuation_subring_conditions_hold.apply_swaps_along_list d (Fin k) (Q.ε w) v).2.1
  have h_prob_bound : Q.R.at w {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < h'} = ({i | col i = t} : Finset (Fin (d + 2))) := by
    ext i
    simpa using Set.ext_iff.1 hat i
  have reduce_polynomial_identity_to_S : ∀ v, σ v = transport_vertex (Q.ε w) v c := fun v => by
    rw [hσ, (Q.edges w).2.2 _ _ _ v hadm, h_prob_bound]
  have house_pow_le_pow_house : ∀ (n : ℕ) v, transport_vertex (Q.ε w) v (c ^ n) = (σ ^ n) v := by
    intro n
    induction n with
    | zero => intro v; simp [house_one_le_one_house_function_and_theta_polynomials]
    | succ n ih => intro v; rw [pow_succ, hmul, ih, pow_succ', Perm.mul_apply, reduce_polynomial_identity_to_S]
  set l : Fin k → ℂ := fun j => if σ.SameCycle j₀ j then 1 else 0 with hl
  have hinv : ∀ a' b' h j, a t < a' → b' < a (t + 1) → ext_is_good w.1 a' b' h → l (Q.S.M w.1 a' b' h j) = l j := by
    intro a' b' h j ha' hb' local_covering_condition
    set P := Q.R.at w {T | T.re ∈ Ioo a' b' ∧ T.im < h} with hP
    have hsub : involution_of_finset P ∈ sub_2 {i | col i = t} := by
      unfold involution_of_finset product_eval
      apply Subgroup.list_prod_mem
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have perm_avoiding_bound : i ∈ P := by simpa using (List.mem_filter.1 hi).2
      have hasFDeriv_re_of_hasDerivAt : (Q.R.y w.valid_frame_to_embedding i).re ∈ Ioo a' b' := by
        simp only [hP, braid_monodromy_data.at, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at perm_avoiding_bound
        exact perm_avoiding_bound.1
      have col_eq_t : col i = t := column_index_from_real_interval Q w L a col t ha hcol i ⟨ha'.trans hasFDeriv_re_of_hasDerivAt.1, hasFDeriv_re_of_hasDerivAt.2.trans hb'⟩
      exact Subgroup.subset_closure ⟨i, by simpa using col_eq_t, rfl⟩
    obtain ⟨n, hn⟩ := h_stability j _ hsub
    rw [(Q.edges w).2.2 _ _ _ j local_covering_condition, ← hP, hn, house_pow_le_pow_house]
    simp only [hl, Perm.sameCycle_pow_right]
  obtain ⟨e, he₁, he₂⟩ := h_covering_implies_periodic k (d + 2) Q.S w.1 (a t) (a (t + 1)) l Q.pos hinv
  refine ⟨e, fun z hz => ⟨?_, (he₁ z hz).2⟩, fun x hx hreg y j => he₂ x hx hreg y j⟩
  obtain ⟨j, hj⟩ := (he₁ z hz).1
  rw [← hj, hl]
  dsimp only
  split_ifs <;> simp

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.strip_local_function_existence_2
