import Proofs.parametrization_bound_framework
import Proofs.valuation_extension
set_option autoImplicit false

namespace parametrization_bound_main_framework.Val
open reduction_valuation_roth hilbert_function_degree_bounds transcendence_bounded_freeness transcendence_bounded_freeness.transcendental_valuation_approximation_2
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness

theorem step_result_bound (n g : ℕ) : mollified_bound (T 8) n g ≤ T (31 * n) g := by
  induction n generalizing g with
  | zero => exact le_trans (by decide : 1 ≤ 65536) (shifted_iterate_satisfies_predicate _ _)
  | succ n ih =>
    have x : ∀ {j}, Le j (T 0 g) g := .le_of_le_R (shifted_iterate_le_self _ _)
    have a1 : Le 4 (T 0 g) (poly_g_bound g) := .add (.mul (.pow x x) x) .le_of_le_default
    have a2 : Le 18 (T 0 g) (real_combined_power_bound (T 8) g) := .add (Le.T 8 (j := 8) (.add (.mul x (.pow a1 x)) x)) .le_of_le_default
    have a3 : Le 21 (T 0 g) (degree_triple (T 8) g) := .add (.mul (.mul a1.mono a2) a2.mono) .le_of_le_default
    have a : pointwise_subset_of_family_eq (T 8) g ≤ T 28 g := T_inequality_via_sum_indices 28 0 (.add (Le.T 8 a2) (.add x (.add (.mul a1.mono a2.mono) (.mul a3.mono a3.mono))))
    have b : Le 0 (T (31 * n + 28 + 1) g) _ := .le_of_le_R ((ih _).trans (tower_le_monotone a))
    have a' : Le 0 (T (31 * n + 28 + 1) g) _ := .le_of_le_R (a.trans (shifted_iterate_monotone (by omega) le_rfl))
    exact T_inequality_via_sum_indices 2 _ (.add (.mul a' b) (.add a' b)) (by omega)

theorem algebraic_dependence_degree_bound_equivalence {k L τ : Type} [Field k] [Field L] [Algebra k L] {g : ℕ} {y : τ → L} {a : L} : adjoint_pair_cyclic_intertwiner_eigenvector k g y a ↔ constructed_bound k g y a := .rfl
theorem valuation_field_extension_tower (alg : master_axioms) (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] : vanishing_ideal_cone_geometry k L (T 8) := by
  refine ⟨shifted_iterate_le_self 8, fun τ κ _ _ g y u P i l o a d => algebraic_dependence_degree_bound_equivalence.2 ?_⟩
  refine (alg k L τ κ g y u ⟨i, l, fun l => algebraic_dependence_degree_bound_equivalence.1 (a l)⟩).1 (Polynomial.X - Polynomial.C P) (MvPolynomial.aeval u P)
    ((Polynomial.natDegree_X_sub_C_le P).trans o) (fun i => ?_) ((Polynomial.monic_X_sub_C P).map _).ne_zero ?_
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_) <;> split_ifs
    exacts [MvPolynomial.totalDegree_one.trans_le g.zero_le, MvPolynomial.totalDegree_zero.trans_le g.zero_le, d,
      MvPolynomial.totalDegree_zero.trans_le g.zero_le]
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  exact sub_self _
theorem le_of_le_default {n g B z : ℕ} (b : B ≤ T (31 * n) g) (h : n ≤ g) (o : 0 < n) (l : z ≤ B) : z * B ^ n ≤ T (50 * g) g ∧ B ≤ T (50 * g) g :=
  ⟨T_inequality_via_sum_indices 3 (31 * n) (.mul (.le_of_le_R (l.trans b)) (.pow (.le_of_le_R b) (.le_of_le_R (h.trans (shifted_iterate_le_self _ g))))) (by omega), b.trans (shifted_iterate_monotone (by omega) le_rfl)⟩
attribute [local irreducible] T mollified_bound
theorem implies_loc (alg : master_axioms) (auxiliary_covering_property_holds : auxiliary_covering_property) : parametrization_bound_main_framework.hypothesis_b_height_bound_dynamical_systems := fun k L _ _ _ _ _ n D y c g A f => by
  classical
  have term_neg_x : n + 1 + A.card ≤ g := by simpa using f.2.1
  obtain ⟨Z, term_one_x, total_scale, power_p_minus_one_in_closure⟩ := reduction_map_adjoin_preserved (valuation_field_extension_tower alg k L) (n + 1) y g A c.tb.1 term_neg_x fun a m => f.2.2 ⟨a, m⟩
  choose U u1 primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2 using fun z : Z => auxiliary_covering_property_holds k L n D y c _ z.1 (total_scale z.1 z.2)
  obtain ⟨box_power, box_scalar_multiple⟩ := le_of_le_default (step_result_bound (n + 1) g) (by omega) n.succ_pos ((Fintype.card_coe Z).trans_le term_one_x)
  refine ⟨Finset.univ.biUnion U, (Finset.card_biUnion_le_card_mul _ _ _ fun z _ => u1 z).trans box_power, fun u m => ?_,
    fun O o ⟨a, a1, a2, a3⟩ => ?_⟩
  · obtain ⟨z, -, m⟩ := Finset.mem_biUnion.1 m
    exact ⟨(primrec_snd_unpair z u m).1, fun i => ((primrec_snd_unpair z u m).2 i).trans box_scalar_multiple⟩
  obtain ⟨z, m, Ω, _, W, e, φ, rfl, period_matrix_col0, period_matrix_col1, third_moment_residual⟩ := power_p_minus_one_in_closure O
  obtain ⟨u, m', q⟩ := witt_vector_generator_root_height_bounds_3_2 ⟨z, m⟩ _ o
  refine ⟨u, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, m'⟩, fun γ mγ r l s poly_f ms reg => ?_⟩
  obtain ⟨z', t1, t2⟩ := approximation_statement_proved k L n D y c γ r l s poly_f reg (W.comap φ) (fun c => (congrArg (· ∈ W) (period_matrix_col0 c)).mpr (o c)) fun t => by
    have : ∀ p q : L, q ≠ 0 → W.valuation (φ p) ≤ W.valuation (φ q) := fun p q z =>
      (lift_mv_poly W φ p q).1 ((top_le_preimage_iff_mem _ p q).2 ⟨(absurd · z), t ▸ ValuationSubring.mem_top _⟩)
    have p := this a 1 one_ne_zero
    have q := this 1 a a2
    rw [period_matrix_col1 a a1, map_one φ, ← map_one e, ← lift_mv_poly, map_one] at p q
    exact a3 (le_antisymm p q)
  obtain ⟨i, -, t2⟩ := Finset.lt_sup_iff.1 t2
  rw [← map_pow, ← not_le, lift_mv_poly, period_matrix_col1 _ (ms i), not_le] at t2
  replace t2 : (W.comap e).valuation ((γ * ∏ j, z j) ^ r) < (W.comap e).valuation (s i) := not_le.1 fun t => t2.not_ge (((lift_mv_poly W e _ _).1 t).trans (by
    simp only [map_pow, map_mul, map_prod, period_matrix_col1 γ mγ]
    exact pow_le_pow_left' (mul_le_mul_right (Finset.prod_le_prod' fun j _ => by simpa only [sub_sub_cancel] using third_moment_residual j _ (t1 j).2) _) _))
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (t2.trans_le (Finset.le_sup (f := fun i => (W.comap e).valuation (s i))
    (Finset.mem_univ i))) (pow_pos ((Valuation.pos_iff _).2 (primrec_snd_unpair _ u m').1) r))
  rw [map_pow, ← mul_pow, map_mul, mul_comm, mul_assoc]
  exact pow_le_pow_left' (le_mul_of_one_le_right' q) r

end parametrization_bound_main_framework.Val
