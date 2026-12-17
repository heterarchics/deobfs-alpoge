import Proofs.bounded_approximation
import Proofs.approximation_data_valuation
import Proofs.lie_algebra_det_bounds
import Proofs.bounded_complex_properties_2
import Proofs.ackermann_iterate_monotone

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_descent_iterated_bounds
open almost_complex_lattice_automorphic gl_scaling_invariance Matrix
variable {F : ℕ → ℕ} {S : zeta_measure_structure} {D : data_bundle_almost_complex_lattice_automorphic} {R R' a b i j : ℕ}
theorem A_9i_le_iterated_F (g : fast_growing_structure F) (i x : ℕ) : A (9 * i) x ≤ F^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [Function.iterate_succ_apply', mul_add, add_comm, ← A_composition_law_bounded_growth_height_transcendence]; exact (g.le _).trans (g.mono h)
theorem st' (g : fast_growing_structure F) (i k : ℕ) (h : a ≤ A j (F^[i] R)) (l : j + 9 * i ≤ 9 * k := by decide) : a ≤ F^[k] R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show i ≤ k by omega)
  exact h.trans ((A_monotone_lie_algebra_determinant_bounds (by omega)).trans ((A_9i_le_iterated_F g m _).trans_eq (Function.iterate_add_apply F m i R).symm))
theorem integral_element_ring_monotone {K : Type} [CommRing K] {z : K} (h : vanishing_ideal_cone_geometry a z) (l : a ≤ b) : vanishing_ideal_cone_geometry b z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (by exact_mod_cast l), h.2.2.2⟩
theorem monotone_in_rank_bound (h : bounded_integral_element_bounded_integrality D a) (l : a ≤ b) : bounded_integral_element_bounded_integrality D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => integral_element_ring_monotone (h.2.2 j) l⟩
theorem implies_galois_descent_iterated_bounds_4 (h : bounded_integral_element_bounded_integrality D R) : gl_scaling_invariance.spectral_gap_data D R := ⟨h.2.1.1, fun i k m => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i k m))⟩
theorem combined_property_transfer (g : fast_growing_structure F) (nm : uniform_filtration_lift_structure F S) {y} (sd : bounded_integral_element_bounded_integrality D R) (cm : irreducible_triple_structure.main_structure_valuation_subgroup_factorization D R y) : irreducible_triple_structure.contraction_like_map (A 5 (F R)) ((S.C D).θ 3 y) := by
  have f_preserves_bound : growth_param_conditions (F R) := sd.1.trans ((base_three_property_automorphism_valuation_transfer le_rfl).trans (g.le R))
  have lv : OpSubgroupStructure 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩
  have minimum_exponential_sum_implies_zero_derivative := (nm.nm D 3 R sd lv).r
  have h := nm.to_onnf_abbrev D D 0 y 3 3 R sd sd lv lv (fun _ _ => ⟨Polynomial.X, Polynomial.X_ne_zero, by simpa using le_trans (by decide) sd.1,
    fun i => by
      have : (1 : ℤ) ≤ R := by exact_mod_cast le_trans (by decide) sd.1
      rw [Polynomial.coeff_X]; split_ifs <;> simp [this], by simp⟩) cm.2 ⟨fun x => by simp, ⟨by simp [map_to_real_x], cm.1.2⟩, fun x _ => by
        simpa [map_to_real_x] using cm.1.1⟩
  have c0 : to_lex_ordering ℂ Unit = 0 := Fintype.card_empty
  have c1 : to_lex_ordering ℂ ((Fin ((S.C D).r 3) → ℂ) × (Fin ((S.C D).r 3) → ℂ)) ≤ A 1 (F R) :=
    (show Fintype.card ((Fin _ × Unit) ⊕ (Fin _ × Unit)) = _ by simp).trans_le (gl_scaling_invariance.ad (j := 0) f_preserves_bound minimum_exponential_sum_implies_zero_derivative minimum_exponential_sum_implies_zero_derivative)
  have c2 : to_lex_ordering ℂ (Unit × (Fin ((S.C D).r 3) → ℂ) × (Fin ((S.C D).r 3) → ℂ)) ≤ A 1 (F R) :=
    (show Fintype.card (Empty ⊕ (Fin _ × Unit) ⊕ (Fin _ × Unit)) = _ by simp).trans_le (gl_scaling_invariance.ad (j := 0) f_preserves_bound minimum_exponential_sum_implies_zero_derivative minimum_exponential_sum_implies_zero_derivative)
  have d := (K.holds_free_lattice_evaluation.to_mvpolynomial ℂ _ _ _ (tower_one_lower_bound (j := 1) f_preserves_bound) c2 c1).2.2.2.2.2.2 base_scale_factor _ _ (K.holds_free_lattice_evaluation.to_mvpolynomial ℂ _ _ _ (tower_one_lower_bound (j := 1) f_preserves_bound) (c0.trans_le (Nat.zero_le _)) c1).2.2.1
    (fun w a w' a' e => h w a w' a' fun P Q p q => e P Q ⟨base_three_property_automorphism_valuation_transfer p.1, fun m => monotone_nat_index (p.2 m) (base_three_property_automorphism_valuation_transfer le_rfl)⟩ ⟨base_three_property_automorphism_valuation_transfer q.1, fun m => monotone_nat_index (q.2 m) (base_three_property_automorphism_valuation_transfer le_rfl)⟩)
  obtain ⟨b, ⟨x, -, s, s', -, s0, e⟩, scaling_factor_existence⟩ := (K.holds_free_lattice_evaluation.main_K_tensor_ranking_instance _ _ _ (tower_one_lower_bound (j := 1) (tower_one_lower_bound (j := 1) f_preserves_bound)) (c0.trans_le (Nat.zero_le _)) (base_three_property_automorphism_valuation_transfer c1) _ d () ()
    (_, _) ⟨D.y₀, mem_connectedComponentIn D.mem, 1, 1, one_ne_zero, one_ne_zero, rfl⟩).1
  have a := K.holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 _ _ _ (tower_one_lower_bound (j := 2) (tower_one_lower_bound (j := 1) (tower_one_lower_bound (j := 1) f_preserves_bound))) (c0.trans_le (Nat.zero_le _)) (base_three_property_automorphism_valuation_transfer (base_three_property_automorphism_valuation_transfer c1)) () b (fun j => j.elim) scaling_factor_existence
  subst e
  refine ⟨((S.C D).base 3 three_pos dvd_rfl).1.model.ne y cm.1.1, s', s0, fun i => ?_⟩
  have := a (.inr (i, ()))
  simp only [map_to_real_x, A_composition_law_bounded_growth_height_transcendence, Matrix.map_zero _ Rat.cast_zero, zero_mulVec, zero_add] at this
  exact this
theorem complex_factorial_property (f_preserves_bound : growth_param_conditions b) {z : ℂ} (h : vanishing_ideal_cone_geometry b z) : W.bounded_integral_element_conjecture_hypothesis_coercions (A 2 b : ℕ) (b.factorial * z) := ⟨(K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality b z h).2.2.2.2.1, fun σ => by
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality b _ ((K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality b z h).2.2.2.1 σ)).1 (Nat.cast_nonneg _)).trans
    (le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  exact_mod_cast filter_mul_step f_preserves_bound (A_factorial_bound (j := 0) f_preserves_bound le_rfl) (gl_scaling_invariance.ad (j := 0) (b := 1) f_preserves_bound le_rfl (ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)))⟩
theorem iterated_composite_property (g : fast_growing_structure F) (nm : uniform_filtration_lift_structure F S) (sp : irreducible_triple_structure.pointwise_valuation_closure F) {y} (sd : bounded_integral_element_bounded_integrality D R) (h : W.multiplicative_submultiplicative D R y) :
    W.nonvanishing_up_to_scalar (A 7 (F^[2] R) : ℕ) ((S.C D).θ 3 y) := by
  obtain ⟨γ, m, c⟩ := (sp D R y sd h).1
  have l := J.infl_le_one_step g R
  obtain ⟨-, s, s0, p⟩ := combined_property_transfer g nm (monotone_in_rank_bound sd l) c
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨r, height_zero_real, e⟩ := (b.sep y h.1.1 _ c.1.1).2 ⟨γ, m, rfl⟩
  refine ⟨b.model.ne y h.1.1, _ * (s * r), mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (A 5 (F (F R))))) (mul_ne_zero s0 height_zero_real), fun i => ?_⟩
  have := complex_factorial_property (tower_one_lower_bound ((sd.1.trans l).trans (J.infl_le_one_step g _))) (p i)
  rwa [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc s, ← mul_assoc, A_composition_law_bounded_growth_height_transcendence] at this
theorem structural_property_S_galois_descent_iterated_bounds (g : fast_growing_structure F) (nm : uniform_filtration_lift_structure F S) (cm : diophantine_approximation_and_covering.matrix_entrywise_bounded_analytic F) : bounded_approximation_properties_2.rational_submodule_bound S (iterate_99 F) := fun D R b sd lb => by
  obtain ⟨y, m, c⟩ := cm D R _ sd le_rfl
  have l := J.infl_le_one_step g R
  have l' := J.infl_le_one_step g (F R)
  have f_preserves_bound : growth_param_conditions (A 5 (F (F R))) := tower_one_lower_bound ((sd.1.trans l).trans l')
  obtain ⟨-, s, s0, p⟩ := combined_property_transfer g nm (monotone_in_rank_bound sd l) ⟨⟨m.1, c.2⟩, c.1⟩
  have a : ∀ z ∈ insert ((S.C D).ζ 3) (Set.range fun i => s * (S.C D).θ 3 y i), vanishing_ideal_cone_geometry (A 5 (F (F R))) z :=
    Set.forall_mem_insert.2 ⟨integral_element_ring_monotone (nm.nm D 3 R sd ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩).ζ (base_three_property_automorphism_valuation_transfer l'), Set.forall_mem_range.2 p⟩
  obtain ⟨-, -, ζ, -, i, e, -, f⟩ := K.holds_free_lattice_evaluation.pair_action_identity _ _ f_preserves_bound a
  have fd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (insert ((S.C D).ζ 3) (Set.range fun i => s * (S.C D).θ 3 y i))) :=
    e ▸ IntermediateField.adjoin.finiteDimensional i.tower_top
  have u := fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem ((S.C D).ζ 3)
    (Set.mem_range_self (f := fun i => s * (S.C D).θ 3 y i) i))
  refine ⟨y, _, ⟨m.1, fd, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _), fun i j => mul_div_mul_left _ _ s0 ▸ div_mem (u i) (u j)⟩,
    ⟨b.cast_nonneg, _ * s, mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (A 5 (F (F R))))) s0, fun i => ?_⟩,
    (st' g 2 99 ((@f ⟨⟩).1.trans_eq A_composition_law_bounded_growth_height_transcendence)).trans lb⟩
  rw [mul_assoc]
  exact ⟨mul_mem (natCast_mem _ _) (u i), (complex_factorial_property f_preserves_bound (p i)).1, fun σ => ((complex_factorial_property f_preserves_bound (p i)).2 σ).trans
    (Real.exp_le_exp.2 (Nat.cast_le.2 ((st' g 2 99 A_composition_law_bounded_growth_height_transcendence.le).trans lb)))⟩
end fast_growing_bounds_algebraic.galois_descent_iterated_bounds
