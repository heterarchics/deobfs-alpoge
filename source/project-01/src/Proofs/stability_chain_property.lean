import Proofs.diophantine_axiom_framework
import Proofs.nonsingular_submatrix_rows

noncomputable section

open MvPolynomial IsLocalRing derivation_frame_existence

namespace ideal_saturation_main_theorems

theorem stability_from_chain : diophantine_full_statement_extends_hypotheses → stable_form_properties → stable_form_unit_gl_preservation → nilpotent_matrix_annihilation → hensel_lift_transcendence → matrix_conjugation_decomposition → Stab := by
  intro full_closure_structure_instance fl sf hu ht hj s N d
  obtain ⟨q₁, p₁, hu⟩ := hu s N d
  obtain ⟨q₂, p₂, ht⟩ := ht s N d
  refine ⟨q₁ * q₂, Nat.mul_pos p₁ p₂, ?_⟩
  intro n a b k _ F hq ha hd hF h0 hM
  let E := AlgebraicClosure k
  have h_q_exists_9 : ((q₁ * q₂ : ℕ) : E) ≠ 0 := by
    rw [← map_natCast (algebraMap k E)]
    exact (map_ne_zero _).2 hq
  rw [Nat.cast_mul] at h_q_exists_9
  have mm := (full_closure_structure_instance.matrix_substitution_polynomial s N k F).2.2.2.2.2.1 E (algebraMap k E)
  have hF' : support_bounded_by_degree_ideal_saturation_main_theorems d (map (algebraMap k E) F) := mm.2.2.2.2 d hF
  have f1 : normalized_and_determined n d a b ⊤ F := ((fl s N n d a b k ⊤ F hF).1 h0).2 hM
  have f2 : normalized_and_determined n d a b ⊤ (map (algebraMap k E) F) :=
    ((fl s N n d a b k ⊤ F hF).2.2 f1).2.2 E ⊤ (by
      ext x
      simp [ValuationSubring.mem_comap])
  have hY : ∀ Y : Matrix (Fin N) (Fin N) E, matrix_differential_operator_ideal_saturation_main_theorems Y (map (algebraMap k E) F) = 0 → Y = 0 := by
    intro Y hY
    obtain ⟨g, y, Z, morphism_evaluation_at_points, rfl, h1, h2⟩ := hj s N d E _ Y hF' hY
    have hG : support_bounded_by_degree_ideal_saturation_main_theorems d (matrix_substitution_polynomial g.val (map (algebraMap k E) F)) := ((full_closure_structure_instance.matrix_substitution_polynomial s N E _).2.2.2.1 d hF').1 g.val
    have pair_three_eq_not := ((fl s N n d a b E ⊤ _ hF').2.2 f2).2.1 1 g (map_one _) fun i j =>
      ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩
    rw [C_1, one_mul] at pair_three_eq_not
    have hT : stewart_theorem_identity (matrix_substitution_polynomial g.val (map (algebraMap k E) F)) := by
      intro K _ _ O _ h hO hh i j
      have hK := ((full_closure_structure_instance.matrix_substitution_polynomial s N E _).2.2.2.2.2.1 K (algebraMap E K)).2.2.2.2 d hG
      have pair_four_eq_and := ((fl s N n d a b E ⊤ _ hG).2.2 pair_three_eq_not).2.2 K O (by
        ext x
        exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => hO x⟩)
      have pair_five_eq_ex := ((fl s N n d a b K O _ hK).2.2 pair_four_eq_and).1
      refine ((sf s N n d a b K O _ 1 h ha hd hK pair_four_eq_and ?_).2 rfl i j).1
      rw [Units.val_one, C_1, one_mul, hh]
      exact pair_five_eq_ex
    rw [hu E _ Z (left_ne_zero_of_mul h_q_exists_9) hG hT morphism_evaluation_at_points h2, ht E _ y (right_ne_zero_of_mul h_q_exists_9) hG hT h1]
    simp
  refine general_linear_group.submatrix_nonsingular_from_rank (fun α (r : Fin N × Fin N) => (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff α) fun y hy => ?_
  funext q
  have h1 : matrix_differential_operator_ideal_saturation_main_theorems (Matrix.of fun i j => y (i, j)) F = 0 := eq_zero_iff.2 fun α =>
    ((full_closure_structure_instance.matrix_substitution_polynomial s N k F).2.2.2.2.2.2.1 (Matrix.of fun i j => y (i, j)) (fun _ => α) q).trans (hy α)
  have h2 := hY _ (by rw [← mm.2.1, h1, map_zero])
  exact (map_eq_zero (algebraMap k E)).1 (congrFun (congrFun h2 q.1) q.2)

end ideal_saturation_main_theorems
