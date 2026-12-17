module
public import Proofs.unipotent_lattice_error
public import Proofs.submodule_map_properties
public import Proofs.matrix_image_galois_connection
import Proofs.submodule_relation_lattice
import Proofs.padic_relative_measure

@[expose] public section

noncomputable section
open scoped ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

namespace field_bridge_data
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓)

theorem infimum_nonneg (𝔟 : integral_element_structure M) (s : O) (E : ℝ) : 0 ≤ B.infimum_def 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem infimum_upper_bound (𝔟 : integral_element_structure M) (s : O) {E : ℝ} (hE : 0 ≤ E) : B.infimum_def 𝔟 s E ≤ E * 𝔟.rank_in_subset := by
  set T := B.T
  set I := B.conjugate_tau (𝔟.box_sum_over_finite_set (algebraMap O 𝔽 s, 1))
  have hp : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := B.approx_dual_basis (𝔟.box_sum_over_finite_set (algebraMap O 𝔽 s, 1))
  have hrk : T.rank_in_subset I = 𝔟.rank_in_subset := by rw [hpure.2, integral_element_structure.norm_of_eq_step_size 𝔟 hp]
  have h_ball_bound_2 : T.rel I (T.nat_poly_bound_growth_bound_predicates E I) = ENNReal.ofReal (E * 𝔟.rank_in_subset) := by
    have h := padic_matrix_height_bounds.rel_join_additivity (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I) hE
    rw [bot_sup_eq, T.rel_zero_of_le bot_le, add_zero, hrk] at h
    exact h
  have hbdd : BddBelow (Set.range fun e : ℕ => (T.rel I
      (B.graph_is_open (row_vector_from_pair (s, 1) e) (B.conjugate_tau (𝔟.b e)) ⊔ T.nat_poly_bound_growth_bound_predicates E I)).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 0).trans ?_
  have hle : T.rel I (B.graph_is_open (row_vector_from_pair (s, 1) 0) (B.conjugate_tau (𝔟.b 0)) ⊔ T.nat_poly_bound_growth_bound_predicates E I) ≤ T.rel I (T.nat_poly_bound_growth_bound_predicates E I) :=
    ultrafilter_limit_completeness.rel_antitone_right_submodule_relation_properties _ _ le_sup_right
  have hnn : 0 ≤ E * 𝔟.rank_in_subset := mul_nonneg hE (by rw [← hrk]; exact ENNReal.toReal_nonneg)
  calc _ ≤ (T.rel I (T.nat_poly_bound_growth_bound_predicates E I)).toReal := ENNReal.toReal_mono (by rw [h_ball_bound_2]; exact ENNReal.ofReal_ne_top) hle
    _ = E * 𝔟.rank_in_subset := by rw [h_ball_bound_2, ENNReal.toReal_ofReal hnn]

theorem infimum_trivial_top (s : O) (E : ℝ) : B.infimum_def (integral_element_structure.const (⊤ : M.Sub Unit)) s E = 0 := by
  classical
  refine le_antisymm ?_ (B.infimum_nonneg _ s E)
  have hbdd : BddBelow (Set.range fun e : ℕ =>
      (B.T.rel (B.conjugate_tau ((integral_element_structure.const (⊤ : M.Sub Unit)).box_sum_over_finite_set (algebraMap O 𝔽 s, 1)))
        (B.graph_is_open (row_vector_from_pair (s, 1) e) (B.conjugate_tau ((integral_element_structure.const (⊤ : M.Sub Unit)).b e)) ⊔
          B.T.nat_poly_bound_growth_bound_predicates E (B.conjugate_tau ((integral_element_structure.const (⊤ : M.Sub Unit)).box_sum_over_finite_set (algebraMap O 𝔽 s, 1))))).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 1).trans (le_of_eq ?_)
  rw [integral_element_structure.const_eq_set, integral_element_structure.const_top_eval]
  set t : Matrix Unit (Fin 1) O := row_vector_from_pair (s, 1) 1 with ht
  set r : Matrix (Fin 1) Unit O := Matrix.of fun _ _ => 1 with hr
  have pred_trace : t * r = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [ht, hr, row_vector_from_pair]
  have hmono : ∀ {X Y : B.T.Sub (Fin 1)}, X ≤ Y → B.graph_is_open t X ≤ B.graph_is_open t Y := fun h =>
    (B.iso Unit).monotone (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ ((B.iso (Fin 1)).symm.monotone h))
  have hr' : B.graph_is_open r (B.conjugate_tau (⊤ : M.Sub Unit)) ≤ B.conjugate_tau (⊤ : M.Sub (Fin 1)) :=
    le_trans (B.op_commutes_with r ⊤) (B.conjugate_tau.monotone le_top)
  have hle : B.conjugate_tau (⊤ : M.Sub Unit) ≤ B.graph_is_open t (B.conjugate_tau (⊤ : M.Sub (Fin 1))) := by
    calc B.conjugate_tau (⊤ : M.Sub Unit) = B.graph_is_open (t * r) (B.conjugate_tau (⊤ : M.Sub Unit)) := by rw [pred_trace, B.identity_matrix_image_is_self]
      _ = B.graph_is_open t (B.graph_is_open r (B.conjugate_tau (⊤ : M.Sub Unit))) := (B.op_inverse_composition t r _).symm
      _ ≤ B.graph_is_open t (B.conjugate_tau (⊤ : M.Sub (Fin 1))) := hmono hr'
  rw [B.T.rel_zero_of_le (le_sup_of_le_left hle)]
  simp

theorem infimum_trivial_bot (s : O) (E : ℝ) : B.infimum_def (integral_element_structure.const (⊥ : M.Sub Unit)) s E = 0 := by
  unfold infimum_def
  simp only [integral_element_structure.const_eq_set, B.lattice_map_bot_is_bot]
  simp [B.T.rel_zero_of_le bot_le]

end field_bridge_data
end additive_combinatorics_sieve.Field
