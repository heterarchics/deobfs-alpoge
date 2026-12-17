module
public import Proofs.vojta_integral_functional
public import Proofs.padic_lattice_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant
namespace ennreal_padic_bound

theorem ennreal_bound_via_lattice {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {X Y : T.Sub ι}
    (hX : T.is_admissible_sub X) (hY : T.is_admissible_sub Y) (hYX : Y ≤ X) (t : Matrix κ ι ℤ) {q : ℝ} (hq : 0 ≤ q)
    (hK : X ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥ ≤ Y ⊔ T.nat_poly_bound_growth_bound_predicates q X) :
    ENNReal.ofReal (q * (T.rank_in_subset X - T.rank_in_subset Y)) ≤ T.rel (X.map t) (Y.map t) := by
  rw [distance_structure_entropy_decomposition_determinant.rel_map_both_sides_with_le T.todistance_structure_entropy_decomposition_determinant t hYX]
  refine le_trans ?_ (distance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties T.todistance_structure_entropy_decomposition_determinant X (sup_le le_sup_left hK))
  have hrel : ENNReal.ofReal (q * T.rank_in_subset X) ≤ T.rel X (Y ⊔ T.nat_poly_bound_growth_bound_predicates q X) + ENNReal.ofReal (q * T.rank_in_subset Y) := by
    rw [← padic_matrix_height_bounds.rel_join_additivity hX hYX hq, ← T.todistance_structure_entropy_decomposition_determinant.rel_inf_eq_rel Y (T.nat_poly_bound_growth_bound_predicates q (T.o.pow ι)), hY.2.2 q hq, hY.rel_scaled_by_t hq]
  have hrk : 0 ≤ q * T.rank_in_subset Y := mul_nonneg hq (by unfold ring_like_structure_on_relation.rank_in_subset; exact ENNReal.toReal_nonneg)
  rw [mul_sub, ENNReal.ofReal_sub _ hrk]
  exact tsub_le_iff_right.2 hrel


theorem padic_val_inequality_submodule {A : matroid_structure_entropy_decomposition_determinant_3} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq ι]
    [DecidableEq ι'] (ℓ : Nat.Primes) (ev : Matrix κ ι ℤ) (l l' : Matrix ι ι' ℤ) (u : ℤ) (hu : u ≠ 0)
    (s : Matrix ι' ι ℤ) (hs : s * (l - u • l') = 1) {S S' : A.M.Sub ι}
    (K : A.M.Sub ι') (main_implication_13 : S ≤ S') (h_zero_locus_prop : matroid_structure_entropy_decomposition_determinant_3.g_S_bound ev S = matroid_structure_entropy_decomposition_determinant_3.g_S_bound ev S')
    (existence_of_differentiable_determinant_function : matroid_structure_entropy_decomposition_determinant_3.equiv_extension_pointwise_iff ev S' = matroid_structure_entropy_decomposition_determinant_3.g_S_bound (l - u • l') K) (hl : matroid_structure_entropy_decomposition_determinant_3.g_S_bound l K ≤ S) (hl' : matroid_structure_entropy_decomposition_determinant_3.g_S_bound l' K ≤ S') :
    A.local_relation_at_prime ℓ ev S' + (padicValInt ℓ u : ℝ≥0∞) * ENNReal.ofReal (finite_strict_complete_distance.theta_log_map S' - finite_strict_complete_distance.theta_log_map S) ≤ A.local_relation_at_prime ℓ ev S := by
  have hX := A.approx_dual_basis ℓ S'
  have hY := A.approx_dual_basis ℓ S
  have hK0 := (A.approx_dual_basis ℓ K).1
  have hYX : A.conjugate_tau ℓ S ≤ A.conjugate_tau ℓ S' := (A.conjugate_tau ℓ).monotone main_implication_13
  have h_dim_bound : A.conjugate_tau ℓ S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 ev ⊥ = (A.conjugate_tau ℓ K).map (l - u • l') := by
    rw [← matroid_structure_entropy_decomposition_determinant_3.eq_inf_x, existence_of_differentiable_determinant_function, matroid_structure_entropy_decomposition_determinant_3.map_of_inverse ℓ hs]
  have h1 : (A.conjugate_tau ℓ K).map l ≤ A.conjugate_tau ℓ S := (A.op_commutes_with ℓ _ _).trans ((A.conjugate_tau ℓ).monotone hl)
  have h2 : (A.conjugate_tau ℓ K).map l' ≤ A.conjugate_tau ℓ S' := (A.op_commutes_with ℓ _ _).trans ((A.conjugate_tau ℓ).monotone hl')
  have implication_chain_4 : (A.conjugate_tau ℓ K).map l' ∈ (A.pl ℓ).T.C ι := (A.pl ℓ).T.map_preserves _ _ hK0.1
  have hu0 : -u ≠ 0 := neg_ne_zero.2 hu
  have complex_sign_to_zmod2 : padicValInt ℓ (-u) = padicValInt ℓ u := by simp [padicValInt]
  have h2' : (A.conjugate_tau ℓ K).map ((-u) • l') ≤ (A.pl ℓ).T.nat_poly_bound_growth_bound_predicates (padicValInt ℓ u) (A.conjugate_tau ℓ S') := by
    have P_holds_for_algebra_map : (-u) • l' = ((-u) • (1 : Matrix ι ι ℤ)) * l' := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [P_holds_for_algebra_map, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, A.cross_rel ℓ _ implication_chain_4 _ hu0, complex_sign_to_zmod2]
    exact (ring_like_structure_on_relation.strict_mono_iff _ implication_chain_4 hX.1.1).2 h2
  have hsplit : l - u • l' = l + (-u) • l' := by rw [neg_smul, sub_eq_add_neg]
  have hK : A.conjugate_tau ℓ S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 ev ⊥ ≤ A.conjugate_tau ℓ S ⊔ (A.pl ℓ).T.nat_poly_bound_growth_bound_predicates (padicValInt ℓ u) (A.conjugate_tau ℓ S') := by
    rw [h_dim_bound, hsplit]
    exact (padic_matrix_height_bounds.submodule_map_add_subadditive _ _ _).trans (sup_le_sup h1 h2')
  have log_bound_2 := ennreal_bound_via_lattice hX.1 hY.1 hYX ev (Nat.cast_nonneg _) hK
  rw [hX.2, hY.2] at log_bound_2
  have hB : (A.conjugate_tau ℓ S').map ev ≤ A.conjugate_tau ℓ (S.map (matrix_map_int_to_ring ℚ ev)) := by
    have := A.op_commutes_with ℓ ev S'
    have e : S.map (matrix_map_int_to_ring ℚ ev) = S'.map (matrix_map_int_to_ring ℚ ev) := h_zero_locus_prop
    rw [e]; exact this
  have hm : (A.conjugate_tau ℓ S).map ev ≤ (A.conjugate_tau ℓ S').map ev := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono ev hYX
  unfold matroid_structure_entropy_decomposition_determinant_3.local_relation_at_prime
  have hS : S'.map (matrix_map_int_to_ring ℚ ev) = S.map (matrix_map_int_to_ring ℚ ev) := h_zero_locus_prop.symm
  rw [hS]
  have hch := distance_structure_entropy_decomposition_determinant.rel_modular_law (A.pl ℓ).T.todistance_structure_entropy_decomposition_determinant (hm.trans hB) ((A.conjugate_tau ℓ S').map ev)
  rw [sup_eq_left.2 hB, sup_eq_right.2 hm, inf_eq_right.2 hB, inf_eq_left.2 hm] at hch
  rw [hch]
  have hq : ENNReal.ofReal ((padicValInt ℓ u : ℝ) * (finite_strict_complete_distance.theta_log_map S' - finite_strict_complete_distance.theta_log_map S)) =
      (padicValInt ℓ u : ℝ≥0∞) * ENNReal.ofReal (finite_strict_complete_distance.theta_log_map S' - finite_strict_complete_distance.theta_log_map S) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [← hq]
  exact add_le_add_right log_bound_2 _

end ennreal_padic_bound
end additive_combinatorics_sieve.Field
