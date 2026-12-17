module

public import Proofs.ball_limit_convexity
public import Proofs.delta_bounded_paths
public import Proofs.submodule_reindex_membership
public import Proofs.empty_module_17

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

theorem matrix_det_mul_inverse {ι κ : Type} [Fintype κ] [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (R : Type) [CommRing R] (h : s * t = 1) : matrix_map_int_to_ring R s * matrix_map_int_to_ring R t = 1 := by
  have := Matrix.map_mul (L := s) (M := t) (f := Int.castRingHom R)
  rw [h, Matrix.map_one _ (map_zero _) (map_one _)] at this
  exact this.symm

theorem det_permutation_matrix_equiv {ι κ : Type} (R : Type) [CommRing R] (e : ι ≃ κ) : matrix_map_int_to_ring R (equivalence_permutation_matrix ℤ e) = equivalence_permutation_matrix R e := by
  ext k i
  simp [equivalence_permutation_matrix]

theorem det_permutation_inverse_product {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) : equivalence_permutation_matrix ℤ e.symm * equivalence_permutation_matrix ℤ e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j) (fun k _ hk => by simp [equivalence_permutation_matrix, hk.symm]) (by simp)]
  simp [equivalence_permutation_matrix, Matrix.one_apply, eq_comm]

theorem matroid_structure_entropy_decomposition_determinant_2.Sub.sup_submodule_map_unit {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{0} R} {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod U).map (fun (_ : Unit) (_ : Unit × J) => (1 : R)) = Finset.univ.sup U := by
  refine (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image_eq_map (fun (_ : Unit) (_ : J) => (1 : R)) U).symm.trans ?_
  refine Finset.sup_congr rfl fun j _ => ?_
  have one : (fun _ _ => 1 : Matrix Unit Unit R) = 1 := by ext; simp
  exact (congrArg (fun t : Matrix Unit Unit R => (U j).map t) one).trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one _)

namespace adelic_structure
variable {A : adelic_structure} {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem kernel_submodule_trivial [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    psi_bot_comap t S = ⊥ := by
  rw [psi_bot_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_bot_eq_bot (matrix_det_mul_inverse ℚ h), inf_bot_eq]

theorem eval_bottom_submodule_zero (n : A.X ℓ) : A.local_weight_at_prime ℓ (⊥ : A.M.Sub ι) n = 0 := by
  rw [local_weight_at_prime, base_change_bot, ring_like_structure_on_relation.limit_of_bottom_is_zero n.pt.2]

theorem eval_top_submodule_zero_when_pl_zero {n : A.X ℓ} (hn : (A.pl ℓ).atom_2 n = 0) : A.local_weight_at_prime ℓ (⊤ : A.M.Sub ι) n = 0 := by
  rw [local_weight_at_prime, map_top_is_identity, ring_like_structure_on_relation.limit_of_full_space n.pt.2, ← theory_with_continuous_lub.atom_2, hn, mul_zero]

theorem weight_additivity_submodule_elimination_and_entropy (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X ℓ) :
    A.local_weight_at_prime ℓ (sub_equiv_congr S S') n = A.local_weight_at_prime ℓ S n + A.local_weight_at_prime ℓ S' n := by
  rw [local_weight_at_prime, sub_equiv_congr, A.sub_module_cond, ring_like_structure_on_relation.limit_additive_in_sub (A.approx_dual_basis ℓ S).1 (A.approx_dual_basis ℓ S').1 n.pt.2, local_weight_at_prime, local_weight_at_prime]

theorem weight_invariant_under_matrix_map [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι)
    (n : A.X ℓ) : A.local_weight_at_prime ℓ (mapped_sub t S) n = A.local_weight_at_prime ℓ S n := by
  rw [local_weight_at_prime, lattice_map_of_inverse ℓ h, ring_like_structure_on_relation.map_invariance_under_split_epi h (A.approx_dual_basis ℓ S).1 n.pt.2, local_weight_at_prime]

theorem weight_invariant_under_equiv_submodule_elimination_and_entropy (e : ι ≃ κ) (S : A.M.Sub ι) (n : A.X ℓ) : A.local_weight_at_prime ℓ (bounded_equiv e S) n = A.local_weight_at_prime ℓ S n := by
  classical
  rw [← weight_invariant_under_matrix_map ℓ (det_permutation_inverse_product e) S n, mapped_sub, det_permutation_matrix_equiv]

theorem weight_of_sum_over_index (U : ι → A.M.Sub Unit) (n : A.X ℓ) : A.local_weight_at_prime ℓ (matrix_step_filtration_foundations.singletons_iInf U) n = ∑ j, A.local_weight_at_prime ℓ (U j) n := by
  revert U
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ U : ι → A.M.Sub Unit,
    A.local_weight_at_prime ℓ (matrix_step_filtration_foundations.singletons_iInf U) n = ∑ j, A.local_weight_at_prime ℓ (U j) n) (fun α β _ e ih U => ?_) (fun U => ?_) (fun α _ ih U => ?_) ι
  · let : Fintype α := .ofEquiv β e.symm
    have h := weight_invariant_under_equiv_submodule_elimination_and_entropy ℓ e (matrix_step_filtration_foundations.singletons_iInf (U ∘ e)) n
    rw [submodule_reindex_membership.map_equiv_reindex, Function.comp_assoc, e.self_comp_symm, Function.comp_id, ih] at h
    rw [h, ← e.sum_comp]
    rfl
  · rw [submodule_reindex_membership.submodule_eq_of_isEmpty (matrix_step_filtration_foundations.singletons_iInf U) ⊥, eval_bottom_submodule_zero, Fintype.sum_empty]
  · have h := weight_invariant_under_equiv_submodule_elimination_and_entropy ℓ (Equiv.optionEquivSumPUnit α) (matrix_step_filtration_foundations.singletons_iInf U) n
    have e : U ∘ (Equiv.optionEquivSumPUnit α).symm = Sum.elim (U ∘ some) fun _ : Unit => U none := by
      funext j
      cases j <;> rfl
    rw [submodule_reindex_membership.map_equiv_reindex, e, submodule_reindex_membership.map_sum_elim_distributes, submodule_reindex_membership.pi_unit_const, weight_additivity_submodule_elimination_and_entropy, ih] at h
    rw [← h, Fintype.sum_option, add_comm]
    rfl

theorem bilinear_form_as_integral_of_step {y : A.M.F} (hy : (range y.step).Finite) {n : A.X ℓ} (hn : (A.pl ℓ).atom_2 n = 0) :
    (A.pl ℓ).b y n = ∫ a, A.local_weight_at_prime ℓ (y.step a) n := by
  simp only [(A.pl ℓ).bilinear_form_integral_representation y hy n hn, local_weight_at_prime, A.uniform_avg_eq]

theorem prime_level_join_relation [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.prime_local_relation_measure ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (sub_equiv_congr S S') =
      (A.pl ℓ).T.rel (A.map_stab ℓ (S ⊔ S')) (A.map_stab ℓ S ⊔ A.map_stab ℓ S') := by
  have cast : matrix_map_int_to_ring ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [Matrix.one_apply]
  simp only [prime_local_relation_measure, sub_equiv_congr, cast, A.sub_module_cond, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

theorem weight_submodular_inequality_submodule_elimination_and_entropy (d : entropy_structure A) {S S' : A.M.Sub ι} (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') (n : A.X ℓ) :
    A.local_weight_at_prime ℓ S n + A.local_weight_at_prime ℓ S' n - A.prime_join_defect ℓ S S' ≤ A.local_weight_at_prime ℓ (S ⊔ S') n + A.local_weight_at_prime ℓ (S ⊓ S') n := by
  classical
  have fin := smith_invariant_finite_of_valuation_finite ℓ (d.summable (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) _ (vanishing_product hS hS'))
  rw [prime_level_join_relation] at fin
  simp only [local_weight_at_prime, lattice_map_inf]
  exact ring_like_structure_on_relation.submodular_inequality_shift_lift_convexity (A.approx_dual_basis ℓ S).1 (A.approx_dual_basis ℓ S').1 (A.approx_dual_basis ℓ _).1 ((A.map_stab ℓ).mono.le_map_sup S S') fin n.pt.2

theorem red_le_T_rel_supremum (P : Nat.Primes) {J : Type} (s : Finset J) (S : J → A.M.Sub Unit) :
    (A.res P).M.rel (A.red P (s.sup S)) (s.sup fun j => A.red P (S j)) ≤
      (A.pl P).T.rel (A.map_stab P (s.sup S)) (s.sup fun j => A.map_stab P (S j)) := by
  have h := (A.transfer_map_matrix_compatibility P (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun j : s => S j)).2
  have cast : ∀ (R : Type) [CommRing R],
      matrix_map_int_to_ring R (fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) = fun _ _ => 1 := fun R _ => by
    funext _ _
    exact Int.cast_one
  rw [red_prod_sub_commute, lattice_map_prod, cast, cast, matroid_structure_entropy_decomposition_determinant_2.Sub.sup_submodule_map_unit, matroid_structure_entropy_decomposition_determinant_2.Sub.sup_submodule_map_unit, matroid_structure_entropy_decomposition_determinant_2.Sub.sup_submodule_map_unit] at h
  simpa only [Finset.univ_eq_attach, Finset.sup_attach s S, Finset.sup_attach s fun j => A.red P (S j),
    Finset.sup_attach s fun j => A.map_stab P (S j)] using h

theorem preserved_under_submodule_elimination_and_entropy_3 (P : Nat.Primes) {y : A.M.F} {δ R : ℝ} (hy : step_function_is_staircase y δ R) : step_function_is_staircase (A.res_functorial_map P y) δ R :=
  hy.ball_map _ _ _

end adelic_structure

namespace entropy_structure
open adelic_structure
variable {A : adelic_structure} (d : entropy_structure A) {y z : A.M.F} {δ R : ℝ}
include d

theorem step_relation_bound_for_sum (hδ : 0 < δ) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R)
    (P : Nat.Primes) (i : ℤ) :
    valued_lattice.rel ((A.res_functorial_map P (y ⊞₂ z)).step (i * δ)) ((A.res_functorial_map P y ⊞₂ A.res_functorial_map P z).step (i * δ)) ≤
      ((A.pl P).T.rel (A.map_stab P ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.map_stab P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  have fin := d.lattice_sup_rel_finite hδ successor_x cubic_polynomial_log_height_main_inequality hy hz P i
  rw [step_commutes_with_red, (preserved_under_submodule_elimination_and_entropy_3 P hy).add_step hδ (preserved_under_submodule_elimination_and_entropy_3 P hz)]
  rw [hy.add_step hδ hz] at fin ⊢
  set s := Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊
  set S : ℤ → A.M.Sub Unit := fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)
  have low : (s.sup fun j => A.red P (S j)) ≤ A.red P (s.sup S) :=
    Finset.sup_le fun j hj => (A.red P).mono (Finset.le_sup hj)
  refine (valued_lattice.rel_antimono_right _ (b := s.sup fun j => A.red P (S j))
    (Finset.sup_mono_fun fun j _ => (A.red P).mono.map_inf_le _ _)).trans ?_
  rw [valued_lattice.rel, inf_eq_right.2 low, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, ← finite_strict_complete_distance.rel_toReal_eq_rank_sub low]
  exact ENNReal.toReal_mono fin (red_le_T_rel_supremum P s S)

theorem integral_difference_bound_height_and_prime_bounds (hδ : 0 < δ) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R)
    (P : Nat.Primes) :
    ∫ p, |p.1 - p.2| ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure (A.res_functorial_map P (y ⊞₂ z)) (A.res_functorial_map P y ⊞₂ A.res_functorial_map P z) ≤ 2 * A.Sub_scaled P y z := by
  have hw := preserved_under_submodule_elimination_and_entropy_3 P ((hy.delta_bounded_round_down hδ).box hδ (hz.delta_bounded_round_down hδ))
  have hw' := (preserved_under_submodule_elimination_and_entropy_3 P (hy.delta_bounded_round_down hδ)).box hδ (preserved_under_submodule_elimination_and_entropy_3 P (hz.delta_bounded_round_down hδ))
  have two : ((2 * ⌊R / δ⌋₊ : ℕ) : ℝ) * δ = ⌊R / δ⌋₊ * δ + ⌊R / δ⌋₊ * δ := by push_cast; ring
  rw [step_function_structure_entropy_decomposition_determinant.integral_abs_diff_copair (by simp only [projection_preserves_mean_and_support, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]), discrete_sum_with_lattice P hδ hy hz,
    integral_step_function_as_sum_entropy_decomposition_determinant hδ (r := 2 * ⌊R / δ⌋₊) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => valued_lattice.rel_eq_zero_of_le_modular_lattice_metric (by rw [hw'.exists_bounded.low a (two ▸ ha)]; exact le_top))
      (fun a ha => valued_lattice.rel_eq_zero_of_le_modular_lattice_metric (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hδ.le) zero_le_two
  push_cast
  exact Finset.sum_le_sum fun i _ => by exact_mod_cast d.step_relation_bound_for_sum hδ successor_x cubic_polynomial_log_height_main_inequality hy hz P i

end entropy_structure
end entropy_decomposition_determinant
