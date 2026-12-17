module
public import Proofs.height_limit_bound
public import Proofs.step_function_discretization_2
public import Proofs.submodule_reindex_membership
public import Proofs.empty_module_8

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

theorem integer_matrix_map_preserves_inverse {ι κ : Type} [Fintype κ] [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (R : Type) [CommRing R] (h : s * t = 1) : matrix_map_int_to_ring R s * matrix_map_int_to_ring R t = 1 := by
  exact Matrix.map_mul.symm.trans
    ((congrArg (Matrix.map · (Int.castRingHom R)) h).trans (Matrix.map_one _ (map_zero _) (map_one _)))

theorem integer_matrix_map_of_equiv {ι κ : Type} (R : Type) [CommRing R] (e : ι ≃ κ) : matrix_map_int_to_ring R (equivalence_permutation_matrix ℤ e) = equivalence_permutation_matrix R e := by
  ext k i; by_cases h : e i = k <;> simp [matrix_map_int_to_ring, equivalence_permutation_matrix, h]

theorem integer_permutation_matrix_inverse {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) : equivalence_permutation_matrix ℤ e.symm * equivalence_permutation_matrix ℤ e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j) (fun k _ hk => by simp [equivalence_permutation_matrix, Ne.symm hk]) (by simp)]
  by_cases hij : i = j <;> simp [equivalence_permutation_matrix, Matrix.one_apply, hij, eq_comm]

theorem matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_via_map_one {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x U).map (fun (_ : Unit) (_ : Unit × J) => (1 : R)) = Finset.univ.sup U := by
  classical
  show (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x U).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : R)) = _
  refine le_antisymm (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 fun v boolean_component_weight => ?_) (Finset.sup_le fun j _ w hw => ?_)
  · show base_tag_true M.W _ v ∈ (Finset.univ.sup U).1
    rw [show base_tag_true M.W (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : R)) v = ∑ j, fun _ => v ((), j) by
      funext ⟨⟩; simp [mulVec_apply_x, Fintype.sum_prod_type, Finset.sum_apply], matroid_structure_entropy_decomposition_determinant_4.Sub.finset_sup_carrier]
    exact Submodule.sum_mem _ fun j _ =>
      Finset.le_sup (f := fun j => (U j).1) (Finset.mem_univ j) (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.1 boolean_component_weight j)
  · refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨fun p => if p.2 = j then w p.1 else 0, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun k => ?_, ?_⟩
    · obtain rfl | hk := eq_or_ne k j; exacts [by simpa using hw, by simp only [hk, ite_false]; exact zero_mem _]
    · funext ⟨⟩; simp [mulVec_apply_x, Fintype.sum_prod_type]

namespace matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem left_inverse_kills_submodule [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    psi_bot_comap t S = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot ℚ).2 ?_
  simpa [← tensor_action_mul, integer_matrix_map_preserves_inverse ℚ h, matrix_vec_mul_one] using
    congrArg (base_tag_true A.M.W (matrix_map_int_to_ring ℚ s)) ((Submodule.mem_bot ℚ).1 hx.2)

theorem trivial_submodule_eval_zero (n : A.X ℓ) : A.local_weight_at_prime ℓ (⊥ : A.M.Sub ι) n = 0 := by
  rw [matroid_structure_entropy_decomposition_determinant_3.local_weight_at_prime, bot_eq_bot]; exact (A.pl ℓ).T.height_of_bot_is_zero n.pt.2

theorem eval_zero_of_pl_zero {n : A.X ℓ} (hn : (A.pl ℓ).lub_value n = 0) : A.local_weight_at_prime ℓ (⊤ : A.M.Sub ι) n = 0 := by
  rw [local_weight_at_prime, top_equals_T_o, (A.pl ℓ).T.height_of_full_pow n.pt.2, show (A.pl ℓ).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.lub_value n.pt.1 = 0 from hn, mul_zero]

theorem eval_add_submodule_elimination_and_entropy (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X ℓ) :
    A.local_weight_at_prime ℓ (add_bounded_sub_properties S S') n = A.local_weight_at_prime ℓ S n + A.local_weight_at_prime ℓ S' n := by
  rw [local_weight_at_prime, local_weight_at_prime, local_weight_at_prime, add_bounded_sub_properties, A.sub_module_cond]; exact ring_like_structure_on_relation.height_additive_on_join (A.approx_dual_basis ℓ S).1 (A.approx_dual_basis ℓ S').1 n.pt.2

theorem eval_invariant_under_matrix_change [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι)
    (n : A.X ℓ) : A.local_weight_at_prime ℓ (g_S_bound t S) n = A.local_weight_at_prime ℓ S n := by
  rw [local_weight_at_prime, local_weight_at_prime, map_of_inverse ℓ h]; exact ring_like_structure_on_relation.height_invariant_under_invertible_map h (A.approx_dual_basis ℓ S).1 n.pt.2

theorem eval_invariant_under_equiv (e : ι ≃ κ) (S : A.M.Sub ι) (n : A.X ℓ) : A.local_weight_at_prime ℓ (equiv_index e S) n = A.local_weight_at_prime ℓ S n := by
  classical
  rw [equiv_index, ← integer_matrix_map_of_equiv]; exact eval_invariant_under_matrix_change ℓ (integer_permutation_matrix_inverse e) S n

theorem eval_sum_over_family (U : ι → A.M.Sub Unit) (n : A.X ℓ) : A.local_weight_at_prime ℓ (matrix_step_filtration_foundations.singletons_iInf U) n = ∑ j, A.local_weight_at_prime ℓ (U j) n := by
  revert U
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∀ U : ι → A.M.Sub Unit, A.local_weight_at_prime ℓ (matrix_step_filtration_foundations.singletons_iInf U) n = ∑ j, A.local_weight_at_prime ℓ (U j) n) ?_ ?_ ?_ ι
  · intro α β _ e ih U
    let : Fintype α := Fintype.ofEquiv β e.symm
    rw [show matrix_step_filtration_foundations.singletons_iInf U = equiv_index e (matrix_step_filtration_foundations.singletons_iInf (U ∘ e)) by rw [submodule_reindex_membership.map_equiv_pi]; congr 1; funext b; simp, eval_invariant_under_equiv, ih]
    exact e.sum_comp (fun b => A.local_weight_at_prime ℓ (U b) n)
  · intro U; rw [show U = fun _ => ⊥ from funext (·.elim), submodule_reindex_membership.pi_bot_x, trivial_submodule_eval_zero]; simp
  · intro α _ ih U
    rw [show matrix_step_filtration_foundations.singletons_iInf U = equiv_index (Equiv.optionEquivSumPUnit α).symm (matrix_step_filtration_foundations.singletons_iInf (Sum.elim (U ∘ some) fun _ => U none))
      by rw [submodule_reindex_membership.map_equiv_pi]; congr 1; funext o; cases o <;> rfl, eval_invariant_under_equiv, submodule_reindex_membership.pi_sum_elim_submodule_reindex_membership, eval_add_submodule_elimination_and_entropy, ih,
      submodule_reindex_membership.pi_unit_id, Fintype.sum_option, add_comm]
    rfl

theorem eval_integral_formula {y : A.M.F} (hy : (range y.step).Finite) {n : A.X ℓ} (hn : (A.pl ℓ).lub_value n = 0) :
    (A.pl ℓ).b y n = ∫ a, A.local_weight_at_prime ℓ (y.step a) n := by
  rw [(A.pl ℓ).b_as_integral_over_steps y hy n hn]; simp only [matroid_structure_entropy_decomposition_determinant_3.local_weight_at_prime, A.uniform_avg_eq]

theorem join_meet_identity [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.prime_local_relation_measure ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (add_bounded_sub_properties S S') =
      (A.pl ℓ).T.rel (A.stab_preserved_under ℓ (S ⊔ S')) (A.stab_preserved_under ℓ S ⊔ A.stab_preserved_under ℓ S') := by
  simp [prime_local_relation_measure, matrix_map_int_to_ring, Matrix.fromCols_map, Matrix.map_one, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, A.sub_module_cond]

theorem eval_submodular_inequality_submodule_elimination_and_entropy (d : entropy_structure A) {S S' : A.M.Sub ι} (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') (n : A.X ℓ) :
    A.local_weight_at_prime ℓ S n + A.local_weight_at_prime ℓ S' n - A.prime_join_defect ℓ S S' ≤ A.local_weight_at_prime ℓ (S ⊔ S') n + A.local_weight_at_prime ℓ (S ⊓ S') n := by
  classical
  simpa only [matroid_structure_entropy_decomposition_determinant_3.local_weight_at_prime, prime_join_defect, submodule_map_inf] using (A.pl ℓ).T.height_submodular_inequality_shift_lift_convexity (A.approx_dual_basis ℓ S).1 (A.approx_dual_basis ℓ S').1
    (A.approx_dual_basis ℓ (S ⊔ S')).1 (sup_le ((A.stab_preserved_under ℓ).monotone le_sup_left) ((A.stab_preserved_under ℓ).monotone le_sup_right))
    (by rw [← join_meet_identity]; exact finite_implies_measure_finite ℓ (d.summable _ _ (good_closed_under_sum_type hS hS'))) n.pt.2

theorem red_le_T_rel_inequality (P : Nat.Primes) {J : Type} (s : Finset J) (S : J → A.M.Sub Unit) :
    (A.res P).M.rel (A.red P (s.sup S)) (s.sup fun j => A.red P (S j)) ≤
      (A.pl P).T.rel (A.stab_preserved_under P (s.sup S)) (s.sup fun j => A.stab_preserved_under P (S j)) := by
  have c : ∀ (K : Type) [CommRing K], matrix_map_int_to_ring K (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) =
      fun _ _ => 1 := fun K _ => by ext; simp [matrix_map_int_to_ring]
  have key := (A.image_map_matrix_compatibility P (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j : s => S j)).2
  rw [c, c, red_commutes_with_sigma_map, eq_submodule_elimination_and_entropy, show (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) = fun _ _ => 1 from rfl,
    matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_via_map_one, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_via_map_one, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_via_map_one, Finset.univ_eq_attach, Finset.sup_attach] at key
  convert key using 2 <;> exact le_antisymm
    (Finset.sup_le fun j hj => Finset.le_sup_of_le (Finset.mem_attach s ⟨j, hj⟩) le_rfl)
    (Finset.sup_le fun j _ => Finset.le_sup_of_le j.2 le_rfl)

theorem preserved_under_map_submodule_elimination_and_entropy (P : Nat.Primes) {y : A.M.F} {δ R : ℝ} (hy : step_function_is_staircase y δ R) : step_function_is_staircase (A.field_map P y) δ R :=
  ⟨fun a => by simp only [red_step_commutes, hy.1 a], by rw [red_step_commutes, hy.2.1, red_preserves_top_additive_combinatorics_sieve],
    fun a ha => by rw [red_step_commutes, hy.2.2 a ha, red_of_bot_is_bot]⟩

end matroid_structure_entropy_decomposition_determinant_3

namespace entropy_structure
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {y z : A.M.F} {δ R : ℝ}
include d

theorem step_rel_bound_via_convolution (hδ : 0 < δ) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R)
    (P : Nat.Primes) (i : ℤ) :
    valued_lattice.rel ((A.field_map P (y ⊞₂ z)).step (i * δ)) ((A.field_map P y ⊞₂ A.field_map P z).step (i * δ)) ≤
      ((A.pl P).T.rel (A.stab_preserved_under P ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.stab_preserved_under P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  have hfin := d.rel_sup_finite hδ successor_x cubic_polynomial_log_height_main_inequality hy hz P i
  simp only [step_function_is_staircase.add_step_in_D hδ (preserved_under_map_submodule_elimination_and_entropy P hy) (preserved_under_map_submodule_elimination_and_entropy P hz) i, red_step_commutes]
  refine (valued_lattice.rel_antitone_right_submodule_relation_properties _ (Finset.sup_mono_fun
    (f := fun j : ℤ => A.red P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))
    fun j _ => (A.red P).monotone.map_inf_le _ _)).trans ?_
  rw [step_function_is_staircase.add_step_in_D hδ hy hz i] at hfin ⊢; rw [← finite_strict_complete_distance.rel_toReal_eq_rel]
  exact ENNReal.toReal_mono hfin (red_le_T_rel_inequality P _ _)

theorem integral_abs_diff_bound (hδ : 0 < δ) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R)
    (P : Nat.Primes) :
    ∫ p, |p.1 - p.2| ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure (A.field_map P (y ⊞₂ z)) (A.field_map P y ⊞₂ A.field_map P z) ≤ 2 * A.Sub_scaled P y z := by
  have hX := preserved_under_map_submodule_elimination_and_entropy P (step_function_is_staircase.box hδ (step_function_is_staircase.step_property_rounds_down_radius hδ hy) (step_function_is_staircase.step_property_rounds_down_radius hδ hz))
  have hY := step_function_is_staircase.box hδ (preserved_under_map_submodule_elimination_and_entropy P (step_function_is_staircase.step_property_rounds_down_radius hδ hy)) (preserved_under_map_submodule_elimination_and_entropy P (step_function_is_staircase.step_property_rounds_down_radius hδ hz))
  have hI := integral_of_step_function_via_riemann_sum (r := 2 * ⌊R / δ⌋₊)
    (f := fun a => valued_lattice.rel ((A.field_map P (y ⊞₂ z)).step a) ((A.field_map P y ⊞₂ A.field_map P z).step a)) hδ
    (fun a => by simp only [← hX.1 a, ← hY.1 a])
    (fun a ha => by
      have h : a ≤ -(⌊R / δ⌋₊ * δ + ⌊R / δ⌋₊ * δ) := by push_cast at ha; linarith
      simp [top_unique (hX.2.1.symm.trans_le (step_function_structure_entropy_decomposition_determinant.anti _ h)), top_unique (hY.2.1.symm.trans_le (step_function_structure_entropy_decomposition_determinant.anti _ h)),
        valued_lattice.rel])
    (fun a ha => by simp [hX.2.2 a (by push_cast at ha; linarith), valued_lattice.rel])
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hI
  rw [step_function_structure_entropy_decomposition_determinant.integral_abs_difference_equals_twice_relative_integral (by simp only [restriction_preserves_invariants, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]), hI, discrete_sum_with_lattice P hδ hy hz]
  gcongr with i; exact step_rel_bound_via_convolution d hδ successor_x cubic_polynomial_log_height_main_inequality hy hz P i

end entropy_structure
end entropy_decomposition_determinant
