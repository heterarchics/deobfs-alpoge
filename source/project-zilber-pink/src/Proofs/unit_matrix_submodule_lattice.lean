import Proofs.local_height_descent_bounds

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant NumberField

variable {A : masking_structure} {ℓ : Nat.Primes}

private def unit_matrix_submodule (A : masking_structure) (ℓ : Nat.Primes) (a : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (i : ℕ) : (A.filter_add_step ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit :=
  A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.filter_add_step ℓ).T.o

private theorem op_monotone_x {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.main_hypotheses_bundle_automorphic_transfer_framework_2) {S S' : (A.filter_add_step ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  have e := A.B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

private theorem b_image_le_T_o (S : A.M.Sub Unit) : A.B.conjugate_tau ℓ S ≤ (A.filter_add_step ℓ).T.o := by
  rw [A.B.uniform_avg_eq, ← (A.filter_add_step ℓ).matrix_sub_top_eq_pow]
  exact (A.filter_add_step ℓ).conjugate_tau.mono le_top

private theorem const_matrix_mul (b c : A.main_hypotheses_bundle_automorphic_transfer_framework_2) :
    (Matrix.of fun _ _ : Unit => b) * (Matrix.of fun _ _ : Unit => c) = Matrix.of fun _ _ : Unit => b * c := by
  ext
  simp [Matrix.mul_apply]

private theorem map_unit_matrix (c : A.main_hypotheses_bundle_automorphic_transfer_framework_2) :
    quotient_alg_hom_cyclotomic_quotient_ring_construction (Matrix.of fun _ _ : Unit => c) = (c : A.F) • (1 : Matrix Unit Unit A.F) := by
  ext
  simp [quotient_alg_hom_cyclotomic_quotient_ring_construction]

private theorem op_le_identity (c : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (S : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.conjugate_tau ℓ S) ≤ A.B.conjugate_tau ℓ S := by
  refine (A.B.tate_data ℓ _ S).trans ((A.B.conjugate_tau ℓ).mono ?_)
  rw [map_unit_matrix]
  exact (matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_le _ _ S).trans_eq (matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self S)

private theorem op_const_le_top (c : A.main_hypotheses_bundle_automorphic_transfer_framework_2) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.filter_add_step ℓ).T.o ≤ (A.filter_add_step ℓ).T.o := by
  have h := op_le_identity (ℓ := ℓ) c ⊤
  rwa [A.B.uniform_avg_eq, (A.filter_add_step ℓ).matrix_sub_top_eq_pow] at h

private theorem unit_matrix_submodule_antitone (a : A.main_hypotheses_bundle_automorphic_transfer_framework_2) {i j : ℕ} (h : i ≤ j) : unit_matrix_submodule A ℓ a j ≤ unit_matrix_submodule A ℓ a i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [unit_matrix_submodule, unit_matrix_submodule, pow_add, ← const_matrix_mul, A.B.op_mul]
  exact op_monotone_x _ (op_const_le_top _)

private theorem bound_monotone_sequence (a : A.main_hypotheses_bundle_automorphic_transfer_framework_2) {Z : ℕ → A.M.Sub Unit} (one_point_weighted_sum_probabilistic_independence_bounds : Monotone Z) {i r : ℕ} (hi : i < r) :
    lattice_sup_construction_main_estimates_and_descent_2 A ℓ a Z r ≤ A.B.conjugate_tau ℓ (Z i) ⊔ unit_matrix_submodule A ℓ a (i + 1) := by
  refine sup_le (Finset.sup_le fun j _ => ?_) (le_sup_of_le_right (unit_matrix_submodule_antitone a hi))
  rcases le_or_gt j i with hj | hj
  · exact le_sup_of_le_left ((op_le_identity _ _).trans ((A.B.conjugate_tau ℓ).mono (one_point_weighted_sum_probabilistic_independence_bounds hj)))
  · exact le_sup_of_le_right ((op_monotone_x _ (b_image_le_T_o _)).trans (unit_matrix_submodule_antitone a hj))

private theorem padic_val_norm_pow (a : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (n : ℕ) :
    (padicValInt ℓ (Algebra.norm ℤ (a ^ n)) : ℝ) = n * padicValInt ℓ (Algebra.norm ℤ a) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [map_pow, padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]

private theorem rel_intersection_consecutive (a : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (ha : a ≠ 0) (S : A.M.Sub Unit) (i : ℕ) :
    (A.filter_add_step ℓ).T.rel (A.B.conjugate_tau ℓ S ⊓ unit_matrix_submodule A ℓ a i) (unit_matrix_submodule A ℓ a (i + 1)) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * finite_strict_complete_distance.theta_log_map S) := by
  set c : ℝ := padicValInt ℓ (Algebra.norm ℤ a) / A.dim * finite_strict_complete_distance.theta_log_map S
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.dim_ge_one)) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S)
  have scalar : ∀ n : ℕ, (A.filter_add_step ℓ).T.rel (A.B.conjugate_tau ℓ S) (unit_matrix_submodule A ℓ a n) = ENNReal.ofReal (n * c) := by
    intro n
    rw [unit_matrix_submodule, A.B.tate_bound ℓ (a ^ n) S (pow_ne_zero n ha), padic_val_norm_pow a n]
    simp only [c, masking_structure.dim]
    ring_nf
  have hle : unit_matrix_submodule A ℓ a (i + 1) ≤ unit_matrix_submodule A ℓ a i := unit_matrix_submodule_antitone a (Nat.le_succ i)
  have key := (A.filter_add_step ℓ).T.rel_add (A := A.B.conjugate_tau ℓ S) (inf_le_inf_left _ hle) inf_le_left
  have e : A.B.conjugate_tau ℓ S ⊓ unit_matrix_submodule A ℓ a i ⊓ unit_matrix_submodule A ℓ a (i + 1) =
      A.B.conjugate_tau ℓ S ⊓ unit_matrix_submodule A ℓ a (i + 1) := by
    rw [inf_assoc, inf_eq_right.2 hle]
  rw [(A.filter_add_step ℓ).T.rel_inf_eq_rel, (A.filter_add_step ℓ).T.rel_inf_eq_rel, ← e, (A.filter_add_step ℓ).T.rel_inf_eq_rel, scalar, scalar, Nat.cast_succ, add_one_mul,
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hc) hc] at key
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 key).symm

private theorem rel_bound_with_gap (a : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (ha : a ≠ 0) (Z : ℕ → A.M.Sub Unit) (i : ℕ) (U : A.M.Sub Unit) :
    ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (finite_strict_complete_distance.theta_log_map U - finite_strict_complete_distance.theta_log_map (Z i)) 0) ≤
      (A.filter_add_step ℓ).T.rel (A.B.conjugate_tau ℓ U ⊓ unit_matrix_submodule A ℓ a i)
        (A.B.conjugate_tau ℓ (Z i) ⊔ unit_matrix_submodule A ℓ a (i + 1)) := by
  set P := A.B.conjugate_tau ℓ U ⊓ unit_matrix_submodule A ℓ a i
  set Y := A.B.conjugate_tau ℓ (Z i)
  set C := unit_matrix_submodule A ℓ a (i + 1)
  have boolean_component_weight : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim := div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.dim_ge_one)
  have hC : C ≤ unit_matrix_submodule A ℓ a i := unit_matrix_submodule_antitone a (Nat.le_succ i)
  have three_way_shifted_sum := (A.filter_add_step ℓ).T.rel_triangle_ineq P (Y ⊓ unit_matrix_submodule A ℓ a i ⊔ C) C
  rw [(A.filter_add_step ℓ).T.rel_sup_right_eq_submodule_relation_properties, rel_intersection_consecutive a ha U i, rel_intersection_consecutive a ha (Z i) i] at three_way_shifted_sum
  have infimum_related_value : Y ⊓ unit_matrix_submodule A ℓ a i ⊔ C = (Y ⊔ C) ⊓ unit_matrix_submodule A ℓ a i := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ hC, sup_comm C]
  have hP : (A.filter_add_step ℓ).T.rel P (Y ⊓ unit_matrix_submodule A ℓ a i ⊔ C) = (A.filter_add_step ℓ).T.rel P (Y ⊔ C) := by
    refine (A.filter_add_step ℓ).T.rel_meet_congr ?_
    rw [infimum_related_value, inf_comm (Y ⊔ C), ← inf_assoc, inf_eq_left.2 (inf_le_right : P ≤ unit_matrix_submodule A ℓ a i)]
  rw [hP] at three_way_shifted_sum
  refine le_trans ?_ (tsub_le_iff_right.2 three_way_shifted_sum)
  rw [← ENNReal.ofReal_sub _ (mul_nonneg boolean_component_weight (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _))]
  rcases le_total (finite_strict_complete_distance.theta_log_map U - finite_strict_complete_distance.theta_log_map (Z i)) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h, mul_sub]

theorem padic_val_relation_bound_main_estimates_and_descent_3 : padic_val_relation_bound_main_estimates_and_descent_2 := by
  intro A ℓ a Z r U ha one_point_weighted_sum_probabilistic_independence_bounds
  set X := lattice_sup_construction_main_estimates_and_descent_2 A ℓ a Z r
  set V := A.B.conjugate_tau ℓ U
  set W : ℕ → (A.filter_add_step ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit := fun i => V ⊓ (X ⊔ unit_matrix_submodule A ℓ a i)
  have anti : ∀ {i j}, i ≤ j → W j ≤ W i := fun h => inf_le_inf_left _ (sup_le_sup_left (unit_matrix_submodule_antitone a h) _)
  have chain : ∀ n, (A.filter_add_step ℓ).T.rel (W 0) (W n) = ∑ i ∈ Finset.range n, (A.filter_add_step ℓ).T.rel (W i) (W (i + 1)) := by
    intro n
    induction n with
    | zero => simp [(A.filter_add_step ℓ).T.rel_zero_of_le le_rfl]
    | succ n ih => rw [Finset.sum_range_succ, ← ih, (A.filter_add_step ℓ).T.rel_add (anti (Nat.le_succ n)) (anti (Nat.zero_le n))]
  have step : ∀ i < r, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim * max (finite_strict_complete_distance.theta_log_map U - finite_strict_complete_distance.theta_log_map (Z i)) 0) ≤
      (A.filter_add_step ℓ).T.rel (W i) (W (i + 1)) := by
    intro i hi
    have hle : X ⊔ unit_matrix_submodule A ℓ a (i + 1) ≤ X ⊔ unit_matrix_submodule A ℓ a i :=
      sup_le_sup_left (unit_matrix_submodule_antitone a (Nat.le_succ i)) _
    have e : W (i + 1) = W i ⊓ (X ⊔ unit_matrix_submodule A ℓ a (i + 1)) := by
      simp only [W]
      rw [inf_assoc, inf_eq_right.2 hle]
    rw [e, (A.filter_add_step ℓ).T.rel_inf_eq_rel]
    refine (rel_bound_with_gap a ha Z i U).trans ((A.filter_add_step ℓ).T.equivalence_preserves_inequality (inf_le_inf_left _ le_sup_right) ?_)
    exact sup_le (bound_monotone_sequence a one_point_weighted_sum_probabilistic_independence_bounds hi) le_sup_right
  have last : W r = V ⊓ X := by
    simp only [W]
    have h : unit_matrix_submodule A ℓ a r ≤ X := le_sup_right
    rw [sup_eq_left.2 h]
  have top : (A.filter_add_step ℓ).T.rel (W 0) (W r) = (A.filter_add_step ℓ).T.rel (W 0) X := by
    refine (A.filter_add_step ℓ).T.rel_meet_congr ?_
    rw [last, ← inf_assoc, inf_eq_left.2 (inf_le_left : W 0 ≤ V)]
  have boolean_component_weight : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / A.dim :=
    div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.dim_ge_one)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg boolean_component_weight (le_max_right _ _)]
  calc _ ≤ ∑ i ∈ Finset.range r, (A.filter_add_step ℓ).T.rel (W i) (W (i + 1)) :=
        Finset.sum_le_sum fun i hi => step i (Finset.mem_range.1 hi)
    _ = (A.filter_add_step ℓ).T.rel (W 0) X := (chain r).symm.trans top
    _ ≤ _ := (A.filter_add_step ℓ).T.rel_mono_left_modular_lattice_metric_3 inf_le_left X

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
