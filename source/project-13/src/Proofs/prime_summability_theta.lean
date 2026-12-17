import Proofs.local_height_subadditivity

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

namespace summable_log_times_b

theorem prime_level_join_relation (A : masking_structure) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.local_relation_at_prime ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.Sub_sum U') =
      (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ (U ⊔ U')) (A.B.map_stab ℓ U ⊔ A.B.map_stab ℓ U') := by
  have cast : matrix_map_int_to_ring A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [witt_vector_structure_algebraic_number_theory_minkowski.local_relation_at_prime, cast, A.B.sub_module_cond, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

theorem relation_finite_not_infinite (A : masking_structure) {U U' : A.M.Sub Unit} (hU : A.sub_module_closure_inductive U) (hU' : A.sub_module_closure_inductive U') :
    A.B.log_weighted_sum_ennreal (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.Sub_sum U') ≠ ∞ :=
  A.dg.summable _ _ (matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.Sub_sum hU hU')

theorem summand_finite_if_sum_finite {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞)
    (ℓ : Nat.Primes) :
    f ℓ ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem summable_log_times_f {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  refine (ENNReal.summable_toReal h).congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

end summable_log_times_b

open summable_log_times_b in
theorem summable_log_times_b_result : summable_log_times_b := by
  intro A U U' hU hU'
  have h := relation_finite_not_infinite A hU hU'
  simp only [witt_vector_structure_algebraic_number_theory_minkowski.log_weighted_sum_ennreal, prime_level_join_relation] at h
  exact ⟨summand_finite_if_sum_finite h, summable_log_times_f h⟩

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

theorem main_theta_partial_sum_bound (h : summable_log_times_b) : log_sum_bound_by_q_term := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.sup_relation_real ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.sup_relation_real ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold witt_vector_structure_algebraic_number_theory_minkowski.prime_excluded_weighted_sum_group_action_invariance witt_vector_structure_algebraic_number_theory_minkowski.ultrafilter_weighted_prime_log_sum
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance

end

end

section

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant

namespace rel_additive_decomposition

theorem rel_decomposition_sub_sup {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X)
    (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.rel_sup_right X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W),
      T.rel_sup_right Y W,
    sup_comm X W, T.rel_sup_left_simplify (le_sup_right : W ≤ Y ⊔ W) X]

end rel_additive_decomposition

theorem padic_val_bound_by_norm_local_height_subadditivity_3 : rel_additive_decomposition := by
  intro A ℓ a U U' ha
  have hY : A.B.map_stab ℓ (U ⊓ U') ≤ A.B.map_stab ℓ U := (A.B.map_stab ℓ).mono inf_le_left
  have hY' : A.B.map_stab ℓ (U ⊓ U') ≤ A.B.map_stab ℓ U' := (A.B.map_stab ℓ).mono inf_le_right
  have split := rel_additive_decomposition.rel_decomposition_sub_sup hY
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.prime_subgroup ℓ).T.o)
  rw [A.B.tate_bound ℓ a U ha, A.B.tate_bound ℓ a _ ha] at split
  have finite : (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ U)
      (A.B.map_stab ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.prime_subgroup ℓ).T.o) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg nonneg (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _))] at real
  calc A.B.submodule_rel_value ℓ a U U'
      ≤ ((A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ U)
          (A.B.map_stab ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.prime_subgroup ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.prime_subgroup ℓ).T.rel_antimono_right _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * valued_lattice.rel U U' := by
        rw [valued_lattice.rel, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, mul_sub]
        linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance

end

end

section

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

namespace ennreal_to_real_bound

theorem toReal_bound_from_ennreal_inequality {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞)
    (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem rel_ne_top_for_nonzero_shift {A₀ : adelic_structure} {F : Type} [Field F] [NumberField F] (B : witt_vector_structure_algebraic_number_theory_minkowski A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.map_stab ℓ U) (B.map_stab ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (ultrafilter_limit_completeness.rel_antimono_right _ _ le_sup_right)
  rw [B.tate_bound ℓ a U ha]
  exact ENNReal.ofReal_ne_top

end ennreal_to_real_bound

open ennreal_to_real_bound in
theorem summable_log_implies_height_subadditivity : summable_log_times_b → ennreal_to_real_bound := by
  intro h A ℓ a U U' V ha hU hU'
  unfold witt_vector_structure_algebraic_number_theory_minkowski.submodule_rel_value witt_vector_structure_algebraic_number_theory_minkowski.sup_relation_real
  exact toReal_bound_from_ennreal_inequality (translated_relation_scaled_measure.rel_subadditivity_via_join _ _ _ _)
    (rel_ne_top_for_nonzero_shift A.B ℓ ha U V) (rel_ne_top_for_nonzero_shift A.B ℓ ha U' V)
        ((h A U U' hU hU').1 ℓ)

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance

end

end

section

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace rel_subadditive_lattice_bounds
variable {T : ring_like_structure_on_relation}

theorem rel_meet_inequality (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.rel_triangle_inequality_modular_lattice_metric_3 X (X ⊓ Y') _).trans ?_
  rw [T.rel_inf_eq_rel, add_comm]
  exact add_le_add (T.rel_meet_le X Y Y') le_rfl

theorem rel_meet_join_bound {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (val_add_lattice : T.rel B W + T.rel (S ⊓ S') W =
        T.rel S W + T.rel S' W) :
    T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.rel_modular_law_pair (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.rel_sup_right, T.rel_sup_right, ← sup_sup_distrib_right, T.rel_sup_right,
    T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)),
    T.rel_sup_right, ← val_add_lattice, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.rel_mono_left_modular_lattice_metric_2 le W)
  have triangular_map := T.rel_triangle_inequality_modular_lattice_metric_3 B (S ⊔ S') W
  rw [key, add_comm] at triangular_map
  exact (ENNReal.add_le_add_iff_right fin).1 triangular_map

end rel_subadditive_lattice_bounds

open rel_subadditive_lattice_bounds in
theorem main_result_from_hypotheses_local_height_subadditivity (hb : b_multiplicative_on_meet) (h : summable_log_times_b) : rel_subadditive_lattice_bounds := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.tate_bound ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ
      A.F * finite_strict_complete_distance.log_cubed_bound S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S)
  have val_add_lattice : (A.B.pl ℓ).T.rel (A.B.map_stab ℓ (U ⊔ U'))
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.map_stab ℓ U ⊓ A.B.map_stab ℓ U')
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.map_stab ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.map_stab ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a)
          (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, finite_strict_complete_distance.modular_law]
  have h_rel_uniform : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.map_stab ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top)
        ((A.B.pl ℓ).T.rel_antimono_right _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.rel_triangle_inequality_modular_lattice_metric_3 (A.B.map_stab ℓ V)
      ((A.B.map_stab ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓
        (A.B.map_stab ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (rel_meet_inequality _ _ _) (rel_meet_join_bound ((A.B.map_stab ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) val_add_lattice)))
  rw [← hb A ℓ U U'] at bound
  unfold witt_vector_structure_algebraic_number_theory_minkowski.submodule_rel_value witt_vector_structure_algebraic_number_theory_minkowski.sup_relation_real
  rw [← ENNReal.toReal_add (h_rel_uniform _ _) (h_rel_uniform _ _),
      ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h_rel_uniform _ _, h_rel_uniform _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨h_rel_uniform _ _, h_rel_uniform _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance

end

end

section

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski

namespace rel_decomposition_difference_bounds

private theorem rel_decomposition_sub_sup {T : ring_like_structure_on_relation} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.rel_sup_right B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _),
      T.rel_sup_right, sup_comm B,
    T.rel_sup_left_simplify le_sup_right]

private theorem rel_difference_bound_rel_decomposition_difference_bounds_3 {T : ring_like_structure_on_relation} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ}
    (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) :
    ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := rel_decomposition_sub_sup le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split,
      ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.rel_eq_zero_of_le_modular_lattice_metric le_sup_left
  simpa only [zero, add_zero] using translated_relation_scaled_measure.rel_subadditivity_via_join B S S' (S' ⊔ W)

end rel_decomposition_difference_bounds

open rel_decomposition_difference_bounds in
theorem hypothesis_implies_structure (h : summable_log_times_b) : rel_decomposition_difference_bounds := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.map_stab ℓ U' ≤ A.B.map_stab ℓ (U ⊔ U') := (A.B.map_stab ℓ).monotone le_sup_right
  have avg_mono : A.B.map_stab ℓ U ≤ A.B.map_stab ℓ (U ⊔ U') := (A.B.map_stab ℓ).monotone le_sup_left
  have key := rel_difference_bound_rel_decomposition_difference_bounds_3 (S := A.B.map_stab ℓ U) le hc (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule U')
      (A.B.tate_bound ℓ a (U ⊔ U') ha)
    (A.B.tate_bound ℓ a U' ha)
  have h_rel_ne_infinity : T.rel (A.B.map_stab ℓ (U ⊔ U')) (A.B.map_stab ℓ U ⊔ A.B.map_stab ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have h_rel_ne_infty : T.rel (A.B.map_stab ℓ U) (A.B.map_stab ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.rel_mono_left_modular_lattice_metric_2 avg_mono _).trans (T.rel_antimono_right _ le_sup_right))
    exact (A.B.tate_bound ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨h_rel_ne_infty, h_rel_ne_infinity⟩),
    ENNReal.toReal_add h_rel_ne_infty h_rel_ne_infinity] at key
  rw [valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_2, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold]
  exact key

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski

namespace norm_log_sum_formulas

theorem log_factorization_formula (n : ℕ) :
    Real.log n = ∑ ℓ ∈ measure_minkowski_constructions.mirror_pair_structure.support_function_set n, Real.log ℓ * (padicValNat ℓ n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h := Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p * (padicValNat p n : ℝ))
    fun p (hp : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), mul_comm]

theorem padicValInt_eq_padicValNat_abs (p : ℕ) (z : ℤ) : padicValInt p z = padicValNat p z.natAbs := rfl

theorem log_abs_of_nonzero_int {z : ℤ} (hz : z ≠ 0) : negation_vector z = Real.log z.natAbs := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  simp only [negation_vector, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

end norm_log_sum_formulas

open norm_log_sum_formulas in
theorem instance_local_height_subadditivity : norm_log_sum_formulas := by
  intro F _ _ q a ha
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have nonvanishing_log_representation : normalized_norm a = ∑ ℓ ∈ measure_minkowski_constructions.mirror_pair_structure.support_function_set (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) := by
    rw [normalized_norm, log_abs_of_nonzero_int hz, log_factorization_formula, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [padicValInt_eq_padicValNat_abs, mul_div_assoc]
  refine ⟨nonvanishing_log_representation, ?_⟩
  rw [adjusted_log_norm, nonvanishing_log_representation]
  by_cases hq : q ∈ measure_minkowski_constructions.mirror_pair_structure.support_function_set (Algebra.norm ℤ a).natAbs
  · rw [Finset.sum_erase_eq_sub hq, mul_comm]
  · have boolean_component_weight : padicValInt q (Algebra.norm ℤ a) = 0 := by
      rw [padicValInt_eq_padicValNat_abs]
      refine padicValNat.eq_zero_of_not_dvd fun hd => hq ?_
      refine Finset.mem_subtype.mpr ?_
      exact Nat.mem_primeFactors.mpr ⟨q.2, hd, hn⟩
    rw [Finset.erase_eq_of_notMem hq, boolean_component_weight]
    simp

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility

namespace height_formula_implication

theorem nonneg_t_from_height_bound {F : Type} [Field F] [NumberField F] (ℓ : Nat.Primes) (a : 𝓞 F) :
    0 ≤ Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end height_formula_implication

open height_formula_implication in
theorem unconditional_height_formula_implication : height_formula_implication := by
  intro le wronskian_to_basis_cond A q a U U' ha
  have hsum := (wronskian_to_basis_cond A.F q a ha).1
  have hrel : 0 ≤ valued_lattice.rel U U' := valued_lattice.rel_nonneg_modular_lattice_metric_2 U U'
  refine ⟨?_, ?_⟩
  · unfold witt_vector_structure_algebraic_number_theory_minkowski.prime_sum_log_relation
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [hsum, Finset.sum_mul]
    unfold witt_vector_structure_algebraic_number_theory_minkowski.prime_sum_log_relation
    calc _ ≤ ∑ ℓ ∈ (measure_minkowski_constructions.mirror_pair_structure.support_function_set (Algebra.norm ℤ a).natAbs).erase q,
            Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F) *
                valued_lattice.rel U U' := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le A ℓ a U U' ha) (Real.log_natCast_nonneg _)
      _ ≤ _ := by
          convert Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q _)
            (fun ℓ _ _ => mul_nonneg (nonneg_t_from_height_bound ℓ a) hrel)

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance

end

end
