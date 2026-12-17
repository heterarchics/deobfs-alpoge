import Proofs.local_height_descent_bounds

open scoped ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant NumberField

private abbrev analytic_mdiff_meromorphic_function {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c

private theorem const_matrix_mul {R : Type} [CommRing R] (a b : R) : analytic_mdiff_meromorphic_function (a * b) = analytic_mdiff_meromorphic_function a * analytic_mdiff_meromorphic_function b := by
  ext i j
  simp [Matrix.mul_apply]

private theorem const_matrix_add {R : Type} [CommRing R] (a b : R) : analytic_mdiff_meromorphic_function (a + b) = analytic_mdiff_meromorphic_function a + analytic_mdiff_meromorphic_function b := by
  ext i j
  simp

private theorem op_monotone_x (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.computable_with_exp_bound)
    {S S' : (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem op_le_identity (A : masking_structure) (ℓ : Nat.Primes) (c : A.computable_with_exp_bound) (U : A.M.Sub Unit) :
    A.B.op ℓ (analytic_mdiff_meromorphic_function c) (A.B.map_stab ℓ U) ≤ A.B.map_stab ℓ U := by
  refine (A.B.tate_data ℓ _ U).trans ((A.B.map_stab ℓ).mono ?_)
  have e : matrix_map_algebra_map_algebraic_number_theory_minkowski_2 (analytic_mdiff_meromorphic_function c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_smul_monotone _ _ U).trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one U).le

private theorem distinguished_submodule_eq_top (A : masking_structure) (ℓ : Nat.Primes) : A.B.map_stab ℓ (⊤ : A.M.Sub Unit) = (A.prime_subgroup ℓ).T.o := by
  rw [A.B.uniform_avg_eq_2]
  exact (A.prime_subgroup ℓ).matrix_sub_top_eq_pow

private theorem indicator_le_top (A : masking_structure) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.map_stab ℓ U ≤ (A.prime_subgroup ℓ).T.o := by
  rw [← distinguished_submodule_eq_top A ℓ]
  exact (A.B.map_stab ℓ).mono le_top

private theorem op_const_le_top (A : masking_structure) (ℓ : Nat.Primes) (c : A.computable_with_exp_bound) :
    A.B.op ℓ (analytic_mdiff_meromorphic_function c) (A.prime_subgroup ℓ).T.o ≤ (A.prime_subgroup ℓ).T.o := by
  rw [← distinguished_submodule_eq_top A ℓ]
  exact op_le_identity A ℓ c ⊤

private theorem op_coprime_fixes_distinguished (A : masking_structure) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m) (U : A.M.Sub Unit) :
    A.B.op ℓ (analytic_mdiff_meromorphic_function (m : A.computable_with_exp_bound)) (A.B.map_stab ℓ U) = A.B.map_stab ℓ U := by
  have e : analytic_mdiff_meromorphic_function (m : A.computable_with_exp_bound) = matrix_map_int_to_ring A.computable_with_exp_bound ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.map_stab ℓ U ∈ (A.prime_subgroup ℓ).T.C Unit := (A.B.approx_dual_basis ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have boolean_component_weight : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.op_matrix_map_eq, A.B.cross_rel ℓ _ hC _ hm0, boolean_component_weight, Nat.cast_zero]
  exact ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hC

private theorem op_const_monotone_sub (A : masking_structure) (ℓ : Nat.Primes) (c : A.computable_with_exp_bound) {S : (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit}
    (h : S ≤ (A.prime_subgroup ℓ).T.o) : A.B.op ℓ (analytic_mdiff_meromorphic_function c) S ≤ A.B.op ℓ (analytic_mdiff_meromorphic_function c) (A.prime_subgroup ℓ).T.o :=
  op_monotone_x A ℓ _ h

private theorem op_meet_join_inequality (A : masking_structure) (ℓ : Nat.Primes) (α β : A.computable_with_exp_bound) (hαβ : not_divisible_by_linear_comb ℓ α β)
    (Y Z : (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) (hY : A.B.op ℓ (analytic_mdiff_meromorphic_function α) (A.prime_subgroup ℓ).T.o ≤ Y)
    (morphism_evaluation_at_points : A.B.op ℓ (analytic_mdiff_meromorphic_function β) (A.prime_subgroup ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.map_stab ℓ U ≤ (A.B.map_stab ℓ U ⊓ Y) ⊔ (A.B.map_stab ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.computable_with_exp_bound) (W : (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit), A.B.op ℓ (analytic_mdiff_meromorphic_function c) (A.prime_subgroup ℓ).T.o ≤ W →
      A.B.op ℓ (analytic_mdiff_meromorphic_function (d * c)) (A.B.map_stab ℓ U) ≤ A.B.map_stab ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (op_le_identity A ℓ _ U) ?_
    rw [mul_comm, const_matrix_mul, A.B.op_mul]
    exact (op_const_monotone_sub A ℓ c ((op_le_identity A ℓ d U).trans (indicator_le_top A ℓ U))).trans hW
  calc A.B.map_stab ℓ U = A.B.op ℓ (analytic_mdiff_meromorphic_function (m : A.computable_with_exp_bound)) (A.B.map_stab ℓ U) := (op_coprime_fixes_distinguished A ℓ m hm U).symm
    _ = A.B.op ℓ (analytic_mdiff_meromorphic_function (x * α) + analytic_mdiff_meromorphic_function (y * β)) (A.B.map_stab ℓ U) := by rw [← const_matrix_add, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z morphism_evaluation_at_points))

private theorem rel_inf_eq (A : masking_structure) (ℓ : Nat.Primes) (α β : A.computable_with_exp_bound) (hαβ : not_divisible_by_linear_comb ℓ α β)
    (Y Z : (A.prime_subgroup ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) (hY : A.B.op ℓ (analytic_mdiff_meromorphic_function α) (A.prime_subgroup ℓ).T.o ≤ Y)
    (morphism_evaluation_at_points : A.B.op ℓ (analytic_mdiff_meromorphic_function β) (A.prime_subgroup ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ U) Y + (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ U) Z =
      (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ U) (Y ⊓ Z) := by
  have val_add_lattice := (A.prime_subgroup ℓ).T.rel_modular_law_pair (A := A.B.map_stab ℓ U) (B := A.B.map_stab ℓ U) (a := A.B.map_stab ℓ U ⊓ Y)
    (b := A.B.map_stab ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.prime_subgroup ℓ).T.rel_inf_eq_rel, (A.prime_subgroup ℓ).T.rel_inf_eq_rel, sup_idem, inf_idem,
    (A.prime_subgroup ℓ).T.rel_eq_zero_of_le_modular_lattice_metric (op_meet_join_inequality A ℓ α β hαβ Y Z hY morphism_evaluation_at_points U), zero_add] at val_add_lattice
  rw [val_add_lattice, ← (A.prime_subgroup ℓ).T.rel_inf_eq_rel (A.B.map_stab ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]

private theorem coprime_mul_right_main_estimates_and_descent_2 {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R} (hb : not_divisible_by_linear_comb ℓ a b)
    (hc : not_divisible_by_linear_comb ℓ a c) : not_divisible_by_linear_comb ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring

private theorem coprime_one_right_x {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : not_divisible_by_linear_comb ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩

theorem pairwise_relation_sum_bound_instance : pairwise_relation_sum_bound := by
  intro A ℓ k a Y X U co_intertwining hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ U) (Y v) =
      (A.prime_subgroup ℓ).T.rel (A.B.map_stab ℓ U) (s.inf Y) ∧ A.B.op ℓ (analytic_mdiff_meromorphic_function (∏ v ∈ s, a v)) (A.prime_subgroup ℓ).T.o ≤ s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.prime_subgroup ℓ).T.rel_eq_zero_of_le_modular_lattice_metric le_top], le_top⟩
    | insert v s boolean_component_weight ih =>
      have hcop : not_divisible_by_linear_comb ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => coprime_mul_right_main_estimates_and_descent_2 ℓ) (coprime_one_right_x ℓ _)
          fun w hw => co_intertwining (fun e => boolean_component_weight (e ▸ hw))
      rw [Finset.sum_insert boolean_component_weight, Finset.inf_insert, Finset.prod_insert boolean_component_weight, ih.1]
      refine ⟨rel_inf_eq A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [const_matrix_mul, A.B.op_mul]
        exact (op_monotone_x A ℓ _ (op_const_le_top A ℓ _)).trans (hY v).1
      · rw [mul_comm, const_matrix_mul, A.B.op_mul]
        exact (op_monotone_x A ℓ _ (op_const_le_top A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.prime_subgroup ℓ).T.rel_antimono_right _ (Finset.le_inf fun v _ => (hY v).2)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
