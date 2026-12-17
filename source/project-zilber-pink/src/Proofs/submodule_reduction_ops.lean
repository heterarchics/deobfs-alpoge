import Proofs.local_height_descent_bounds

open scoped ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant NumberField

private abbrev const_matrix_unit {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c

private theorem const_matrix_mul {R : Type} [CommRing R] (a b : R) : const_matrix_unit (a * b) = const_matrix_unit a * const_matrix_unit b := by
  ext i j
  simp [Matrix.mul_apply]

private theorem const_matrix_add {R : Type} [CommRing R] (a b : R) : const_matrix_unit (a + b) = const_matrix_unit a + const_matrix_unit b := by
  ext i j
  simp

private theorem op_monotone_x (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.main_hypotheses_bundle_automorphic_transfer_framework_2)
    {S S' : (A.filter_add_step ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem op_le_identity (A : masking_structure) (ℓ : Nat.Primes) (c : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (U : A.M.Sub Unit) :
    A.B.op ℓ (const_matrix_unit c) (A.B.conjugate_tau ℓ U) ≤ A.B.conjugate_tau ℓ U := by
  refine (A.B.tate_data ℓ _ U).trans ((A.B.conjugate_tau ℓ).mono ?_)
  have e : quotient_alg_hom_cyclotomic_quotient_ring_construction (const_matrix_unit c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_le _ _ U).trans (matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self U).le

private theorem distinguished_submodule_eq_top (A : masking_structure) (ℓ : Nat.Primes) : A.B.conjugate_tau ℓ (⊤ : A.M.Sub Unit) = (A.filter_add_step ℓ).T.o := by
  rw [A.B.uniform_avg_eq]
  exact (A.filter_add_step ℓ).matrix_sub_top_eq_pow

private theorem b_image_le_T_o (A : masking_structure) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.conjugate_tau ℓ U ≤ (A.filter_add_step ℓ).T.o := by
  rw [← distinguished_submodule_eq_top A ℓ]
  exact (A.B.conjugate_tau ℓ).mono le_top

private theorem op_const_le_top (A : masking_structure) (ℓ : Nat.Primes) (c : A.main_hypotheses_bundle_automorphic_transfer_framework_2) :
    A.B.op ℓ (const_matrix_unit c) (A.filter_add_step ℓ).T.o ≤ (A.filter_add_step ℓ).T.o := by
  rw [← distinguished_submodule_eq_top A ℓ]
  exact op_le_identity A ℓ c ⊤

private theorem op_coprime_fixes_distinguished (A : masking_structure) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m) (U : A.M.Sub Unit) :
    A.B.op ℓ (const_matrix_unit (m : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (A.B.conjugate_tau ℓ U) = A.B.conjugate_tau ℓ U := by
  have e : const_matrix_unit (m : A.main_hypotheses_bundle_automorphic_transfer_framework_2) = matrix_map_int_to_ring A.main_hypotheses_bundle_automorphic_transfer_framework_2 ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.conjugate_tau ℓ U ∈ (A.filter_add_step ℓ).T.C Unit := (A.B.approx_dual_basis ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have boolean_component_weight : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.op_matrix_map_eq, A.B.cross_rel ℓ _ hC _ hm0, boolean_component_weight, Nat.cast_zero]
  exact ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hC

private theorem op_const_monotone_sub (A : masking_structure) (ℓ : Nat.Primes) (c : A.main_hypotheses_bundle_automorphic_transfer_framework_2) {S : (A.filter_add_step ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit}
    (h : S ≤ (A.filter_add_step ℓ).T.o) : A.B.op ℓ (const_matrix_unit c) S ≤ A.B.op ℓ (const_matrix_unit c) (A.filter_add_step ℓ).T.o :=
  op_monotone_x A ℓ _ h

private theorem op_meet_join_inequality (A : masking_structure) (ℓ : Nat.Primes) (α β : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (hαβ : not_divisible_by_linear_comb ℓ α β)
    (Y Z : (A.filter_add_step ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) (hY : A.B.op ℓ (const_matrix_unit α) (A.filter_add_step ℓ).T.o ≤ Y)
    (one_point_weighted_sum_probabilistic_independence_bounds : A.B.op ℓ (const_matrix_unit β) (A.filter_add_step ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.conjugate_tau ℓ U ≤ (A.B.conjugate_tau ℓ U ⊓ Y) ⊔ (A.B.conjugate_tau ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (W : (A.filter_add_step ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit), A.B.op ℓ (const_matrix_unit c) (A.filter_add_step ℓ).T.o ≤ W →
      A.B.op ℓ (const_matrix_unit (d * c)) (A.B.conjugate_tau ℓ U) ≤ A.B.conjugate_tau ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (op_le_identity A ℓ _ U) ?_
    rw [mul_comm, const_matrix_mul, A.B.op_mul]
    exact (op_const_monotone_sub A ℓ c ((op_le_identity A ℓ d U).trans (b_image_le_T_o A ℓ U))).trans hW
  calc A.B.conjugate_tau ℓ U = A.B.op ℓ (const_matrix_unit (m : A.main_hypotheses_bundle_automorphic_transfer_framework_2)) (A.B.conjugate_tau ℓ U) := (op_coprime_fixes_distinguished A ℓ m hm U).symm
    _ = A.B.op ℓ (const_matrix_unit (x * α) + const_matrix_unit (y * β)) (A.B.conjugate_tau ℓ U) := by rw [← const_matrix_add, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z one_point_weighted_sum_probabilistic_independence_bounds))

private theorem rel_inf_eq (A : masking_structure) (ℓ : Nat.Primes) (α β : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (hαβ : not_divisible_by_linear_comb ℓ α β)
    (Y Z : (A.filter_add_step ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) (hY : A.B.op ℓ (const_matrix_unit α) (A.filter_add_step ℓ).T.o ≤ Y)
    (one_point_weighted_sum_probabilistic_independence_bounds : A.B.op ℓ (const_matrix_unit β) (A.filter_add_step ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.filter_add_step ℓ).T.rel (A.B.conjugate_tau ℓ U) Y + (A.filter_add_step ℓ).T.rel (A.B.conjugate_tau ℓ U) Z =
      (A.filter_add_step ℓ).T.rel (A.B.conjugate_tau ℓ U) (Y ⊓ Z) := by
  have val_add_modular := (A.filter_add_step ℓ).T.rel_modular_identity_submodule_relation_properties (A := A.B.conjugate_tau ℓ U) (B := A.B.conjugate_tau ℓ U) (a := A.B.conjugate_tau ℓ U ⊓ Y)
    (b := A.B.conjugate_tau ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.filter_add_step ℓ).T.rel_inf_eq_rel, (A.filter_add_step ℓ).T.rel_inf_eq_rel, sup_idem, inf_idem,
    (A.filter_add_step ℓ).T.rel_zero_of_le (op_meet_join_inequality A ℓ α β hαβ Y Z hY one_point_weighted_sum_probabilistic_independence_bounds U), zero_add] at val_add_modular
  rw [val_add_modular, ← (A.filter_add_step ℓ).T.rel_inf_eq_rel (A.B.conjugate_tau ℓ U) (Y ⊓ Z)]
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

private theorem coprime_one_right_2 {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : not_divisible_by_linear_comb ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩

theorem pairwise_relation_sum_bound_instance : pairwise_relation_sum_bound := by
  intro A ℓ k a Y X U co_intertwining hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.filter_add_step ℓ).T.rel (A.B.conjugate_tau ℓ U) (Y v) =
      (A.filter_add_step ℓ).T.rel (A.B.conjugate_tau ℓ U) (s.inf Y) ∧ A.B.op ℓ (const_matrix_unit (∏ v ∈ s, a v)) (A.filter_add_step ℓ).T.o ≤ s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.filter_add_step ℓ).T.rel_zero_of_le le_top], le_top⟩
    | insert v s boolean_component_weight ih =>
      have hcop : not_divisible_by_linear_comb ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => coprime_mul_right_main_estimates_and_descent_2 ℓ) (coprime_one_right_2 ℓ _)
          fun w hw => co_intertwining (fun e => boolean_component_weight (e ▸ hw))
      rw [Finset.sum_insert boolean_component_weight, Finset.inf_insert, Finset.prod_insert boolean_component_weight, ih.1]
      refine ⟨rel_inf_eq A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [const_matrix_mul, A.B.op_mul]
        exact (op_monotone_x A ℓ _ (op_const_le_top A ℓ _)).trans (hY v).1
      · rw [mul_comm, const_matrix_mul, A.B.op_mul]
        exact (op_monotone_x A ℓ _ (op_const_le_top A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.filter_add_step ℓ).T.rel_antitone_right_submodule_relation_properties _ (Finset.le_inf fun v _ => (hY v).2)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
