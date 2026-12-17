import Proofs.minkowski_house_bound

section

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module

variable {A : adelic_structure} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : witt_vector_structure_algebraic_number_theory_minkowski A F}
namespace graded_module_with_power_structure

theorem op_relation_monotone (h : graded_module_with_power_structure (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (X Y : (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y := by
  set P := h.pow ℓ
  have hd : ((Fintype.card (Fin (finrank ℚ F)) : ℕ) : ℝ≥0∞) ≠ 0 := by
    simpa using (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have key := P.rel (B.op ℓ t X) (B.op ℓ t Y)
  rw [h.e_op, h.e_op] at key
  have base := P.rel X Y
  have hle := (A.pl ℓ).T.rel_le_of_monotone_val_preserving (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t) (P.e ι X) (P.e ι Y)
  rw [← key, ← base] at hle
  exact (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).1 hle

theorem op_commutes_with_scaling (h : graded_module_with_power_structure (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (s : ℝ) {X : (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (hX : X ∈ (B.pl ℓ).T.C ι) :
    B.op ℓ t ((B.pl ℓ).T.power_2 s X) = (B.pl ℓ).T.power_2 s (B.op ℓ t X) := by
  set P := h.pow ℓ
  apply (P.e κ).injective
  rw [h.e_op, P.power_2, P.power_2, h.e_op, ← shifted_submodule_shift.shift_map_shift_lift_convexity (t := left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t) (hX := (P.mem X).1 hX)]

end graded_module_with_power_structure

end bounded_height_framework.algebraic_number_theory_minkowski

end

end

section

open scoped ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module

variable {A : adelic_structure} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : witt_vector_structure_algebraic_number_theory_minkowski A F}
namespace witt_vector_structure_algebraic_number_theory_minkowski

private theorem op_monotone_x (B : witt_vector_structure_algebraic_number_theory_minkowski A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤
        B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private theorem op_zero_matrix (B : witt_vector_structure_algebraic_number_theory_minkowski A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.op_matrix_map_eq ℓ (0 : Matrix κ ι ℤ) S
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_zero] at h
  simpa [matrix_map_int_to_ring] using h

private theorem op_sum_bound (B : witt_vector_structure_algebraic_number_theory_minkowski A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι]
    [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [op_zero_matrix]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)

omit [NumberField F] in
private theorem matrix_single_decomposition {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = matrix_map_int_to_ring (𝓞 F) (indicator_matrix_entropy_decomposition_determinant_2 ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * matrix_map_int_to_ring (𝓞 F) (indicator_matrix_entropy_decomposition_determinant_2 ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, indicator_matrix_entropy_decomposition_determinant_2, matrix_map_int_to_ring, hk, hi, @eq_comm _ k k', @eq_comm _ i i']

theorem op_pow_bound_local_relation_admissible_filter_3 (B : witt_vector_structure_algebraic_number_theory_minkowski A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.scalar_operator_bounded ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (op_sum_bound B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (op_sum_bound B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [matrix_single_decomposition, B.op_mul, B.op_mul, B.op_matrix_map_eq, B.op_matrix_map_eq]
  have height_bound_bilinear : (n.pt.1.pow ι).map (indicator_matrix_entropy_decomposition_determinant_2 ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id] using matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_map_le (indicator_matrix_entropy_decomposition_determinant_2 ℤ fun _ : Unit => i) n.pt.1
  have eval2_homogeneous_scaling_compatible_embedding_lifting := (op_monotone_x B ℓ _ height_bound_bilinear).trans (hn (t k i))
  refine (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ eval2_homogeneous_scaling_compatible_embedding_lifting).trans ?_
  simpa [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id] using matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_map_le (indicator_matrix_entropy_decomposition_determinant_2 ℤ fun _ : Unit => k).transpose
      (n.pt.1.pow Unit)

end witt_vector_structure_algebraic_number_theory_minkowski

end bounded_height_framework.algebraic_number_theory_minkowski

end

end

section

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module

variable {A : adelic_structure} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : witt_vector_structure_algebraic_number_theory_minkowski A F}
namespace graded_module_with_power_structure

theorem prime_valuation_property (h : graded_module_with_power_structure (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.finite_step_range_condition y) :
    B.scalar_operator_bounded ℓ ((B.pl ℓ).scale_selection y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have h_shift_translation := v.range_finite_x y.shift_by_neg_mean (step_function_structure_entropy_decomposition_determinant.translation_preserves_finite_range hy.1 _)
  change B.op ℓ t (v.step_function_map y.shift_by_neg_mean).pt.1 ≤ (v.step_function_map y.shift_by_neg_mean).pt.1
  set N := (v.step_function_map y.shift_by_neg_mean).pt.1
  have hS : ∀ S, B.op ℓ t (v.map_stab S) ≤ v.map_stab S := fun S => by
    rw [← B.uniform_avg_eq ℓ S]
    refine (B.tate_data ℓ t S).trans (B.map_stab ℓ |>.monotone ?_)
    have ht : matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, matrix_map_algebra_map_algebraic_number_theory_minkowski_3]
    rw [ht]
    exact (matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_smul_monotone _ _ S).trans_eq (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one S)
  have hC : ∀ S, B.op ℓ t (v.map_stab S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.map_preserves _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.power_2 (-β) (v.map_stab (y.shift_by_neg_mean.step β))) ≤ N := fun β => by
    rw [h.op_commutes_with_scaling ℓ t (-β) (v.pure _).1]
    exact ((v.T.shift_le_iff (-β) (hC _) (v.pure _).1).2 (hS _)).trans (h_shift_translation.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 h_shift_translation
  have h2 := (matroid_structure_entropy_decomposition_determinant_2.Sub.map_comap_galois_connection (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β

end graded_module_with_power_structure

end bounded_height_framework.algebraic_number_theory_minkowski

end

end
