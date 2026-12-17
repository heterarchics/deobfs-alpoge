import Proofs.surjective_symmetry_transforms
import Proofs.norm_reduction_quadratic_forms
import Proofs.unitary_quadratic_form_bounds

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrix_vector_pair g}

theorem isogeny_structure.exists_special : ∃ s : isogeny_structure g M, s.twist_surjectivity ∧ s.prodLift_x = derivative_coefficient_map M := by
  let s : isogeny_structure g M :=
    ⟨id, id, fun _ => 1, Function.surjective_id, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h : s.prodLift_x = derivative_coefficient_map M := by
    funext P r
    simp [isogeny_structure.prodLift_x, s]
  have k (P) : s.perm_preserves_agreement_sets P P := ⟨1, 1, one_ne_zero, one_ne_zero, 1, block_matrix_determinant_condition_matrix_quadratic_forms.one_2, fun r => by simp [h]⟩
  exact ⟨s, ⟨fun P hP => ⟨P, hP, k P⟩, fun P hP => ⟨P, hP, k P⟩⟩, h⟩

theorem isogeny_structure.composition_of_gamma_relations (r s : isogeny_structure g M) :
    ∃ u : isogeny_structure g M, ∀ P Q R, r.perm_preserves_agreement_sets P Q → s.perm_preserves_agreement_sets Q R → u.perm_preserves_agreement_sets P R := by
  refine ⟨⟨s.left ∘ r.left, s.right ∘ r.right, fun x => r.phase x * s.phase (x.map r.left r.right),
    s.left_surjective.comp r.left_surjective, s.right_surjective.comp r.right_surjective,
    fun x => by rw [mul_pow, r.root_of_unity_inner_product, s.root_of_unity_inner_product, one_mul], fun χ h => s.symmetric_approximation_existence _ (r.symmetric_approximation_existence χ h)⟩, ?_⟩
  rintro P Q R ⟨c, d, c0, d0, B, hB, h⟩ ⟨c', d', h_obtained_2, h_finrank_nonneg_2, B', hB', h'⟩
  refine ⟨c' * c, d' * d, mul_ne_zero h_obtained_2 c0, mul_ne_zero h_finrank_nonneg_2 d0, B' * B, hB'.mul hB, fun x => ?_⟩
  rw [h, isogeny_structure.prodLift_x, h', isogeny_structure.prodLift_x, isogeny_structure.prodLift_x, Sum.map_map, Sum.isRight_map]
  simp only [smul_vecMul, vecMul_vecMul, smul_smul]
  congr 1
  split_ifs <;> ring

theorem isogeny_structure.twist_surjectivity.composition_of_gamma_relations {r s : isogeny_structure g M} (hr : r.twist_surjectivity) (hs : s.twist_surjectivity) :
    ∃ u : isogeny_structure g M, u.twist_surjectivity ∧ ∀ P Q R, r.perm_preserves_agreement_sets P Q → s.perm_preserves_agreement_sets Q R → u.perm_preserves_agreement_sets P R := by
  obtain ⟨u, hu⟩ := r.composition_of_gamma_relations s
  refine ⟨u, ⟨fun X hX => ?_, fun Z morphism_evaluation_at_points => ?_⟩, hu⟩
  · obtain ⟨Y, hY, e⟩ := hr.1 X hX
    obtain ⟨Z, morphism_evaluation_at_points, e'⟩ := hs.1 Y hY
    exact ⟨Z, morphism_evaluation_at_points, hu _ _ _ e e'⟩
  · obtain ⟨Y, hY, e'⟩ := hs.2 Z morphism_evaluation_at_points
    obtain ⟨X, hX, e⟩ := hr.2 Y hY
    exact ⟨X, hX, hu _ _ _ e e'⟩

theorem exists_minimizer_of_rational_function {K : ℕ} (h : good_bound_structure_ackermann_iterate_bounds_3 K P.1) (hM : M ≠ 0) :
    ∃ n : Fin g → ℤ, ∀ l : Fin g → ℤ, real_part_with_imaginary_correction P (fun i => n i / M) ≤ real_part_with_imaginary_correction P fun i => l i / M := by
  let b : Fin g → ℝ := fun i => K * (P.2 i).im
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  obtain ⟨R, hR⟩ := exists_nat_ge (M * (2 * ∑ i, b i ^ 2 + 2))
  have fin : {n : Fin g → ℤ | real_part_with_imaginary_correction P (fun i => n i / M) ≤ 0}.Finite := by
    refine (Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).subset fun n hn i => ?_
    set x : Fin g → ℝ := fun i => n i / M with hx
    have h1 := h x
    have h2 : K * real_part_with_imaginary_correction P x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K) hn
    have h3 : ∑ i, (x i + b i) ^ 2 = ∑ i, x i ^ 2 + K * (2 * ∑ i, x i * (P.2 i).im) + ∑ i, b i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, b]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : (x i + b i) ^ 2 ≤ ∑ i, (x i + b i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (x i + b i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h5 : b i ^ 2 ≤ ∑ i, b i ^ 2 :=
      Finset.single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [real_part_with_imaginary_correction, mul_add] at h2
    have reduction_coordinate_height_dichotomy : |x i| ≤ 2 * ∑ i, b i ^ 2 + 2 := abs_le.2
      ⟨by nlinarith [sq_nonneg (x i + b i + 1), sq_nonneg (b i - 1)],
        by nlinarith [sq_nonneg (x i + b i - 1), sq_nonneg (b i + 1)]⟩
    have h7 : |(n i : ℝ)| ≤ R := by
      rw [hx, abs_div, abs_of_pos M0, div_le_iff₀' M0] at reduction_coordinate_height_dichotomy
      exact reduction_coordinate_height_dichotomy.trans hR
    exact abs_le.1 (by exact_mod_cast h7)
  have zero : real_part_with_imaginary_correction P (fun i => ((0 : Fin g → ℤ) i : ℝ) / M) = 0 := by simp [real_part_with_imaginary_correction, imaginary_quadratic_form_matrix_quadratic_forms]
  obtain ⟨n, hn, min⟩ := Set.exists_min_image _ (fun n : Fin g → ℤ => real_part_with_imaginary_correction P fun i => n i / M) fin
    ⟨0, zero.le⟩
  refine ⟨n, fun l => ?_⟩
  by_cases hl : real_part_with_imaginary_correction P (fun i => l i / M) ≤ 0
  · exact min l hl
  · exact hn.trans (not_le.1 hl).le

theorem shift_identity_matrix_quadratic_forms_2 (h : Ω.IsSymm) (z : Fin g → ℂ) (a : V (Fin g)) (x : Fin g → ℝ) :
    real_part_with_imaginary_correction (Ω, z + affine_transform Ω a) x = real_part_with_imaginary_correction (Ω, z) (x + a.1) - real_part_with_imaginary_correction (Ω, z) a.1 := by
  have e (i) : (affine_transform Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    rw [← matrix_imaginary_part_map]; simp [affine_transform, embed_real_to_complex_complex_exponential_fundamentals]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [real_part_with_imaginary_correction, imaginary_quadratic_form_matrix_quadratic_forms, Pi.add_apply, add_im, e, mul_add, add_mul, Finset.sum_add_distrib, mulVec_add,
    dotProduct_add, add_dotProduct, s]
  rw [show ∑ i, x i * (Ω.map im *ᵥ a.1) i = x ⬝ᵥ Ω.map im *ᵥ a.1 from rfl]
  ring

theorem witt_polynomial_data.decomposition_via_lattice (h : witt_polynomial_data Ω) (hM : M ≠ 0) (z : Fin g → ℂ) :
    ∃ l w, reduced_nonnegative_structure M (Ω, w) ∧ z = w + affine_transform Ω (scaled_lattice_vector_matrix_quadratic_forms_2 M l) := by
  obtain ⟨n, hn⟩ := exists_minimizer_of_rational_function (P := (Ω, z)) h.gen_set_at_j hM
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let x : Fin g → ℝ := fun i => n i / M
  let m : Fin g → ℤ := fun i => round ((z + Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals x) i).re
  refine ⟨(-n, fun i => M * m i), z + affine_transform Ω (x, fun i => -m i), ⟨h, fun i => ?_, fun l => ?_⟩, ?_⟩
  · have : ((z + affine_transform Ω (x, fun i => -m i)) i).re = ((z + Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals x) i).re - m i := by
      simp [affine_transform, embed_real_to_complex_complex_exponential_fundamentals]; ring
    rw [this]
    exact (abs_sub_round _).trans (by norm_num)
  · rw [shift_identity_matrix_quadratic_forms_2 h.symm, sub_nonneg]
    convert hn (l + n) using 2
    funext i
    simp [x, add_div]
  · have : scaled_lattice_vector_matrix_quadratic_forms_2 M (-n, fun i => M * m i) = -(x, fun i => -(m i : ℝ)) := by
      ext i <;> simp [scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector, x] <;> field_simp
    obtain ⟨E, hE⟩ := h.symm_implies.lift_equiv_from_images
    rw [this, ← hE, map_neg, add_neg_cancel_right]

theorem even_dim_transform_exists (hM : M ≠ 0) (h₂ : Even M) (h : symmetric_positive_definite_imaginary Ω) {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen matrix_reduction_relation Ω W) (z : Fin g → ℂ) :
    ∃ (s : isogeny_structure g M) (w : Fin g → ℂ), s.twist_surjectivity ∧ s.perm_preserves_agreement_sets (Ω, z) (W, w) := by
  have surjectivity_alpha {Z : Matrix (Fin g) (Fin g) ℂ} (k : symmetric_positive_definite_imaginary Z) (w) : ∃ a, affine_transform Z a = w := by
    obtain ⟨E, hE⟩ := k.lift_equiv_from_images
    exact hE ▸ E.surjective w
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := isogeny_structure.exists_special (g := g) (M := M)
    exact ⟨s, z, hs, 1, 1, one_ne_zero, one_ne_zero, 1, block_matrix_determinant_condition_matrix_quadratic_forms.one_2, fun r => by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, w, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.exists_transform_from_relation
    obtain ⟨s, hs⟩ := T.even_dim_transform_exists hM h₂
    have k (Z) (morphism_evaluation_at_points : symmetric_positive_definite_imaginary Z) (a) : s.perm_preserves_agreement_sets (Z, affine_transform Z a) (f Z, affine_transform (f Z) (T.map a)) :=
      (hf Z morphism_evaluation_at_points).2.2.elim fun κ => hs _ _ κ a morphism_evaluation_at_points (hf Z morphism_evaluation_at_points).1
    have mod : s.twist_surjectivity := by
      constructor
      · rintro ⟨Z, v⟩ morphism_evaluation_at_points
        obtain ⟨a, rfl⟩ := surjectivity_alpha (Z := Z) morphism_evaluation_at_points v
        exact ⟨_, (hf Z morphism_evaluation_at_points).1, k Z morphism_evaluation_at_points a⟩
      · rintro ⟨Z, v⟩ morphism_evaluation_at_points
        obtain ⟨a, rfl⟩ := surjectivity_alpha (Z := Z) morphism_evaluation_at_points v
        obtain ⟨Y, hY, rfl⟩ := (hf Z morphism_evaluation_at_points).2.1
        obtain ⟨a, rfl⟩ := T.map.surjective a
        exact ⟨_, hY, k Y hY a⟩
    obtain ⟨u, u₁, hu⟩ := r₁.composition_of_gamma_relations mod
    obtain ⟨a, rfl⟩ := surjectivity_alpha (transitive_closure_preserves_positive_definite c h) w
    exact ⟨u, _, u₁, hu _ _ _ r₂ (k _ (transitive_closure_preserves_positive_definite c h) a)⟩

theorem decomposition_via_lattice (hM : M ≠ 0) (h₂ : Even M) (h : symmetric_positive_definite_imaginary P.1) :
    ∃ (s : isogeny_structure g M) (Q : matrix_vector_pair g), s.twist_surjectivity ∧ reduced_nonnegative_structure M Q ∧ s.perm_preserves_agreement_sets P Q := by
  obtain ⟨W, hW, c⟩ := exists_scaling_with_height_bound h
  obtain ⟨r, v, r₁, r₂⟩ := even_dim_transform_exists hM h₂ h c P.2
  obtain ⟨l, w, red, rfl⟩ := hW.decomposition_via_lattice hM v
  obtain ⟨s, hs⟩ := translation_symmetry_exists (g := g) hM l
  have mod : s.twist_surjectivity := by
    refine ⟨fun X hX => ⟨(X.1, X.2 - affine_transform X.1 (scaled_lattice_vector_matrix_quadratic_forms_2 M l)), hX, ?_⟩,
      fun X hX => ⟨(X.1, X.2 + affine_transform X.1 (scaled_lattice_vector_matrix_quadratic_forms_2 M l)), hX, hs X.1 X.2 hX⟩⟩
    simpa using hs X.1 (X.2 - affine_transform X.1 (scaled_lattice_vector_matrix_quadratic_forms_2 M l)) hX
  obtain ⟨u, u₁, hu⟩ := r₁.composition_of_gamma_relations mod
  exact ⟨u, _, u₁, red, hu _ _ _ r₂ (hs W w hW.symm_implies)⟩

end matrix_quadratic_forms
