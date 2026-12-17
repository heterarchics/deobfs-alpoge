import Proofs.quadratic_form_norm
import Proofs.lattice_reduction_bounds

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrix_vector_pair g}

private theorem surjective_sigma_with_roots_of_unity (hM : M ≠ 0) (f : phase_space_pair (Fin g) → phase_space_pair (Fin g))
    (h₁ : ∀ b : pair_of_fin_functions (Fin g) M, congruent_mod_lattice_matrix_quadratic_forms_3 M (f (scale_lattice_point b)) 0)
    (h₂ : ∀ b : pair_of_fin_functions (Fin g) M, ∃ b' : pair_of_fin_functions (Fin g) M,
      congruent_mod_lattice_matrix_quadratic_forms_3 1 (f (scale_lattice_point b')) (scale_lattice_point b)) :
    ∃ (σ : pair_of_fin_functions (Fin g) M → pair_of_fin_functions (Fin g) M) (η : pair_of_fin_functions (Fin g) M → ℂ),
      Function.Surjective σ ∧
      (∀ b, η b ^ (4 * M ^ 2) = 1) ∧
        (∀ b, congruent_mod_lattice_matrix_quadratic_forms_3 1 (f (scale_lattice_point b)) (scale_lattice_point (σ b))) ∧ ∀ e Ω z b,
        phase_root_of_unity b • weighted_series_sum e Ω z (f (scale_lattice_point b)) = η b • phase_root_of_unity
          (σ b) • weighted_series_sum e Ω z (scale_lattice_point (σ b)) := by
  have h₃ (b : pair_of_fin_functions (Fin g) M) :
    ∃ (b' : pair_of_fin_functions (Fin g) M) (l : _),
    f (scale_lattice_point b) = scale_lattice_point b' + cast_integer_to_real_pair l := by
    obtain ⟨b', l, e⟩ := (h₁ b).congruence_map_shift hM
    exact ⟨b', l, by simpa [scaled_lattice_vector_matrix_quadratic_forms_3, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₃
  have h₄ (b) : congruent_mod_lattice_matrix_quadratic_forms_3 1 (f (scale_lattice_point b)) (scale_lattice_point (σ b)) :=
    ⟨l b, by simp [hσ, scaled_lattice_vector_matrix_quadratic_forms_3]⟩
  refine ⟨σ, fun b =>
    phase_root_of_unity b * complex_exponential_factor (((l b).1 ⬝ᵥ (l b).2 : ℤ) + symplectic_form_gaussian_sum_identities (scale_lattice_point (σ b))
      (cast_integer_to_real_pair (l b))) / phase_root_of_unity (σ b),
    fun b => (h₂ b).imp fun b' e => injectivity_of_b_invariant ((h₄ b').symm.trans e),
      fun b => ?_, h₄, fun e Ω z b => ?_⟩
  · have k (b : pair_of_fin_functions (Fin g) M) : phase_root_of_unity b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, phase_is_root_of_unity, one_pow]
    rw [div_pow, mul_pow, k, k, show 4 * M ^ 2 = 2 * M * (2 * M) by
      ring, pow_mul, root_of_unity_condition_matrix_quadratic_forms hM]
    simp
  · rw [hσ, theta_series_lattice_shift_matrix_quadratic_forms_3, smul_smul, smul_smul,
      div_mul_cancel₀ _ (show phase_root_of_unity (σ b) ≠ 0 from complex_exp_never_zero _)]

theorem symmetry_data_matrix_quadratic_forms_3.exists_relation_for_even_M (T : symmetry_data_matrix_quadratic_forms_3 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : surjective_phase_structure g M, ∀ Ω W κ a, valid_kahler_potential Ω → valid_kahler_potential W → T.scaled_congruence_condition Ω W κ →
      s.perm_preserves_agreement_sets (Ω, shifted_momentum Ω a) (W, shifted_momentum W (T.map a)) := by
  obtain ⟨γ, hγ, hφ⟩ := T.phase_shift_existence
  obtain ⟨σ, η, hσ, hη, hc, height_bound_bilinear⟩ := surjective_sigma_with_roots_of_unity hM γ.map (fun b => ((γ.congruence_iff_mapped M _ _).2
    (of_divisor hM dvd_rfl b)).trans (γ.map_zero.equiv_rel_even_doubling h₂ hM))
    fun b => γ.even_congruence_lattice_image hM h₂ (of_divisor hM dvd_rfl b)
  have k (b : pair_of_fin_functions (Fin g) M) : (γ.phase (scale_lattice_point b) * η b) ^ (4 * M ^ 2) = 1 := by
    rw [mul_pow, hη, show 4 * M ^ 2 = 4 * M * M by
      ring, pow_mul, canonical_rep_formula, ← scaled_lattice_vector_matrix_quadratic_forms_3, γ.root_of_unity_inner_product M _ h₂,
        one_pow,
      one_mul]
  refine ⟨⟨σ, σ, Sum.elim (fun b => γ.phase (scale_lattice_point b) * η b) fun b =>
    γ.phase (scale_lattice_point b) * η b, hσ, hσ,
    fun r => by cases r <;> exact k _, fun χ hχ q hq => ?_⟩, fun Ω W κ a sym_implies hW h => ?_⟩
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc'⟩ :=
      hχ q ((γ.congruence_iff_mapped 4 _ _).1 (hq.trans (γ.map_zero.equiv_rel_even_doubling (by decide) four_ne_zero).symm))
    exact ⟨c, ((hc _).symm.congruence_divisibility_trans two_ne_zero (one_dvd 2)).trans ((γ.congruence_iff_mapped 2 _ _).2 hc')⟩
  obtain ⟨d₁, B₁, d₁₀, t₁, e₁⟩ := unipotent_basis_existence sym_implies 0 a
  obtain ⟨B₂, t₂, e₂⟩ := h.eigenvalue_unipotent_transfer sym_implies hW
  obtain ⟨d₃, B₃, h_unipotent_basis, t₃, e₃⟩ := unipotent_basis_existence hW (shifted_momentum W (T.map a)) (-T.map a)
  have z₃ : shifted_momentum W (T.map a) + shifted_momentum W (-T.map a) = 0 := by
    rw [← neg_one_smul ℝ (T.map a), bilinear_form_smul_gaussian_sum_identities]
    simp
  rw [zero_add] at e₁
  rw [z₃] at e₃
  refine ⟨κ, d₁ * κ * d₃, h.1, mul_ne_zero (mul_ne_zero d₁₀ h.1) h_unipotent_basis, B₃ * B₂ * B₁, by
    simpa using (t₃.mul t₂).mul t₁,
    fun r => ?_⟩
  rcases r with b | b
  · change _ = κ • ((γ.phase (scale_lattice_point b) * η b) • witt_vector_component M _ (.inl (σ b))) ᵥ* _
    rw [eisenstein_series_inl sym_implies, eisenstein_series_inl hW, mul_smul, ← height_bound_bilinear, (e₁ _).1, e₂, (e₃ _).1, hφ, hγ]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  · change _ = (d₁ * κ * d₃) • ((γ.phase (scale_lattice_point b) * η b) • witt_vector_component M _ (.inr (σ b)))
      ᵥ* _
    rw [eisenstein_series_inr sym_implies, eisenstein_series_inr hW, mul_smul (γ.phase _), ← height_bound_bilinear, (e₁ _).2, e₂, (e₃ _).2, hφ,
      hγ, map_add,
      add_assoc, neg_add_cancel_left]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    have e : complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point b) a) * complex_exponential_factor
      (symplectic_form_gaussian_sum_identities (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (T.map a + T.map (scale_lattice_point b))) *
        complex_exponential_factor (symplectic_form_gaussian_sum_identities (T.map a + (T.map (scale_lattice_point b) + scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index))
          (-T.map a)) =
        complex_exponential_factor (symplectic_form_gaussian_sum_identities (scaled_lattice_vector_matrix_quadratic_forms_3 2 T.pair_to_index) (T.map (scale_lattice_point b))) := by
      rw [← is_additive_to_multiplicative, ← is_additive_to_multiplicative, ← ofReal_add, ← ofReal_add,
        ← T.sym_map (scale_lattice_point b)]
      congr 2
      simp only [symplectic_form_gaussian_sum_identities, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
        add_dotProduct, dotProduct_add,
        dotProduct_neg, dotProduct_comm (T.map a).2]
      ring
    linear_combination phase_root_of_unity b * d₁ * κ * d₃ * e

theorem exists_aut_translating (hM : M ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ s : surjective_phase_structure g M,
    ∀ Ω z, valid_kahler_potential Ω → s.perm_preserves_agreement_sets (Ω, z + shifted_momentum Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M l)) (Ω, z) := by
  have h₀ : congruent_mod_lattice_matrix_quadratic_forms_3 M (scaled_lattice_vector_matrix_quadratic_forms_3 M l) 0 := ⟨l, sub_zero _⟩
  obtain ⟨σ, η, hσ, hη, -, height_bound_bilinear⟩ :=
    surjective_sigma_with_roots_of_unity hM (scaled_lattice_vector_matrix_quadratic_forms_3 M l + ·) (fun b => (congruence_shift_by_lattice _ b).trans h₀)
    fun b => (((of_divisor hM dvd_rfl b).trans
      h₀.symm).congruence_map_shift hM).imp fun _ => congruent_mod_lattice_matrix_quadratic_forms_3.symm
  refine ⟨⟨id, σ, Sum.elim (fun _ => 1) fun b =>
    complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point b) (scaled_lattice_vector_matrix_quadratic_forms_3 M l)) * η b, Function.surjective_id, hσ,
    fun r => ?_, fun _ h => h⟩, fun Ω z sym_implies => ?_⟩
  · rcases r with b | b
    · exact one_pow _
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [Sum.elim_inr, mul_pow, hη, mul_one, canonical_rep_formula, scaled_lattice_vector_matrix_quadratic_forms_3,
      bilinear_smul_left, bilinear_smul_right, bilinear_on_lattice_components]
    generalize (pair_nat_to_int_cast b).1 ⬝ᵥ l.2 - (pair_nat_to_int_cast b).2 ⬝ᵥ l.1 = k
    rw [complex_exponential_factor, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (2 * k)]
    congr 1
    push_cast
    field_simp
    ring
  obtain ⟨d, B, d₀, t, e⟩ := unipotent_basis_existence sym_implies z (scaled_lattice_vector_matrix_quadratic_forms_3 M l)
  refine ⟨1, d, one_ne_zero, d₀, B, t, fun r => ?_⟩
  rcases r with b | b
  · change _ = (1 : ℂ) • ((1 : ℂ) • witt_vector_component M _ (.inl b)) ᵥ* _
    rw [eisenstein_series_inl sym_implies, eisenstein_series_inl sym_implies, one_smul, one_smul, smul_vecMul, ← (e _).1]
  · change _ = d • ((complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point b) (scaled_lattice_vector_matrix_quadratic_forms_3 M l)) * η b) • witt_vector_component
      M _ (.inr (σ b))) ᵥ* _
    rw [eisenstein_series_inr sym_implies, eisenstein_series_inr sym_implies, mul_smul, ← height_bound_bilinear, (e _).2]
    simp only [smul_vecMul, smul_smul]
    congr 1
    ring

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrix_vector_pair g}

theorem surjective_phase_structure.exists_special_relation :
    ∃ s : surjective_phase_structure g M, s.bidirectional_relation ∧ s.prodLift_x = witt_vector_component M := by
  let s : surjective_phase_structure g M :=
    ⟨id, id, fun _ => 1, Function.surjective_id, Function.surjective_id, fun _ => one_pow _,
      fun _ h => h⟩
  have h : s.prodLift_x = witt_vector_component M := by
    funext P r
    simp [surjective_phase_structure.prodLift_x, s]
  have k (P) : s.perm_preserves_agreement_sets P P := ⟨1, 1, one_ne_zero, one_ne_zero, 1, block_det_condition.one_2, fun r => by
    simp [h]⟩
  exact ⟨s, ⟨fun P hP => ⟨P, hP, k P⟩, fun P hP => ⟨P, hP, k P⟩⟩, h⟩

theorem surjective_phase_structure.special_relation_composition (r s : surjective_phase_structure g M) :
    ∃ u : surjective_phase_structure g M, ∀ P Q R, r.perm_preserves_agreement_sets P Q → s.perm_preserves_agreement_sets Q R → u.perm_preserves_agreement_sets P R := by
  refine ⟨⟨s.left ∘ r.left, s.right ∘ r.right, fun x => r.phase x * s.phase (x.map r.left r.right),
    s.left_surjective.comp r.left_surjective, s.right_surjective.comp r.right_surjective,
    fun x => by rw [mul_pow, r.root_of_unity_inner_product, s.root_of_unity_inner_product,
      one_mul], fun χ h => s.symmetric_approximation_existence _ (r.symmetric_approximation_existence χ h)⟩, ?_⟩
  rintro P Q R ⟨c, d, c0, d0, B, hB, h⟩ ⟨c', d', h_obtained_3, h_finrank_nonneg_2, B', hB', h'⟩
  refine ⟨c' * c, d' * d, mul_ne_zero h_obtained_3 c0, mul_ne_zero h_finrank_nonneg_2 d0, B' * B, hB'.mul hB, fun x => ?_⟩
  rw [h, surjective_phase_structure.prodLift_x, h', surjective_phase_structure.prodLift_x, surjective_phase_structure.prodLift_x, Sum.map_map,
    Sum.isRight_map]
  simp only [smul_vecMul, vecMul_vecMul, smul_smul]
  congr 1
  split_ifs <;> ring

theorem surjective_phase_structure.bidirectional_relation.special_relation_composition {r s : surjective_phase_structure g M} (hr : r.bidirectional_relation)
    (hs : s.bidirectional_relation) :
    ∃ u : surjective_phase_structure g M, u.bidirectional_relation ∧ ∀ P Q R, r.perm_preserves_agreement_sets P Q → s.perm_preserves_agreement_sets Q R →
      u.perm_preserves_agreement_sets P R := by
  obtain ⟨u, hu⟩ := r.special_relation_composition s
  refine ⟨u, ⟨fun X hX => ?_, fun Z morphism_evaluation_at_points => ?_⟩, hu⟩
  · obtain ⟨Y, hY, e⟩ := hr.1 X hX
    obtain ⟨Z, morphism_evaluation_at_points, e'⟩ := hs.1 Y hY
    exact ⟨Z, morphism_evaluation_at_points, hu _ _ _ e e'⟩
  · obtain ⟨Y, hY, e'⟩ := hs.2 Z morphism_evaluation_at_points
    obtain ⟨X, hX, e⟩ := hr.2 Y hY
    exact ⟨X, hX, hu _ _ _ e e'⟩

theorem exists_minimal_n {K : ℕ} (h : imaginary_form_dominates K P.1) (hM : M ≠ 0) :
    ∃ n : Fin g → ℤ, ∀ l : Fin g → ℤ, real_valued_function P (fun i => n i / M) ≤ real_valued_function P fun i =>
      l i / M := by
  let b : Fin g → ℝ := fun i => K * (P.2 i).im
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  obtain ⟨R, hR⟩ := exists_nat_ge (M * (2 * ∑ i, b i ^ 2 + 2))
  have fin : {n : Fin g → ℤ | real_valued_function P (fun i => n i / M) ≤ 0}.Finite := by
    refine (Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).subset fun n hn i => ?_
    set x : Fin g → ℝ := fun i => n i / M with hx
    have h1 := h x
    have h2 : K * real_valued_function P x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K) hn
    have h3 : ∑ i, (x i + b i) ^ 2 = ∑ i, x i ^ 2 + K * (2 * ∑ i, x i * (P.2 i).im) + ∑ i,
      b i ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, b]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : (x i + b i) ^ 2 ≤ ∑ i, (x i + b i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (x i + b i) ^ 2) (fun _ _ =>
        sq_nonneg _) (Finset.mem_univ i)
    have h5 : b i ^ 2 ≤ ∑ i, b i ^ 2 :=
      Finset.single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [real_valued_function, mul_add] at h2
    have reduction_coordinate_height_dichotomy : |x i| ≤ 2 * ∑ i, b i ^ 2 + 2 := abs_le.2
      ⟨by nlinarith [sq_nonneg (x i + b i + 1), sq_nonneg (b i - 1)],
        by nlinarith [sq_nonneg (x i + b i - 1), sq_nonneg (b i + 1)]⟩
    have h7 : |(n i : ℝ)| ≤ R := by
      rw [hx, abs_div, abs_of_pos M0, div_le_iff₀' M0] at reduction_coordinate_height_dichotomy
      exact reduction_coordinate_height_dichotomy.trans hR
    exact abs_le.1 (by exact_mod_cast h7)
  have zero : real_valued_function P (fun i => ((0 : Fin g → ℤ) i : ℝ) / M) = 0 := by
    simp [real_valued_function, imaginary_quadratic_form_matrix_quadratic_forms]
  obtain ⟨n, hn, min⟩ :=
    Set.exists_min_image _ (fun n : Fin g → ℤ => real_valued_function P fun i => n i / M) fin
    ⟨0, zero.le⟩
  refine ⟨n, fun l => ?_⟩
  by_cases hl : real_valued_function P (fun i => l i / M) ≤ 0
  · exact min l hl
  · exact hn.trans (not_le.1 hl).le

theorem functional_shift_identity (h : Ω.IsSymm) (z : Fin g → ℂ) (a : phase_space_pair (Fin g))
    (x : Fin g → ℝ) :
    real_valued_function (Ω, z + shifted_momentum Ω a) x = real_valued_function (Ω, z) (x + a.1) - real_valued_function (Ω,
      z) a.1 := by
  have e (i) : (shifted_momentum Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    rw [← imag_part_omega_map]; simp [shifted_momentum, embed_real_to_complex_gaussian_sum_identities]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [real_valued_function, imaginary_quadratic_form_matrix_quadratic_forms, Pi.add_apply, add_im, e, mul_add, add_mul, Finset.sum_add_distrib,
    mulVec_add,
    dotProduct_add, add_dotProduct, s]
  rw [show ∑ i, x i * (Ω.map im *ᵥ a.1) i = x ⬝ᵥ Ω.map im *ᵥ a.1 from rfl]
  ring

theorem hermite_reduction_conditions.pair_solution_exists (h : hermite_reduction_conditions Ω) (hM : M ≠ 0) (z : Fin g → ℂ) :
    ∃ l w, reduced_nonnegative_structure M (Ω, w) ∧ z = w + shifted_momentum Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M l) := by
  obtain ⟨n, hn⟩ := exists_minimal_n (P := (Ω, z)) h.gen_set_at_j hM
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let x : Fin g → ℝ := fun i => n i / M
  let m : Fin g → ℤ := fun i => round ((z + Ω *ᵥ embed_real_to_complex_gaussian_sum_identities x) i).re
  refine ⟨(-n, fun i => M * m i), z + shifted_momentum Ω (x, fun i => -m i), ⟨h, fun i => ?_, fun l =>
    ?_⟩, ?_⟩
  · have : ((z + shifted_momentum Ω (x, fun i => -m i)) i).re = ((z + Ω *ᵥ embed_real_to_complex_gaussian_sum_identities x) i).re - m
      i := by
      simp [shifted_momentum, embed_real_to_complex_gaussian_sum_identities]; ring
    rw [this]
    exact (abs_sub_round _).trans (by norm_num)
  · rw [functional_shift_identity h.symm, sub_nonneg]
    convert hn (l + n) using 2
    funext i
    simp [x, add_div]
  · have : scaled_lattice_vector_matrix_quadratic_forms_3 M (-n, fun i => M * m i) = -(x, fun i => -(m i : ℝ)) := by
      ext i <;> simp [scaled_lattice_vector_matrix_quadratic_forms_3, cast_integer_to_real_pair, x] <;> field_simp
    obtain ⟨E, hE⟩ := h.symmetric_implies.hermitian_positive_definite_diagonalization
    rw [this, ← hE, map_neg, add_neg_cancel_right]

theorem exists_relation_for_even_M (hM : M ≠ 0) (h₂ : Even M) (h : valid_kahler_potential Ω)
    {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen matrix_reduction_step Ω W) (z : Fin g → ℂ) :
    ∃ (s : surjective_phase_structure g M) (w : Fin g → ℂ), s.bidirectional_relation ∧ s.perm_preserves_agreement_sets (Ω, z) (W, w) := by
  have surjectivity_alpha {Z : Matrix (Fin g) (Fin g) ℂ} (k : valid_kahler_potential Z) (w) :
    ∃ a, shifted_momentum Z a = w := by
    obtain ⟨E, hE⟩ := k.hermitian_positive_definite_diagonalization
    exact hE ▸ E.surjective w
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := surjective_phase_structure.exists_special_relation (g := g) (M := M)
    exact ⟨s, z, hs, 1, 1, one_ne_zero, one_ne_zero, 1, block_det_condition.one_2, fun r => by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, w, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.relation_factorization
    obtain ⟨s, hs⟩ := T.exists_relation_for_even_M hM h₂
    have k (Z) (morphism_evaluation_at_points : valid_kahler_potential Z) (a) :
      s.perm_preserves_agreement_sets (Z, shifted_momentum Z a) (f Z, shifted_momentum (f Z) (T.map a)) :=
      (hf Z morphism_evaluation_at_points).2.2.elim fun κ => hs _ _ κ a morphism_evaluation_at_points (hf Z morphism_evaluation_at_points).1
    have mod : s.bidirectional_relation := by
      constructor
      · rintro ⟨Z, v⟩ morphism_evaluation_at_points
        obtain ⟨a, rfl⟩ := surjectivity_alpha (Z := Z) morphism_evaluation_at_points v
        exact ⟨_, (hf Z morphism_evaluation_at_points).1, k Z morphism_evaluation_at_points a⟩
      · rintro ⟨Z, v⟩ morphism_evaluation_at_points
        obtain ⟨a, rfl⟩ := surjectivity_alpha (Z := Z) morphism_evaluation_at_points v
        obtain ⟨Y, hY, rfl⟩ := (hf Z morphism_evaluation_at_points).2.1
        obtain ⟨a, rfl⟩ := T.map.surjective a
        exact ⟨_, hY, k Y hY a⟩
    obtain ⟨u, u₁, hu⟩ := r₁.special_relation_composition mod
    obtain ⟨a, rfl⟩ := surjectivity_alpha (nondegeneracy_preserved_by_transitive_closure c h) w
    exact ⟨u, _, u₁, hu _ _ _ r₂ (k _ (nondegeneracy_preserved_by_transitive_closure c h) a)⟩

theorem pair_solution_exists (hM : M ≠ 0) (h₂ : Even M) (h : valid_kahler_potential P.1) :
    ∃ (s : surjective_phase_structure g M) (Q : matrix_vector_pair g), s.bidirectional_relation ∧ reduced_nonnegative_structure M Q ∧
      s.perm_preserves_agreement_sets P Q := by
  obtain ⟨W, hW, c⟩ := image_decomposition_System h
  obtain ⟨r, v, r₁, r₂⟩ := exists_relation_for_even_M hM h₂ h c P.2
  obtain ⟨l, w, red, rfl⟩ := hW.pair_solution_exists hM v
  obtain ⟨s, hs⟩ := exists_aut_translating (g := g) hM l
  have mod : s.bidirectional_relation := by
    refine ⟨fun X hX => ⟨(X.1, X.2 - shifted_momentum X.1 (scaled_lattice_vector_matrix_quadratic_forms_3 M l)), hX, ?_⟩,
      fun X hX => ⟨(X.1, X.2 + shifted_momentum X.1 (scaled_lattice_vector_matrix_quadratic_forms_3 M l)), hX, hs X.1 X.2 hX⟩⟩
    simpa using hs X.1 (X.2 - shifted_momentum X.1 (scaled_lattice_vector_matrix_quadratic_forms_3 M l)) hX
  obtain ⟨u, u₁, hu⟩ := r₁.special_relation_composition mod
  exact ⟨u, _, u₁, red, hu _ _ _ r₂ (hs W w hW.symmetric_implies)⟩

end matrix_quadratic_forms

end
