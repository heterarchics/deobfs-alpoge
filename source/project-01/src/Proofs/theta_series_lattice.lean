import Proofs.theta_series_summable
import Proofs.theta_series_transformations

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.theta_series_transformations
open ring_automorphism_lifting.K matrix_quadratic_forms_2 Matrix Complex MvPolynomial bounded_height_framework_2.gaussian_theta_transformations

variable {g M : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : symmetry_data_matrix_quadratic_forms_2 (Fin g)} {κ : ℂ}

def theta_series_def_theta_series_transformations (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (z : Fin g → ℂ) : ℂ :=
  ∑' l, ex (2 * (prepend_relation a l ⬝ᵥ z)) * term Ω a l

theorem symm_transform_identity (h : Ω.IsSymm) (c a : V (Fin g)) :
    sqrt_eight_lambda_eta 1 c (relation_data_fast_growing_bounds_algebraic Ω) a = ex (cast_to_complex a.1 ⬝ᵥ affine_transform Ω a) * theta_series_def_theta_series_transformations Ω c (affine_transform Ω a) := by
  rw [sqrt_eight_lambda_eta, ofReal_one, one_mul, ← theta_at_none_equals_base h, basis_map_eq_lifted, theta_series_def_theta_series_transformations, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun l => by simp only [Option.elim, one_mul]; rw [symmetric_term_factorization h c a l]

theorem multiset_shift_decomposition (s : Multiset (Fin g)) (z : Fin g → ℂ) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) :
    rational_point_lattice_term s M Ω z b = bilinear_form_evaluation_matrix_quadratic_forms b * ∑' l, multiset_product_of_reals s (fun j => (l j : ℝ) + ((b.1 j : ℕ) : ℝ) / M) *
      (ex (2 * (prepend_relation (scaled_y0 b) l ⬝ᵥ z)) * term Ω (scaled_y0 b) l) := by
  rw [rational_point_lattice_term, shifted_lattice_sum, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (((l j : ℝ) + ((b.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) = prepend_relation (scaled_y0 b) l := by
    funext j; simp [prepend_relation, scaled_y0]
  have k : 2 * (prepend_relation (scaled_y0 b) l ⬝ᵥ fun j => ((b.2 j : ℕ) : ℂ) / M) =
      cast_to_complex (scaled_y0 b).1 ⬝ᵥ cast_to_complex (scaled_y0 b).2 + (fun i => 2 * (l i : ℂ) + (scaled_y0 b).1 i) ⬝ᵥ cast_to_complex (scaled_y0 b).2 := by
    simp only [dotProduct, prepend_relation, cast_to_complex, scaled_y0, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have k' : (prepend_relation (scaled_y0 b) l ⬝ᵥ fun j => z j + ((b.2 j : ℕ) : ℂ) / M) =
      prepend_relation (scaled_y0 b) l ⬝ᵥ z + prepend_relation (scaled_y0 b) l ⬝ᵥ fun j => ((b.2 j : ℕ) : ℂ) / M := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
  simp only [theta_function_kernel]
  rw [e, bilinear_form_evaluation_matrix_quadratic_forms, term, ← complex_exp_add_complex_exponential_fundamentals, mul_left_comm, ← complex_exp_add_complex_exponential_fundamentals, ex, k']
  congr 2
  linear_combination (Real.pi * I : ℂ) * k

theorem empty_multiset_theta (z : Fin g → ℂ) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) :
    rational_point_lattice_term 0 M Ω z b = bilinear_form_evaluation_matrix_quadratic_forms b * theta_series_def_theta_series_transformations Ω (scaled_y0 b) z := by
  rw [multiset_shift_decomposition, theta_series_def_theta_series_transformations]
  simp [multiset_product_of_reals]

theorem singleton_multiset_identity (j : Fin g) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) :
    rational_point_lattice_term {j} M Ω 0 b = bilinear_form_evaluation_matrix_quadratic_forms b * cons_derivations Ω (scaled_y0 b) (some j) := by
  rw [multiset_shift_decomposition, basis_map_eq_lifted]
  congr 1
  refine tsum_congr fun l => ?_
  simp [multiset_product_of_reals, prepend_relation, scaled_y0, complex_exp_at_zero_equals_one]

theorem lattice_shift_factorization (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) (j : Option (Fin g)) :
    cons_derivations Ω (a + lattice_span l) j = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (lattice_span l)) * cons_derivations Ω a j := by
  rw [basis_map_eq_lifted, basis_map_eq_lifted, ← (Equiv.addRight l.1).tsum_eq (fun n => j.elim 1 (prepend_relation a n) * term Ω a n),
    ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : prepend_relation (a + lattice_span l) n = prepend_relation a (n + l.1) := by
    funext i; simp [prepend_relation, lattice_span]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + lattice_span l).1 i) ⬝ᵥ cast_to_complex (a + lattice_span l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (lattice_span l)) + (fun i => 2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ cast_to_complex a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, cast_to_complex, lattice_span, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← complex_exp_add_complex_exponential_fundamentals, ← add_assoc, complex_exp_add_complex_exponential_fundamentals _ (2 * _),
    complex_exp_two_mul_integer, mul_one, add_left_comm]

theorem symm_shift_phase_identity (h : W.IsSymm) (c a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    sqrt_eight_lambda_eta 1 (c + lattice_span l) (relation_data_fast_growing_bounds_algebraic W) a = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym c (lattice_span l)) * sqrt_eight_lambda_eta 1 c (relation_data_fast_growing_bounds_algebraic W) a := by
  have e := theta_series_lattice_shift_matrix_quadratic_forms_2 (Ω := W) (a + c) l none
  rw [theta_series_none_equals_base h, theta_series_none_equals_base h] at e
  rw [sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, ← add_assoc, e, ← mul_assoc, ← mul_assoc, ← approximation_hypotheses_valuation_definitions.ex_additive_law, ← approximation_hypotheses_valuation_definitions.ex_additive_law]
  congr 2
  rw [approximation_hypotheses_valuation_definitions.sym_add_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_add_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_antisymmetric_theta_exponential_symmetry (lattice_span l) a]
  push_cast
  ring

theorem doubling_map_existence (T : symmetry_data_matrix_quadratic_forms_2 (Fin g)) (hM : M ≠ 0) (h₄ : 4 ∣ M) :
    ∃ (s : phase_map_structure_matrix_quadratic_forms_2 g M) (l : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → (Fin g → ℤ) × (Fin g → ℤ)), (∀ b,
      T.map (scaled_y0 b) + main_result_degree_four 2 T.pair_of_fin2 = scaled_y0 (s.map b) + lattice_span (l b) ∧
      s.phase b = bilinear_form_evaluation_matrix_quadratic_forms b * ex (sym (main_result_degree_four 2 T.pair_of_fin2) (T.map (scaled_y0 b))) *
        ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (scaled_y0 (s.map b)) (lattice_span (l b))) / bilinear_form_evaluation_matrix_quadratic_forms (s.map b)) ∧
      ∀ b, congruent_mod_lattice_matrix_quadratic_forms_2 (M / 2) (scaled_y0 b) 0 → congruent_mod_lattice_matrix_quadratic_forms_2 (M / 2) (scaled_y0 (s.map b)) 0 := by
  have h₂ : Even M := (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄))
  obtain ⟨γ, hγ, hφ⟩ := T.phase_map_decomposition
  have h₁ (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : ∃ (b' : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) (l : _), γ.map (scaled_y0 b) = scaled_y0 b' + lattice_span l := by
    obtain ⟨b', l, e⟩ := (((γ.congruence_iff_mapped M _ _).2 (base_point_in_lattice hM dvd_rfl b)).trans
      (γ.map_zero.relation_even_power_from_two h₂ hM)).congruence_one_map_shift hM
    exact ⟨b', l, by simpa [main_result_degree_four, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : congruent_mod_lattice_matrix_quadratic_forms_2 1 (γ.map (scaled_y0 b)) (scaled_y0 (σ b)) := ⟨l b, by simp [hσ, main_result_degree_four]⟩
  refine ⟨⟨σ, fun b => bilinear_form_evaluation_matrix_quadratic_forms b * γ.phase (scaled_y0 b) * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (scaled_y0 (σ b)) (lattice_span (l b))) /
    bilinear_form_evaluation_matrix_quadratic_forms (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, l,
      fun b => ⟨by rw [← hγ, hσ], by dsimp only; rw [hφ]⟩, fun b hb => ?_⟩
  · obtain ⟨b', e⟩ := γ.congruence_even_map_quotient hM h₂ (base_point_in_lattice hM dvd_rfl b)
    exact ⟨b', b_eq_b_of_equiv ((h₃ b').symm.trans e)⟩
  · have k (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : bilinear_form_evaluation_matrix_quadratic_forms b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, root_of_unity_order_bound_matrix_quadratic_forms, one_pow]
    have k' : γ.phase (scaled_y0 b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, approximation_hypotheses_valuation_definitions.eq_scaled_up, ← main_result_degree_four, γ.root_of_unity_inner_product M _ h₂, one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, ex_power_eq_one hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ := hχ q ((γ.congruence_iff_mapped 4 _ _).1 (hq.trans (γ.map_zero.relation_even_power_from_two (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.val_aeval_dvd two_ne_zero (one_dvd 2)).trans ((γ.congruence_iff_mapped 2 _ _).2 hc)⟩
  · have hM2 : M / 2 ≠ 0 := by omega
    have hE : Even (M / 2) := even_iff_two_dvd.2 (Nat.dvd_div_of_mul_dvd (by simpa using h₄))
    exact ((h₃ b).symm.val_aeval_dvd hM2 (one_dvd _)).trans
      (((γ.congruence_iff_mapped (M / 2) _ _).2 hb).trans (γ.map_zero.relation_even_power_from_two hE hM2))

theorem even_components_characterization (hM : 0 < M) (h₂ : 2 ∣ M) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) :
    (∀ j, Even (b.1 j : ℕ) ∧ Even (b.2 j : ℕ)) ↔ congruent_mod_lattice_matrix_quadratic_forms_2 (M / 2) (scaled_y0 b) 0 := by
  obtain ⟨k, rfl⟩ := h₂
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [show 2 * k / 2 = k by omega]
  constructor
  · intro h
    refine ⟨(fun j => ((b.1 j : ℕ) / 2 : ℕ), fun j => ((b.2 j : ℕ) / 2 : ℕ)), ?_⟩
    have e (x : ℕ) (hx : Even x) : (x : ℝ) / ((2 * k : ℕ) : ℝ) = (k : ℝ)⁻¹ * (((x / 2 : ℕ) : ℤ) : ℝ) := by
      have h2 : ((x / 2 : ℕ) : ℝ) * 2 = x := by exact_mod_cast Nat.div_mul_cancel (even_iff_two_dvd.1 hx)
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, ← h2]
      field_simp
    ext j
    · simpa [scaled_y0, main_result_degree_four, lattice_span] using e _ (h j).1
    · simpa [scaled_y0, main_result_degree_four, lattice_span] using e _ (h j).2
  · rintro ⟨l, hl⟩ j
    have e (x : ℕ) (m : ℤ) (hx : (x : ℝ) / ((2 * k : ℕ) : ℝ) = (k : ℝ)⁻¹ * (m : ℝ)) : Even x := by
      have h1 : (x : ℝ) = 2 * m := by
        push_cast at hx
        field_simp at hx
        linarith
      have h2 : (x : ℤ) = 2 * m := by exact_mod_cast h1
      exact Int.even_coe_nat x |>.1 ⟨m, by omega⟩
    exact ⟨e _ (l.1 j) (by simpa [scaled_y0, main_result_degree_four, lattice_span] using congrFun (congrArg Prod.fst hl) j),
      e _ (l.2 j) (by simpa [scaled_y0, main_result_degree_four, lattice_span] using congrFun (congrArg Prod.snd hl) j)⟩

def quadratic_form_difference (T : symmetry_data_matrix_quadratic_forms_2 (Fin g)) (Ω W : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) : ℂ :=
  cast_to_complex (T.map a).1 ⬝ᵥ affine_transform W (T.map a) - cast_to_complex a.1 ⬝ᵥ affine_transform Ω a

theorem quadratic_form_antisymmetry (sym_implies : Ω.IsSymm) (hW : W.IsSymm) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, affine_transform W (T.map a) = A *ᵥ affine_transform Ω a) {a a' : V (Fin g)} (ha : affine_transform Ω a' = I • affine_transform Ω a) :
    quadratic_form_difference T Ω W a' = -quadratic_form_difference T Ω W a := by
  let β : V (Fin g) → V (Fin g) → ℂ := fun x y => cast_to_complex (T.map x).1 ⬝ᵥ affine_transform W (T.map y) - cast_to_complex x.1 ⬝ᵥ affine_transform Ω y
  have hβ (x y : V (Fin g)) : β x y = (cast_to_complex (T.map x).1 ᵥ* A - cast_to_complex x.1) ⬝ᵥ affine_transform Ω y := by
    simp only [β, hA, dotProduct_mulVec, sub_dotProduct]
  have hsym (x y : V (Fin g)) : β x y = β y x := by
    simp only [β]
    rw [sym_antisymmetry_identity hW (T.map x) (T.map y), sym_antisymmetry_identity sym_implies x y, T.sym_map]
    ring
  calc quadratic_form_difference T Ω W a' = β a' a' := rfl
    _ = (cast_to_complex (T.map a').1 ᵥ* A - cast_to_complex a'.1) ⬝ᵥ (I • affine_transform Ω a) := by rw [hβ, ha]
    _ = I * β a' a := by rw [dotProduct_smul, smul_eq_mul, hβ]
    _ = I * β a a' := by rw [hsym]
    _ = I * ((cast_to_complex (T.map a).1 ᵥ* A - cast_to_complex a.1) ⬝ᵥ (I • affine_transform Ω a)) := by rw [hβ, ha]
    _ = I * (I * β a a) := by rw [dotProduct_smul, smul_eq_mul, hβ]
    _ = -quadratic_form_difference T Ω W a := by rw [← mul_assoc, I_mul_I, neg_one_mul]; rfl

section arithmetic_geometry_heights
variable {s : phase_map_structure_matrix_quadratic_forms_2 g M} {l : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → (Fin g → ℤ) × (Fin g → ℤ)}
  (hs : ∀ b, T.map (scaled_y0 b) + main_result_degree_four 2 T.pair_of_fin2 = scaled_y0 (s.map b) + lattice_span (l b) ∧
      s.phase b = bilinear_form_evaluation_matrix_quadratic_forms b * ex (sym (main_result_degree_four 2 T.pair_of_fin2) (T.map (scaled_y0 b))) *
        ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (scaled_y0 (s.map b)) (lattice_span (l b))) / bilinear_form_evaluation_matrix_quadratic_forms (s.map b))
include hs

theorem theta_transform_under_T (h : T.interchange_condition Ω W κ) (sym_implies : symmetric_positive_definite_imaginary Ω) (hW : symmetric_positive_definite_imaginary W) (a : V (Fin g)) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) :
    rational_point_lattice_term 0 M Ω (affine_transform Ω a) b =
      κ * s.phase b * ex (quadratic_form_difference T Ω W a) * rational_point_lattice_term 0 M W (affine_transform W (T.map a)) (s.map b) := by
  have e := h.eq_trdeg_quotient (scaled_y0 b) a
  rw [(hs b).1, symm_shift_phase_identity hW.1, symm_transform_identity hW.1, symm_transform_identity sym_implies.1] at e
  have hq : ex (quadratic_form_difference T Ω W a) * ex (cast_to_complex a.1 ⬝ᵥ affine_transform Ω a) = ex (cast_to_complex (T.map a).1 ⬝ᵥ affine_transform W (T.map a)) := by
    rw [← complex_exp_add_complex_exponential_fundamentals, quadratic_form_difference, sub_add_cancel]
  rw [← hq] at e
  have n0 : bilinear_form_evaluation_matrix_quadratic_forms (s.map b) ≠ 0 := approximation_hypotheses_valuation_definitions.exp_complex_nonzero _
  rw [empty_multiset_theta, empty_multiset_theta, (hs b).2]
  apply mul_left_cancel₀ (complex_exp_ne_zero_complex_exponential_fundamentals (cast_to_complex a.1 ⬝ᵥ affine_transform Ω a))
  field_simp
  linear_combination (bilinear_form_evaluation_matrix_quadratic_forms b) * e

theorem transform_null_scaling (h : T.interchange_condition Ω W κ) (sym_implies : symmetric_positive_definite_imaginary Ω) (hW : symmetric_positive_definite_imaginary W) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) :
    theta_series_zero_linear_term M Ω b = κ * s.null W b := by
  have p0 (X : Matrix (Fin g) (Fin g) ℂ) : affine_transform X (0 : V (Fin g)) = 0 := by
    funext i; simp [affine_transform, cast_to_complex, mulVec, dotProduct]
  have e := theta_transform_under_T hs h sym_implies hW 0 b
  rw [map_zero, p0, p0, quadratic_form_difference, map_zero, p0, p0, dotProduct_zero, sub_zero, complex_exp_at_zero_equals_one,
    mul_one] at e
  rw [theta_series_zero_linear_term, eq_zero_gaussian_theta_transformations, e, phase_map_structure_matrix_quadratic_forms_2.null, theta_series_zero_linear_term,
    eq_zero_gaussian_theta_transformations]
  ring

theorem transform_single_index_phase_sum (h : T.interchange_condition Ω W κ) (sym_implies : symmetric_positive_definite_imaginary Ω) (hW : symmetric_positive_definite_imaginary W) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, affine_transform W (T.map a) = A *ᵥ affine_transform Ω a) (e : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) (j : Fin g) :
    rational_point_lattice_term {j} M Ω 0 e = κ * s.phase e * ∑ i, rational_point_lattice_term {i} M W 0 (s.map e) * A i j := by
  have n0 : bilinear_form_evaluation_matrix_quadratic_forms (s.map e) ≠ 0 := approximation_hypotheses_valuation_definitions.exp_complex_nonzero _
  rw [singleton_multiset_identity, h.linear_map_theta_transformation sym_implies hW hA, (hs e).1]
  simp only [lattice_shift_factorization, singleton_multiset_identity, (hs e).2, mul_assoc, ← Finset.mul_sum]
  field_simp

theorem transform_pair_product_scaling (h : T.interchange_condition Ω W κ) (sym_implies : symmetric_positive_definite_imaginary Ω) (hW : symmetric_positive_definite_imaginary W) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, affine_transform W (T.map a) = A *ᵥ affine_transform Ω a) (c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M × extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) (z : Fin g → ℂ) :
    rational_point_lattice_term 0 M Ω z c.1 * rational_point_lattice_term 0 M Ω (I • z) c.2 = κ ^ 2 * s.phase c.1 * s.phase c.2 *
      (rational_point_lattice_term 0 M W (A *ᵥ z) (s.map c.1) * rational_point_lattice_term 0 M W (I • (A *ᵥ z)) (s.map c.2)) := by
  obtain ⟨P, hP⟩ := sym_implies.lift_equiv_from_images
  obtain ⟨a, rfl⟩ : ∃ a, affine_transform Ω a = z := ⟨P.symm z, by rw [← hP]; exact P.apply_symm_apply z⟩
  obtain ⟨a', ha'⟩ : ∃ a', affine_transform Ω a' = I • affine_transform Ω a := ⟨P.symm _, by rw [← hP]; exact P.apply_symm_apply _⟩
  have e1 := theta_transform_under_T hs h sym_implies hW a c.1
  have e2 := theta_transform_under_T hs h sym_implies hW a' c.2
  rw [hA] at e1
  rw [hA, ha', mulVec_smul] at e2
  have k : ex (quadratic_form_difference T Ω W a) * ex (quadratic_form_difference T Ω W a') = 1 := by
    rw [quadratic_form_antisymmetry sym_implies.1 hW.1 hA ha', ← complex_exp_add_complex_exponential_fundamentals, add_neg_cancel, complex_exp_at_zero_equals_one]
  rw [e1, e2]
  linear_combination (κ ^ 2 * s.phase c.1 * s.phase c.2 * rational_point_lattice_term 0 M W (A *ᵥ affine_transform Ω a) (s.map c.1) *
    rational_point_lattice_term 0 M W (I • (A *ᵥ affine_transform Ω a)) (s.map c.2)) * k

end arithmetic_geometry_heights

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.theta_series_transformations
