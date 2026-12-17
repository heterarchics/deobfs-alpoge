import Proofs.quadratic_form_auxiliary_data
import Proofs.resultant_ring_hom_transfer

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix galois_stabilizer_spec lattice_reindexing_linear_maps.K

def digit_extraction_high (s g L i : ℕ) : ℕ := L / s ^ g / s ^ i % s

def digit_extraction_low (s g L i : ℕ) : ℕ := L % s ^ g / s ^ i % s

def combine_digit_vectors (s g : ℕ) (f f' : ℕ → ℕ) : ℕ :=
  ((List.range g).map fun i => f' i * s ^ i).sum + s ^ g * ((List.range g).map fun i => f i * s ^ i).sum

def twisted_convolution_condition (g N M : ℕ) {R : Type} [CommRing R] (ζ : R) (W : ℕ → ℕ → R) (L B : ℕ) : Prop :=
  let u := fun i => M / N * digit_extraction_high N g B i
  let u' := fun i => M / N * digit_extraction_low N g B i
  let l := digit_extraction_high (N * M) g L
  let l' := digit_extraction_low (N * M) g L
  W L B * ζ ^ ((List.range g).map fun i => u' i * l i + M * ((l i + u i) / M * ((l' i + u' i) % M))).sum =
    ζ ^ ((List.range g).map fun i => u i * l' i + M ^ 2 * ((l i + u i) / M * ((l' i + u' i) / M)) +
      M * ((l' i + u' i) / M * ((l i + u i) % M))).sum *
        W (combine_digit_vectors (N * M) g (fun i => (l i + u i) % M) fun i => (l' i + u' i) % M) 0

variable {g N M s : ℕ}

theorem list_range_sum_eq_fin_sum_matrix_quadratic_forms_2 (f : ℕ → ℕ) : ((List.range g).map f).sum = ∑ i : Fin g, f i := Finset.sum_range f

theorem digit_extraction_of_encoded (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) s) (i : Fin g) :
    digit_extraction_high s g (pair_to_fin_equiv b) i = b.1 i ∧ digit_extraction_low s g (pair_to_fin_equiv b) i = b.2 i :=
  ⟨congrArg (fun c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) s => (c.1 i : ℕ)) ((index_reindexing_map g s).symm_apply_apply b),
    congrArg (fun c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) s => (c.2 i : ℕ)) ((index_reindexing_map g s).symm_apply_apply b)⟩

theorem combine_inverts_encoding {f f' : ℕ → ℕ} (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) s) (h : ∀ i : Fin g, f i = b.1 i ∧ f' i = b.2 i) :
    combine_digit_vectors s g f f' = pair_to_fin_equiv b := by
  simp [combine_digit_vectors, list_range_sum_eq_fin_sum_matrix_quadratic_forms_2, pair_to_fin_equiv, finFunctionFinEquiv_apply, h]

theorem twisted_condition_equiv_matrix_identity [NeZero M] (hM : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) {W : ℕ → ℕ → ℂ}
    (var_generator : ∀ r : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M, evaluate_quadratic_form M Ω r = W (combine_digit_vectors (N * M) g (digit_extraction_high M g (pair_to_fin_equiv r))
      (digit_extraction_low M g (pair_to_fin_equiv r))) 0) (l : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (N * M)) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) :
    twisted_convolution_condition g N M (ex (1 / M ^ 2)) W (pair_to_fin_equiv l) (pair_to_fin_equiv b) ↔
      evaluation_2 N Ω (main_result_degree_four M (up l)) b = W (pair_to_fin_equiv l) (pair_to_fin_equiv b) := by
  obtain ⟨j, hj⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (hj ▸ NeZero.ne M)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have M₁ : (M : ℝ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have d : M / N = j := by rw [hj, Nat.mul_div_cancel_left _ N₀.bot_lt]
  let r : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M := (fun i => Fin.ofNat M (l.1 i + j * b.1 i), fun i => Fin.ofNat M (l.2 i + j * b.2 i))
  let q : (Fin g → ℤ) × (Fin g → ℤ) :=
    (fun i => ((l.1 i + j * b.1 i) / M : ℕ), fun i => ((l.2 i + j * b.2 i) / M : ℕ))
  have lift_fraction_ring (c : ℕ) : (c : ℝ) / N = j * c / M := by
    rw [div_eq_div_iff N₁ M₁, hj]
    push_cast
    ring
  have one (a c : ℕ) : (M : ℝ)⁻¹ * ((a : ℤ) : ℝ) + c / N = ((a + j * c) % M : ℕ) / M + (((a + j * c) / M : ℕ) : ℤ) := by
    have : (((a + j * c) % M : ℕ) : ℝ) + M * ((a + j * c) / M : ℕ) = a + j * c := by exact_mod_cast Nat.mod_add_div _ M
    rw [lift_fraction_ring, Int.cast_natCast, Int.cast_natCast]
    field_simp
    linarith
  have e : main_result_degree_four M (up l) + scaled_y0 b = scaled_y0 r + lattice_span q := Prod.ext (funext fun i => one _ _) (funext fun i => one _ _)
  have power (n : ℕ) (t : ℂ) : ex t ^ n = ex (n * t) := by rw [ex, ex, ← Complex.exp_nat_mul, mul_left_comm]
  have col := var_generator r
  simp only [combine_digit_vectors, list_range_sum_eq_fin_sum_matrix_quadratic_forms_2, digit_extraction_of_encoded] at col
  simp only [twisted_convolution_condition, combine_digit_vectors, list_range_sum_eq_fin_sum_matrix_quadratic_forms_2, digit_extraction_of_encoded, d]
  erw [← col]
  rw [eq_comm, ← div_eq_iff (pow_ne_zero _ (complex_exp_ne_zero_complex_exponential_fundamentals _))]
  refine iff_of_eq (congrArg (· = _) ?_)
  rw [div_eq_iff (pow_ne_zero _ (complex_exp_ne_zero_complex_exponential_fundamentals _)), theta_shift_identity_matrix_quadratic_forms_2 h, sqrt_eight_lambda_eta, e, gaussian_shift_identity_complex_exponential_fundamentals h, ← exp_int_one, ← ex_additive_law, ← mul_assoc,
    ← ex_additive_law, mul_right_comm, power, power, ← ex_additive_law, evaluate_quadratic_form]
  congr 2
  simp only [sym, dotProduct, scaled_y0, lift_fraction_ring, main_result_degree_four, lattice_span, up, q, r, Fin.val_ofNat, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, Int.cast_natCast, Nat.cast_sum, Int.cast_sum, Int.cast_mul, Complex.ofReal_sub,
    Complex.ofReal_sum, Complex.ofReal_one, one_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize (l.1 i + j * b.1 i) / M = a, (l.2 i + j * b.2 i) / M = a', (l.1 i + j * b.1 i) % M = c,
    (l.2 i + j * b.2 i) % M = c'
  push_cast
  field_simp
  ring

theorem primitive_root_characterization_matrix_quadratic_forms [NeZero M] {ζ : algebraic_closure_Q_galois_stabilizer_arithmetic} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, e ζ = ex (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (ex (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [ex]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

theorem main_equivalence_with_computable_bounds : ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic) (y : ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic),
    M ≠ 0 → 8 ∣ N → N ∣ M →
    (∀ j < M ^ g * M ^ g, y j = W (combine_digit_vectors (N * M) g (digit_extraction_high M g j) (digit_extraction_low M g j)) 0) →
    (has_complex_multiplication_realization (g := g) (N := N) (M := M) (s := N * M) (fun l b => W (pair_to_fin_equiv l) (pair_to_fin_equiv b)) ↔
      ∃ ζ, IsPrimitiveRoot ζ (2 * M ^ 2) ∧ ((bounded_matrix_structure fun b => y (index_reindexing_map g M b) ≠ 0) ∧
        bezout_coprime_data ζ (D (g + M)) (T (g + M)) fun b => y (index_reindexing_map g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, twisted_convolution_condition g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := computable_degree_bound_for_algebraic_independence
  obtain ⟨A, hA, -, group_action_fixed_point_bound⟩ := dual_basis_structure_galois_valuation_descent.computable_vanishing_bound_for_matrix_sums
  refine ⟨D, fun n => A n * (D n + 1), hD, Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y M₀ z_sub_x_ne_zero hM hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : relation_data_fast_growing_bounds_algebraic Ω (vanishing_ideal_cone_geometry.replace_form (vanishing_ideal_cone_geometry.project_to_tail c)) = evaluate_quadratic_form M Ω c :=
    congrArg _ (by ext <;> simp [scaled_y0, vanishing_ideal_cone_geometry.replace_form, vanishing_ideal_cone_geometry.project_to_tail])
  have rule {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {κ ζ} (infinite_place_coefficient_data : κ ≠ 0) (L B) :
      twisted_convolution_condition g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ twisted_convolution_condition g N M ζ W L B := by
    simp only [twisted_convolution_condition]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' infinite_place_coefficient_data, ← map_pow, ← map_pow, ← map_mul, ← map_mul, e.injective.eq_iff]
  refine ⟨fun ⟨e, Ω, κ, h, infinite_place_coefficient_data, w⟩ => ?_, fun ⟨ζ, p, ⟨conditional_select, homogeneous_ideal_generation⟩, w⟩ => ?_⟩
  · obtain ⟨ε, hε⟩ := exists_rational_lift_of_complex_ex e
    have z : e (ε (1 / M ^ 2)) = ex (1 / M ^ 2) := (hε _).trans (by simp)
    have col (r : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : evaluate_quadratic_form M Ω r = κ * e (W (combine_digit_vectors (N * M) g (digit_extraction_high M g (pair_to_fin_equiv r))
        (digit_extraction_low M g (pair_to_fin_equiv r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [theta_shift_identity_matrix_quadratic_forms_2 h, sqrt_eight_lambda_eta, show scaled_y0 (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) = 0 by ext <;> simp [scaled_y0], ← combine_inverts_encoding (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (digit_extraction_of_encoded r),
        ← combine_inverts_encoding (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (relation_data_fast_growing_bounds_algebraic Ω) (eq_scaled_up r)).trans (.trans (b := relation_data_fast_growing_bounds_algebraic Ω (main_result_degree_four M (up (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [sym, combine_digit_vectors, ex] using this
    have v (r : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : relation_data_fast_growing_bounds_algebraic Ω (vanishing_ideal_cone_geometry.replace_form (vanishing_ideal_cone_geometry.project_to_tail r)) = κ * e (y (index_reindexing_map g M r)) := by
      rw [val, hy _ (index_reindexing_map g M r).2]
      exact col r
    refine ⟨_, primitive_root_characterization_matrix_quadratic_forms.2 ⟨e, z⟩, ⟨fun b => (dual_basis_structure_galois_valuation_descent.nonvanishing_of_matrix_transformed_vector (z_sub_x_ne_zero.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB => ?_⟩
    · have := group_action_fixed_point_bound g M l (.trans (by decide) (z_sub_x_ne_zero.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, lattice_reindexing_linear_maps.K.row, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [dual_basis_structure_galois_valuation_descent.fin_function_fin_equiv_combinatorics, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ), ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun _ _ => infinite_place_coefficient_data))
    · obtain ⟨l, hl⟩ := (index_reindexing_map g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (index_reindexing_map g N).surjective ⟨B, hB⟩
      obtain rfl : pair_to_fin_equiv l = L := congrArg Fin.val hl
      obtain rfl : pair_to_fin_equiv b = B := congrArg Fin.val hb
      exact (rule infinite_place_coefficient_data _ _).1 (z ▸ (twisted_condition_equiv_matrix_identity hM h col l b).2 (w l b))
  obtain ⟨e, z⟩ := primitive_root_characterization_matrix_quadratic_forms.1 p
  obtain ⟨κ, Ω, infinite_place_coefficient_data, h, v⟩ := null g M algebraic_closure_Q_galois_stabilizer_arithmetic e ζ z (z_sub_x_ne_zero.trans hM) M₀ _ conditional_select fun l le x hx => homogeneous_ideal_generation l le x fun P _ => hx P le_top
  exact ⟨e, Ω, κ, h, infinite_place_coefficient_data, fun l b => (twisted_condition_equiv_matrix_identity (W := fun L B => κ * e (W L B)) hM h (fun r => (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (index_reindexing_map g M r).2)))) l b).1 (z ▸ (rule infinite_place_coefficient_data _ _).2 (w _ (index_reindexing_map g _ l).2 _ (index_reindexing_map g _ b).2))⟩

end matrix_quadratic_forms_2
