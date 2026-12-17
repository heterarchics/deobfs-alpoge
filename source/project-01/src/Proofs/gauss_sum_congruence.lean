import Proofs.cyclotomic_primitive_roots
import Proofs.ring_hom_sum_linearity
import Proofs.quadratic_form_auxiliary_data

namespace matrix_quadratic_forms_2.solution_search_encoding

open ring_automorphism_lifting.K galois_stabilizer_spec

variable {g N M s k : ℕ}

theorem congruence_iff_lattice_translation {q : ℕ} {x y : (Fin g → ℤ) × (Fin g → ℤ)} : sub_module_monotone_structure q x y ↔ ∃ t, x = y + q • t := by
  refine ⟨fun h => ?_, ?_⟩
  · choose t ht using fun i => (h i).1
    choose u hu using fun i => (h i).2
    exact ⟨(t, u), Prod.ext (funext fun i => by simp [← ht]) (funext fun i => by simp [← hu])⟩
  · rintro ⟨t, rfl⟩ i
    simp

theorem thue_bound_le_siegel_bound (g : ℕ) (hk : 2 ≤ k) : def_factorial_power_bound g ≤ scaled_tower_exponent_bound g k := by
  have h₁ : g.factorial ≤ (g + 1) ^ g := (Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left g.le_succ g)
  have h₂ : g + 2 ≤ 2 * 2 ^ g := by have := @Nat.lt_two_pow_self g; omega
  have h₃ : 2 ^ g * 2 ^ g ≤ ((16 * k) ^ 2) ^ g := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) g
  calc def_factorial_power_bound g = 16 * (g + 1) * (g.factorial * (2 ^ g * (g + 2))) := by
        rw [def_factorial_power_bound, Nat.factorial_succ, Nat.factorial_succ]
        ring
    _ ≤ 16 * (g + 1) * ((g + 1) ^ g * (k * ((16 * k) ^ 2) ^ g)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁
        ((Nat.mul_le_mul_left _ h₂).trans ((mul_left_comm _ _ _).trans_le (Nat.mul_le_mul hk h₃))))
    _ = _ := by
        rw [scaled_tower_exponent_bound, tower_exponent_bound_matrix_quadratic_forms, mul_pow (g + 1)]
        ring

private theorem primitive_root_characterization_matrix_quadratic_forms [NeZero M] {ζ : algebraic_closure_Q_galois_stabilizer_arithmetic} :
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

private theorem gauss_sum_scaling_identity (hM : M ≠ 0) (hN : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) :
    evaluation_2 N Ω (main_result_degree_four M l) b = indicator_map (ex (1 / M ^ 2)) (evaluate_quadratic_form M Ω) l ((M / N) • approximation_hypotheses_valuation_definitions.up b) := by
  obtain ⟨j, rfl⟩ := hN
  have N₀ := left_ne_zero_of_mul hM
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  rw [matrix_identity _ _ hM h, theta_shift_identity_matrix_quadratic_forms_2 h, approximation_hypotheses_valuation_definitions.eq_scaled_up, Nat.mul_div_cancel_left _ N₀.bot_lt, ← natCast_zsmul,
    main_result_degree_four.eq_1 _ (_ • _), approximation_hypotheses_valuation_definitions.embed_int_smul, smul_smul, Nat.cast_mul, Int.cast_natCast, mul_inv, inv_mul_cancel_right₀ j₀]

theorem main_hypothesis.gauss_sum_injective_transfer (hL : def_factorial_power_bound g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M) {R : Type} [CommRing R] [DecidableEq R]
    {φ : R →+* algebraic_closure_Q_galois_stabilizer_arithmetic} (hφ : Function.Injective φ) {ζ : R} {y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → R} (h : main_hypothesis ζ y) :
    has_complex_multiplication_realization (N := N) (M := M) (s := s) fun l b => φ (indicator_map ζ y (approximation_hypotheses_valuation_definitions.up l) ((M / N) • approximation_hypotheses_valuation_definitions.up b)) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  have := NeZero.mk hM
  obtain ⟨e, he⟩ := primitive_root_characterization_matrix_quadratic_forms.1 ((h.primitive_root_order_bound_solution_search_encoding hM).map_of_injective hφ)
  obtain ⟨Ω, sym_implies, κ, infinite_place_coefficient_data, hκ⟩ := (cyclotomic_periodicity_equiv hL h₄ (e := e.comp φ) (e.injective.comp hφ) he).1 h
  refine ⟨e, Ω, κ, sym_implies, infinite_place_coefficient_data, fun l b => ?_⟩
  rw [gauss_sum_scaling_identity hM hN sym_implies, hκ, smul_setoid_compat, ← he]
  exact congrArg _ (ring_hom_compat_hensel_lift_main_2 _ _ (e.comp φ) ζ y).symm

theorem existence_of_root_of_unified_vanishing [DecidableEq algebraic_closure_Q_galois_stabilizer_arithmetic] (hL : def_factorial_power_bound g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M) (hs : M ≤ s)
    {w : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) s → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → algebraic_closure_Q_galois_stabilizer_arithmetic} (h : has_complex_multiplication_realization (M := M) w) : ∃ (ζ : algebraic_closure_Q_galois_stabilizer_arithmetic) (y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → algebraic_closure_Q_galois_stabilizer_arithmetic),
      ζ ^ (2 * M ^ 2) = 1 ∧ (∀ r, ∃ l b, y r = w l b) ∧ main_hypothesis ζ y ∧
        ∀ l b, w l b = indicator_map ζ y (approximation_hypotheses_valuation_definitions.up l) ((M / N) • approximation_hypotheses_valuation_definitions.up b) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  have := NeZero.mk hM
  have := NeZero.mk (ne_zero_of_dvd_ne_zero hM hN)
  obtain ⟨e, Ω, κ, sym_implies, infinite_place_coefficient_data, h⟩ := h
  obtain ⟨ζ, hζ⟩ : ∃ ζ, e ζ = ex (1 / M ^ 2) := by
    obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot algebraic_closure_Q_galois_stabilizer_arithmetic (2 * M ^ 2)
    obtain ⟨e', coroot_commutes_with_other_e⟩ := primitive_root_characterization_matrix_quadratic_forms.1 hη
    obtain ⟨n, -, hn⟩ := (hη.map_of_injective e.injective).eq_pow_of_pow_eq_one
      (coroot_commutes_with_other_e ▸ (hη.map_of_injective e'.injective).pow_eq_one)
    exact ⟨η ^ n, (map_pow _ _ _).trans hn⟩
  let y (r : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : algebraic_closure_Q_galois_stabilizer_arithmetic := w (fun i => (r.1 i).castLE hs, fun i => (r.2 i).castLE hs) 0
  have hy : evaluate_quadratic_form M Ω = κ • (e ∘ y) := funext fun r => by
    refine Eq.trans ?_ (h _ 0)
    rw [theta_shift_identity_matrix_quadratic_forms_2 sym_implies, show scaled_y0 (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) = 0 by ext <;> simp [scaled_y0], approximation_hypotheses_valuation_definitions.one_zero_id, evaluate_quadratic_form, approximation_hypotheses_valuation_definitions.eq_scaled_up]
    rfl
  refine ⟨ζ, y, (primitive_root_characterization_matrix_quadratic_forms.2 ⟨e, hζ⟩).pow_eq_one, fun r => ⟨_, _, rfl⟩,
    (cyclotomic_periodicity_equiv hL h₄ e.injective hζ).2 ⟨Ω, sym_implies, κ, infinite_place_coefficient_data, hy⟩, fun l b => e.injective (mul_left_cancel₀ infinite_place_coefficient_data ?_)⟩
  rw [← h, gauss_sum_scaling_identity hM hN sym_implies, hy, smul_setoid_compat, ring_hom_compat_hensel_lift_main_2, hζ]

end matrix_quadratic_forms_2.solution_search_encoding
