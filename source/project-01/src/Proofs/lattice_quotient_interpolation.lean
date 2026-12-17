import Proofs.quadratic_form_auxiliary_data
import Proofs.theta_constant_finite_order
import Proofs.homog_poly_valuation_bound
import Proofs.period_matrix_kernel_2
import Proofs.theta_function_algebraicity
import Proofs.resultant_ring_hom_transfer

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix galois_stabilizer_spec MvPolynomial

variable {g k m N M r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}

def lattice_to_module_homomorphism (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ V (Fin g) := .mk' lattice_span isogeny_addition_formula

noncomputable def quotient_module_with_exponent_structure (h : symmetric_positive_definite_imaginary Ω) (k₀ : k ≠ 0) {L : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ))}
    (hL : ∀ l, k • l ∈ L) : abelian_variety_data g k (V (Fin g) ⧸ L.map (lattice_to_module_homomorphism g)) ⊥ where
  Ω := Ω
  map := QuotientAddGroup.mk' _
  action := 1
  symm_implies := h
  ne_zero := k₀
  surjective := QuotientAddGroup.mk'_surjective _
  integral a ha := ((QuotientAddGroup.eq_zero_iff a).1 ha).imp fun _ e => e.2.symm
  exponent l := (QuotientAddGroup.eq_zero_iff _).2 ⟨_, hL l, map_nsmul (lattice_to_module_homomorphism g) k l⟩
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨relation_data_fast_growing_bounds_algebraic Ω, h.c_prime_is_valid, fun l hl => ?_, fun n _ => ⟨.id, 1, fun a _ => ⟨rfl, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    obtain ⟨l, -, rfl⟩ := (QuotientAddGroup.eq_zero_iff l).1 hl
    rw [← map_nsmul]
    refine (h.gaussian_shift_on_base _).trans ?_
    rw [Even.neg_one_zpow, one_smul]
    rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
    exact Even.mul_right (by decide) _

theorem periodic_eigenform_structure.vanishing_function_on_lattice {F : V (Fin g) → ℂ} (hF : periodic_eigenform_structure N Ω r F) (h : symmetric_positive_definite_imaginary Ω) (hN : Even N) (M₀ : M ≠ 0)
    (hM : N * r ∣ M) (z : ∀ l : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (N * M), F (main_result_degree_four M (up l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.even_integer_representation h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨s, hs⟩ := subgroup_map (m := N * M) l
  obtain ⟨q, hq⟩ := hs 0
  rw [show up (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have e : main_result_degree_four M l = main_result_degree_four M (up s) + (N : ℝ) • lattice_span q := by
    rw [hq, main_result_degree_four, main_result_degree_four, isogeny_addition_formula, embed_int_smul]
    push_cast
    match_scalars <;> field_simp
  exact mul_ne_zero (exp_complex_nonzero _) (e ▸ hl) ((congrFun (hF.period q) _).trans (z s))

theorem algebraicity_of_normalized_lattice_values (h : symmetric_positive_definite_imaginary Ω) (infinite_place_coefficient_data : κ ≠ 0) (alg : ∀ b, IsAlgebraic ℚ (evaluate_quadratic_form 8 Ω b / κ)) (M₀ : M ≠ 0)
    (two : 2 ∣ M) (hM : N ∣ M) (l) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) : IsAlgebraic ℚ (evaluation_2 N Ω (main_result_degree_four M l) b / κ) := by
  have root {ζ : ℂ} (k : IsOfFinOrder ζ) : IsAlgebraic ℚ ζ := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨n, s, q⟩ := gaussian_sum_decomposition_matrix_quadratic_forms_3 h M₀ hM l b
  rw [q, mul_div_assoc, ← ex_mul_pow]
  refine IsAlgebraic.mul (by simpa using ex_rational_is_algebraic (n * (1 / M ^ (2 : ℕ))))
    (algebraic_from_quartic_relation_matrix_quadratic_forms_2 (α := extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) (y := fun s => evaluate_quadratic_form M Ω s / κ) (fun s => ?_) s)
  obtain ⟨u, s', t, hu, q⟩ := fourth_power_sum_decomposition h M₀ two s
  have two : ((2 ^ g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine ⟨fun d => ((2 ^ g : ℕ) : ℂ)⁻¹ * (u d * (theta_series_with_characteristic Ω (t d) / κ) ^ 3), s', fun d =>
    (isAlgebraic_natCast _).inv.mul ((root (hu d)).mul (.pow ?_ 3)), ?_⟩
  · rw [← (inv_mul_eq_iff_eq_mul₀ (exp_complex_nonzero _)).2 (eight_expansion h (t d)), mul_div_assoc]
    exact (ex_rational_is_algebraic _).inv.mul (alg _)
  · rw [div_pow, ← inv_mul_cancel_left₀ two (evaluate_quadratic_form M Ω s ^ 4), q, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by field_simp

namespace abelian_variety_data
variable {C : Type} [AddCommGroup C] {X : abelian_variety_data g k C ⊥}

theorem is_theta_compatible.self_conjugation_property {F : V (Fin g) → ℂ} (h : X.is_theta_compatible F) (σ) : X.galois_theta_compatibility σ F F := by
  obtain rfl : σ = 1 := Subsingleton.elim ..
  intro n a a' _ ha e
  rw [map_one, Module.End.one_apply, eq_comm, ← sub_eq_zero, ← map_sub] at e
  obtain ⟨z, hz⟩ := sym_integer_valued e ha
  rw [show (16 * n) • a' = (16 * n) • a + 16 • n • (a' - a) by module]
  refine (h.predicate_periodicity_16 (by rw [map_nsmul, e, smul_zero]) (z := 128 * z) ?_).symm
  rw [sym_smul_right_matrix_quadratic_forms] at hz
  rw [sym_smul_left_matrix_quadratic_forms, sym_smul_right_matrix_quadratic_forms]
  push_cast at hz ⊢
  linear_combination 128 * hz

theorem existence_of_interpolating_functions (infinite_place_coefficient_data : κ ≠ 0) (M₀ : M ≠ 0) (hM : 16 * k ∣ M)
    (alg : ∀ b, IsAlgebraic ℚ (evaluate_quadratic_form 8 X.Ω b / κ)) {w : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k * M) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k) → algebraic_closure_Q_galois_stabilizer_arithmetic}
    (hw : ∀ l b, evaluation_2 (16 * k) X.Ω (main_result_degree_four M (up l)) b = κ * e (w l b)) {v : Fin m → _ → algebraic_closure_Q_galois_stabilizer_arithmetic}
    (span : Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (Set.range v) =
      Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic ((fun b l => w l b) '' {b | integer_symplectic_pairing X.map.ker ((16 : ℝ) • scaled_y0 b)})) :
    ∃ ψ : Fin m → V (Fin g) → ℂ, X.theta_span_condition_theta_galois_modular ψ ∧ (∀ i l, ψ i (main_result_degree_four M (up l)) = e (v i l)) ∧
      ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x) := by
  have add {F G} (h : X.is_theta_compatible F) (h' : X.is_theta_compatible G) : X.is_theta_compatible (F + G) := ⟨h.1.add h'.1, fun l hl =>
    (_root_.funext fun a => mul_add ..).trans (congrArg₂ (· + ·) (h.2 l hl) (h'.2 l hl))⟩
  have zero : X.is_theta_compatible 0 := by simpa using (omega_satisfies_predicate (X := X)).smul 0
  have value {b} (hb : integer_symplectic_pairing X.map.ker ((16 : ℝ) • scaled_y0 b)) (x) : X.sigma_eval_def b x = evaluation_2 (16 * k) X.Ω x b := by
    rw [sigma_eval_def, ite_eq_left hb, theta_shift_identity_matrix_quadratic_forms_2 X.symm_implies]
  have lift : ∀ u ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (Set.range v), ∃ F, X.is_theta_compatible F ∧ (∀ l, F (main_result_degree_four M (up l)) = e (u l)) ∧
      ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x) := fun u hu => by
    rw [span] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      refine ⟨_, (satisfies_predicate b).smul κ⁻¹, fun l => ?_, fun n x n₀ hx => ?_⟩
      · rw [Pi.smul_apply, value hb, hw, smul_eq_mul, inv_mul_cancel_left₀ infinite_place_coefficient_data]
      · obtain ⟨l, hl⟩ := X.integral _ (map_smul_divisibility hx (dvd_mul_left n M))
        obtain rfl : x = main_result_degree_four (M * n) l := by
          rw [main_result_degree_four, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (mul_ne_zero M₀ n₀))]
        rw [Pi.smul_apply, value hb, smul_eq_mul, inv_mul_eq_div]
        exact algebraicity_of_normalized_lattice_values X.symm_implies infinite_place_coefficient_data alg (mul_ne_zero M₀ n₀)
          ((Dvd.dvd.trans ⟨8 * k, by ring⟩ hM).mul_right n) (hM.mul_right n) l b
    | zero => exact ⟨0, zero, fun _ => (map_zero e).symm, fun _ _ _ _ => isAlgebraic_zero⟩
    | add _ _ _ _ h h' =>
      obtain ⟨F, a, b, c⟩ := h
      obtain ⟨G, a', b', c'⟩ := h'
      exact ⟨_, add a a', fun l => by simp [b, b'], fun n x n₀ hx => (c n x n₀ hx).add (c' n x n₀ hx)⟩
    | smul t _ _ h =>
      obtain ⟨F, a, b, c⟩ := h
      exact ⟨_, a.smul (e t), fun l => by simp [b], fun n x n₀ hx =>
        (((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic t).algHom e.toRatAlgHom).mul (c n x n₀ hx)⟩
  choose ψ theta val alg using fun i => lift _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨ψ, ⟨theta, fun σ i => (theta i).self_conjugation_property σ, fun b => ?_⟩, val, alg⟩
  by_cases hb : integer_symplectic_pairing X.map.ker ((16 : ℝ) • scaled_y0 b)
  swap
  · rw [sigma_eval_def, ite_eq_right hb]
    exact zero_mem _
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun algebraic_closure_Q_galois_stabilizer_arithmetic).1 (span.ge (Submodule.subset_span ⟨b, hb, rfl⟩))
  have := (add (satisfies_predicate b) (Finset.sum_induction (s := Finset.univ) _ _ (fun _ _ => add) zero
    fun i _ => (theta i).smul (-(κ * e (t i))))).modular_form_even_weight.vanishing_function_on_lattice X.symm_implies (Even.mul_right (by decide) k) M₀
      (by rwa [mul_one]) fun l => by
        simp [value hb, hw, val, show w l b = _ from (congrFun ht l).symm, Finset.mul_sum, mul_assoc]
  rw [eq_neg_of_add_eq_zero_left this]
  exact neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem entropy_axioms_full.kernel_span_characterization {ψ : Fin m → V (Fin g) → ℂ} {f Λ} (h : X.entropy_axioms_full ψ f Λ) (s : X.theta_span_condition_theta_galois_modular ψ) (M₀ : M ≠ 0)
    (hM : 16 * k * tower_exponent_bound_matrix_quadratic_forms g (16 * k) ∣ M) {v : Fin m → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k * M) → algebraic_closure_Q_galois_stabilizer_arithmetic}
    (val : ∀ i l, ψ i (main_result_degree_four M (up l)) = e (v i l)) {S : Set ((Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → algebraic_closure_Q_galois_stabilizer_arithmetic)}
    (kernel : ∀ u, (∀ l, ∑ μ, u μ * ∏ j, v (μ j) l = 0) ↔ u ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic S) {y : Fin m → ℂ} (y₀ : y ≠ 0) :
    (∃ z, ∃ a : ℂ, y = a • f z) ↔ ∀ Q ∈ S, ∑ μ, e (Q μ) * ∏ j, y (μ j) = 0 := by
  refine ⟨fun ⟨z, a, q⟩ Q hQ => ?_, fun all => by_contra fun off => ?_⟩
  · obtain ⟨P, hP⟩ := X.symm_implies.lift_equiv_from_images
    obtain ⟨x, rfl⟩ := hP ▸ P.surjective z
    obtain ⟨c, -, hc⟩ := h.value x
    have hom : (∑ μ, MvPolynomial.C (e (Q μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial (Fin m) ℂ).IsHomogeneous
        (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) := IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := periodic_eigenform_structure.eval (w := 1) (x := fun x i => ψ i x) (fun i => (s.isTheta i).modular_form_even_weight) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    have zero := congrFun (sec.vanishing_function_on_lattice X.symm_implies (Even.mul_right (by decide) k) M₀ hM fun l => by
      simpa [val] using congrArg e ((kernel Q).2 (Submodule.subset_span hQ) l)) (16 • x)
    simp only [q, hc, smul_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm (e _),
      ← Finset.mul_sum]
    rw [show ∑ μ, e (Q μ) * ∏ j, ψ (μ j) (16 • x) = 0 from zero]
    simp
  · obtain ⟨Q, hQ, zero, ne⟩ := h.zmodq_module_extension s y₀ fun z c q => off ⟨z, c, q⟩
    obtain ⟨w, rfl⟩ := homogeneous_vanishing_height.homogeneous_coefficient_decomposition _ Q hQ
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
    clear hQ hM
    generalize tower_exponent_bound_matrix_quadratic_forms g (16 * k) = d at *
    refine ne ((lattice_reindexing_linear_maps.K.ring_hom_row_transfer.linear_independence_transfer_ring_hom_row_transfer e (· ∈ Set.univ) (fun (μ : Fin d → Fin m) l => ∏ j, v (μ j) l)
      fun μ => ∏ j, y (μ j)).2 (fun u hu => ?_) w fun l _ => by simpa only [map_prod, ← val] using zero _)
    replace hu := (kernel u).1 fun l => hu l trivial
    induction hu using Submodule.span_induction with
    | mem Q hQ => exact all Q hQ
    | zero => simp
    | add _ _ _ _ a b => simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    | smul t _ _ a => simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a, mul_zero]

end abelian_variety_data

end matrix_quadratic_forms_2
