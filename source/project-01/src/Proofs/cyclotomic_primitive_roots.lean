import Proofs.matrix_rank_span
import Proofs.sym2_finsupp_box_sum
import Proofs.computable_vanishing_characterization
import Proofs.homogeneous_vanishing_height

namespace matrix_quadratic_forms_2.solution_search_encoding

open Finset Matrix ring_automorphism_lifting.K bounded_height_framework_2.gaussian_theta_transformations MvPolynomial multivariable_power_series_bounds

variable {R S : Type} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S] {g M : ℕ} {ζ : R}
  {y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → R}

theorem injective_ring_hom_preserves_primitive_root {φ : R →+* S} (h : Function.Injective φ) : main_hypothesis (φ ζ) (φ ∘ y) ↔ main_hypothesis ζ y := by
  have h₁ : ∀ j, φ ζ ^ j = 1 ↔ ζ ^ j = 1 := fun j => by rw [← map_pow, map_eq_one_iff φ h]
  refine and_congr (by simp only [ne_eq, h₁]) (and_congr (by simp only [Function.comp, map_ne_zero_iff φ h]) ?_)
  rw [← rank_preserved_under_injective_ring_homomorphism h (pi_sum_definition ζ), ← rank_preserved_under_injective_ring_homomorphism h fun o : Option _ => o.elim _ (pi_sum_definition ζ)]
  refine Eq.congr (congrArg _ (funext fun o => funext fun μ => ?_)) (by simp only [ring_hom_commutes_with_construction_solution_search_encoding])
  cases o <;> simp [ring_hom_commutes_with_construction_solution_search_encoding]

theorem main_hypothesis.primitive_root_order_bound_solution_search_encoding (h : main_hypothesis ζ y) (hM : M ≠ 0) : IsPrimitiveRoot ζ (2 * M ^ 2) := by
  exact .mk_of_lt ζ (by positivity) h.1.1 fun j h₀ hj => h.1.2 j (mem_Ioo.2 ⟨h₀, hj⟩)

private theorem quadratic_form_congruence_equiv (hM : M ≠ 0) (h₄ : 4 ∣ M) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    sub_module_monotone_structure (M / 2) (approximation_hypotheses_valuation_definitions.up b) ((M / 4) • l) ↔ congruent_mod_lattice_matrix_quadratic_forms_2 2 (scaled_y0 b) (main_result_degree_four 4 l) := by
  obtain ⟨m, rfl⟩ := h₄
  have m₀ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  have key (u : ℕ) (v k : ℤ) : (u : ℝ) / (4 * m : ℕ) - ((4 : ℕ) : ℝ)⁻¹ * v = ((2 : ℕ) : ℝ)⁻¹ * k ↔
      (u : ℤ) - m * v = (2 * m : ℕ) * k := by
    rw [← Int.cast_inj (α := ℝ)]
    push_cast
    field_simp
    constructor <;> intro h <;> linarith
  rw [show 4 * m / 2 = 2 * m by omega, show 4 * m / 4 = m by omega]
  simp only [sub_module_monotone_structure, congruent_mod_lattice_matrix_quadratic_forms_2, main_result_degree_four, scaled_y0, lattice_span, approximation_hypotheses_valuation_definitions.up, Prod.ext_iff, funext_iff, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, key, forall_and]
  refine ⟨fun ⟨h, h'⟩ => ?_, fun ⟨k, h, h'⟩ => ⟨fun i => ⟨_, h i⟩, fun i => ⟨_, h' i⟩⟩⟩
  choose k hk using h
  choose k' hk' using h'
  exact ⟨(k, k'), hk, hk'⟩

theorem character_extension_criterion (hM : M ≠ 0) (h₄ : 4 ∣ M) (p : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → Prop) :
    (∀ a : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4, ∃ b, sub_module_monotone_structure (M / 2) (approximation_hypotheses_valuation_definitions.up b) ((M / 4) • approximation_hypotheses_valuation_definitions.up a) ∧ p b) ↔ ∃ χ, covering_condition_matrix_quadratic_forms_2 χ ∧ ∀ c, p (χ c) := by
  simp only [quadratic_form_congruence_equiv hM h₄]
  refine ⟨fun h => ?_, fun ⟨χ, hχ, hp⟩ a => (hχ _ (congruence_zero_iff_lattice.2 ⟨_, rfl⟩)).elim fun c hc => ⟨_, hc, hp c⟩⟩
  choose χ h₁ h₂ using fun c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2 => h (fun i => (c.1 i).castLE (by norm_num), fun i => (c.2 i).castLE (by norm_num))
  refine ⟨χ, fun q hq => ?_, h₂⟩
  obtain ⟨l, rfl⟩ := congruence_zero_iff_lattice.1 hq
  have lt (x : ℤ) : (x % 2).toNat < 2 := by omega
  refine ⟨(fun i => ⟨_, lt (l.1 i)⟩, fun i => ⟨_, lt (l.2 i)⟩), (h₁ _).trans
    (congruent_mod_lattice_matrix_quadratic_forms_2.symm ⟨(fun i => l.1 i / 2, fun i => l.2 i / 2), ?_⟩)⟩
  have key (x : ℤ) : ((4 : ℕ) : ℝ)⁻¹ * x - ((4 : ℕ) : ℝ)⁻¹ * (((x % 2).toNat : ℤ) : ℝ) = ((2 : ℕ) : ℝ)⁻¹ * (x / 2 : ℤ) := by
    have := congrArg (Int.cast : ℤ → ℝ) (show x = (x % 2).toNat + 2 * (x / 2) by omega)
    push_cast at this ⊢
    linarith
  exact Prod.ext (funext fun i => key _) (funext fun i => key _)

theorem vanishing_on_cyclotomic_points (hM : M ≠ 0) {G : MvPolynomial (derivation_rank_kernel_structure g M) ℂ}
    (h : ∀ q ∈ special_point_set g M, eval q G = 0) : aeval (multivariate_power_series_matrix_quadratic_forms M (ex (2 / M ^ 2))) G = 0 := by
  have one : symmetric_positive_definite_imaginary (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := ⟨isSymm_one.smul _, by
    convert PosDef.one (n := Fin g) (R := ℝ) using 1
    ext i j
    by_cases e : i = j <;> simp [one_apply, e]⟩
  obtain ⟨ξ, hξ⟩ := sym2_to_matrix_surjective hM one.1
  refine mv_power_series_has_sum_on_set.maps_to_zero (H := {ξ | symmetric_positive_definite_imaginary (periodic_on M ξ)}) (fun η hη => ?_) positive_def_set_is_open
    ⟨ξ, show symmetric_positive_definite_imaginary (periodic_on M ξ) from hξ.symm ▸ one⟩ fun η hη t => positive_def_preserved_under_imag_shift hη (by simp)
  convert mv_power_series_has_sum_on_set.aeval (auxiliary_height_bound_matrix_quadratic_forms_2 hM) G η hη using 1
  exact (h _ ⟨_, hη, 1, one_ne_zero, (one_smul _ _).symm⟩).symm

private theorem gauss_sum_formula (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) :
    bilinear_form_evaluation_matrix_quadratic_forms b = ex (1 / M ^ 2) ^ ∑ i, (b.1 i : ℕ) * (b.2 i : ℕ) := by
  rw [bilinear_form_evaluation_matrix_quadratic_forms, ex, ex, ← Complex.exp_nat_mul, mul_left_comm, dotProduct, Nat.cast_sum, Finset.sum_mul]
  refine congrArg (fun s => Complex.exp (_ * s)) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [cast_to_complex, scaled_y0]
  push_cast
  ring

private theorem exp_inv_M2_is_primitive_root (hM : M ≠ 0) : IsPrimitiveRoot (ex (1 / M ^ 2)) (2 * M ^ 2) := by
  convert Complex.isPrimitiveRoot_exp (2 * M ^ 2) (by positivity) using 1
  rw [ex]
  push_cast
  ring_nf

private theorem cyclotomic_vanishing_dot_product (hL : def_factorial_power_bound g ≤ M) (h₄ : 4 ∣ M) {D : ℕ} (c : (Fin D → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) → ℂ) :
    (∀ q ∈ special_point_set g M, eval q (∑ μ, C (c μ) * ∏ j, X (μ j)) = 0) ↔
      ∀ d, c ⬝ᵥ pi_sum_definition (t := aux_func_three_pow g M ^ 3 * D) (ex (1 / M ^ 2)) d = 0 := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  have sq : ex (1 / M ^ 2) ^ 2 = ex (2 / M ^ 2) := by rw [sq, ← approximation_hypotheses_valuation_definitions.ex_additive_law, ← add_div, one_add_one_eq_two]
  have coeff : ∀ (d) (n : Sym2 (Fin g) →₀ ℕ), (∀ i j, n s(i, j) = d i j) →
      c ⬝ᵥ pi_sum_definition (t := aux_func_three_pow g M ^ 3 * D) (ex (1 / M ^ 2)) d = MvPowerSeries.coeff n
        (aeval (multivariate_power_series_matrix_quadratic_forms M (ex (2 / M ^ 2))) (∑ μ, C (c μ) * ∏ j, X (μ j) : MvPolynomial _ ℂ)) := fun d n h => by
    simp only [dotProduct, map_sum, map_mul, map_prod, aeval_C, aeval_X, MvPowerSeries.algebraMap_apply,
      MvPowerSeries.coeff_C_mul, multivariate_power_series_coeff_identity _ hM (exp_inv_M2_is_primitive_root hM).pow_eq_one h, sq,
      Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨fun h d => ?_, fun h => (vanishing_coefficient_criterion_matrix_quadratic_forms_3 g M hL h₄ D _ ?_).2 fun n hn => ?_⟩
  · by_cases hd : ∀ i j, d i j = d j i
    · rw [coeff d (Finsupp.equivFunOnFinite.symm (Sym2.lift ⟨fun i j => d i j, fun i j => congrArg _ (hd i j)⟩))
        fun _ _ => rfl, vanishing_on_cyclotomic_points hM h, map_zero]
    · obtain ⟨i, j, hd⟩ := by simpa only [not_forall] using hd
      simp only [dotProduct, vanishes_when_d_asymmetric _ hd, mul_zero, sum_const_zero]
  · exact IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
  · rw [← coeff (fun i j => ⟨n s(i, j), Nat.lt_succ_of_le ((Finsupp.le_degree _ _).trans hn)⟩) n fun _ _ => rfl, h]

theorem cyclotomic_periodicity_equiv (hL : def_factorial_power_bound g ≤ M) (h₄ : 4 ∣ M) {e : R →+* ℂ} (he : Function.Injective e)
    (hζ : e ζ = ex (1 / M ^ 2)) : main_hypothesis ζ y ↔ ∃ Ω, symmetric_positive_definite_imaginary Ω ∧ ∃ κ : ℂ, κ ≠ 0 ∧ evaluate_quadratic_form M Ω = κ • (e ∘ y) := by
  classical
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  have prim := exp_inv_M2_is_primitive_root hM
  have ne (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : bilinear_form_evaluation_matrix_quadratic_forms b ≠ 0 := approximation_hypotheses_valuation_definitions.exp_complex_nonzero _
  have cone : (∃ Ω, symmetric_positive_definite_imaginary Ω ∧ ∃ κ : ℂ, κ ≠ 0 ∧ evaluate_quadratic_form M Ω = κ • (e ∘ y)) ↔
      (fun b => bilinear_form_evaluation_matrix_quadratic_forms b * e (y b)) ∈ special_point_set g M := by
    refine exists_congr fun Ω => and_congr_right fun h => ⟨fun ⟨κ, infinite_place_coefficient_data, k⟩ => ⟨κ⁻¹, inv_ne_zero infinite_place_coefficient_data, funext fun b => ?_⟩,
      fun ⟨κ, infinite_place_coefficient_data, k⟩ => ⟨κ⁻¹, inv_ne_zero infinite_place_coefficient_data, funext fun b => mul_left_cancel₀ (ne b) ?_⟩⟩
    · rw [Pi.smul_apply, twisted_eval_symmetric_case h.1, show relation_data_fast_growing_bounds_algebraic Ω (scaled_y0 b) = κ * e (y b) from congrFun k b,
        smul_eq_mul, mul_left_comm, inv_mul_cancel_left₀ infinite_place_coefficient_data]
    · rw [evaluate_quadratic_form, ← twisted_eval_symmetric_case h.1, Pi.smul_apply, smul_eq_mul, mul_left_comm, Function.comp,
        congrFun k b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ infinite_place_coefficient_data]
  rw [cone, vanishing_characterization_matrix_quadratic_forms_3 g M hL h₄, ← injective_ring_hom_preserves_primitive_root he, hζ, main_hypothesis, character_extension_criterion hM h₄, rank_increases_iff_in_span,
    span_membership_via_orthogonal_complement, and_iff_right ⟨prim.pow_eq_one, fun j hj =>
      prim.pow_ne_one_of_pos_of_lt (mem_Ioo.1 hj).1.ne' (mem_Ioo.1 hj).2⟩]
  refine and_congr (by simp [ne]) ⟨fun h G hG rel => ?_, fun h c hc => ?_⟩
  · obtain ⟨c, rfl⟩ := homogeneous_vanishing_height.homogeneous_coefficient_decomposition _ G hG
    simpa [dotProduct, gauss_sum_formula] using h c ((cyclotomic_vanishing_dot_product hL h₄ c).1 rel)
  · simpa [dotProduct, gauss_sum_formula] using h _ (IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _)
      ((cyclotomic_vanishing_dot_product hL h₄ c).2 hc)

end matrix_quadratic_forms_2.solution_search_encoding
