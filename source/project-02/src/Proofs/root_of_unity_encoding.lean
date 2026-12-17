import Proofs.matrix_rank_span
import Proofs.box_expansion_sym2_sum
import Proofs.log_height_product_bound

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms.solution_search_encoding

open Finset Matrix bounded_height_framework.gaussian_theta_transformations MvPolynomial multivariable_power_series_bounds

variable {R S : Type} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S] {g M : ℕ} {ζ : R}
  {y : pair_of_fin_functions (Fin g) M → R}

theorem ring_hom_preserves_relation_solution_search_encoding {φ : R →+* S} (h : Function.Injective φ) :
    composite_hypothesis_on_root_and_rank (φ ζ) (φ ∘ y) ↔ composite_hypothesis_on_root_and_rank ζ y := by
  have h₁ : ∀ j, φ ζ ^ j = 1 ↔ ζ ^ j = 1 := fun j => by rw [← map_pow, map_eq_one_iff φ h]
  refine and_congr (by simp only [ne_eq, h₁]) (and_congr (by
    simp only [Function.comp, map_ne_zero_iff φ h]) ?_)
  rw [← rank_injective_map_preserved h (matrix_entry_family ζ), ← rank_injective_map_preserved h fun o : Option _ => o.elim _ (matrix_entry_family ζ)]
  refine Eq.congr (congrArg _ (funext fun o => funext fun μ => ?_)) (by simp only [ring_hom_commutes_with_construction_solution_search_encoding])
  cases o <;> simp [ring_hom_commutes_with_construction_solution_search_encoding]

theorem composite_hypothesis_on_root_and_rank.primitive_root_order_bound_solution_search_encoding (h : composite_hypothesis_on_root_and_rank ζ y) (hM : M ≠ 0) : IsPrimitiveRoot ζ (2 * M ^ 2) := by
  exact .mk_of_lt ζ (by positivity) h.1.1 fun j h₀ hj => h.1.2 j (mem_Ioo.2 ⟨h₀, hj⟩)

private theorem quadratic_form_modular_equivalence (hM : M ≠ 0) (h₄ : 4 ∣ M) (b : pair_of_fin_functions (Fin g) M)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    sub_module_monotone_structure (M / 2) (pair_nat_to_int_cast b) ((M / 4) • l) ↔
      congruent_mod_lattice_matrix_quadratic_forms_3 2 (scale_lattice_point b) (local_contribution_at_prime 4 l) := by
  obtain ⟨m, rfl⟩ := h₄
  have m₀ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  have key (u : ℕ) (v k : ℤ) : (u : ℝ) / (4 * m : ℕ) - ((4 : ℕ) : ℝ)⁻¹ * v = ((2 : ℕ) : ℝ)⁻¹ * k ↔
      (u : ℤ) - m * v = (2 * m : ℕ) * k := by
    rw [← Int.cast_inj (α := ℝ)]
    push_cast
    field_simp
    constructor <;> intro h <;> linarith
  rw [show 4 * m / 2 = 2 * m by omega, show 4 * m / 4 = m by omega]
  simp only [sub_module_monotone_structure, congruent_mod_lattice_matrix_quadratic_forms_3, local_contribution_at_prime, scale_lattice_point, cast_integer_to_real_pair, pair_nat_to_int_cast,
    Prod.ext_iff, funext_iff, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, key,
      forall_and]
  refine ⟨fun ⟨h, h'⟩ => ?_, fun ⟨k, h, h'⟩ => ⟨fun i => ⟨_, h i⟩, fun i => ⟨_, h' i⟩⟩⟩
  choose k hk using h
  choose k' hk' using h'
  exact ⟨(k, k'), hk, hk'⟩

theorem quadratic_form_characterization (hM : M ≠ 0) (h₄ : 4 ∣ M) (p : pair_of_fin_functions (Fin g) M → Prop) :
    (∀ a : pair_of_fin_functions (Fin g) 4, ∃ b, sub_module_monotone_structure (M / 2) (pair_nat_to_int_cast b) ((M / 4) • pair_nat_to_int_cast a) ∧
      p b) ↔ ∃ χ, covering_condition_matrix_quadratic_forms_3 χ ∧ ∀ c, p (χ c) := by
  simp only [quadratic_form_modular_equivalence hM h₄]
  refine ⟨fun h => ?_, fun ⟨χ, hχ, hp⟩ a => (hχ _ (congruence_zero_iff_lattice.2 ⟨_, rfl⟩)).elim fun c hc =>
    ⟨_, hc, hp c⟩⟩
  choose χ h₁ h₂ using fun c : pair_of_fin_functions (Fin g) 2 => h (fun i => (c.1 i).castLE (by
    norm_num), fun i => (c.2 i).castLE (by norm_num))
  refine ⟨χ, fun q hq => ?_, h₂⟩
  obtain ⟨l, rfl⟩ := congruence_zero_iff_lattice.1 hq
  have lt (x : ℤ) : (x % 2).toNat < 2 := by omega
  refine ⟨(fun i => ⟨_, lt (l.1 i)⟩, fun i => ⟨_, lt (l.2 i)⟩), (h₁ _).trans
    (congruent_mod_lattice_matrix_quadratic_forms_3.symm ⟨(fun i => l.1 i / 2, fun i => l.2 i / 2), ?_⟩)⟩
  have key (x : ℤ) :
    ((4 : ℕ) : ℝ)⁻¹ * x - ((4 : ℕ) : ℝ)⁻¹ * (((x % 2).toNat : ℤ) : ℝ) = ((2 : ℕ) : ℝ)⁻¹ *
    (x / 2 : ℤ) := by
    have := congrArg (Int.cast : ℤ → ℝ) (show x = (x % 2).toNat + 2 * (x / 2) by omega)
    push_cast at this ⊢
    linarith
  exact Prod.ext (funext fun i => key _) (funext fun i => key _)

theorem multivariate_polynomial_vanishing_solution_search_encoding (hM : M ≠ 0) {G : MvPolynomial (derivation_rank_kernel_structure g M) ℂ}
    (h : ∀ q ∈ special_point_set g M, eval q G = 0) : aeval (mv_power_series_from_congruence M (complex_exponential_factor (2 / M ^ 2))) G = 0 := by
  have one : valid_kahler_potential (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := ⟨isSymm_one.smul _, by
    convert PosDef.one (n := Fin g) (R := ℝ) using 1
    ext i j
    by_cases e : i = j <;> simp [one_apply, e]⟩
  obtain ⟨ξ, hξ⟩ := surjectivity_of_matrix_map hM one.1
  refine mv_power_series_has_sum_on_set.maps_to_zero (H := {ξ | valid_kahler_potential (scaled_symmetric_matrix M ξ)}) (fun η hη =>
    ?_) is_open_positive_definite_set
    ⟨ξ, show valid_kahler_potential (scaled_symmetric_matrix M ξ) from hξ.symm ▸ one⟩ fun η hη t => positivity_preserved_under_imaginary_shift hη (by
      simp)
  convert mv_power_series_has_sum_on_set.aeval (theta_function_transformation_law_matrix_quadratic_forms_4 hM) G η hη using 1
  exact (h _ ⟨_, hη, 1, one_ne_zero, (one_smul _ _).symm⟩).symm

private theorem quadratic_form_norm_identity (b : pair_of_fin_functions (Fin g) M) :
    phase_root_of_unity b = complex_exponential_factor (1 / M ^ 2) ^ ∑ i, (b.1 i : ℕ) * (b.2 i : ℕ) := by
  rw [phase_root_of_unity, complex_exponential_factor, complex_exponential_factor, ← Complex.exp_nat_mul, mul_left_comm, dotProduct, Nat.cast_sum,
    Finset.sum_mul]
  refine congrArg (fun s => Complex.exp (_ * s)) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [embed_real_to_complex_gaussian_sum_identities, scale_lattice_point]
  push_cast
  ring

private theorem root_of_unity_order_solution_search_encoding (hM : M ≠ 0) :
    IsPrimitiveRoot (complex_exponential_factor (1 / M ^ 2)) (2 * M ^ 2) := by
  convert Complex.isPrimitiveRoot_exp (2 * M ^ 2) (by positivity) using 1
  rw [complex_exponential_factor]
  push_cast
  ring_nf

private theorem polynomial_vanishing_coefficient_equivalence (hL : def_factorial_power_bound g ≤ M) (h₄ : 4 ∣ M) {D : ℕ} (c : (Fin D →
    pair_of_fin_functions (Fin g) M) → ℂ) :
    (∀ q ∈ special_point_set g M, eval q (∑ μ, C (c μ) * ∏ j, X (μ j)) = 0) ↔
      ∀ d, c ⬝ᵥ matrix_entry_family (t := bound_expression_g_M g M ^ 3 * D) (complex_exponential_factor (1 / M ^ 2)) d = 0 := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  have sq : complex_exponential_factor (1 / M ^ 2) ^ 2 = complex_exponential_factor (2 / M ^ 2) := by
    rw [sq, ← is_additive_to_multiplicative, ← add_div, one_add_one_eq_two]
  have coeff : ∀ (d) (n : Sym2 (Fin g) →₀ ℕ), (∀ i j, n s(i, j) = d i j) →
      c ⬝ᵥ matrix_entry_family (t := bound_expression_g_M g M ^ 3 * D) (complex_exponential_factor (1 / M ^ 2)) d = MvPowerSeries.coeff
        n
        (aeval (mv_power_series_from_congruence M (complex_exponential_factor (2 / M ^ 2))) (∑ μ, C (c μ) * ∏ j,
          X (μ j) : MvPolynomial _ ℂ)) := fun d n h => by
    simp only [dotProduct, map_sum, map_mul, map_prod, aeval_C, aeval_X,
      MvPowerSeries.algebraMap_apply,
      MvPowerSeries.coeff_C_mul,
        coeff_product_expansion _ hM (root_of_unity_order_solution_search_encoding hM).pow_eq_one h, sq,
      Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨fun h d => ?_, fun h => (vanishing_coefficient_criterion_matrix_quadratic_forms_3 g M hL h₄ D _ ?_).2 fun n hn => ?_⟩
  · by_cases hd : ∀ i j, d i j = d j i
    · rw [coeff d (Finsupp.equivFunOnFinite.symm (Sym2.lift ⟨fun i j => d i j, fun i j =>
        congrArg _ (hd i j)⟩))
        fun _ _ => rfl, multivariate_polynomial_vanishing_solution_search_encoding hM h, map_zero]
    · obtain ⟨i, j, hd⟩ := by simpa only [not_forall] using hd
      simp only [dotProduct, vanishes_when_d_asymmetric _ hd, mul_zero, sum_const_zero]
  · exact IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
  · rw [← coeff (fun i j => ⟨n s(i, j), Nat.lt_succ_of_le ((Finsupp.le_degree _ _).trans hn)⟩) n
      fun _ _ => rfl, h]

theorem relation_characterization_via_embedding (hL : def_factorial_power_bound g ≤ M) (h₄ : 4 ∣ M) {e : R →+* ℂ} (he : Function.Injective e)
    (hζ : e ζ = complex_exponential_factor (1 / M ^ 2)) : composite_hypothesis_on_root_and_rank ζ y ↔ ∃ Ω, valid_kahler_potential Ω ∧ ∃ κ : ℂ, κ ≠ 0 ∧
      eval_quadratic_form_on_lattice M Ω = κ • (e ∘ y) := by
  classical
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  have prim := root_of_unity_order_solution_search_encoding hM
  have ne (b : pair_of_fin_functions (Fin g) M) : phase_root_of_unity b ≠ 0 := complex_exp_never_zero _
  have cone : (∃ Ω, valid_kahler_potential Ω ∧ ∃ κ : ℂ, κ ≠ 0 ∧ eval_quadratic_form_on_lattice M Ω = κ • (e ∘ y)) ↔
      (fun b => phase_root_of_unity b * e (y b)) ∈ special_point_set g M := by
    refine exists_congr fun Ω => and_congr_right fun h => ⟨fun ⟨κ, infinite_place_coefficient_data, k⟩ => ⟨κ⁻¹, inv_ne_zero infinite_place_coefficient_data,
      funext fun b => ?_⟩,
      fun ⟨κ, infinite_place_coefficient_data, k⟩ => ⟨κ⁻¹, inv_ne_zero infinite_place_coefficient_data, funext fun b => mul_left_cancel₀ (ne b) ?_⟩⟩
    · rw [Pi.smul_apply, auxiliary_function_symm h.1,
        show gauss_sum_shifted Ω (scale_lattice_point b) = κ * e (y b) from congrFun k b,
        smul_eq_mul, mul_left_comm, inv_mul_cancel_left₀ infinite_place_coefficient_data]
    · rw [eval_quadratic_form_on_lattice, ← auxiliary_function_symm h.1, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        Function.comp,
        congrFun k b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ infinite_place_coefficient_data]
  rw [cone, characterization_of_special_points_main g M hL h₄, ← ring_hom_preserves_relation_solution_search_encoding he, hζ, composite_hypothesis_on_root_and_rank, quadratic_form_characterization hM h₄,
    option_elim_span_characterization,
    span_orthogonal_complement, and_iff_right ⟨prim.pow_eq_one, fun j hj =>
      prim.pow_ne_one_of_pos_of_lt (mem_Ioo.1 hj).1.ne' (mem_Ioo.1 hj).2⟩]
  refine and_congr (by simp [ne]) ⟨fun h G hG rel => ?_, fun h c hc => ?_⟩
  · obtain ⟨c, rfl⟩ := derivative_eval_index_type.homogeneous_polynomial_coefficient_expansion _ G hG
    simpa [dotProduct, quadratic_form_norm_identity] using h c ((polynomial_vanishing_coefficient_equivalence hL h₄ c).1 rel)
  · simpa [dotProduct, quadratic_form_norm_identity] using h _ (IsHomogeneous.sum _ _ _ fun μ _ =>
      IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _)
      ((polynomial_vanishing_coefficient_equivalence hL h₄ c).2 hc)

end matrix_quadratic_forms.solution_search_encoding
