import Proofs.horner_minpoly_quotient
import Proofs.bounded_lattice_shift
import Proofs.approximation_basis_identity

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer

open NumberField Module Polynomial
open multivariate_polynomial_homogeneous.weil_height_bounds_2 (log_house_mul_le valuation_add_ultrametric valuation_neg_symmetric_weil_height_bounds height_one_eq_zero_weil_height_bounds log_house_pow_le height_int_coe)
open number_field_height_witt (cubic_degree_bound_number_field_height_witt number_field_power_basis_structure)

variable {F : Type} [Field F] [NumberField F]

def polynomial_eval_map {d : ℕ} {μ : Type} (θ : 𝓞 F) : (μ × Fin d → ℤ) →+ (μ → 𝓞 F) where
  toFun m i := ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ)
  map_zero' := by funext i; simp
  map_add' m m' := by funext i; simp [add_smul, Finset.sum_add_distrib]

def affine_subgroup {μ : Type} (y : μ → 𝓞 F) (w : ℕ) : AddSubgroup (μ → 𝓞 F) :=
  (AddMonoidHom.mk' (fun p : 𝓞 F × (μ → 𝓞 F) => fun i => p.1 * y i + (w : 𝓞 F) * p.2 i)
    (fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)).range

omit [NumberField F] in
theorem polynomial_eval_map_apply {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) :
    polynomial_eval_map θ m i = ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ) := rfl

omit [NumberField F] in
theorem module_membership_characterization {μ : Type} (y : μ → 𝓞 F) (w : ℕ) (z : μ → 𝓞 F) :
    z ∈ affine_subgroup y w ↔
      ∃ t : 𝓞 F, ∃ v : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * v i = z i := by
  simp [affine_subgroup, funext_iff]

theorem height_bound_coefficient_height_function_properties {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) {E : ℝ}
    (hE : 0 ≤ E) (hm : ∀ a, |(m (i, a) : ℝ)| ≤ Real.exp E) :
    bounded_height_framework.height_bound_monomial_system.log_house (polynomial_eval_map θ m i) ≤ E + d * bounded_height_framework.height_bound_monomial_system.log_house θ + d := by
  have h := max_abs_log_sum_le Finset.univ (fun a : Fin d => m (i, a) • θ ^ (a : ℕ))
    (add_nonneg hE (mul_nonneg d.cast_nonneg (log_house_nonneg θ))) fun a _ => by
      have := mul_le_mul_of_nonneg_right (Nat.cast_le.2 a.isLt.le) (log_house_nonneg θ)
      linarith [max_abs_log_smul_le_add (m (i, a)) (θ ^ (a : ℕ)), abs_log_le_exp_bound hE (hm a),
        log_house_pow_le θ a]
  rwa [Finset.card_univ, Fintype.card_fin] at h

private theorem height_bound_polynomial_eval_height_function_properties {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : number_field_power_basis_structure F d θ f Δ co) (a : ℕ) :
    bounded_height_framework.height_bound_monomial_system.log_house (minpoly_div_partial_sum f θ a) ≤
      (d + 1) * cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + d := by
  have hθ : bounded_height_framework.height_bound_monomial_system.log_house θ ≤ cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := hT.log_house_bound_house_infinite_place_bounds
  have hK : 0 ≤ (d + 1) * (cubic_degree_bound_number_field_height_witt d : ℝ) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F :=
    mul_nonneg (by positivity) (by linarith [unit_lower_bound (F := F)])
  have h := max_abs_log_sum_le (Finset.range (f.natDegree - a)) (fun i => f.coeff (a + 1 + i) • θ ^ i)
    (B := (d + 1) * cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) hK fun i hi => by
      rw [Finset.mem_range, hT.natDegree_eq] at hi
      have := mul_le_mul (Nat.cast_le.2 (by omega : i ≤ d)) hθ (log_house_nonneg θ) d.cast_nonneg
      have : bounded_height_framework.negation_vector (f.coeff (a + 1 + i)) ≤ cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F :=
        hT.coeff_height_bound (a + 1 + i)
      linarith [max_abs_log_smul_le_add (f.coeff (a + 1 + i)) (θ ^ i), log_house_pow_le θ i]
  have : ((f.natDegree - a : ℕ) : ℝ) ≤ d := by rw [hT.natDegree_eq]; exact_mod_cast d.sub_le a
  rw [Finset.card_range] at h
  exact h.trans (by linarith)

theorem weight_filter_nondegeneracy {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : number_field_power_basis_structure F d θ f Δ co) {μ : Type} [Fintype μ]
    (y : μ → 𝓞 F) (w B : ℕ) {L Y : ℝ} (hB : 1 ≤ B) (hY : ∀ i, bounded_height_framework.height_bound_monomial_system.log_house (y i) ≤ Y)
    (hsize : (Fintype.card (μ × Fin d) : ℝ) * B *
        Real.exp (Y + (d + 1) * cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) < w)
    (h_j_bound_2 : Real.log B + (d + 1) * cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + 2 * d ≤ L)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, bounded_height_framework.height_bound_monomial_system.log_house (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) :
    bounded_independence_condition ((affine_subgroup y w).comap (polynomial_eval_map (d := d) θ)) w B := by
  classical
  intro l hl log_height_division_bound
  have hD := unit_lower_bound (F := F)
  have hθ : bounded_height_framework.height_bound_monomial_system.log_house θ ≤ cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := hT.log_house_bound_house_infinite_place_bounds
  have h_b_le_c_n : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hK : 0 ≤ (d + 1) * (cubic_degree_bound_number_field_height_witt d : ℝ) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F :=
    mul_nonneg (by positivity) (by linarith)
  have co_intertwining : ∀ (j : Fin d) (p : μ × Fin d),
      |(co (θ ^ (j : ℕ) * y p.1) p.2 : ℝ)| ≤
        Real.exp (Y + (d + 1) * cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) := by
    intro j p
    refine (abs_le_exp_log _).trans (Real.exp_le_exp.2 ?_)
    have : bounded_height_framework.negation_vector (co (θ ^ (j : ℕ) * y p.1) p.2) ≤ bounded_height_framework.height_bound_monomial_system.log_house (θ ^ (j : ℕ) * y p.1) +
        cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F :=
      hT.algebraic_integer_coefficient_log_bound _ _
    have := mul_le_mul (Nat.cast_le.2 j.isLt.le) hθ (log_house_nonneg θ) d.cast_nonneg
    linarith [log_house_mul_le (θ ^ (j : ℕ)) (y p.1), log_house_pow_le θ j, hY p.1]
  have h_homogeneous_in_set : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0 := by
    intro j
    refine Int.eq_zero_of_abs_lt_dvd (log_height_division_bound _ ?_) ?_
    · rw [AddSubgroup.mem_comap, module_membership_characterization]
      refine ⟨Δ * θ ^ (j : ℕ), 0, fun i => ?_⟩
      rw [polynomial_eval_map_apply, Pi.zero_apply, mul_zero, add_zero, mul_assoc, hT.product_expansion_via_structure_constants]
    · have : |∑ p : μ × Fin d, (l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2| < w := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_ hsize)
        calc ∑ p, |(l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2|
            ≤ ∑ _p : μ × Fin d, (B : ℝ) *
                Real.exp (Y + (d + 1) * cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) := by
              gcongr with p
              rw [abs_mul]
              exact mul_le_mul (by exact_mod_cast hl p) (co_intertwining j p) (abs_nonneg _) (by positivity)
          _ = _ := by simp [mul_assoc]
      exact_mod_cast this
  obtain ⟨hsum, kernel_nonzero⟩ := linear_combination_horner_vanishing hT y l h_homogeneous_in_set
  by_contra h_last_bound
  refine kernel_nonzero h_last_bound (hrel _ (fun i => ?_) hsum)
  have h := max_abs_log_sum_le Finset.univ (fun a : Fin d => l (i, a) • minpoly_div_partial_sum f θ a)
    (B := Real.log B + ((d + 1) * cubic_degree_bound_number_field_height_witt d * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + d))
    (by linarith [Real.log_nonneg h_b_le_c_n, (d.cast_nonneg : (0 : ℝ) ≤ d)]) fun a _ => by
      linarith [max_abs_log_smul_le_add (l (i, a)) (minpoly_div_partial_sum f θ a), height_bound_polynomial_eval_height_function_properties hT a,
        log_two_le_log_bound h_b_le_c_n (by exact_mod_cast hl (i, a))]
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith

theorem det_nonvanishing_reindexing {d : ℕ} {θ : 𝓞 F}
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ))) (hd : finrank ℚ F = d)
    {μ : Type} [Fintype μ] [DecidableEq μ] (v : μ × Fin d → μ × Fin d → ℤ)
    (boolean_component_weight : (Matrix.of v).det ≠ 0) :
    ∃ e : μ → μ × Fin d, (Matrix.of fun k i => polynomial_eval_map θ (v (e k)) i).det ≠ 0 := by
  classical
  let φ : (μ × Fin d → ℚ) →ₗ[ℚ] (μ → F) := LinearMap.pi fun i =>
    ∑ a : Fin d, (LinearMap.proj (i, a) : (μ × Fin d → ℚ) →ₗ[ℚ] ℚ).smulRight ((θ : F) ^ (a : ℕ))
  have hφ : ∀ m i, φ m i = ∑ a : Fin d, m (i, a) • (θ : F) ^ (a : ℕ) := fun m i => by simp [φ]
  have hinj : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot'.2 fun m hm => funext fun p => by
    have h := congrFun hm p.1
    rw [hφ, Pi.zero_apply] at h
    exact Fintype.linearIndependent_iff.1 hind (fun a => m (p.1, a)) h p.2
  let r : μ × Fin d → (μ → F) := fun b => φ fun p => (v b p : ℚ)
  have hr : LinearIndependent ℚ r := by
    refine LinearIndependent.map' ?_ φ hinj
    have h : ((Int.castRingHom ℚ).mapMatrix (Matrix.of v)).det ≠ 0 := by
      rw [← RingHom.map_det, eq_intCast]
      exact Int.cast_ne_zero.2 boolean_component_weight
    exact Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h.isUnit)
  have hcard : Fintype.card (μ × Fin d) = finrank ℚ (μ → F) := by
    simp [Module.finrank_pi_fintype, hd, Fintype.card_prod, mul_comm]
  have h_deformation : ∀ z : μ → F, z ∈ Submodule.span F (Set.range r) := fun z =>
    Submodule.span_le_restrictScalars ℚ F _
      (by rw [hr.span_eq_top_of_card_eq_finrank' hcard]; trivial)
  obtain ⟨s, hs, h_b_prime, hli⟩ := exists_linearIndependent F (Set.range r)
  let bs : Basis s F (μ → F) :=
    Basis.mk hli (by rw [Subtype.range_coe, h_b_prime]; exact fun z _ => h_deformation z)
  let e₀ : s ≃ μ := bs.indexEquiv (Pi.basisFun F μ)
  choose e he using fun k : μ => hs (e₀.symm k).2
  have det_bound_divisibility := (Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 (hli.comp _ e₀.symm.injective))
  refine ⟨e, fun h0 => det_bound_divisibility.ne_zero ?_⟩
  have h_matrix_def : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of fun k i => polynomial_eval_map θ (v (e k)) i) =
      Matrix.of fun k => ((e₀.symm k : s) : μ → F) := by
    ext k i
    rw [Matrix.of_apply, ← he k]
    simp [polynomial_eval_map_apply, r, hφ, Rat.smul_def, zsmul_eq_mul]
  have h1 := congrArg (algebraMap (𝓞 F) F) h0
  rw [RingHom.map_det, h_matrix_def, map_zero] at h1
  exact h1

theorem uniform_height_bound_existence_height_function_properties (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
      0 ≤ L → (∀ i, bounded_height_framework.height_bound_monomial_system.log_house (y i) ≤ Y) → L + Y + C * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ Real.log w →
      (∀ c : μ → 𝓞 F, (∀ i, bounded_height_framework.height_bound_monomial_system.log_house (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
          bounded_height_framework.height_bound_monomial_system.log_house (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ∧
          bounded_height_framework.height_bound_monomial_system.log_house (t b) ≤ 2 * Real.log w ∧ bounded_height_framework.height_bound_monomial_system.log_house (v b i) ≤ 2 * Real.log w := by
  classical
  obtain ⟨analytic_stratification_jets, cramer_rule_det_2⟩ := uniform_approximation_bound_height_function_properties d
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (cubic_degree_bound_number_field_height_witt d : ℝ)
  set C₁ : ℝ := (d + 1) * K + 2 * d + M + 2 with hC₁
  set C₂ : ℝ := max analytic_stratification_jets 0
  refine ⟨C₁ + d * K + 3 * M + 2 * d + C₂ + 3, fun F _ _ hd y w L Y hL hY hw hrel => ?_⟩
  set C : ℝ := C₁ + d * K + 3 * M + 2 * d + C₂ + 3 with hC
  set D : ℝ := bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F
  have hD1 : 1 ≤ D := unit_lower_bound
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have omega1_relation : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hCD : C * D = C₁ * D + d * K * D + 3 * M * D + 2 * d * D + C₂ * D + 3 * D := by
    rw [hC]; ring
  have h_lift_reduction : (d + 1) * K * D + (2 * d + M + 2) ≤ C₁ * D := by
    rw [hC₁]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * d + M + 2) (sub_nonneg.2 hD1)]
  have h_cd_nonneg : 0 ≤ C₁ * D := le_trans (by positivity) h_lift_reduction
  have h_det_eq_d : (M : ℝ) ≤ M * D := le_mul_of_one_le_right omega1_relation hD1
  have h_finrank_pos : (d : ℝ) ≤ d * D := le_mul_of_one_le_right moller_character_formula hD1
  have d_k_d_nonneg : 0 ≤ d * K * D := by positivity
  have h_main_bound_3 : analytic_stratification_jets * D ≤ C₂ * D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have h_intro_8 : 0 ≤ C₂ * D := mul_nonneg (le_max_right _ _) (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i₀⟩⟩
  · exact ⟨0, 0, by simp, isEmptyElim⟩
  have log_height_nonneg_2 : 0 ≤ Y := (log_house_nonneg (y i₀)).trans (hY i₀)
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.2 fun h => by simp [h] at hw; linarith
  have h_partial_choice : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have nonvanishing_log_representation : 0 ≤ Real.log w := Real.log_nonneg h_partial_choice
  set B : ℕ := ⌊Real.exp (L - C₁ * D)⌋₊
  obtain hB0 | hB1 := Nat.eq_zero_or_pos B
  ·
    have h_local_bound : L < C₁ * D := by
      have := Nat.floor_eq_zero.1 hB0
      rw [← Real.exp_zero, Real.exp_lt_exp] at this
      linarith
    have h_log_height_2 : bounded_height_framework.height_bound_monomial_system.log_house (w : 𝓞 F) = Real.log w := by
      have := height_int_coe (F := F) w
      rwa [Int.cast_natCast, log_abs_nat_eq_log hw1] at this
    refine ⟨0, fun b i => (1 : Matrix μ μ (𝓞 F)) b i, ?_, fun b i => ?_⟩
    · have : (Matrix.of fun b i => (0 : μ → 𝓞 F) b * y i + w * (1 : Matrix μ μ (𝓞 F)) b i) =
          (w : 𝓞 F) • (1 : Matrix μ μ (𝓞 F)) := by
        ext b i
        simp
      rw [this, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (by exact_mod_cast (by omega : w ≠ 0))
    · obtain rfl | h := eq_or_ne b i
      · simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply_eq, mul_one, h_log_height_2, log_house_zero,
          height_one_eq_zero_weil_height_bounds]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      · simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply_ne h, mul_zero, log_house_zero]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
  have h_b_le_c_n : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have b_le_g_sub_u : (B : ℝ) ≤ Real.exp (L - C₁ * D) := Nat.floor_le (Real.exp_pos _).le
  have h_exp_bound : Real.exp (L - C₁ * D) < B + 1 := Nat.lt_floor_add_one _
  obtain ⟨θ, f, Δ, co, hT⟩ := existence_of_integral_basis_data F d hd
  have hθ : bounded_height_framework.height_bound_monomial_system.log_house θ ≤ K * D := hT.log_house_bound_house_infinite_place_bounds
  have hsize : (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) < w := calc
    _ ≤ Real.exp M * Real.exp (L - C₁ * D) * Real.exp (Y + (d + 1) * K * D) := by
        gcongr
        linarith [Real.add_one_le_exp (M : ℝ)]
    _ = Real.exp (M + (L - C₁ * D) + (Y + (d + 1) * K * D)) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ < Real.exp (Real.log w) := Real.exp_lt_exp.2 (by linarith)
    _ = w := Real.exp_log (by linarith)
  have h_j_bound_2 : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by
    linarith [(Real.log_le_iff_le_exp (by linarith)).2 b_le_g_sub_u]
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (affine_subgroup y w).comap (polynomial_eval_map (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, module_membership_characterization, map_zsmul]
    exact ⟨0, polynomial_eval_map θ m, fun i => by simp⟩
  obtain ⟨v, h_det_bound_3, det_bound_divisibility, h_bounded_dep⟩ := approximation_implies_basis_trivial_identity
    lattice_approximation_property_proof (μ × Fin d) _ w B (by omega) hB1 hU
    (weight_filter_nondegeneracy hT y w B hB1 hY hsize h_j_bound_2 hrel)
  rw [← hM] at h_bounded_dep
  obtain ⟨e, he⟩ := det_nonvanishing_reindexing (power_basis_discriminant.int_to_rat_linear_independence d θ
      hT.linearIndependent) hd v det_bound_divisibility
  choose P U hP using fun k => (module_membership_characterization y w _).1 (AddSubgroup.mem_comap.1 (h_det_bound_3 (e k)))
  choose T h_res_snd residual_property using fun k => cramer_rule_det_2 F hd (P k) w (by exact_mod_cast (by omega : w ≠ 0))
  choose Q hQ using h_res_snd
  have hentry : ∀ k i, T k * y i + w * (U k i + Q k * y i) = polynomial_eval_map θ (v (e k)) i := by
    intro k i
    rw [← hP k i]
    linear_combination (-(y i)) * (by simpa using hQ k : P k - T k = w * Q k)
  have hsq : √((M : ℝ) / B) ≤ Real.exp (M + (C₁ * D - L) / 2) := by
    rw [show (M : ℝ) + (C₁ * D - L) / 2 = (2 * M + (C₁ * D - L)) / 2 by ring, Real.exp_half]
    gcongr
    rw [div_le_iff₀ (by linarith), Real.exp_add]
    have hu := Real.exp_pos (C₁ * D - L)
    have huv : Real.exp (C₁ * D - L) * Real.exp (L - C₁ * D) = 1 := by rw [← Real.exp_add]; simp
    have h2 : 1 ≤ 2 * (Real.exp (C₁ * D - L) * B) := by
      linarith [mul_lt_mul_of_pos_left h_exp_bound hu, mul_le_mul_of_nonneg_left h_b_le_c_n hu.le]
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * (M : ℝ)))
      (by positivity : 0 ≤ Real.exp (C₁ * D - L) * B), mul_le_mul_of_nonneg_left h2 omega1_relation]
  have h_log_house_bound_15 : ∀ k i,
      bounded_height_framework.height_bound_monomial_system.log_house (polynomial_eval_map θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have h_theta_transformations : ∀ p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C₁ * D - L) / 2) := by
      intro p
      refine (h_bounded_dep (e k) p).trans ?_
      rw [show Real.log w + 2 * M + (C₁ * D - L) / 2 = Real.log w + M + (M + (C₁ * D - L) / 2)
        by ring, Real.exp_add, Real.exp_add, Real.exp_log (by linarith), mul_assoc]
      gcongr
      exact Real.add_one_le_exp _
    have := height_bound_coefficient_height_function_properties θ (v (e k)) i (by linarith) fun a => h_theta_transformations (i, a)
    have := mul_le_mul_of_nonneg_left hθ moller_character_formula
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, by simpa only [hentry] using he, fun k i => ?_⟩
  have analytic_approx : bounded_height_framework.height_bound_monomial_system.log_house (T k) ≤ Real.log w + analytic_stratification_jets * D := by simpa only [log_abs_nat_eq_log hw1] using residual_property k
  have h_t_eq_s : bounded_height_framework.height_bound_monomial_system.log_house (T k * y i) ≤ Real.log w + analytic_stratification_jets * D + Y := by
    linarith [log_house_mul_le (T k) (y i), hY i]
  refine ⟨by rw [hentry]; linarith [h_log_house_bound_15 k i], by linarith, ?_⟩
  have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = polynomial_eval_map θ (v (e k)) i + -(T k * y i) := by
    rw [← hentry]; ring
  have h1 := max_abs_log_mul_nat_le hw1 (U k i + Q k * y i)
  have h2 := valuation_add_ultrametric (polynomial_eval_map θ (v (e k)) i) (-(T k * y i))
  rw [valuation_neg_symmetric_weil_height_bounds, ← hsub] at h2
  have h3 : max (bounded_height_framework.height_bound_monomial_system.log_house (polynomial_eval_map θ (v (e k)) i)) (bounded_height_framework.height_bound_monomial_system.log_house (T k * y i)) ≤
      2 * Real.log w - 1 :=
    max_le (by linarith [h_log_house_bound_15 k i]) (by linarith)
  linarith

end multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer
