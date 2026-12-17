module
public import Proofs.minpoly_shifted_coefficients

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer.height_bounds_and_polynomial_evaluation
open NumberField Module Polynomial
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

variable {F : Type} [Field F] [NumberField F]

def polynomial_eval_map {d : ℕ} {μ : Type} (θ : 𝓞 F) : (μ × Fin d → ℤ) →+ (μ → 𝓞 F) where
  toFun m i := ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ)
  map_zero' := by funext i; simp
  map_add' m m' := by funext i; simp [add_smul, Finset.sum_add_distrib]

omit [NumberField F] in
theorem polynomial_eval_map_apply {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) :
    polynomial_eval_map θ m i = ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ) := rfl

def affine_subgroup {μ : Type} (y : μ → 𝓞 F) (w : ℕ) : AddSubgroup (μ → 𝓞 F) :=
  (AddMonoidHom.mk' (fun p : 𝓞 F × (μ → 𝓞 F) => fun i => p.1 * y i + (w : 𝓞 F) * p.2 i)
    (fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)).range

omit [NumberField F] in
theorem affine_subgroup_mem_iff {μ : Type} (y : μ → 𝓞 F) (w : ℕ) (z : μ → 𝓞 F) :
    z ∈ affine_subgroup y w ↔ ∃ t : 𝓞 F, ∃ v : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * v i = z i := by
  unfold affine_subgroup
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨⟨t, v⟩, h⟩
    exact ⟨t, v, fun i => congrFun h i⟩
  · rintro ⟨t, v, h⟩
    exact ⟨⟨t, v⟩, funext h⟩

theorem log_bound_of_exp_bound {n : ℤ} {E : ℝ} (hE : 0 ≤ E) (h : |(n : ℝ)| ≤ Real.exp E) : negation_vector n ≤ E := by
  have := log_bound_le_log_height_bounds_and_polynomial_evaluation (Real.one_le_exp hE) h
  rwa [Real.log_exp] at this

section Laws
variable (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2)
include f_is_additive

theorem height_mul_nat_ge {w : ℕ} (hw : 1 ≤ w) (x : 𝓞 F) : log_house x ≤ log_house ((w : 𝓞 F) * x) := by
  have h0 := height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive ((w : 𝓞 F) * x)
  rw [height_le_iff_all_places_exp f_is_additive x h0]
  intro σ
  have h1 := (height_le_iff_all_places_exp f_is_additive ((w : 𝓞 F) * x) h0).mp le_rfl σ
  have h2 : σ (((w : 𝓞 F) * x : 𝓞 F) : F) = w * σ (x : F) := by
    rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  have h3 : 0 ≤ σ (x : F) := by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _
  have h4 : σ (x : F) ≤ w * σ (x : F) := le_mul_of_one_le_left h3 (by exact_mod_cast hw)
  linarith

theorem height_polynomial_eval_bound_height_bounds_and_polynomial_evaluation {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) {E : ℝ} (hE : 0 ≤ E)
    (hm : ∀ a, |(m (i, a) : ℝ)| ≤ Real.exp E) : log_house (polynomial_eval_map θ m i) ≤ E + d * log_house θ + d := by
  rw [polynomial_eval_map_apply]
  have h_siegel_exists := height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive θ
  have log_height_bound_2 : ∀ a ∈ (Finset.univ : Finset (Fin d)), log_house (m (i, a) • θ ^ (a : ℕ)) ≤ E + d * log_house θ := by
    intro a _
    have h1 := height_zsmul_le_add f_is_additive (m (i, a)) (θ ^ (a : ℕ))
    have h2 := log_bound_of_exp_bound hE (hm a)
    have h3 := height_pow_le_mul_height_bounds_and_polynomial_evaluation f_is_additive θ a
    have h4 : (a : ℝ) * log_house θ ≤ d * log_house θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) h_siegel_exists
    linarith
  have hnn : 0 ≤ E + d * log_house θ := by
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) h_siegel_exists
    linarith
  have h := height_sum_bound_p_adic_valuation_height_identities_2 f_is_additive Finset.univ _ hnn log_height_bound_2
  rwa [Finset.card_univ, Fintype.card_fin] at h

theorem coefficient_height_bound_height_bounds_and_polynomial_evaluation {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : integral_basis_structure_bounded_height_framework F d θ f Δ co) (a : ℕ) : log_house (minpoly_div_partial_sum f θ a) ≤ (d + 1) * cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F + d := by
  unfold minpoly_div_partial_sum
  have hD : 1 ≤ discr_log_bound_height_bound_monomial_system F := unit_lower_bound f_is_additive
  have hθ : log_house θ ≤ cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F := hT.hθ
  have h_siegel_exists := height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive θ
  have log_height_bound_2 : ∀ i ∈ Finset.range (f.natDegree - a),
      log_house (f.coeff (a + 1 + i) • θ ^ i) ≤ (d + 1) * cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F := by
    intro i hi
    rw [Finset.mem_range, hT.nat_degree_eq] at hi
    have h1 := height_zsmul_le_add f_is_additive (f.coeff (a + 1 + i)) (θ ^ i)
    have h2 : negation_vector (f.coeff (a + 1 + i)) ≤ cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F := hT.coeff_negation_bound (a + 1 + i)
    have h3 := height_pow_le_mul_height_bounds_and_polynomial_evaluation f_is_additive θ i
    have h4 : (i : ℝ) * log_house θ ≤ d * (cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F) :=
      mul_le_mul (by exact_mod_cast (by omega : i ≤ d)) hθ h_siegel_exists (Nat.cast_nonneg _)
    linarith
  have hnn : 0 ≤ (d + 1) * (cubic_degree_bound_bounded_height_framework d : ℝ) * discr_log_bound_height_bound_monomial_system F :=
    mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
  have h := height_sum_bound_p_adic_valuation_height_identities_2 f_is_additive _ _ hnn log_height_bound_2
  rw [Finset.card_range] at h
  have : ((f.natDegree - a : ℕ) : ℝ) ≤ d := by rw [hT.nat_degree_eq]; exact_mod_cast Nat.sub_le d a
  linarith

theorem core_main_estimate {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : integral_basis_structure_bounded_height_framework F d θ f Δ co) {μ : Type} [Fintype μ] (y : μ → 𝓞 F) (w B : ℕ) {L Y : ℝ} (hB : 1 ≤ B)
    (hY : ∀ i, log_house (y i) ≤ Y)
    (hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F) < w)
    (h_j_bound_2 : Real.log B + (d + 1) * cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F + 2 * d ≤ L)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, log_house (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) :
    height_bound_implications.Core.bounded_independence_condition ((affine_subgroup y w).comap (polynomial_eval_map (d := d) θ)) w B := by
  classical
  intro l hl log_height_division_bound
  have hD : 1 ≤ discr_log_bound_height_bound_monomial_system F := unit_lower_bound f_is_additive
  have hθ : log_house θ ≤ cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F := hT.hθ
  have h_siegel_exists := height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive θ
  have h_b_le_c_n : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h_homogeneous_in_set : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0 := by
    intro j
    have hmem : (fun p : μ × Fin d => co (θ ^ (j : ℕ) * y p.1) p.2) ∈
        (affine_subgroup y w).comap (polynomial_eval_map (d := d) θ) := by
      rw [AddSubgroup.mem_comap, affine_subgroup_mem_iff]
      refine ⟨(Δ : 𝓞 F) * θ ^ (j : ℕ), 0, fun i => ?_⟩
      rw [polynomial_eval_map_apply, Pi.zero_apply, mul_zero, add_zero]
      show (Δ : 𝓞 F) * θ ^ (j : ℕ) * y i = ∑ a : Fin d, co (θ ^ (j : ℕ) * y i) a • θ ^ (a : ℕ)
      rw [← hT.coord]
      ring
    have h_forall_k_j := log_height_division_bound _ hmem
    apply Int.eq_zero_of_abs_lt_dvd h_forall_k_j
    have hm : ∀ p : μ × Fin d,
        |(co (θ ^ (j : ℕ) * y p.1) p.2 : ℝ)| ≤ Real.exp (Y + (d + 1) * cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F) := by
      intro p
      refine (abs_int_le_exp_log _).trans (Real.exp_le_exp.mpr ?_)
      have h1 : negation_vector (co (θ ^ (j : ℕ) * y p.1) p.2) ≤ log_house (θ ^ (j : ℕ) * y p.1) + cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F :=
        hT.w_negation_bound (θ ^ (j : ℕ) * y p.1) p.2
      have h2 := height_mul_le_add_height_bounds_and_polynomial_evaluation f_is_additive (θ ^ (j : ℕ)) (y p.1)
      have h3 := height_pow_le_mul_height_bounds_and_polynomial_evaluation f_is_additive θ j
      have h4 : (j : ℝ) * log_house θ ≤ d * (cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F) :=
        mul_le_mul (by exact_mod_cast j.isLt.le) hθ h_siegel_exists (Nat.cast_nonneg _)
      have h5 := hY p.1
      linarith
    have hsum : |((∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 : ℤ) : ℝ)| < w := by
      push_cast
      refine lt_of_le_of_lt ?_ hsize
      calc |∑ p : μ × Fin d, (l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2|
          ≤ ∑ p : μ × Fin d, |(l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : μ × Fin d, (B : ℝ) * Real.exp (Y + (d + 1) * cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F) := by
            refine Finset.sum_le_sum (fun p _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (by exact_mod_cast hl p) (hm p) (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    exact_mod_cast hsum
  obtain ⟨sum_abs_nonneg, kernel_nonzero⟩ := trace_form_linear_relation hT y l h_homogeneous_in_set
  by_contra h_last_bound
  apply kernel_nonzero h_last_bound
  apply hrel _ _ sum_abs_nonneg
  intro i
  have log_height_bound_2 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      log_house (l (i, a) • minpoly_div_partial_sum f θ a) ≤ Real.log B + ((d + 1) * cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F + d) := by
    intro a _
    have h1 := height_zsmul_le_add f_is_additive (l (i, a)) (minpoly_div_partial_sum f θ a)
    have h2 : negation_vector (l (i, a)) ≤ Real.log B := log_bound_le_log_height_bounds_and_polynomial_evaluation h_b_le_c_n (by exact_mod_cast hl (i, a))
    have h3 := coefficient_height_bound_height_bounds_and_polynomial_evaluation f_is_additive hT a
    linarith
  have hnn : 0 ≤ Real.log B + ((d + 1) * cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F + d) := by
    have h1 := Real.log_nonneg h_b_le_c_n
    have h2 : 0 ≤ (d + 1) * (cubic_degree_bound_bounded_height_framework d : ℝ) * discr_log_bound_height_bound_monomial_system F :=
      mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
    have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h := height_sum_bound_p_adic_valuation_height_identities_2 f_is_additive Finset.univ _ hnn log_height_bound_2
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith

end Laws

theorem exists_nonsingular_eval_matrix {d : ℕ} {θ : 𝓞 F}
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ))) (hd : finrank ℚ F = d)
    {μ : Type} [Fintype μ] [DecidableEq μ] (v : μ × Fin d → μ × Fin d → ℤ) (boolean_component_weight : (Matrix.of v).det ≠ 0) :
    ∃ e : μ → μ × Fin d, (Matrix.of fun k i => polynomial_eval_map θ (v (e k)) i).det ≠ 0 := by
  classical
  let φQ : (μ × Fin d → ℚ) →ₗ[ℚ] (μ → F) := LinearMap.pi fun i =>
    ∑ a : Fin d, (LinearMap.proj (i, a) : (μ × Fin d → ℚ) →ₗ[ℚ] ℚ).smulRight ((θ : F) ^ (a : ℕ))
  have phi_property : ∀ m i, φQ m i = ∑ a : Fin d, m (i, a) • (θ : F) ^ (a : ℕ) := by
    intro m i
    simp [φQ]
  have hinj : Function.Injective φQ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    funext p
    have h := congrFun hm p.1
    rw [phi_property, Pi.zero_apply] at h
    exact Fintype.linearIndependent_iff.mp hind (fun a => m (p.1, a)) h p.2
  let q : μ × Fin d → μ × Fin d → ℚ := fun b p => (v b p : ℚ)
  have hq : LinearIndependent ℚ q := by
    have h1 : ((Int.castRingHom ℚ).mapMatrix (Matrix.of v)).det ≠ 0 := by
      rw [← RingHom.map_det, eq_intCast]
      exact Int.cast_ne_zero.mpr boolean_component_weight
    exact Matrix.linearIndependent_rows_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h1))
  let r : μ × Fin d → (μ → F) := fun b => φQ (q b)
  have hr : LinearIndependent ℚ r := hq.map' φQ (LinearMap.ker_eq_bot.mpr hinj)
  have hcard : Fintype.card (μ × Fin d) = finrank ℚ (μ → F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, hd, Fintype.card_prod,
      Fintype.card_fin]
  have h_ib_result : Submodule.span ℚ (Set.range r) = ⊤ := hr.span_eq_top_of_card_eq_finrank' hcard
  have h_local_var : ∀ z : μ → F, z ∈ Submodule.span F (Set.range r) := by
    intro z
    have hz : z ∈ Submodule.span ℚ (Set.range r) := by rw [h_ib_result]; trivial
    exact Submodule.span_le_restrictScalars ℚ F (Set.range r) hz
  obtain ⟨s, hs, h_deformation, hli⟩ := exists_linearIndependent F (Set.range r)
  let bs : Basis s F (μ → F) := Basis.mk hli (by
    rw [Subtype.range_coe, h_deformation]
    intro z _
    exact h_local_var z)
  let e0 : s ≃ μ := bs.indexEquiv (Pi.basisFun F μ)
  have hmem : ∀ k : μ, ∃ b, r b = ((e0.symm k : s) : μ → F) := fun k => hs (e0.symm k).2
  choose e he using hmem
  refine ⟨e, ?_⟩
  have h_ring_extension : LinearIndependent F (fun k : μ => ((e0.symm k : s) : μ → F)) := hli.comp _ e0.symm.injective
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp h_ring_extension
  have h_matrix_prop := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have h_matrix_def_2 : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of fun k i => polynomial_eval_map θ (v (e k)) i) =
      Matrix.of fun k => ((e0.symm k : s) : μ → F) := by
    ext k i
    rw [Matrix.of_apply, ← he k]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, polynomial_eval_map_apply, map_sum,
      map_pow, r, phi_property, q, Rat.smul_def, Rat.cast_intCast, zsmul_eq_mul, RingOfIntegers.coe_eq_algebraMap,
      map_mul, map_intCast]
  intro h0
  apply h_matrix_prop.ne_zero
  have h1 : (algebraMap (𝓞 F) F) (Matrix.of fun k i => polynomial_eval_map θ (v (e k)) i).det = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det, h_matrix_def_2] at h1
  exact h1

theorem main_theorem_assembly_height_bounds_and_polynomial_evaluation (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (indep : height_bound_implications.Core.basis_existence_property_core_diophantine_approximation)
    (residue : bounded_remainder_mod_integer) : matrix_invertibility_bound_number_field_p_adic_transfer := by
  intro d μ _ _
  classical
  obtain ⟨analytic_stratification_jets, cramer_rule_det⟩ := residue d
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (cubic_degree_bound_bounded_height_framework d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with spectrum_map_comp
  set h_max_def_2 : ℝ := max analytic_stratification_jets 0 with h_max_def
  refine ⟨C1 + d * K + 3 * M + 2 * d + h_max_def_2 + 3, ?_⟩
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + h_max_def_2 + 3 with hC
  set D : ℝ := discr_log_bound_height_bound_monomial_system F with hd_def
  have hD : 1 ≤ D := unit_lower_bound f_is_additive
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have omega1_relation : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_max_nonneg : 0 ≤ h_max_def_2 := le_max_right _ _
  have h_derivations_le_max : analytic_stratification_jets ≤ h_max_def_2 := le_max_left _ _
  have h_coeff_bound_13 : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
    have := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * d + M + 2 by positivity)
    rw [spectrum_map_comp]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D - 1 by linarith)]
  have h_c1d_nonneg : 0 ≤ C1 * D := by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D by linarith)
    linarith
  have h_expand_product : C * D = C1 * D + d * K * D + 3 * M * D + 2 * d * D + h_max_def_2 * D + 3 * D := by rw [hC]; ring
  have h_det_eq_d : (M : ℝ) ≤ M * D := le_mul_of_one_le_right omega1_relation hD
  have h_finrank_pos : (d : ℝ) ≤ d * D := le_mul_of_one_le_right moller_character_formula hD
  have d_k_d_nonneg : 0 ≤ d * K * D := mul_nonneg (mul_nonneg moller_character_formula hK0) (by linarith)
  have h_main_bound_2 : analytic_stratification_jets * D ≤ h_max_def_2 * D := mul_le_mul_of_nonneg_right h_derivations_le_max (by linarith)
  have prod_nonneg_2 : 0 ≤ h_max_def_2 * D := mul_nonneg h_max_nonneg (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have log_height_nonneg_2 : 0 ≤ Y := (height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have h_partial_choice : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have exp_log_w : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_log_height_7 : log_house (w : 𝓞 F) = Real.log w := by
    have := height_int_eq_abs f_is_additive (F := F) (w : ℤ)
    rwa [Int.cast_natCast, log_eq_cast_log hw1] at this
  have h_log_nonneg_8 : 0 ≤ Real.log w := Real.log_nonneg h_partial_choice
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with b_def
  rcases Nat.eq_zero_or_pos B with hB0 | b_pos_x
  ·
    have h_local_bound_2 : L < C1 * D := by
      have h1 := Nat.floor_eq_zero.mp hB0
      have h2 : L - C1 * D < 0 := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
      linarith
    refine ⟨fun _ => 0, fun b i => if b = i then 1 else 0, ?_, ?_⟩
    · have hdiag : (Matrix.of fun b i => (0 : 𝓞 F) * y i + (w : 𝓞 F) * (if b = i then 1 else 0)) =
          Matrix.diagonal (fun _ => (w : 𝓞 F)) := by
        ext b i
        by_cases main_hypothesis_chain_two_unconditional : b = i
        · simp [main_hypothesis_chain_two_unconditional]
        · simp [main_hypothesis_chain_two_unconditional, Matrix.diagonal_apply_ne _ main_hypothesis_chain_two_unconditional]
      simp only
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ hw0
    · intro b i
      simp only
      refine ⟨?_, ?_, ?_⟩
      · by_cases main_hypothesis_chain_two_unconditional : b = i
        · rw [if_pos main_hypothesis_chain_two_unconditional, zero_mul, zero_add, mul_one, h_log_height_7]
          linarith
        · rw [if_neg main_hypothesis_chain_two_unconditional, zero_mul, zero_add, mul_zero, height_zero_eq_zero_number_field_p_adic_transfer f_is_additive]
          linarith
      · rw [height_zero_eq_zero_number_field_p_adic_transfer f_is_additive]
        linarith
      · by_cases main_hypothesis_chain_two_unconditional : b = i
        · rw [if_pos main_hypothesis_chain_two_unconditional, height_one_height_bounds_and_polynomial_evaluation f_is_additive]
          linarith
        · rw [if_neg main_hypothesis_chain_two_unconditional, height_zero_eq_zero_number_field_p_adic_transfer f_is_additive]
          linarith
  have hB1 : 1 ≤ B := b_pos_x
  have h_b_le_c_n : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have b_le_g_sub_u : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have h_exp_bound : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have log_b_nonneg : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr b_le_g_sub_u
  obtain ⟨θ, f, Δ, co, hT⟩ := integral_basis_existence_height_bounds_and_polynomial_evaluation F d hd
  have hθ : log_house θ ≤ K * D := hT.hθ
  have h_siegel_exists := height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive θ
  have hind := house_and_aeval_bounds.oeF_linear_indep_lifts d θ hT.indep
  have h_j_bound_2 : Real.log B + (d + 1) * cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F + 2 * d ≤ L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 b_le_g_sub_u (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * cubic_degree_bound_bounded_height_framework d * discr_log_bound_height_bound_monomial_system F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := exp_log_w
  have core_estimate := core_main_estimate f_is_additive hT y w B hB1 hY hsize h_j_bound_2 hrel
  have hU : ∀ m : μ × Fin d → ℤ, (w : ℤ) • m ∈ (affine_subgroup y w).comap (polynomial_eval_map (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, affine_subgroup_mem_iff]
    refine ⟨0, polynomial_eval_map θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, polynomial_eval_map_apply, polynomial_eval_map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, h_det_bound_4, det_bound_divisibility, h_bounded_dep_3⟩ := indep (μ × Fin d) ((affine_subgroup y w).comap (polynomial_eval_map (d := d) θ)) w B
    (by omega) (by omega) hU core_estimate
  rw [← hM] at h_bounded_dep_3
  obtain ⟨e, he⟩ := exists_nonsingular_eval_matrix hind hd v det_bound_divisibility
  have exists_mv_poly : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * u i = polynomial_eval_map θ (v (e k)) i := by
    intro k
    have := h_det_bound_4 (e k)
    rwa [AddSubgroup.mem_comap, affine_subgroup_mem_iff] at this
  choose P U hP using exists_mv_poly
  have hres : ∀ k : μ, ∃ t : 𝓞 F, ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ log_house t ≤ negation_vector (w : ℤ) + analytic_stratification_jets * D :=
    fun k => cramer_rule_det F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T h_res_snd residual_property using hres
  choose Q hQ using h_res_snd
  have hentry : ∀ k i, T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = polynomial_eval_map θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have h_theta_transformations : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (h_bounded_dep_3 (e k) p).trans ?_
    set z : ℝ := M + (C1 * D - L) / 2 with hz
    have hsq : Real.sqrt ((M : ℝ) / B) ≤ Real.exp z := by
      rw [← Real.sqrt_sq (Real.exp_pos z).le]
      apply Real.sqrt_le_sqrt
      have e1 : Real.exp z ^ 2 = Real.exp (2 * M) * Real.exp (C1 * D - L) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have e2 : Real.exp (L - C1 * D) * Real.exp (C1 * D - L) = 1 := by
        rw [← Real.exp_add]
        simp
      have eval_rename_sum_inr_eq_aeval_map : 2 * (M : ℝ) + 1 ≤ Real.exp (2 * M) := by linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have hu := Real.exp_pos (C1 * D - L)
      have h5 : 1 ≤ 2 * B * Real.exp (C1 * D - L) := by
        have numeric_bound : Real.exp (L - C1 * D) ≤ 2 * B := by linarith
        have h_mul_le_10 := mul_le_mul_of_nonneg_right numeric_bound hu.le
        linarith
      rw [e1, div_le_iff₀ (by linarith)]
      have reduction_coordinate_height_dichotomy : (M : ℝ) ≤ M * (2 * B * Real.exp (C1 * D - L)) := le_mul_of_one_le_right omega1_relation h5
      have z_sub_x_ne_zero : 0 ≤ Real.exp (C1 * D - L) * B := by positivity
      have h7 : (2 * M + 1) * (Real.exp (C1 * D - L) * B) ≤ Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) :=
        mul_le_mul_of_nonneg_right eval_rename_sum_inr_eq_aeval_map z_sub_x_ne_zero
      have bounded_rational_projection_from_linear_map : (2 * (M : ℝ) + 1) * (Real.exp (C1 * D - L) * B) =
          M * (2 * B * Real.exp (C1 * D - L)) + Real.exp (C1 * D - L) * B := by ring
      have bounded_height_and_index_main_implication : Real.exp (2 * M) * Real.exp (C1 * D - L) * B =
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) := by ring
      rw [bounded_height_and_index_main_implication]
      linarith
    have h1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    have h2 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B) ≤ Real.exp M * Real.exp z :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc (w : ℝ) * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B))
        ≤ Real.exp (Real.log w) * (Real.exp M * Real.exp z) := by
          rw [exp_log_w]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hz]
          ring
  have h_log_house_bound_10 : ∀ k i, log_house (polynomial_eval_map θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have h_e_eq_zero : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := height_polynomial_eval_bound_height_bounds_and_polynomial_evaluation f_is_additive θ (v (e k)) i h_e_eq_zero (fun a => h_theta_transformations k (i, a))
    have h2 : (d : ℝ) * log_house θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ moller_character_formula
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have h_matrix_def_2 : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => polynomial_eval_map θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [h_matrix_def_2]
    exact he
  · intro k i
    have analytic_approx : log_house (T k) ≤ Real.log w + analytic_stratification_jets * D := by
      have := residual_property k
      rwa [log_eq_cast_log hw1] at this
    have h_t_eq_s : log_house (T k * y i) ≤ Real.log w + analytic_stratification_jets * D + Y := by
      linarith [height_mul_le_add_height_bounds_and_polynomial_evaluation f_is_additive (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := h_log_house_bound_10 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := height_mul_nat_ge f_is_additive hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = polynomial_eval_map θ (v (e k)) i + -(T k * y i) := by
        rw [← hentry]
        ring
      have h1 := height_add_le_max_add_one_height_bounds_and_polynomial_evaluation f_is_additive (polynomial_eval_map θ (v (e k)) i) (-(T k * y i))
      rw [height_neg_eq_height_bounds_and_polynomial_evaluation f_is_additive] at h1
      have h2 := h_log_house_bound_10 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (log_house (polynomial_eval_map θ (v (e k)) i)) (log_house (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + analytic_stratification_jets * D + Y) := max_le_max h2 h_t_eq_s
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + analytic_stratification_jets * D + Y) + 1 ≤ 2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + analytic_stratification_jets * D + Y) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith

end bounded_height_framework.V.number_field_p_adic_transfer.height_bounds_and_polynomial_evaluation

namespace bounded_height_framework.V.number_field_p_adic_transfer
open height_bounds_and_polynomial_evaluation

theorem final_consequence_number_field_p_adic_transfer : prop_core_conjunction := fun f_is_additive indep =>
  ⟨height_axioms_imply_bounded_remainder f_is_additive, main_theorem_assembly_height_bounds_and_polynomial_evaluation f_is_additive indep (height_axioms_imply_bounded_remainder f_is_additive)⟩

end bounded_height_framework.V.number_field_p_adic_transfer
