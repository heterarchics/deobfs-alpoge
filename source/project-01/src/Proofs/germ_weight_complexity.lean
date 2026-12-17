import Proofs.germ_height_bound
import Proofs.size_tower_growth_bounds
import Proofs.diophantine_roth_bound

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.germ_weight_and_complexity_bounds
open NumberField Module Height MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.distance_completeness smooth_proper_scheme_over_field
open diophantine_approximation_height_bounds (is_scalar_tower_map)
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (choice_admissibility)

private theorem general_degree_bound {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : choice_admissibility 2 b P) : bounded_height_number_field_conditions b P :=
  ⟨h.1, h.2⟩

private theorem existence_bounded_integer_poly {σ : Type} {g b : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ b) (h : bounded_height_number_field_conditions g P) :
    choice_admissibility 2 b P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem bounded_algebraic_dependence_degree_monotone {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, ratio_le_sum_cross⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, ratio_le_sum_cross⟩

private theorem is_transcendence_basis_of_alg_indep_germ_weight_and_complexity_bounds {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) (h : ∀ f, ∃ g, bounded_dependence_with_constant g τ f) : IsTranscendenceBasis ℚ τ := by
  rw [hτ.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun f => ?_⟩
  by_contra hf
  obtain ⟨g, H, hH, -, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := h f
  have hind := (hτ.option_iff_transcendental f).2 hf
  apply hH
  have h1 : aeval (fun o : Option (Fin n) => o.elim f τ) (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact house_zero_eq_zero_house_function_and_theta_polynomials
  have h2 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
    rw [algebraicIndependent_iff_injective_aeval] at hind
    exact hind (h1.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem nonzero_on_dense_open {k : Type} [Field k] {V : smooth_proper_scheme_over_field k} {D : V.divisor_data}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.ratio_regular_on_affine U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

private theorem germ_bound_monotone_subset {F : Type} [Field F] [NumberField F] {𝒢 : Germ F} {Φ Ψ : Set 𝒢.K} (h : Φ ⊆ Ψ)
    {N : ℕ+} {w : surjective_valuation_structure F} {ℓ : ℝ} (hΦ : 𝒢.germ_log_inequality Φ N w ℓ) : 𝒢.germ_log_inequality Ψ N w ℓ := by
  obtain ⟨u, hu, left_kernel_of_one_minus_eps, hle⟩ := hΦ
  exact ⟨u, fun i => h (hu i), left_kernel_of_one_minus_eps, hle⟩

def mk_germ_from_transcendence_basis {k : Type} [Field k] [NumberField k] {V : smooth_proper_scheme_over_field k} {q s : ℕ} (𝒜 : V.atlas_data q s)
    (shift_deriv : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (fderiv_of_smooth_map_differentiable : ∀ a b, shift_deriv b (𝒜.τ a) = if a = b then 1 else 0) (hτ : IsTranscendenceBasis ℚ 𝒜.τ)
    {F : Type} [Field F] (z : bounded_height_framework_2.V.pointed_stalk_hom V.K F) (hloc : bounded_height_framework_2.V.height_bound_framework_2.local_chart_data_spectral_sl2_analytic z)
    (fraction_surj : Subfield.closure (z.A : Set V.K) = ⊤) (hmem : ∀ i, 𝒜.τ i ∈ z.A) : Germ F where
  K := V.K
  s := V.dim
  T := 𝒜.τ
  basis := hτ
  D := ⇑shift_deriv
  dual i j := by
    rw [fderiv_of_smooth_map_differentiable j i]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  z := z
  isLocal := hloc
  lift_fraction_ring := fraction_surj
  mem := hmem

variable {F : Type} [Field F] [NumberField F]

open Classical in
def germ_weight_function {ι : Type} (κ : ι → F) (φ : F) (c : surjective_valuation_structure F → ι) (T : Finset (surjective_valuation_structure F)) (h : T → F)
    (w : surjective_valuation_structure F) : ℝ :=
  -Real.log (w.norm (κ (c w) / φ * if hw : w ∈ T then h ⟨w, hw⟩ else 1)) - if w ∈ T then w.mean_log_abs_norm else 0

private theorem germ_weight_sum_decomposition (hPL : product_formula_axiom) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F)
    (hφ : φ ≠ 0) (c : surjective_valuation_structure F → ι) (T : Finset (surjective_valuation_structure F)) (h : T → F) (hh : ∀ w, h w ≠ 0) :
    (germ_weight_function κ φ c T h).support.Finite ∧ ∑ᶠ w, germ_weight_function κ φ c T h w =
      (∑ᶠ w : surjective_valuation_structure F, -Real.log (w.norm (κ (c w)))) + ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.mean_log_abs_norm) := by
  classical
  obtain ⟨hm, -, hp, -, -⟩ := hPL F
  have hpos : ∀ (w : surjective_valuation_structure F) (x : F), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  set A : surjective_valuation_structure F → ℝ := fun w => Real.log (w.norm (κ (c w))) with hA
  set B : surjective_valuation_structure F → ℝ := fun w => Real.log (w.norm φ) with hB
  set C : surjective_valuation_structure F → ℝ :=
    fun w => if hw : w ∈ T then Real.log (w.norm (h ⟨w, hw⟩)) + w.mean_log_abs_norm else 0 with hC
  have existence_special_eigenvector : ∀ w, germ_weight_function κ φ c T h w = -A w + B w - C w := by
    intro w
    have hk := hpos w _ (hκ (c w))
    have hf := hpos w _ hφ
    have hmul : ∀ x y : F, w.norm (x * y) = w.norm x * w.norm y := fun x y => (hm w x y).1
    have hinv : ∀ x : F, w.norm x⁻¹ = (w.norm x)⁻¹ := fun x => (hm w x x).2.1
    by_cases hw : w ∈ T
    · have hx := hpos w _ (hh ⟨w, hw⟩)
      simp only [germ_weight_function, hA, hB, hC, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv, hinv]
      rw [Real.log_mul (by positivity) hx.ne', Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
    · simp only [germ_weight_function, hA, hB, hC, hw, ↓reduceDIte, ↓reduceIte, hmul, div_eq_mul_inv, hinv]
      have h1 : w.norm 1 = 1 := by
        have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
        have h2 := (hm w 1 1).1
        rw [mul_one] at h2
        exact mul_left_cancel₀ h0 (h2.symm.trans (mul_one _).symm)
      rw [h1, mul_one, Real.log_mul hk.ne' (inv_pos.mpr hf).ne', Real.log_inv]
      ring
  have c_zero_outside_t : ∀ w, w ∉ T → C w = 0 := fun w hw => by simp only [hC, hw, ↓reduceDIte]
  have h_good_sequence : (Function.support A).Finite := by
    refine (Set.finite_iUnion fun i => (hp (κ i) (hκ i)).1).subset fun w hw => ?_
    refine Set.mem_iUnion.mpr ⟨c w, fun h1 => hw ?_⟩
    simp only [hA, h1, Real.log_one]
  have hBf : (Function.support B).Finite :=
    (hp φ hφ).1.subset fun w hw h1 => hw (by simp only [hB, h1, Real.log_one])
  have hCf : (Function.support C).Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (c_zero_outside_t w (Finset.mem_coe.not.mp hT))
  have neg_a_support_finite : (Function.support fun w => -A w).Finite :=
    h_good_sequence.subset fun w hw h0 => hw (show -A w = 0 by rw [h0, neg_zero])
  have hAB : (Function.support fun w => -A w + B w).Finite :=
    (neg_a_support_finite.union hBf).subset (Function.support_add _ _)
  have heq : germ_weight_function κ φ c T h = fun w => -A w + B w - C w := funext existence_special_eigenvector
  refine ⟨heq ▸ (hAB.union hCf).subset (Function.support_sub _ _), ?_⟩
  rw [heq, finsum_sub_distrib hAB hCf, finsum_add_distrib neg_a_support_finite hBf]
  have hsB : ∑ᶠ w, B w = 0 := (hp φ hφ).2
  have hsC : ∑ᶠ w, C w = ∑ w : T, (Real.log (w.1.norm (h w)) + w.1.mean_log_abs_norm) := by
    rw [finsum_eq_sum_of_support_subset C (s := T) fun w hw => by
      by_contra hT
      exact hw (c_zero_outside_t w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T C]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hC, w.2, ↓reduceDIte]
  have h_mul_le_16 : ∑ w : T, (-Real.log (w.1.norm (h w)) - w.1.mean_log_abs_norm) =
      -∑ w : T, (Real.log (w.1.norm (h w)) + w.1.mean_log_abs_norm) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsB, hsC, h_mul_le_16]
  ring

private theorem power_max_bound {dual_pair_sep_val dual_basis_structure_galois_valuation_descent H Y S B E d s_eq_lam C1 diophantine_approximation_and_covering g : ℝ} (hsum : dual_basis_structure_galois_valuation_descent = dual_pair_sep_val) (v_le_bound_expr : dual_basis_structure_galois_valuation_descent ≤ 1 / B * H + E + 2 * d * s_eq_lam)
    (hH : H ≤ S * (Y + d * C1)) (h_alg_indep_apply : 0 ≤ H) (hS : 0 < S) (hSB : (g + 1) * S ≤ B) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hC : 2 * s_eq_lam + C1 ≤ diophantine_approximation_and_covering) (spectrum_map_comp_4 : 0 ≤ C1) : dual_pair_sep_val ≤ 1 / (g + 1) * Y + (E + d * diophantine_approximation_and_covering) := by
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hSB
  have h_second : 0 ≤ Y + d * C1 := by
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  have h1 : 1 / B * H ≤ 1 / (g + 1) * (Y + d * C1) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hB]
    calc H ≤ S * (Y + d * C1) := hH
      _ = 1 / (g + 1) * (Y + d * C1) * ((g + 1) * S) := by field_simp
      _ ≤ 1 / (g + 1) * (Y + d * C1) * B := by
        apply mul_le_mul_of_nonneg_left hSB
        positivity
  have h2 : 1 / (g + 1) * (d * C1) ≤ d * C1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hd spectrum_map_comp_4]
  have h3 : d * (2 * s_eq_lam + C1) ≤ d * diophantine_approximation_and_covering := mul_le_mul_of_nonneg_left hC hd
  rw [← hsum]
  nlinarith

structure parameter_constraints_germ_weight_and_complexity_bounds (g j β Z C a L : ℕ) (N : ℕ+) : Prop where
  fin2_decompose : lift_scale_factor 1 (size (g + 1 + threshold_power (g + 1) 5)) = N
  rank : g + 1 ≤ a
  level : L = a + (g + 1 + threshold_power (g + 1) 4)
  size_le : size (L + threshold_power a 3) ≤ Z
  count : ∀ q s, q + s ≤ g → (q + 1) * (s + s + size (threshold_power g 2) * (g + 2) ^ (2 * g + 3)) ≤ 2 ^ β
  frame : 2 ^ (g + 1 + threshold_power (g + 1) 4 + threshold_power (g + 1) 2) ≤ β
  family : ∀ s n x, s ≤ g → n ≤ g → x ≤ (g + 2) ^ (2 * g + 3) → s + x ^ n ≤ a ∧ s + s ^ n ≤ a
  slope : (j + 1) * size (g + 1 + threshold_power (g + 1) 3) ≤ 2 ^ β
  log2_le_level : ∀ n ≤ g, 2 * Real.log ((N ^ (n + 1) * lift_scale_factor N (size (L + threshold_power a 5)) : ℕ+) : ℕ) +
    (1 + 2 * Real.log (lift_scale_factor N (size (g + 1 + threshold_power (g + 1) 5)) : ℕ)) ≤ C

theorem main_complexity_bound_germ_weight_and_complexity_bounds (hPL : product_formula_axiom) (h_intro_var2 : derivations_existence_statement) (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) (hLP : point_to_germ_realization) (mem_v_all : derivation_basis_valuation_condition)
    (hSR : germ_adjoin_propagation) (hCe : finiteness_of_special_set) (h_bound_60 : germ_auxiliary_set_bound) (hBC : germ_matrix_norm_bound) (h_bc : germ_height_transfer)
    (sum_nonneg_4 : germ_sum_height_bound) {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (h_option_equiv_eq : germ_height_bound_main e err) (β : ℕ → ℕ → ℕ)
    (Z B : ℕ → ℕ) (hN : ∀ g j, ∃ a L N, parameter_constraints_germ_weight_and_complexity_bounds g j (β g j) (Z g) (B g) a L N) :
    diophantine_approximation_bound_height_bound_roth_theorem (fun g j d => e g (β g j) d + Z g) fun g j d L => err g (β g j) d L + (d * B g : ℕ) := by
  intro g j₀ k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  classical
  beta_reduce
  obtain ⟨a₂, L₂, N₁, hn⟩ := hN g j₀
  generalize β g j₀ = β₀ at hn ⊢
  generalize Z g = Z₀ at hn ⊢
  generalize B g = B₀ at hn ⊢
  obtain ⟨L₁, complexification_tensor_lift_2⟩ : ∃ L₁, L₁ = g + 1 + threshold_power (g + 1) 4 := ⟨_, rfl⟩
  by_cases hx : has_small_degree_annihilator (e g β₀ (finrank ℚ F) + Z₀) (P.pullback_section_to_ring ∘ 𝒜.τ)
  · exact Or.inl hx
  right
  intro c T D h hc hD
  have hqs : q + s ≤ g := h𝒜.1
  have hdim : V.dim ≤ s := by
    simpa using Fintype.card_le_of_injective _ 𝒜.independent.injective.of_comp
  have c1 := binomial_coefficient_positivity (g + 1) 1
  have h_pow_le_10 : 2 * threshold_power (g + 1) 1 ≤ threshold_power (g + 1) 2 := binom_double_le_succ (g + 1) 1
  have h_binom_double_le : 2 * threshold_power (g + 1) 2 ≤ threshold_power (g + 1) 3 := binom_double_le_succ (g + 1) 2
  have h_cost_bound_9 : 2 * threshold_power (g + 1) 3 ≤ threshold_power (g + 1) 4 := binom_double_le_succ (g + 1) 3
  have hrank := hn.rank
  have h_tower_monotone := tower_monotone_base 3 hrank
  have hL2 := hn.level
  have h_g_le_succ : g ≤ size (g + 1) := (Nat.le_succ g).trans (L_le_size_L _)
  obtain ⟨h_log_house_bound_10, shift_deriv, fderiv_of_smooth_map_differentiable⟩ := h_intro_var2 k V 𝒜.τ 𝒜.independent
  have hτ := is_transcendence_basis_of_alg_indep_germ_weight_and_complexity_bounds 𝒜.independent h_log_house_bound_10
  obtain ⟨z, evaluation_degree_bound_weighted_homogeneity_evaluation_integral, h_z_in_analytic, h_lp_component, h_integrality⟩ := hLP k V F P
  have entries_in_z : ∀ i j, 𝒜.t i j ∈ z.A := fun i j =>
    (h_z_in_analytic _).2 (((𝒜.variable_inclusion_map_substitution_polynomial_construction i) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (hP i))
  let 𝒢 : Germ F := mk_germ_from_transcendence_basis 𝒜 shift_deriv fderiv_of_smooth_map_differentiable hτ z h_lp_component h_integrality fun i => entries_in_z 0 (𝒜.base i)
  have complex_sign_to_zmod2 : z.val ∘ 𝒢.T = P.pullback_section_to_ring ∘ 𝒜.τ := by
    rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integral]
    rfl
  have h_not_bounded : ¬ has_small_degree_annihilator Z₀ (z.val ∘ 𝒢.T) := fun h' =>
    hx (bounded_algebraic_dependence_degree_monotone (by omega) (complex_sign_to_zmod2 ▸ h'))
  have h_not_alg_dep : ¬ has_small_degree_annihilator (e g β₀ (finrank ℚ F)) (z.val ∘ 𝒢.T) := fun h' =>
    hx (bounded_algebraic_dependence_degree_monotone (by omega) (complex_sign_to_zmod2 ▸ h'))
  have h_val_compat_3 : ∀ a' L k', V.dim ≤ a' → a' ≤ L → L + threshold_power a' k' ≤ L₂ + threshold_power a₂ 3 → 𝒢.valuation_compatibility_state_machine_expansion a' 2 L k' := by
    intro a' L k' h1 h2 h3
    exact ⟨h1, h2, le_rfl, fun H hH hs h0 => h_not_bounded ⟨H, hH,
      ⟨(general_degree_bound hs).1.trans ((size_monotone_inductive_step_arithmetic h3).trans hn.size_le), (general_degree_bound hs).2.trans
        (Nat.pow_le_pow_right two_pos ((size_monotone_inductive_step_arithmetic h3).trans hn.size_le))⟩, h0⟩⟩
  have r_nonneg : ∀ k', k' ≤ 4 → 𝒢.valuation_compatibility_state_machine_expansion (g + 1) 2 (g + 1) k' := fun k' hk' =>
    h_val_compat_3 _ _ _ (by omega) le_rfl (by have := function_monotone_in_k (g + 1) hk'; omega)
  have hR1 : 𝒢.valuation_compatibility_state_machine_expansion (g + 1) 2 L₁ 3 := h_val_compat_3 _ _ _ (by omega) (by omega) (by omega)
  have valuation_compat : 𝒢.valuation_compatibility_state_machine_expansion a₂ 2 L₂ 3 :=
    h_val_compat_3 _ _ _ (by omega) (by omega) (by omega)
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ f, bounded_dependence_with_constant g 𝒜.τ f → conditions 2 (g + 1) 𝒢.T f := by
    rintro f ⟨H, hH, hb, h0⟩
    exact ⟨H, hH, existence_bounded_integer_poly h_g_le_succ hb, h0⟩
  have h_valuation_cond_9 : ∀ i j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (g + 1) (𝒜.t i j) := fun i j => ⟨entries_in_z i j, log_height_upper_bound_height_bounds_and_monotonicity _ (h𝒜.2 i j)⟩
  have hreg : ∀ f, bounded_dependence_with_constant g 𝒜.τ f → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (g + 1) f := fun f hf =>
    hSR F (Fin s) 𝒢 (g + 1) 2 (g + 1) (𝒜.t 0) (r_nonneg 3 (by norm_num)) (h_valuation_cond_9 0) 𝒜.unit_ratio_nonvanishing f (log_height_upper_bound_height_bounds_and_monotonicity f hf)
  have coefficients_realizable_as_mvpolynomials := fun L => (hr_applied F 𝒢 (g + 1) 2 L).2.2.2.1
  have hs1 : 𝒢.s ≤ g + 1 := show V.dim ≤ g + 1 by omega
  have log_height_division_bound : ∀ x y : V.K, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (g + 1) x → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (g + 1) y → y ≠ 0 →
      𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (g + 2 + threshold_power (g + 1) 1) (x / y) ∧ z.val (x / y) = z.val x / z.val y ∧ z.val y ≠ 0 := by
    intro x y hx' hy hy0
    obtain ⟨kernel_nonzero, hyi⟩ := (hr_applied F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 y (r_nonneg 0 (by norm_num)) hy
    have hx2 : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (g + 2) x := 𝒢.germ_monotone_in_L (by norm_num) le_rfl (by omega) hx'
    have hmul := size_bound_mul 𝒢 (coefficients_realizable_as_mvpolynomials (g + 2)) (by omega) (by omega) (by omega) le_rfl hx2 hyi
    have e2 : (y * y⁻¹ : V.K) = 1 := mul_inv_cancel₀ hy0
    have hv1 : z.val y * z.val y⁻¹ = 1 :=
      calc z.val y * z.val y⁻¹ = z.val (y * y⁻¹) := (valuation_val_mul z hy.1 hyi.1).symm
        _ = z.val 1 := by rw [e2]
        _ = 1 := val_phi_one z
    refine ⟨by rw [div_eq_mul_inv]; exact hmul, ?_, kernel_nonzero hy0⟩
    calc z.val (x / y) = z.val (x * y⁻¹) := by rw [div_eq_mul_inv]
      _ = z.val x * z.val y⁻¹ := valuation_val_mul z hx2.1 hyi.1
      _ = z.val x / z.val y := by rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_right hv1]
  have h_bound_121 : ∀ x y : V.K, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (g + 2 + threshold_power (g + 1) 1) x → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (g + 1) y →
      𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (g + 2 + threshold_power (g + 1) 1 + threshold_power (g + 1) 1) (x * y) ∧ z.val (x * y) = z.val x * z.val y := by
    intro x y hx' hy
    have hy2 : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 (g + 2 + threshold_power (g + 1) 1) y := 𝒢.germ_monotone_in_L (by norm_num) le_rfl (by omega) hy
    exact ⟨size_bound_mul 𝒢 (coefficients_realizable_as_mvpolynomials _) (by omega) (by omega) (by omega) le_rfl hx' hy2, valuation_val_mul z hx'.1 hy.1⟩
  have house_one_le_one_house_function_and_theta_polynomials : ∀ i j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L₁ (1 + 𝒜.t i j : V.K) := by
    intro i j
    have hS := bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.mv_polynomial_height_axioms_instance
    have h1 := (coefficients_realizable_as_mvpolynomials (g + 1)) (Fin 1) ![𝒜.t i j] (C 1 + X 0) hs1 (by omega) le_rfl
      (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow) (fun l => by fin_cases l; exact h_valuation_cond_9 i j)
      (mvpolynomial_size_bound (by norm_num) _ ((hS (Fin 1) 2 1 1 _ _ le_rfl).2.2.1
        (bounded_poly_C le_rfl 1 (by norm_num)) (bounded_poly_X (by norm_num) 0)))
    simp only [map_add, map_one, aeval_X] at h1
    exact 𝒢.germ_monotone_in_L (by norm_num) le_rfl (by omega) h1
  have h_shift_deriv_result := mem_v_all k V q s 𝒜 shift_deriv fderiv_of_smooth_map_differentiable
  have hbc := hBC F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t (r_nonneg 1 (by norm_num)) (by omega)
    (fun i j => ⟨𝒜.ne_zero i j, h_valuation_cond_9 i j⟩) h_shift_deriv_result.1
  rw [hn.fin2_decompose] at hbc
  have hb1 : ∀ (w : surjective_valuation_structure F) (N : ℕ+), 1 ≤ w.bound N := fun w N => ((hPL F).2.1 w N 1).1
  have h_w_lt_one : ∀ (w : surjective_valuation_structure F) j, w.norm (z.val (𝒜.t (c w) j)) ≤ w.bound N₁ := by
    intro w j
    obtain ⟨i, hi⟩ := hbc w
    have hi' : ∀ j, w.norm (P.pullback_section_to_ring (𝒜.t i j)) ≤ w.bound N₁ := by
      intro j
      rw [← evaluation_degree_bound_weighted_homogeneity_evaluation_integral]
      exact hi j
    rw [evaluation_degree_bound_weighted_homogeneity_evaluation_integral]
    exact (hc w).2 i (hP i) _ (hb1 w _) hi' j
  have h_alg_indep_13 : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 :=
    hA.2.2.2.restrictScalars (algebraMap ℚ k).injective
  have h_bounded_poly := sum_nonneg_4 F 𝒢 (g + 1) (g + 1) (q + 1) s m 𝒜.t a σ (r_nonneg 3 (by norm_num)) (by omega) hA.1 (by omega)
    (fun i j => h_valuation_cond_9 i j) (fun i => ⟨nonzero_on_dense_open ⟨P.pt, hP i⟩ (ha i).1, hreg _ (ha i).2⟩)
    (fun l => hreg _ (hσ l)) hA.2.1 h_alg_indep_13
    (fun i O hO l => (h_shift_deriv_result.2 i ⟨P.pt, hP i⟩).2 A m (a i) (σ l) (ha i).1 (hA.2.2.1 l) O hO) c N₁ h_w_lt_one
  have center_eq_comap_3 := hCe V.K V.dim g 𝒜.τ (by omega) 𝒜.independent
  have bilinear_form_sub_left : ∀ i f, bounded_dependence_with_constant g 𝒜.τ f → (germ_auxiliary_set (⇑shift_deriv) (𝒜.t i) f).Finite ∧
      (germ_auxiliary_set (⇑shift_deriv) (𝒜.t i) f).ncard ≤ (g + 2) ^ (2 * g + 3) ∧
      ∀ u ∈ germ_auxiliary_set (⇑shift_deriv) (𝒜.t i) f, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L₁ u := fun i f hf =>
    complexification_tensor_lift_2 ▸ h_bound_60 F 𝒢 (g + 1) 2 (g + 1) s (𝒜.t i) f (r_nonneg 4 le_rfl) (by omega) (h_valuation_cond_9 i) (hreg f hf)
  let fs : Fin (q + 1) → V.K → Finset V.K := fun i f =>
    if hf : (germ_auxiliary_set (⇑shift_deriv) (𝒜.t i) f).Finite then hf.toFinset else ∅
  let Φ : Finset V.K := Finset.univ.biUnion fun i =>
    (Finset.univ.image (𝒜.t i) ∪ Finset.univ.image fun j => 1 + 𝒜.t i j) ∪ center_eq_comap_3.1.toFinset.biUnion (fs i)
  have bounded_dep_in_phi : ∀ i f, bounded_dependence_with_constant g 𝒜.τ f → ∀ u ∈ germ_auxiliary_set (⇑shift_deriv) (𝒜.t i) f, u ∈ Φ := by
    intro i f hf u hu
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨f, center_eq_comap_3.1.mem_toFinset.2 hf, ?_⟩)⟩
    simp only [fs, (bilinear_form_sub_left i f hf).1, ↓reduceDIte, Set.Finite.mem_toFinset]
    exact hu
  have inr_inr_mem_iff : ∀ i j, 𝒜.t i j ∈ Φ := fun i j => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))⟩
  have h_pair_in_s_2 : ∀ i j, 1 + 𝒜.t i j ∈ Φ := fun i j => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun j => 1 + 𝒜.t i j) (Finset.mem_univ j)))⟩
  have h_bound_129 : ∀ u ∈ Φ, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 2 L₁ u := by
    intro u hu
    obtain ⟨i, -, hu⟩ := Finset.mem_biUnion.1 hu
    rcases Finset.mem_union.1 hu with hu | hu
    · rcases Finset.mem_union.1 hu with hu | hu
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact 𝒢.germ_monotone_in_L (by norm_num) le_rfl (by omega) (h_valuation_cond_9 i j)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
        exact house_one_le_one_house_function_and_theta_polynomials i j
    · obtain ⟨f, hf, hu⟩ := Finset.mem_biUnion.1 hu
      have hf' : bounded_dependence_with_constant g 𝒜.τ f := center_eq_comap_3.1.mem_toFinset.1 hf
      simp only [fs, (bilinear_form_sub_left i f hf').1, ↓reduceDIte, Set.Finite.mem_toFinset] at hu
      exact (bilinear_form_sub_left i f hf').2.2 u hu
  have h_card_le_pow : Φ.card ≤ 2 ^ β₀ := by
    refine le_trans ?_ (hn.count q s hqs)
    refine Finset.card_biUnion_le.trans ?_
    have valuation_bound_estimate_discriminant_solution_decomposition : ∀ i ∈ (Finset.univ : Finset (Fin (q + 1))),
        ((Finset.univ.image (𝒜.t i) ∪ Finset.univ.image fun j => 1 + 𝒜.t i j) ∪
          center_eq_comap_3.1.toFinset.biUnion (fs i)).card ≤ s + s + size (threshold_power g 2) * (g + 2) ^ (2 * g + 3) := by
      intro i _
      refine (Finset.card_union_le _ _).trans
        (add_le_add ((Finset.card_union_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
      · refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ ((g + 2) ^ (2 * g + 3)) fun f hf => ?_).trans ?_
        · have hf' : bounded_dependence_with_constant g 𝒜.τ f := center_eq_comap_3.1.mem_toFinset.1 hf
          simp only [fs, (bilinear_form_sub_left i f hf').1, ↓reduceDIte]
          rw [← Set.ncard_eq_toFinset_card _ (bilinear_form_sub_left i f hf').1]
          exact (bilinear_form_sub_left i f hf').2.1
        · rw [smul_eq_mul, ← Set.ncard_eq_toFinset_card _ center_eq_comap_3.1]
          exact Nat.mul_le_mul_right _ center_eq_comap_3.2
    refine (Finset.sum_le_card_nsmul _ _ _ valuation_bound_estimate_discriminant_solution_decomposition).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rcases h_option_equiv_eq F 𝒢 g (g + 1) L₁ β₀ Φ (show V.dim ≤ g by omega) hR1
      (by rw [complexification_tensor_lift_2]; exact hn.frame) h_card_le_pow h_bound_129 with hex | hgf
  · exact absurd hex h_not_alg_dep
  rw [← evaluation_degree_bound_weighted_homogeneity_evaluation_integral]
  have phi_bound : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have h_nonneg_expression : ∀ i, κ i ≠ 0 := fun i => nonzero_on_dense_open ⟨P.pt, hP i⟩ (hκ i).1
  have height_bound_with_discriminant_height_and_lattice_definitions : ∀ w : T, h w ≠ 0 := fun w => nonzero_on_dense_open ⟨P.pt, hP _⟩ (hD w).2.1
  have h_v_ne_zero_2 : ∀ f : V.K, bounded_dependence_with_constant g 𝒜.τ f → f ≠ 0 → z.val f ≠ 0 := fun f hf rational_in_zmultiples_implies_zero =>
    ((hr_applied F 𝒢 (g + 1) 2 (g + 1)).2.2.2.2.1 f (r_nonneg 0 (by norm_num)) (hreg f hf)).1 rational_in_zmultiples_implies_zero
  obtain ⟨hfin, h_f_property_3⟩ := germ_weight_sum_decomposition hPL (fun i => z.val (κ i)) (fun i => h_v_ne_zero_2 _ (hκ i).2 (h_nonneg_expression i))
    (z.val φ) (h_v_ne_zero_2 _ hφ phi_bound) c T (fun w => z.val (h w)) (fun w => h_v_ne_zero_2 _ (hD w).2.2 (height_bound_with_discriminant_height_and_lattice_definitions w))
  have weighted_monomial_function := fun (n' : ℕ) (hn' : n' ≤ (g + 2) ^ (2 * g + 3)) =>
    hn.family s V.dim n' (show s ≤ g by omega) (show V.dim ≤ g by omega) hn'
  have key := hgf (N₁ ^ (𝒢.s + 1) * lift_scale_factor N₁ (size (L₂ + threshold_power a₂ 5)))
    (germ_weight_function (fun i => z.val (κ i)) (z.val φ) c T fun w => z.val (h w))
    hfin (fun w => by
      obtain ⟨hq, hqv, -⟩ := log_height_division_bound (κ (c w)) φ (hreg _ (hκ _).2) (hreg _ hφ) phi_bound
      by_cases hw : w ∈ T
      · obtain ⟨hb, hbv⟩ := h_bound_121 _ (h ⟨w, hw⟩) hq (hreg _ (hD ⟨w, hw⟩).2.2)
        have hfr := ((h_shift_deriv_result.2 (c w) ⟨P.pt, hP _⟩).1 K φ (κ (c w)) hK (hκ _).1).2 (D ⟨w, hw⟩) (h ⟨w, hw⟩)
          (hD ⟨w, hw⟩).1 (hD ⟨w, hw⟩).2.1
        have hF := bilinear_form_sub_left (c w) (h ⟨w, hw⟩) (hD ⟨w, hw⟩).2.2
        have bilinear_form_add_left_pointwise_product_bilinear_shift := (h_bc F 𝒢 a₂ L₂ s (𝒜.t (c w)) (κ (c w) / φ * h ⟨w, hw⟩ : V.K) w
          N₁ valuation_compat (fun j => 𝒢.germ_monotone_in_L (by norm_num) le_rfl (by omega) (h_valuation_cond_9 _ j))
          (𝒢.germ_monotone_in_L (by norm_num) le_rfl (by omega) hb) (h_w_lt_one w)).1 _ hF.1 (weighted_monomial_function _ hF.2.1).1
          (fun u hu => 𝒢.germ_monotone_in_L (by norm_num) le_rfl (by omega) (hF.2.2 u hu)) hfr
        have log_height_bound_2 : germ_weight_function (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w)) w =
            -Real.log (w.norm (z.val (κ (c w) / φ * h ⟨w, hw⟩))) - w.mean_log_abs_norm := by
          simp only [germ_weight_function, hw, ↓reduceDIte, ↓reduceIte, hbv, hqv]
        rw [log_height_bound_2]
        exact germ_bound_monotone_subset (fun u hu => bounded_dep_in_phi _ _ (hD ⟨w, hw⟩).2.2 u hu) bilinear_form_add_left_pointwise_product_bilinear_shift
      · have bilinear_form_add_left_pointwise_product_bilinear_shift := (h_bc F 𝒢 a₂ L₂ s (𝒜.t (c w)) (κ (c w) / φ : V.K) w
          N₁ valuation_compat (fun j => 𝒢.germ_monotone_in_L (by norm_num) le_rfl (by omega) (h_valuation_cond_9 _ j))
          (𝒢.germ_monotone_in_L (by norm_num) le_rfl (by omega) hq) (h_w_lt_one w)).2 (weighted_monomial_function 0 (Nat.zero_le _)).2
          ((h_shift_deriv_result.2 (c w) ⟨P.pt, hP _⟩).1 K φ (κ (c w)) hK (hκ _).1).1
        have log_height_bound_2 : germ_weight_function (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w)) w =
            -Real.log (w.norm (z.val (κ (c w) / φ))) := by
          simp only [germ_weight_function, hw, ↓reduceDIte, ↓reduceIte, hqv, mul_one, sub_zero]
        rw [log_height_bound_2]
        refine germ_bound_monotone_subset (fun u hu => ?_) bilinear_form_add_left_pointwise_product_bilinear_shift
        rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact inr_inr_mem_iff _ j
        · exact h_pair_in_s_2 _ j)
  have h_alg_indep_apply : 0 ≤ ∑ i, logHeight₁ (z.val (𝒢.T i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hC := hn.log2_le_level 𝒢.s (show V.dim ≤ g by omega)
  have hS := sz_pos (g + 1 + threshold_power (g + 1) 3)
  have hSB := hn.slope
  generalize size (g + 1 + threshold_power (g + 1) 3) = S at h_bounded_poly hS hSB
  generalize lift_scale_factor N₁ (size (g + 1 + threshold_power (g + 1) 5)) = N₃ at h_bounded_poly hC
  generalize N₁ ^ (𝒢.s + 1) * lift_scale_factor N₁ (size (L₂ + threshold_power a₂ 5)) = N₂ at key hC
  have spectrum_map_comp_4 : 0 ≤ 1 + 2 * Real.log ((N₃ : ℕ) : ℝ) := by positivity
  rw [Nat.cast_mul]
  exact power_max_bound h_f_property_3 key h_bounded_poly h_alg_indep_apply (by exact_mod_cast hS) (by exact_mod_cast hSB) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hC spectrum_map_comp_4

end bounded_height_framework_2.V.height_bound_roth_theorem.germ_weight_and_complexity_bounds
