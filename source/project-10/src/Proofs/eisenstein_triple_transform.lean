module
public import Proofs.newform_cusp_height_bounds
public import Proofs.power_series_modular_sum

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane CongruenceSubgroup ModularForm Function
open scoped MatrixGroups ModularForm

open valuation_height_bounds_4.modular_power_series

private noncomputable def triple_e4_e6_g (G : ℍ → ℂ) (τ : ℍ) : Fin 3 → ℂ :=
  ![ModularForm.E₄ τ, ModularForm.E₆ τ, G τ]

private noncomputable def log_derivative_E_k_power_series (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m =>
    if m = 0 then 1 else -(2 * k / bernoulli k) * (ArithmeticFunction.sigma (k - 1) m : ℚ)

private lemma E_k_log_derivative_convergence {k : ℕ} (hk : 3 ≤ k) (transfer_prop_a : Even k) :
    has_sum_as_power_series 1 (ModularForm.E hk)
      (PowerSeries.map (algebraMap ℚ ℂ) (log_derivative_E_k_power_series k)) := by
  intro τ
  have := ModularForm.hasSum_qExpansion (ModularForm.E hk) one_pos (by simp) τ
  convert this using 2 with m
  rw [EisensteinSeries.E_qExpansion_coeff hk transfer_prop_a m]
  simp only [log_derivative_E_k_power_series, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> push_cast <;> rfl

private lemma cusp_form_square_relation_existence (log_height_rational_bound : weight4_modular_form_polynomial_relation) {M : ℕ} (hM : 5 ≤ M)
    (g : CuspForm (Gamma1 M) 2) (sc_iterate_predicate : ℕ → ℤ) (hbg : ∀ n, (qExpansion 1 g).coeff n = sc_iterate_predicate n)
    (κ : ℂ) (hκ : κ ≠ 0) (bG : ℕ → ℤ)
    (hG : ∀ τ : ℍ, HasSum (fun n : ℕ => (bG n : ℂ) * Periodic.qParam 1 τ ^ n)
      (κ * weight4_eisenstein_series M τ)) :
    ∃ (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ),
      (∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k) ∧
      (∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4) ∧
      (∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (triple_e4_e6_g (fun τ => κ * weight4_eisenstein_series M τ) τ) ≠ 0) ∧
      ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (triple_e4_e6_g (fun τ => κ * weight4_eisenstein_series M τ) τ)) *
        g τ ^ 2 = ∑ β ∈ t, (b β : ℂ) * mono β (triple_e4_e6_g (fun τ => κ * weight4_eisenstein_series M τ) τ) := by
  classical
  set bounded_chart_structure : ℍ → ℂ := fun τ => κ * weight4_eisenstein_series M τ with h_g_le_k
  set g' : ModularForm (Gamma1 M) 2 := CuspForm.toModularFormₗ g
  have hg2 : ∀ τ, (g'.mul g') τ = g τ ^ 2 := fun τ => by
    rw [sq]
    rfl
  obtain ⟨A, B, k, hA, hB, ⟨h_intro_26, g_nonzero_tau⟩, hrel⟩ := log_height_rational_bound M (g'.mul g') hM
  set Q : Fin 3 → PowerSeries ℚ := ![log_derivative_E_k_power_series 4, log_derivative_E_k_power_series 6,
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk bG)] with hQ
  set h_generators : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk sc_iterate_predicate) with h_mem_univ
  set ι : PowerSeries ℚ →+* PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) with hι
  have h_rat_approx : ∀ i, has_sum_as_power_series 1 (fun τ => triple_e4_e6_g bounded_chart_structure τ i) (ι (Q i)) := by
    intro i
    fin_cases i
    · exact E_k_log_derivative_convergence (k := 4) (by norm_num) (by decide)
    · exact E_k_log_derivative_convergence (k := 6) (by norm_num) (by decide)
    · intro τ
      simpa [triple_e4_e6_g, Q, ι, PowerSeries.coeff_map, bounded_chart_structure] using hG τ
  have hgexp : has_sum_as_power_series 1 (g : ℍ → ℂ) (ι h_generators) := by
    intro τ
    have : Fact (IsCusp OnePoint.infty (Gamma1 M : Subgroup (GL (Fin 2) ℝ))) :=
      ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (by simp)⟩
    have := ModularForm.hasSum_qExpansion g one_pos (by simp) τ
    simpa [h_generators, ι, PowerSeries.coeff_map, hbg] using this
  have hmono : ∀ α, has_sum_as_power_series 1 (fun τ => mono α (triple_e4_e6_g bounded_chart_structure τ)) (ι (mono α Q)) := by
    intro α
    rw [sub_map_mono]
    exact has_sum_as_power_series.mono one_pos h_rat_approx α
  have h_finset_sum : ∀ (u : Finset (Fin 3 →₀ ℕ)) (e : (Fin 3 →₀ ℕ) → ℂ),
      has_sum_as_power_series 1 (fun τ => ∑ α ∈ u, e α * mono α (triple_e4_e6_g bounded_chart_structure τ))
        (∑ α ∈ u, PowerSeries.C (e α) * ι (mono α Q)) :=
    fun u e => modular_pred_finset_sum u _ _ fun α _ => (hmono α).has_sum_smul (e α)
  set c : (Fin 3 →₀ ℕ) → ℂ := fun α => A.coeff α / κ ^ α 2 with hc
  set d : (Fin 3 →₀ ℕ) → ℂ := fun β => B.coeff β / κ ^ β 2 with hd
  have heval : ∀ (P : MvPolynomial (Fin 3) ℂ) (τ : ℍ),
      MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, weight4_eisenstein_series M τ] P =
        ∑ α ∈ P.support, P.coeff α / κ ^ α 2 * mono α (triple_e4_e6_g bounded_chart_structure τ) := by
    intro P τ
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [mono, triple_e4_e6_g, bounded_chart_structure, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_pow]
    field_simp
  have h_admissible_representability : (∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q)) * (ι h_generators * ι h_generators) =
      ∑ β ∈ B.support, PowerSeries.C (d β) * ι (mono β Q) := by
    refine has_sum_as_power_series.unique_2 one_pos ((h_finset_sum _ c).mul one_pos (hgexp.mul one_pos hgexp)) ?_
    convert h_finset_sum B.support d using 1
    funext τ
    rw [← heval B τ, ← hrel τ, heval A τ, hg2 τ, sq]
  have h_deg : ∀ n, ∑ α ∈ A.support, c α * (((mono α Q * (h_generators * h_generators)).coeff n : ℚ) : ℂ) =
      ∑ β ∈ B.support, d β * (((mono β Q).coeff n : ℚ) : ℂ) := by
    intro n
    have := congrArg (PowerSeries.coeff n) h_admissible_representability
    simpa [Finset.sum_mul, mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
      map_sum, ι] using this
  have h_poly_coeff_nonneg : ∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q) ≠ 0 := by
    intro h0
    apply g_nonzero_tau
    rw [heval A h_intro_26]
    have h1 := h_finset_sum A.support c h_intro_26
    rw [h0] at h1
    have h2 : HasSum (fun _ : ℕ => (0 : ℂ)) (∑ α ∈ A.support, c α * mono α (triple_e4_e6_g bounded_chart_structure h_intro_26)) := by
      simpa using h1
    exact h2.unique hasSum_zero
  obtain ⟨n0, quadratic_form_real_part_nonnegativity⟩ : ∃ n, (∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q)).coeff n ≠ 0 := by
    by_contra! H
    exact h_poly_coeff_nonneg (PowerSeries.ext fun n => by simpa using H n)
  set v : ℂ := ∑ α ∈ A.support, c α * (((mono α Q).coeff n0 : ℚ) : ℂ) with boolean_component_weight
  have cons_le_sum_pairs : v ≠ 0 := by
    simpa [v, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, ι] using quadratic_form_real_part_nonnegativity
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ ℂ, φ v ≠ 0 := by
    by_contra! H
    exact cons_le_sum_pairs ((Module.forall_dual_apply_eq_zero_iff ℚ v).mp H)
  have h_phi_mul_scalar : ∀ (z : ℂ) (r : ℚ), φ (z * (r : ℂ)) = φ z * r := by
    intro z r
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  set a : (Fin 3 →₀ ℕ) → ℚ := fun α => φ (c α) with ha
  set b : (Fin 3 →₀ ℕ) → ℚ := fun β => φ (d β) with hb
  have h_sum_eq_3 : ∑ α ∈ A.support, PowerSeries.C (a α) * (mono α Q * (h_generators * h_generators)) =
      ∑ β ∈ B.support, PowerSeries.C (b β) * mono β Q := by
    ext n
    have := congrArg φ (h_deg n)
    simp only [map_sum, h_phi_mul_scalar] at this
    simpa [PowerSeries.coeff_C_mul, map_sum, a, b] using this
  have hw : ∀ {P : MvPolynomial (Fin 3) ℂ} {m : ℕ}, P.IsWeightedHomogeneous ![4, 6, 4] m →
      ∀ α ∈ P.support, 4 * α 0 + 6 * α 1 + 4 * α 2 = m := by
    intro P m hP α hα
    have := hP (MvPolynomial.mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, mul_comm] using this
  refine ⟨A.support, B.support, a, b, k, hw hA, hw hB, ?_, ?_⟩
  · by_contra! H
    have h1 : has_sum_as_power_series 1 (fun _ => 0) (∑ α ∈ A.support, PowerSeries.C ((a α : ℚ) : ℂ) *
        ι (mono α Q)) := fun τ => by
      convert h_finset_sum A.support (fun α => (a α : ℂ)) τ using 1
      exact (H τ).symm
    have h0 := congrArg (PowerSeries.coeff n0) (has_sum_as_power_series.maps_to_zero one_pos h1)
    apply hφ
    have h3 : φ v = ∑ α ∈ A.support, a α * (mono α Q).coeff n0 := by
      simp only [v, map_sum, h_phi_mul_scalar, a]
    rw [h3]
    exact_mod_cast (by simpa [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, ι]
      using h0 : ∑ α ∈ A.support, ((a α : ℚ) : ℂ) * (((mono α Q).coeff n0 : ℚ) : ℂ) = 0)
  · intro τ
    have hL := (h_finset_sum A.support (fun α => (a α : ℂ))).mul one_pos (hgexp.mul one_pos hgexp)
    have hR := h_finset_sum B.support (fun β => (b β : ℂ))
    have factorization_eq_2 : (∑ α ∈ A.support, PowerSeries.C ((a α : ℚ) : ℂ) * ι (mono α Q)) * (ι h_generators * ι h_generators) =
        ∑ β ∈ B.support, PowerSeries.C ((b β : ℚ) : ℂ) * ι (mono β Q) := by
      have := congrArg ι h_sum_eq_3
      simpa [map_sum, map_mul, Finset.sum_mul, mul_assoc, ι] using this
    have h1 := hL τ
    rw [factorization_eq_2] at h1
    rw [sq]
    exact h1.unique (hR τ)

private lemma mono_weight_scaling (s : Finset (Fin 3 →₀ ℕ)) (a : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k) (j : ℂ) (x : Fin 3 → ℂ) :
    ∑ α ∈ s, (a α : ℂ) * mono α ![j ^ 4 * x 0, j ^ 6 * x 1, j ^ 4 * x 2] =
      j ^ k * ∑ α ∈ s, (a α : ℂ) * mono α x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [mono_weighted_variables, hs α hα]
  ring

private lemma modular_form_sl2z_transformation {k : ℤ} (f : ModularForm 𝒮ℒ k)
    (γ : SL(2, ℤ)) (τ : ℍ) : f (γ • τ) = denom γ τ ^ k * f τ :=
  SlashInvariantForm.slash_action_eqn'' f (γ := Matrix.SpecialLinearGroup.mapGL ℝ γ)
    (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ

private lemma triple_sl2z_transformation (G : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    triple_e4_e6_g G (γ • τ) = ![denom γ τ ^ 4 * triple_e4_e6_g (G ∣[(4 : ℤ)] γ) τ 0,
      denom γ τ ^ 6 * triple_e4_e6_g (G ∣[(4 : ℤ)] γ) τ 1,
      denom γ τ ^ 4 * triple_e4_e6_g (G ∣[(4 : ℤ)] γ) τ 2] := by
  have hd := denom_ne_zero γ τ
  have h4 := modular_form_sl2z_transformation ModularForm.E₄ γ τ
  have reduction_coordinate_height_dichotomy := modular_form_sl2z_transformation ModularForm.E₆ γ τ
  have hG : (G ∣[(4 : ℤ)] γ) τ = G (γ • τ) * denom γ τ ^ (-4 : ℤ) := SL_slash_apply _ _ _
  generalize denom γ τ = j at hd h4 reduction_coordinate_height_dichotomy hG
  ext m
  fin_cases m
  · simpa [triple_e4_e6_g] using h4
  · simpa [triple_e4_e6_g] using reduction_coordinate_height_dichotomy
  · simp only [triple_e4_e6_g, Fin.reduceFinMk, Matrix.cons_val]
    rw [hG, zpow_neg]
    field_simp

private lemma monomial_relation_under_slash (g G : ℍ → ℂ) (γ : SL(2, ℤ)) (c : ℂ)
    (hg : g ∣[(2 : ℤ)] γ = c • g)
    (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k)
    (ht : ∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4)
    (hrel : ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (triple_e4_e6_g G τ)) * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (triple_e4_e6_g G τ)) (τ : ℍ) :
    (∑ α ∈ s, (a α : ℂ) * mono α (triple_e4_e6_g (G ∣[(4 : ℤ)] γ) τ)) * c ^ 2 * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (triple_e4_e6_g (G ∣[(4 : ℤ)] γ) τ) := by
  have hd := denom_ne_zero γ τ
  have h1 := hrel (γ • τ)
  have h_mem_graded_ideal : (g ∣[(2 : ℤ)] γ) τ = g (γ • τ) * denom γ τ ^ (-2 : ℤ) := SL_slash_apply _ _ _
  rw [hg] at h_mem_graded_ideal
  rw [triple_sl2z_transformation, mono_weight_scaling s a k hs, mono_weight_scaling t b (k + 4) ht] at h1
  generalize denom γ τ = j at hd h1 h_mem_graded_ideal
  simp only [Pi.smul_apply, smul_eq_mul, zpow_neg] at h_mem_graded_ideal
  have h_g_smul_eq : g (γ • τ) = j ^ 2 * (c * g τ) := by
    rw [h_mem_graded_ideal]
    field_simp
  rw [h_g_smul_eq] at h1
  have hj : j ^ (k + 4) ≠ 0 := pow_ne_zero _ hd
  apply mul_left_cancel₀ hj
  rw [← h1]
  ring

private lemma monomial_relation_under_T_power {M N : ℕ} (g : CuspForm (Gamma1 M) 2) (G : ℍ → ℂ) (z : ℂ)
    (hg : (g : ℍ → ℂ) ∣[(2 : ℤ)] lower_unipotent_matrix_valuation_height_bounds_5_3 N = z • (g : ℍ → ℂ))
    (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k)
    (ht : ∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4)
    (hrel : ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (triple_e4_e6_g G τ)) * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (triple_e4_e6_g G τ)) (i : ℕ) :
    (∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (triple_e4_e6_g (G ∣[(4 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ i)) τ)) *
      (z ^ i) ^ 2 * g τ ^ 2 =
        ∑ β ∈ t, (b β : ℂ) * mono β (triple_e4_e6_g (G ∣[(4 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ i)) τ)) ∧
    ((∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (triple_e4_e6_g G τ) ≠ 0) →
      ∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (triple_e4_e6_g (G ∣[(4 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ i)) τ) ≠ 0) := by
  have hgi : ∀ n : ℕ, (g : ℍ → ℂ) ∣[(2 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ n) = z ^ n • (g : ℍ → ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, SlashAction.slash_mul, ih, SL_smul_slash, hg, smul_smul, pow_succ]
  refine ⟨monomial_relation_under_slash g G _ _ (hgi i) s t a b k hs ht hrel, ?_⟩
  rintro ⟨τ₀, h_tau0_nonneg⟩
  refine ⟨(lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ i)⁻¹ • τ₀, fun h0 => h_tau0_nonneg ?_⟩
  have := triple_sl2z_transformation G (lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ i) ((lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ i)⁻¹ • τ₀)
  rw [smul_inv_smul] at this
  rw [this, mono_weight_scaling s a k hs, h0, mul_zero]

private lemma monomial_power_series_convergence {h : ℝ} (hh : 0 < h) {G : ℍ → ℂ} {c : Fin 3 → PowerSeries ℂ}
    (h0 : has_sum_as_power_series h ModularForm.E₄ (c 0)) (h1 : has_sum_as_power_series h ModularForm.E₆ (c 1))
    (h2 : has_sum_as_power_series h G (c 2)) (s : Finset (Fin 3 →₀ ℕ)) (a : (Fin 3 →₀ ℕ) → ℚ) :
    has_sum_as_power_series h (fun τ => ∑ α ∈ s, (a α : ℂ) * mono α (triple_e4_e6_g G τ))
      (∑ α ∈ s, PowerSeries.C (a α : ℂ) * mono α c) := by
  refine modular_pred_finset_sum s _ _ fun α _ => ?_
  have hF : ∀ j, has_sum_as_power_series h (![⇑ModularForm.E₄, ⇑ModularForm.E₆, G] j) (c j) := by
    intro j; fin_cases j <;> assumption
  refine ((has_sum_as_power_series.mono hh hF α).has_sum_smul (a α : ℂ)).congr fun τ => ?_
  congr 2
  funext j; fin_cases j <;> rfl

theorem implies_cusp_form_divisor_constraint_valuation_height_bounds_5_3 : implies_cusp_form_divisor_constraint_valuation_height_bounds_5_2 := by
  intro log_height_rational_bound exp_nilpotent_intertiner M h _ g b t h_le_maximal h_last_4 hg0 hb h_upper_unipotent_eq u
  rcases Nat.lt_or_ge h 2 with h1 | h2
  · have : h = 1 := by have := NeZero.pos h; omega
    subst this
    exact Subsingleton.elim _ _
  obtain ⟨κ, hκ, hE⟩ := exp_nilpotent_intertiner
  obtain ⟨bG, r, hG, hS⟩ := hE M h h_le_maximal (by omega)
  have h_total_coeff_degree : 5 ≤ M := by have := Nat.div_le_self M h; omega
  obtain ⟨s, tt, a, tower_function_growth_tower_construction, k, hs, ht, kernel_nonzero, hrel⟩ := cusp_form_square_relation_existence log_height_rational_bound h_total_coeff_degree g b hb κ hκ bG hG
  set N := M / h with hN
  set quasi_regular_sequence : ℍ → ℂ := fun τ => κ * weight4_eisenstein_series M τ with hGf
  have h_valuation_subring : (0 : ℝ) < h := by exact_mod_cast NeZero.pos h
  have hpos : 0 < h := NeZero.pos h
  have h_quasi_regular_eq : ∀ (i : ℕ) (τ : ℍ), (quasi_regular_sequence ∣[(4 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ i)) τ =
      κ * (weight4_eisenstein_series M ∣[(4 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ i)) τ := by
    intro i τ
    have : quasi_regular_sequence = κ • weight4_eisenstein_series M := rfl
    rw [this, SL_smul_slash]
    rfl
  let S : ℕ → PowerSeries ℂ := fun i => PowerSeries.mk fun n =>
    ∑ d : ZMod h, (r n (i * d) : ℂ) * ZMod.stdAddChar d
  have h_sum_exp_product : ∀ i : ℕ, i.Coprime h → has_sum_as_power_series h (quasi_regular_sequence ∣[(4 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ i)) (S i) := by
    intro i hi τ
    simpa [S, h_quasi_regular_eq, PowerSeries.coeff_mk] using hS i hi τ
  let wirtinger_coefficients : PowerSeries ℚ := power_series_nth_root h (log_derivative_E_k_power_series 4)
  let polynomial_height_bounds_2 : PowerSeries ℚ := power_series_nth_root h (log_derivative_E_k_power_series 6)
  have weight_decomp_proximity : has_sum_as_power_series h ModularForm.E₄ (PowerSeries.map (algebraMap ℚ ℂ) wirtinger_coefficients) := by
    simpa [wirtinger_coefficients, power_series_nth_root_map_commutes] using (E_k_log_derivative_convergence (k := 4) (by norm_num) (by decide)).power_series_nth_root hpos
  have h_six_le_e : has_sum_as_power_series h ModularForm.E₆ (PowerSeries.map (algebraMap ℚ ℂ) polynomial_height_bounds_2) := by
    simpa [polynomial_height_bounds_2, power_series_nth_root_map_commutes] using (E_k_log_derivative_convergence (k := 6) (by norm_num) (by decide)).power_series_nth_root hpos
  have : Fact (IsCusp OnePoint.infty (Gamma1 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (by simp)⟩
  have hg1 : has_sum_as_power_series 1 g (qExpansion 1 g) := fun τ =>
    ModularForm.hasSum_qExpansion g one_pos (by simp) τ
  let matrix_entrywise_norm_bound_p_adic_valuation_galois_2 : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk b)
  have h_b_ne_zero : PowerSeries.map (algebraMap ℚ ℂ) matrix_entrywise_norm_bound_p_adic_valuation_galois_2 = qExpansion 1 g := by
    ext n
    simp [matrix_entrywise_norm_bound_p_adic_valuation_galois_2, hb]
  let ps_divide_coeff : PowerSeries ℚ := power_series_nth_root h (matrix_entrywise_norm_bound_p_adic_valuation_galois_2 * matrix_entrywise_norm_bound_p_adic_valuation_galois_2)
  let mapped_series : PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) ps_divide_coeff
  have hg2 : has_sum_as_power_series h (fun τ => g τ ^ 2) mapped_series := by
    have := ((hg1.mul one_pos hg1).power_series_nth_root hpos).congr fun τ => (sq (g τ)).symm
    simpa [mapped_series, ps_divide_coeff, power_series_nth_root_map_commutes, h_b_ne_zero] using this
  have term_obpbsh : mapped_series ≠ 0 := by
    have hq : qExpansion 1 g ≠ 0 := by
      intro h0
      apply hg0
      ext τ
      simpa [h0] using (hg1 τ).tsum_eq.symm
    simp only [mapped_series, ps_divide_coeff, power_series_nth_root_map_commutes, map_mul, h_b_ne_zero]
    exact power_series_nth_root_ne_zero hpos (mul_ne_zero hq hq)
  let V : (ZMod h)ˣ → Fin 3 → PowerSeries ℂ := fun w =>
    ![PowerSeries.map (algebraMap ℚ ℂ) wirtinger_coefficients, PowerSeries.map (algebraMap ℚ ℂ) polynomial_height_bounds_2,
      S ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val]
  let X : (ZMod h)ˣ → PowerSeries ℂ := fun w =>
    ∑ α ∈ s, PowerSeries.C (a α : ℂ) * mono α (V w)
  let Y : (ZMod h)ˣ → PowerSeries ℂ := fun w =>
    ∑ β ∈ tt, PowerSeries.C (tower_function_growth_tower_construction β : ℂ) * mono β (V w)
  have hz : ∀ (x : ZMod h) (n : ℕ), ZMod.stdAddChar x ^ n = ZMod.stdAddChar ((n : ZMod h) * x) :=
    fun x n => by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hB : ∀ w : (ZMod h)ˣ,
      X w * PowerSeries.C (ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h))) * mapped_series -
        Y w = 0 := by
    intro w
    obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val := ⟨_, rfl⟩
    have hcop : i.Coprime h := hi ▸ ZMod.val_coe_unit_coprime _
    obtain ⟨h_alg_extension_eq, -⟩ := monomial_relation_under_T_power g quasi_regular_sequence (ZMod.stdAddChar t) h_upper_unipotent_eq s tt a tower_function_growth_tower_construction k hs ht hrel i
    have coeff_zero_ne := h_sum_exp_product i hcop
    subst hi
    have hX := monomial_power_series_convergence (c := V w) h_valuation_subring weight_decomp_proximity h_six_le_e coeff_zero_ne s a
    have hY := monomial_power_series_convergence (c := V w) h_valuation_subring weight_decomp_proximity h_six_le_e coeff_zero_ne tt tower_function_growth_tower_construction
    have z_decomposition : (ZMod.stdAddChar t ^ ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val) ^ 2 =
        ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h)) := by
      rw [← pow_mul, hz]
      congr 1
      push_cast [ZMod.natCast_val, ZMod.cast_id]
      ring
    have hc := has_asymptotic_expansion_const (h : ℝ) ((ZMod.stdAddChar t ^ ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val) ^ 2)
    rw [z_decomposition] at hc
    have cubic_diophantine_bound_for_helper_fn := ((hX.mul h_valuation_subring hc).mul h_valuation_subring hg2).sub_2 hY
    have h0 : has_sum_as_power_series h (fun _ => 0)
        (X w * PowerSeries.C (ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h))) * mapped_series -
          Y w) :=
      cubic_diophantine_bound_for_helper_fn.congr fun τ => by
        have := h_alg_extension_eq τ
        rw [z_decomposition] at this
        rw [this, sub_self]
    exact has_sum_as_power_series.maps_to_zero h_valuation_subring h0
  let CP : PowerSeries ℚ →+* PowerSeries (Polynomial ℚ) := PowerSeries.map Polynomial.C
  let T : PowerSeries (Polynomial ℚ) := PowerSeries.mk fun n =>
    ∑ d : ZMod h, Polynomial.C (r n d) * Polynomial.X ^ d.val
  let kernel_vector_condition : Fin 3 → PowerSeries (Polynomial ℚ) := ![CP wirtinger_coefficients, CP polynomial_height_bounds_2, T]
  let Φ : PowerSeries (Polynomial ℚ) :=
    (∑ α ∈ s, PowerSeries.C (Polynomial.C (a α)) * mono α kernel_vector_condition) *
      PowerSeries.C (Polynomial.X ^ (2 * t).val) * CP ps_divide_coeff -
    ∑ β ∈ tt, PowerSeries.C (Polynomial.C (tower_function_growth_tower_construction β)) * mono β kernel_vector_condition
  let ev : (ZMod h)ˣ → PowerSeries (Polynomial ℚ) →+* PowerSeries ℂ := fun w =>
    PowerSeries.map (Polynomial.aeval (ZMod.stdAddChar (w : ZMod h))).toRingHom
  have h_ratfunc_eval_pair : ∀ w (Q : PowerSeries ℚ), ev w (CP Q) = PowerSeries.map (algebraMap ℚ ℂ) Q := by
    intro w Q
    ext n
    simp [ev, CP]
  have h_ev_eq : ∀ w, (fun j => ev w (kernel_vector_condition j)) = V w := by
    intro w
    funext j
    fin_cases j
    · exact h_ratfunc_eval_pair w wirtinger_coefficients
    · exact h_ratfunc_eval_pair w polynomial_height_bounds_2
    · ext n
      simp only [ev, kernel_vector_condition, T, V, S, PowerSeries.coeff_map]
      simp [map_sum, zmod_additive_char_substitution]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ w, ev w Φ =
      X w * PowerSeries.C (ZMod.stdAddChar (2 * t * (w : ZMod h))) * mapped_series - Y w := by
    intro w
    have h_ev_const : ∀ q : ℚ, ev w (PowerSeries.C (Polynomial.C q)) = PowerSeries.C (q : ℂ) := by
      intro q
      simp only [ev, PowerSeries.map_C]
      congr 1
      simp
    have h_eventually_eq_neg_imag : ev w (PowerSeries.C (Polynomial.X ^ (2 * t).val)) =
        PowerSeries.C (ZMod.stdAddChar (2 * t * (w : ZMod h))) := by
      simp only [ev, PowerSeries.map_C]
      congr 1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X]
      rw [hz, ZMod.natCast_zmod_val, mul_comm]
    simp only [Φ, map_sub, map_mul, map_sum, sub_map_mono, h_ev_eq, h_ratfunc_eval_pair, h_ev_const, h_eventually_eq_neg_imag, X, Y, mapped_series]
  have h_eventually_in_poly : ev 1 Φ = 0 := by
    rw [homogeneous_form_eval_diophantine_approximation_main_2]
    simpa using hB 1
  have ev_submodule_eq_one : ∀ w, ev w Φ = 0 := by
    intro w
    ext n
    have h1 := congrArg (PowerSeries.coeff n) h_eventually_in_poly
    simp only [ev, PowerSeries.coeff_map, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Units.val_one] at h1 ⊢
    exact zmod_char_vanishing_independent_of_unit h1 w
  have key := (homogeneous_form_eval_diophantine_approximation_main_2 u).symm.trans (ev_submodule_eq_one u)
  have graded_eigenvector_fixed := hB u
  have h_det_unit : X u ≠ 0 := by
    obtain ⟨-, hne'⟩ := monomial_relation_under_T_power g quasi_regular_sequence (ZMod.stdAddChar t) h_upper_unipotent_eq s tt a tower_function_growth_tower_construction k hs ht hrel
      ((u⁻¹ : (ZMod h)ˣ) : ZMod h).val
    obtain ⟨sc_inv_lam_pow_le_one, hτ1⟩ := hne' kernel_nonzero
    exact (monomial_power_series_convergence (c := V u) h_valuation_subring weight_decomp_proximity h_six_le_e (h_sum_exp_product _ (ZMod.val_coe_unit_coprime _)) s a).ne_zero_of_equiv
      hτ1
  have hdiff : X u * mapped_series * (PowerSeries.C (ZMod.stdAddChar (2 * t * (u : ZMod h))) -
      PowerSeries.C (ZMod.stdAddChar (2 * t * ((u⁻¹ : (ZMod h)ˣ) : ZMod h)))) = 0 := by
    linear_combination key - graded_eigenvector_fixed
  rcases mul_eq_zero.mp hdiff with h0 | h0
  · exact absurd h0 (mul_ne_zero h_det_unit term_obpbsh)
  · have h1 := congrArg (PowerSeries.coeff 0) (sub_eq_zero.mp h0)
    simp only [PowerSeries.coeff_zero_C] at h1
    have h2 := ZMod.injective_stdAddChar h1
    have hu : ((u⁻¹ : (ZMod h)ˣ) : ZMod h) * u = 1 := Units.inv_mul u
    calc 2 * t * ((u : ZMod h) ^ 2 - 1)
        = (2 * t * (u : ZMod h) - 2 * t * ((u⁻¹ : (ZMod h)ˣ) : ZMod h)) * u := by
          linear_combination (2 * t) * hu
      _ = 0 := by rw [h2, sub_self, zero_mul]

end valuation_height_bounds_4
