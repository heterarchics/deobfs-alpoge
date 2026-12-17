import Proofs.discriminant_height_main

noncomputable section

open Metric Set

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem cover_has_partition_of_unity (U : structure_with_polynomial_data X n) : U.degree_d_covering id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ _, isOpen_univ, isOpen_univ, (Homeomorph.prodPUnit (univ : Set X)).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private theorem structure_with_polynomial_data.transition_composition_preserves_holomorphic (f_is_additive : entropy_admissibility) {U V : structure_with_polynomial_data X n} {J : X → ℂ} (hU : U.connected_branch_chart)
    (hV : U.graded_automorphism V J) {f : X → ℂ} (hf : U.monodromy_around_circle f) : V.monodromy_around_circle f :=
  ((f_is_additive.change n X U V J hU hV).2.2.2 X id 1 (cover_has_partition_of_unity U)).2.1 f hf

private theorem norm_one_lower_bound {d : ℕ} (w : lifting_data_valuation_ring_axioms d) (l : Fin d) (h : w l = 1) : 1 ≤ squared_norm_sum_main_multivariable_approximation w := by
  unfold main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation
  calc (1 : ℝ) = ‖w l‖ ^ 2 := by simp [h]
    _ ≤ ∑ i, ‖w i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ l)

private theorem norm_squared_upper_bound_discriminant_height_main {d : ℕ} (w : lifting_data_valuation_ring_axioms d) {C : ℝ} (h : ‖w‖ ≤ C) : squared_norm_sum_main_multivariable_approximation w ≤ d * C ^ 2 := by
  unfold main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation
  calc ∑ i, ‖w i‖ ^ 2 ≤ ∑ _i : Fin d, C ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm w i).trans h) 2
    _ = d * C ^ 2 := by simp

private theorem sum_sq_norms_smul {d : ℕ} (t : ℂ) (w : lifting_data_valuation_ring_axioms d) : squared_norm_sum_main_multivariable_approximation (t • w) = ‖t‖ ^ 2 * squared_norm_sum_main_multivariable_approximation w := by
  simp only [main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem log_norm_power (s : ℂ) (m : ℤ) : Real.log (‖s ^ m‖ ^ 2) = m * Real.log (‖s‖ ^ 2) := by
  rw [Real.log_pow, Real.log_pow, norm_zpow, Real.log_zpow]
  push_cast
  ring

private theorem log_norm_product {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    Real.log (‖s * t‖ ^ 2) = Real.log (‖s‖ ^ 2) + Real.log (‖t‖ ^ 2) := by
  rw [norm_mul, mul_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hs))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr ht))]

theorem main_result_9 : combining_implies_opaque := by
  intro f_is_additive n d N c X _ U y κ T σ a hU hy hA v
  have mod := f_is_additive.weakly_differentiable_of_norm_bounded n X U hU.1
  have mem : ∀ {B : X → ℝ}, U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B → B ∈ Submodule.span ℝ {B | U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B} :=
    fun h => Submodule.subset_span h
  have hα : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds U.α := mod.2.2.2.2.2.2.1
  have hψ : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (eval_at_gen_hom y) := ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ =>
    ⟨lt_of_lt_of_le one_pos (norm_one_lower_bound (y x) 1 (hy.2.1 x).2.2), rfl⟩⟩
  have hκ : κ ∈ Submodule.span ℝ {B | U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B} := by
    have := Submodule.sub_mem _ (mem hA.free) (Submodule.smul_mem _ (c : ℝ) (mem hα))
    simpa using this
  have h_cong_lift : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (U.bounded_hull y κ v) :=
    add_mem (add_mem (Submodule.smul_mem _ _ (mem hα)) (Submodule.smul_mem _ _ (mem hψ)))
      (Submodule.smul_mem _ _ hκ)
  refine ⟨h_cong_lift, (mod.2.2.2.2.2.2.2.2 _ h_cong_lift).1, fun γ => ?_⟩
  obtain ⟨hch, -, threshold_bound_2⟩ := hA.covers.1 γ
  obtain ⟨C₁, h₁⟩ := hA.local_equation_def γ
  obtain ⟨C₃, h₃⟩ := hA.canonical γ
  obtain ⟨l, Y, C₂, -, hY, h_kappa_prop⟩ := hA.monomial γ
  have hσ : DifferentiableOn ℂ (σ γ ∘ (T γ).ι) (T γ).image_subring :=
    structure_with_polynomial_data.transition_composition_preserves_holomorphic f_is_additive hU hch (hA.V_smoothness_transfer γ) _ _ threshold_bound_2
  have opaque_theorem_in_namespace_Y : DifferentiableOn ℂ ((fun x => y x l) ∘ (T γ).ι) (T γ).image_subring :=
    (hch.2.2.2.1 _ (hy.2.2 l)).1 _ _ threshold_bound_2
  have left_kernel_of_one_minus_eps : DifferentiableOn ℂ ((T γ).J ∘ (T γ).ι) (T γ).image_subring := hch.2.2.2.2.1.1 _ _ threshold_bound_2
  have denominator_ne_zero_x : Differentiable ℂ (grid_point (a γ) : lifting_data_valuation_ring_axioms n → ℂ) := by
    unfold grid_point
    fun_prop
  have grid_point_nonvanishing : ∀ ζ ∈ (T γ).image_subring, grid_point (a γ) ζ ≠ 0 := fun ζ hζ => (div_ne_zero_iff.mp (h₃ ζ hζ).1).2
  have hu : DifferentiableOn ℂ (fun ζ => (T γ).J ((T γ).ι ζ) / grid_point (a γ) ζ) (T γ).image_subring :=
    (left_kernel_of_one_minus_eps.mul (denominator_ne_zero_x.differentiableOn.inv grid_point_nonvanishing)).congr fun ζ _ => by simp [div_eq_mul_inv]
  have h_vanishing_nonzero : ∀ ζ ∈ (T γ).image_subring, y ((T γ).ι ζ) l ≠ 0 ∧ Y ζ l = 1 := by
    intro ζ hζ
    have h1 := congrFun (hY ζ hζ) 1
    have hl := congrFun (hY ζ hζ) l
    simp only [Pi.smul_apply, smul_eq_mul, (hy.2.1 _).2.2] at h1 hl
    have kernel_nonzero : y ((T γ).ι ζ) l ≠ 0 := fun h0 => by simp [h0] at h1
    exact ⟨kernel_nonzero, by
      have : y ((T γ).ι ζ) l * 1 = y ((T γ).ι ζ) l * Y ζ l := by rw [mul_one]; exact hl
      exact (mul_left_cancel₀ kernel_nonzero this).symm⟩
  set B₂ := Real.log ((d + 2 : ℕ) * C₂ ^ 2)
  have h₂ : ∀ ζ ∈ (T γ).image_subring, |eval_at_gen_hom y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2)| ≤ B₂ := by
    intro ζ hζ
    obtain ⟨kernel_nonzero, h_r_bound_le_qy⟩ := h_vanishing_nonzero ζ hζ
    have hpos : 0 < squared_norm_sum_main_multivariable_approximation (Y ζ) := lt_of_lt_of_le one_pos (norm_one_lower_bound _ l h_r_bound_le_qy)
    have complex_sign_to_zmod2 : eval_at_gen_hom y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2) = Real.log (squared_norm_sum_main_multivariable_approximation (Y ζ)) := by
      have hn : squared_norm_sum_main_multivariable_approximation (y ((T γ).ι ζ)) = ‖y ((T γ).ι ζ) l‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (Y ζ) := by rw [← sum_sq_norms_smul, ← hY ζ hζ]
      rw [eval_at_gen_hom, hn, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr kernel_nonzero)) hpos.ne']
      ring
    rw [complex_sign_to_zmod2, abs_of_nonneg (Real.log_nonneg (norm_one_lower_bound _ l h_r_bound_le_qy))]
    exact Real.log_le_log hpos (norm_squared_upper_bound_discriminant_height_main _ (h_kappa_prop ζ hζ.1).1)
  refine ⟨fun ζ => σ γ ((T γ).ι ζ) ^ v.1 * y ((T γ).ι ζ) l ^ v.2.1 *
      ((T γ).J ((T γ).ι ζ) / grid_point (a γ) ζ) ^ v.2.2, ?_, |(v.1 : ℝ)| * C₁ + |(v.2.1 : ℝ)| * B₂ + |(v.2.2 : ℝ)| * C₃,
    fun ζ hζ => ?_⟩
  · exact ((hσ.zpow (Or.inl fun ζ hζ => (h₁ ζ hζ).1)).mul (opaque_theorem_in_namespace_Y.zpow (Or.inl fun ζ hζ => (h_vanishing_nonzero ζ hζ).1))).mul
      (hu.zpow (Or.inl fun ζ hζ => (h₃ ζ hζ).1))
  obtain ⟨hs, e₁⟩ := h₁ ζ hζ
  obtain ⟨hu0, e₃⟩ := h₃ ζ hζ
  have ht := (h_vanishing_nonzero ζ hζ).1
  have e₂ := h₂ ζ hζ
  simp only [Function.comp_apply] at hs e₁
  refine ⟨mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hs) (zpow_ne_zero _ ht)) (zpow_ne_zero _ hu0), ?_⟩
  rw [log_norm_product (mul_ne_zero (zpow_ne_zero _ hs) (zpow_ne_zero _ ht)) (zpow_ne_zero _ hu0),
    log_norm_product (zpow_ne_zero _ hs) (zpow_ne_zero _ ht), log_norm_power, log_norm_power, log_norm_power]
  simp only [structure_with_polynomial_data.bounded_hull, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc _ = |(v.1 : ℝ) * (U.α ((T γ).ι ζ) - Real.log (‖σ γ ((T γ).ι ζ)‖ ^ 2)) +
        (v.2.1 : ℝ) * (eval_at_gen_hom y ((T γ).ι ζ) - Real.log (‖y ((T γ).ι ζ) l‖ ^ 2)) +
        (v.2.2 : ℝ) * (κ ((T γ).ι ζ) - Real.log (‖(T γ).J ((T γ).ι ζ) / grid_point (a γ) ζ‖ ^ 2))| := by
        congr 1; ring
    _ ≤ _ := by
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      gcongr

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
