module
public import Proofs.theta_transformation_psd

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem eval_invariant_under_rational_scaling {M M' : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : derivation_rank_kernel_structure g M) (c' : derivation_rank_kernel_structure g M')
    (h1 : ∀ j, ((c.1 j : ℕ) : ℂ) / M = ((c'.1 j : ℕ) : ℂ) / M')
    (h2 : ∀ j, ((c.2 j : ℕ) : ℂ) / M = ((c'.2 j : ℕ) : ℂ) / M') :
    theta_series_zero_linear_term M τ c = theta_series_zero_linear_term M' τ c' := by
  unfold theta_series_zero_linear_term theta_series_with_shift_gaussian_theta_transformations_3
  simp only [h1, h2]

private theorem homogeneous_independent_card_bound (hF : fourier_approximation_existence_gaussian_theta_transformations_3) (hC : psd_matrix_counting_bound)
    (hV : vanishing_via_approximation) (g M : ℕ) (h2 : 2 ∣ M) (hM : 0 < M) :
    ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ (ι : Type) [Fintype ι]
      (v : ι → MvPolynomial (derivation_rank_kernel_structure g M) ℂ), (∀ i, (v i).IsHomogeneous k) →
      LinearIndependent ℂ (fun i => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} =>
        eval (theta_series_zero_linear_term M τ.1) (v i)) →
      (Fintype.card ι : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  obtain ⟨L, hL, Φ, prop_17, field_element_property, -, -⟩ := hF g M hM
  obtain ⟨ρ, hρ⟩ := hV g M h2 hM L hL
  obtain ⟨C, range_bdd_above⟩ := hC g
  set n := g * (g + 1) / 2
  set Z : Finset (derivation_rank_kernel_structure g M → ℂ) :=
    Fintype.piFinset fun _ => (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset
  set R : ℕ := Fintype.card (Equiv.Perm (derivation_rank_kernel_structure g M)) * Z.card
  refine ⟨R * (|C| * max ρ 0 + 1) ^ n, fun k hk ι _ v ratio_le_sum_cross hli => ?_⟩
  set X : ℝ := max ρ 0 * k with h_ratio_quantity_eq
  have h_log_height_nonneg_4 : 0 ≤ X := by positivity
  obtain ⟨S, hS, h_encard_le_card⟩ := range_bdd_above X h_log_height_nonneg_4
  set I := (Finset.univ : Finset (Equiv.Perm (derivation_rank_kernel_structure g M))) ×ˢ Z ×ˢ S
  let sub : Equiv.Perm (derivation_rank_kernel_structure g M) → (derivation_rank_kernel_structure g M → ℂ) →
      MvPolynomial (derivation_rank_kernel_structure g M) ℂ →ₐ[ℂ] MvPolynomial (derivation_rank_kernel_structure g M) ℂ :=
    fun σ ζ => bind₁ fun c => MvPolynomial.C (ζ c) * MvPolynomial.X (σ c)
  let Λ : (ι → ℂ) →ₗ[ℂ] (I → ℂ) := LinearMap.pi fun i : I =>
    LinearMap.proj i.1.2.2 ∘ₗ Φ ∘ₗ (rename Sum.inl).toLinearMap ∘ₗ
      (sub i.1.1 i.1.2.1).toLinearMap ∘ₗ Fintype.linearCombination ℂ v
  have hcard : Fintype.card ι ≤ I.card := by
    by_contra hlt
    rw [not_le] at hlt
    have existence_of_differentiable_determinant_function : LinearMap.ker Λ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hlt)
    obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp existence_of_differentiable_determinant_function
    apply ha0
    set G := ∑ j, a j • v j with h_zero
    have hG : G.IsHomogeneous k :=
      (mem_homogeneousSubmodule _ _).mp (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (ratio_le_sum_cross j)))
    have h_homogeneous_in_set := hρ k G hk hG (by
      intro σ ζ hζ
      have morphism_evaluation_at_points : ζ ∈ Z := by
        rw [Fintype.mem_piFinset]
        intro c
        rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by positivity)]
        exact hζ c
      refine ⟨Φ (rename Sum.inl (sub σ ζ G)), fun T hT => ⟨prop_17 _ _ hT, ?_⟩,
        fun τ hτ => ?_⟩
      · by_contra hlt
        rw [not_le] at hlt
        apply hT
        have pred_trace : (diagonal_sum_gaussian_theta_transformations_2 T : ℝ) ≤ X :=
          hlt.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        have hmem : (σ, ζ, T) ∈ I := by
          simp only [I, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨morphism_evaluation_at_points, hS T (prop_17 _ _ hT) pred_trace⟩
        have := congrFun (LinearMap.mem_ker.mp ha) ⟨(σ, ζ, T), hmem⟩
        simpa [Λ, Fintype.linearCombination_apply, h_zero] using this
      · have := field_element_property (rename Sum.inl (sub σ ζ G)) τ hτ
        rw [aeval_rename] at this
        convert this using 1
        simp only [sub, aeval_bind₁, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self,
          RingHom.id_apply]
        rfl)
    have hsum : ∑ j, a j • (fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} =>
        eval (theta_series_zero_linear_term M τ.1) (v j)) = 0 := by
      funext τ
      have := h_homogeneous_in_set τ.1 τ.2
      simpa [h_zero, map_sum] using this
    funext j
    exact (Fintype.linearIndependent_iff.mp hli) a hsum j
  have h_card_bound_19 : (I.card : ℝ) ≤ R * (C * X + 1) ^ n := by
    simp only [I, Finset.card_product, Finset.card_univ, R]
    push_cast
    rw [mul_assoc]
    gcongr
  have house_pow_le_pow_house : (C * X + 1) ^ n ≤ ((|C| * max ρ 0 + 1) * k) ^ n := by
    have h1 : (C * X + 1) ^ n ≤ |C * X + 1| ^ n := by
      rw [← abs_pow]
      exact le_abs_self _
    refine h1.trans (pow_le_pow_left₀ (abs_nonneg _) ?_ n)
    have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc |C * X + 1| ≤ |C| * X + 1 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg h_log_height_nonneg_4, abs_one]
      _ = (|C| * max ρ 0) * k + 1 := by rw [h_ratio_quantity_eq]; ring
      _ ≤ (|C| * max ρ 0 + 1) * k := by
          have : 0 ≤ |C| * max ρ 0 := by positivity
          nlinarith
  calc (Fintype.card ι : ℝ) ≤ I.card := by exact_mod_cast hcard
    _ ≤ R * (C * X + 1) ^ n := h_card_bound_19
    _ ≤ R * ((|C| * max ρ 0 + 1) * k) ^ n := by gcongr
    _ = R * (|C| * max ρ 0 + 1) ^ n * (k : ℝ) ^ n := by rw [mul_pow]; ring
private theorem exists_even_denominator_embedding (g M : ℕ) :
    ∃ M' : ℕ, 2 ∣ M' ∧ 0 < M' ∧ ∃ e : derivation_rank_kernel_structure g M → derivation_rank_kernel_structure g M',
      ∀ τ c, theta_series_zero_linear_term M' τ (e c) = theta_series_zero_linear_term M τ c := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨2, dvd_rfl, two_pos, fun c => (fun j => (c.1 j).elim0, fun j => (c.2 j).elim0),
      fun τ c => (eval_invariant_under_rational_scaling τ c _ (fun j => (c.1 j).elim0)
        (fun j => (c.2 j).elim0)).symm⟩
  · refine ⟨2 * M, dvd_mul_right _ _, by omega,
      fun c => (fun j => ⟨2 * c.1 j, by have := (c.1 j).isLt; omega⟩,
        fun j => ⟨2 * c.2 j, by have := (c.2 j).isLt; omega⟩), fun τ c => ?_⟩
    refine (eval_invariant_under_rational_scaling τ c _ (fun j => ?_) (fun j => ?_)).symm <;>
    · push_cast
      rw [mul_div_mul_left _ _ two_ne_zero]

theorem main_result_17 : conjecture_B_fourier_approximation_chain := by
  intro hF hC hV g M
  obtain ⟨M', h2, hM', e, he⟩ := exists_even_denominator_embedding g M
  obtain ⟨K, hK⟩ := homogeneous_independent_card_bound hF hC hV g M' h2 hM'
  refine ⟨K, fun k hk s hs hli => ?_⟩
  have := hK k hk s (fun G => rename e G.1) (fun G => (hs G.1 G.2).rename_isHomogeneous) (by
    convert hli using 3 with G τ
    rw [eval_rename]
    have : theta_series_zero_linear_term M' τ.1 ∘ e = theta_series_zero_linear_term M τ.1 := funext fun c => he τ.1 c
    rw [this])
  simpa using this

end bounded_height_framework_2.gaussian_theta_transformations
