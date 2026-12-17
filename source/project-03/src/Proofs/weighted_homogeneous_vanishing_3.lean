module
public import Proofs.theta_transformation_psd

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex MvPolynomial

private def weighted_homogeneous_vanishing_condition (g M L : ℕ) (ρ : ℝ) : Prop :=
  ∀ (k : ℕ) (G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ), 1 ≤ k →
    G.IsWeightedHomogeneous (multiplicity_on_sum_type g M) k →
    (∀ (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ζ : derivation_rank_kernel_structure g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      fourier_expansion_property g L (ρ * k) (fun τ => aeval (theta_transformed σ ζ τ) G)) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imag τ → aeval (combined_theta_on_sum_type M τ) G = 0

private abbrev root_of_unity_substitution_type (g M : ℕ) : Type :=
  {p : (derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) × (derivation_rank_kernel_structure g M → ℂ) //
    ∀ c, p.2 c ^ (8 * M ^ 2) = 1}

private theorem identity_substitution_eval_eq {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    theta_transformed (Equiv.refl (derivation_rank_kernel_structure g M)) (fun _ => 1) τ = combined_theta_on_sum_type M τ := by
  funext x
  cases x <;> simp [theta_transformed, combined_theta_on_sum_type]

private theorem growth_condition_monotone_gaussian_theta_transformations {g L : ℕ} {t t' : ℝ}
    {F : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : t' ≤ t) (hF : fourier_expansion_property g L t F) :
    fourier_expansion_property g L t' F := by
  obtain ⟨a, ha, hs⟩ := hF
  exact ⟨a, fun T hT => ⟨(ha T hT).1, h.trans (ha T hT).2⟩, hs⟩

private theorem homogeneous_implies_weighted_homogeneous_gaussian_theta_transformations {g M k : ℕ}
    {G : MvPolynomial (derivation_rank_kernel_structure g M) ℂ} (hG : G.IsHomogeneous k) :
    (rename (Sum.inl : derivation_rank_kernel_structure g M → derivation_rank_kernel_structure g M ⊕ Frame g M) G).IsWeightedHomogeneous
      (multiplicity_on_sum_type g M) k := by
  rw [← G.support_sum_monomial_coeff, map_sum]
  simp_rw [rename_monomial]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hG (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
  simp [multiplicity_on_sum_type]

private theorem vanishing_implies_growth {g M L : ℕ} {ρ : ℝ} (h : weighted_homogeneous_vanishing_condition g M L ρ) :
    homogeneous_vanishing_property g M L ρ := by
  intro k G hk hG exp_nilpotent_intertiner τ hτ
  have e : ∀ (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ζ : derivation_rank_kernel_structure g M → ℂ),
      (fun τ => aeval (theta_transformed σ ζ τ)
        (rename (Sum.inl : derivation_rank_kernel_structure g M → derivation_rank_kernel_structure g M ⊕ Frame g M) G)) =
        fun τ => eval (fun c => ζ c * theta_series_zero_linear_term M τ (σ c)) G := by
    intro σ ζ
    funext τ
    rw [aeval_rename]
    rfl
  have boolean_component_weight := h k _ hk (homogeneous_implies_weighted_homogeneous_gaussian_theta_transformations hG)
    (fun σ ζ hζ => by rw [e σ ζ]; exact exp_nilpotent_intertiner σ ζ hζ) τ hτ
  rw [aeval_rename] at boolean_component_weight
  exact boolean_component_weight

private theorem vanishing_base_case {M L : ℕ} : weighted_homogeneous_vanishing_condition 0 M L 1 := by
  intro k G hk _ exp_nilpotent_intertiner τ hτ
  obtain ⟨a, ha, hsum⟩ := exp_nilpotent_intertiner (Equiv.refl _) (fun _ => 1) (fun _ => one_pow _)
  have hz : ∀ T, a T = 0 := by
    intro T
    by_contra hT
    have ht := (ha T hT).2
    simp only [diagonal_sum_gaussian_theta_transformations_2, Finset.univ_eq_empty, Finset.sum_empty, Int.cast_zero,
      one_mul] at ht
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h0 : HasSum (fun T : upper_triangle_indices 0 → ℤ => a T *
      exp (2 * Real.pi * I * (∑ p : upper_triangle_indices 0, (T p : ℂ) * τ p.1.1 p.1.2) / L)) 0 := by
    simp [hz]
  have boolean_component_weight : aeval (theta_transformed (Equiv.refl _) (fun _ => 1) τ) G = 0 := (hsum τ hτ).unique h0
  rwa [identity_substitution_eval_eq] at boolean_component_weight

private theorem root_of_unity_substitution_finite {g M : ℕ} (hM : 0 < M) : Finite (root_of_unity_substitution_type g M) := by
  have hn : 0 < 8 * M ^ 2 := by positivity
  let e : root_of_unity_substitution_type g M → (derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) ×
      (derivation_rank_kernel_structure g M → (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset) :=
    fun p => (p.1.1, fun c => ⟨p.1.2 c, by
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]; exact p.2 c⟩)
  refine Finite.of_injective e ?_
  rintro ⟨⟨σ, ζ⟩, hζ⟩ ⟨⟨σ', ζ'⟩, hζ'⟩ q_exists
  simp only [e, Prod.mk.injEq] at q_exists
  obtain ⟨h1, h2⟩ := q_exists
  subst h1
  have : ζ = ζ' := funext fun c => congrArg Subtype.val (congrFun h2 c)
  subst this
  rfl

private theorem symplectic_determinant_norm_identity (h_intro_assumption_3 : symplectic_action_well_definedness) (hI : imaginary_part_determinant_identity) {g : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) {h : ℂ}
    (hh : h ^ 2 = (lower_block_linear_action γ τ).det) {k : ℕ} {x y : ℂ} (hxy : x = h ^ k * y) :
    ‖x‖ * ((fractional_linear_transformation γ τ).map Complex.im).det ^ ((k : ℝ) / 4) =
      ‖y‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4) := by
  have hd : (lower_block_linear_action γ τ).det ≠ 0 :=
    (h_intro_assumption_3 g γ hγ τ hτ).1.ne_zero
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by
    rintro rfl
    exact hd (by rw [← hh]; ring)
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr height_bound_with_discriminant_height_and_lattice_definitions
  have hnd : ‖(lower_block_linear_action γ τ).det‖ = ‖h‖ ^ 2 := by rw [← hh, norm_pow]
  have hY : 0 ≤ (τ.map Complex.im).det := hτ.2.det_pos.le
  have house_pow_le_pow_house : ((‖h‖ ^ 2) ^ 2) ^ ((k : ℝ) / 4) = ‖h‖ ^ k := by
    rw [← pow_mul, ← Real.rpow_natCast (‖h‖) (2 * 2), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast (‖h‖) k]
    congr 1
    push_cast
    ring
  rw [hI g γ hγ τ hτ, hnd, hxy, norm_mul, norm_pow, Real.div_rpow hY (by positivity), house_pow_le_pow_house]
  field_simp

private theorem vanishing_inductive_step (alt_path_symplectic : symplectic_invariance_conjecture) (h_analyticity : continuity_conjecture)
    (h_intro_assumption_3 : symplectic_action_well_definedness) (hI : imaginary_part_determinant_identity) (hR : symplectic_uniform_bound_property)
    (hMax : maximum_principle_conjecture)
    (h_theta_diff_2 : vanishing_conjecture) (h_join_defect : inductive_decay_conjecture) {g M L : ℕ} (hM2 : 2 ∣ M)
    (omega1_relation : 0 < M) (l_pos : 0 < L) {ρ' : ℝ} (h_ideal_membership_4 : homogeneous_vanishing_property g M L ρ') :
    ∃ ρ, weighted_homogeneous_vanishing_condition (g + 1) M L ρ := by
  obtain ⟨poly_ring, hs⟩ := h_join_defect g M L hM2 omega1_relation l_pos ρ' h_ideal_membership_4
  obtain ⟨c, hc, h_main_bound_3⟩ := hR (g + 1)
  obtain ⟨ρ₀, h₀⟩ := h_theta_diff_2 (g + 1) L c l_pos hc
  refine ⟨max poly_ring ρ₀, fun k G hk hG exp_nilpotent_intertiner τ hτ => ?_⟩
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_eps_expansion : ∀ (σ : derivation_rank_kernel_structure (g + 1) M ≃ derivation_rank_kernel_structure (g + 1) M)
      (ζ : derivation_rank_kernel_structure (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      fourier_expansion_property (g + 1) L (poly_ring * k) (fun τ => aeval (theta_transformed σ ζ τ) G) :=
    fun σ ζ hζ => growth_condition_monotone_gaussian_theta_transformations
      (mul_le_mul_of_nonneg_right (le_max_left _ _) transition_matrix_existence) (exp_nilpotent_intertiner σ ζ hζ)
  have := root_of_unity_substitution_finite (g := g + 1) omega1_relation
  let j₀ : root_of_unity_substitution_type (g + 1) M := ⟨(Equiv.refl _, fun _ => 1), fun _ => one_pow _⟩
  have : Nonempty (root_of_unity_substitution_type (g + 1) M) := ⟨j₀⟩
  let F : root_of_unity_substitution_type (g + 1) M → Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ → ℂ :=
    fun i τ => aeval (theta_transformed i.1.1 i.1.2 τ) G
  obtain ⟨i, τ₀, h_tau0_nonneg, h_root_bound_2, hmax⟩ := hMax (g + 1) c ((k : ℝ) / 4) (root_of_unity_substitution_type (g + 1) M) F hc
    (by positivity) h_main_bound_3 (fun i => h_analyticity _ _ _ _ _)
    (fun γ hγ i => by
      obtain ⟨σ', ζ', hζ', hT⟩ := alt_path_symplectic (g + 1) M hM2 omega1_relation γ hγ i.1.1 i.1.2 i.2
      refine ⟨⟨(σ', ζ'), hζ'⟩, fun τ hτ => ?_⟩
      obtain ⟨h, hh, hG'⟩ := hT τ hτ
      exact symplectic_determinant_norm_identity h_intro_assumption_3 hI hγ hτ hh (hG' k G hG))
    (fun ε hε => by
      obtain ⟨R, hR'⟩ := hs c hc k G hk hG h_eps_expansion ε hε
      exact ⟨R, fun i τ hτ h_condition_5 h_final_bound_2 => hR' i.1.1 i.1.2 i.2 τ hτ h_condition_5 h_final_bound_2⟩)
  have house_zero_eq_zero_house_function_and_theta_polynomials : F i τ₀ = 0 :=
    h₀ k (F i) τ₀ hk (growth_condition_monotone_gaussian_theta_transformations
      (mul_le_mul_of_nonneg_right (le_max_right _ _) transition_matrix_existence) (exp_nilpotent_intertiner i.1.1 i.1.2 i.2)) h_tau0_nonneg h_root_bound_2
      (fun τ hτ => hmax i τ hτ)
  have hle := hmax j₀ τ hτ
  rw [house_zero_eq_zero_house_function_and_theta_polynomials, norm_zero, zero_mul] at hle
  have hpos : 0 < (τ.map Complex.im).det ^ ((k : ℝ) / 4) :=
    Real.rpow_pos_of_pos hτ.2.det_pos _
  have hn : ‖F j₀ τ‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (F j₀ τ)]) (norm_nonneg _)
  have boolean_component_weight := norm_eq_zero.mp hn
  simpa [F, j₀, identity_substitution_eval_eq] using boolean_component_weight

theorem main_conjecture_module : main_conjecture_full_implication_chain := by
  intro alt_path_symplectic h_analyticity h_intro_assumption_3 hI hR hMax h_theta_diff_2 h_join_defect g M hM2 omega1_relation L l_pos
  have key : ∀ g : ℕ, ∃ ρ, weighted_homogeneous_vanishing_condition g M L ρ := by
    intro g
    induction g with
    | zero => exact ⟨1, vanishing_base_case⟩
    | succ g ih =>
      obtain ⟨ρ', h'⟩ := ih
      exact vanishing_inductive_step alt_path_symplectic h_analyticity h_intro_assumption_3 hI hR hMax h_theta_diff_2 h_join_defect hM2 omega1_relation l_pos
        (vanishing_implies_growth h')
  obtain ⟨ρ, hρ⟩ := key g
  exact ⟨ρ, fun k G hk hG exp_nilpotent_intertiner => hρ k G hk hG exp_nilpotent_intertiner⟩

end bounded_height_framework.gaussian_theta_transformations
