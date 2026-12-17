module
public import Proofs.galois_descent_chain
public import Proofs.gaussian_theta_main_result_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open NumberField Module

private theorem ereal_mul_cancel_left {n : ℝ} (hn : 0 < n) {x x' : EReal}
    (h : (n : EReal) * x = (n : EReal) * x') : x = x' := by
  have hinv : ∀ z : EReal, ((n⁻¹ : ℝ) : EReal) * ((n : EReal) * z) = z := fun z => by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hn.ne', EReal.coe_one, one_mul]
  rw [← hinv x, h, hinv]

theorem main_result_conjunction_gaussian_theta_transformations
    (twisted_period_cond : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → twisted_period_equivalence g M hM)
    (hIn : main_existence_statement_gaussian_theta_transformations_4) (h_span_ideal : polynomial_span_of_ideal_vanishing) (k_div_r_nonneg : kernel_element_aeval_vanishing)
    (h_galois_factorization : galois_embedding_factorization_gaussian_theta_transformations_3) (h_intro_29 : embedding_extension_exists_gaussian_theta_transformations_3) (h_equivariant_perm : equivariant_permutation_exists_gaussian_theta_transformations_2)
    (hTS : norm_and_identity_conditions) (transfer_equiv : transfer_equivalence)
    (height_bound_witness : main_implication_gaussian_theta_transformations_3) : existence_of_diagonalizing_transform := by
  intro g
  obtain ⟨M₂, hM₂, h₂⟩ := twisted_period_cond g
  obtain ⟨M₃, h_m3_exists, h₃⟩ := hIn g
  obtain ⟨M₄, m4_exists, h₄⟩ := h_span_ideal g
  refine ⟨M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_ih_result_5 F _ _ ρ hρ s => ?_⟩
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₂ * M₄, by ring⟩ hdvd
  have h_dvd_trans : M₄ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃, by ring⟩ hdvd
  obtain ⟨N₁, δ, b₀, -, -, -, -, -, -, h_last_5⟩ := h₃ M hM d₃
  obtain ⟨⟨ζ, zeta_prop⟩, k, hk, homomorphism_lift_via_surjection⟩ := h_galois_factorization M hM L i s hζ
  obtain ⟨σ, hσ⟩ := h_equivariant_perm g M hM k hk
  obtain ⟨φ, hφ⟩ := h_intro_29 L i s
  have h_root_unity_map : φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k := by
    rw [← zeta_prop, hφ]
    exact homomorphism_lift_via_surjection ζ zeta_prop
  obtain ⟨τ', κ₁, hτ', -, hiff⟩ := h₂ M hM d₂ φ k hk h_root_unity_map σ hσ τ hτ
  obtain ⟨hrel, -⟩ := transfer_equiv g M L i s φ τ τ' σ (twisting_factor M k) hφ hiff
  have existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ (twisting_factor M k) :=
    hρ.trans hrel
  have hε : ∀ c, ‖twisting_factor M k c‖ = 1 := (hTS g M hM k).1
  have hε0 : ∀ c, twisting_factor M k c ≠ 0 := fun c h => by
    have h1 := hε c
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  exact ⟨τ', σ, twisting_factor M k, hτ', hε, existence_of_differentiable_determinant_function, k_div_r_nonneg g M hM L i τ F ρ hτ hρ,
    height_bound_witness g M L i s φ τ τ' σ _ hε0 hφ h_ih_result_5 hiff (fun p hp hP => h₄ M hM h_dvd_trans τ' hτ' p hp hP) F ρ hρ,
    h_last_5 τ hτ L i y hy F ρ hρ s τ' σ _ hτ' hε existence_of_differentiable_determinant_function⟩

theorem main_existence_with_11_hypotheses (h_val_bound_13 : main_existence_statement_gaussian_theta_transformations_2) (h_mem_t_3 : main_conclusion_statement_gaussian_theta_transformations)
    (closed_under_d : algebraic_independence_transfer_gaussian_theta_transformations_2) (theta_spanning : existence_module_element_real_valued)
    (h_fast_growing : uniqueness_of_height_under_specialization) (h_theta_diff_2 : proportionality_of_height_satisfying_vectors) (h_intro_31 : scalar_multiple_preserves_height_condition)
    (h_weight_le_submodule : number_field_descent_with_special_element)
    (adjoin_le_sup : nonempty_transfer_across_extension_gaussian_theta_transformations_2) (hBC : height_scaling_by_field_degree)
    (h_range_membership : integrality_range_property) : existence_of_bounded_height_element := by
  intro K _ A hA S hS
  obtain ⟨σ, Ω, sym_implies, h_extra_27⟩ := hA
  obtain ⟨U, t, u, N, eval_ne_zero⟩ := h_extra_27
  obtain ⟨M₁, hM₁, h₁⟩ := theta_spanning A.dim
  obtain ⟨M₂, hM₂, h₂⟩ := h_fast_growing A.dim
  obtain ⟨M₃, h_m3_exists, h₃⟩ := h_theta_diff_2 A.dim
  obtain ⟨M₄, m4_exists, h₄⟩ := h_intro_31 A.dim
  have hM : 0 < 8 * (M₁ * M₂ * M₃ * M₄) := by positivity
  have z_sub_x_ne_zero : 8 ∣ 8 * (M₁ * M₂ * M₃ * M₄) := dvd_mul_right 8 _
  have d₁ : M₁ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₂ * M₃ * M₄, by ring⟩
  have d₂ : M₂ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₃ * M₄, by ring⟩
  have d₃ : M₃ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₂ * M₄, by ring⟩
  have h_dvd_trans : M₄ ∣ 8 * (M₁ * M₂ * M₃ * M₄) := ⟨8 * M₁ * M₂ * M₃, by ring⟩
  obtain ⟨D, -, hL⟩ := h_val_bound_13 _ hM z_sub_x_ne_zero A.dim (finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, l_prime_exists, -, hi, hy, hζ, h_g_d_c, -⟩ :=
    hL K A σ Ω S rfl rfl sym_implies ⟨U, t, u, N, eval_ne_zero⟩ hS
  obtain ⟨F, _, _, ρ, φ, hρ, hcomp⟩ := h_mem_t_3 _ hM z_sub_x_ne_zero K A σ Ω sym_implies ⟨U, t, u, N, eval_ne_zero⟩ L j i y hi hy h_g_d_c
  have h_ih_result_5 := closed_under_d _ hM z_sub_x_ne_zero K A σ Ω U t u N sym_implies eval_ne_zero L j i y hi hy h_g_d_c
  obtain ⟨m₁, hm₁, r, hr⟩ := h₁ _ hM d₁ Ω sym_implies L i y hy hζ h_ih_result_5 F ρ hρ
  have has_deriv_at_smul_single := h₃ _ hM d₃ Ω sym_implies L i y hy hζ h_ih_result_5 F ρ hρ
  have h_nonzero_conductor := h₄ _ hM h_dvd_trans Ω sym_implies L i y hy hζ h_ih_result_5 F ρ hρ
  obtain ⟨m, hm, m', hm', co_intertwining, hcf, ball_image_subset⟩ :=
    h_weight_le_submodule A.dim K L A.functionField_abelian_scheme_morphisms _ φ hcomp has_deriv_at_smul_single h_nonzero_conductor ⟨m₁, hm₁⟩
      (adjoin_le_sup A.dim K L A.functionField_abelian_scheme_morphisms _ φ hcomp ⟨m₁⟩)
  have hh := hBC A.dim K L A.functionField_abelian_scheme_morphisms _ φ hcomp (h_range_membership K A) m m' hm hm' co_intertwining hcf ball_image_subset
  have hu := h₂ _ hM d₂ Ω sym_implies L i y hy hζ h_ih_result_5 F ρ hρ m' m₁ hm' hm₁
  have hn : (0 : ℝ) < finrank K L := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨m, hm, r / finrank K L, ereal_mul_cancel_left hn ?_⟩
  rw [← hh, hu, hr, ← EReal.coe_mul, mul_div_cancel₀ r hn.ne']

theorem main_existence_with_7_hypotheses (h_val_bound_13 : main_existence_statement_gaussian_theta_transformations_2) (h_mem_t_3 : main_conclusion_statement_gaussian_theta_transformations)
    (closed_under_d : algebraic_independence_transfer_gaussian_theta_transformations_2) (h_fast_growing : uniqueness_of_height_under_specialization)
    (lifting_property_x : morphism_lifting_property) (hBC : height_scaling_by_field_degree)
    (h_range_membership : integrality_range_property) : uniqueness_of_height_for_abelian_variety := by
  intro K _ A hA S hS m m' hm hm'
  obtain ⟨σ, Ω, sym_implies, h_extra_27⟩ := hA
  obtain ⟨U, t, u, N, eval_ne_zero⟩ := h_extra_27
  obtain ⟨M₂, hM₂, h₂⟩ := h_fast_growing A.dim
  have hM : 0 < 8 * M₂ := by positivity
  have z_sub_x_ne_zero : 8 ∣ 8 * M₂ := dvd_mul_right 8 _
  have d₂ : M₂ ∣ 8 * M₂ := dvd_mul_left M₂ 8
  obtain ⟨D, -, hL⟩ := h_val_bound_13 _ hM z_sub_x_ne_zero A.dim (finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, l_prime_exists, -, hi, hy, hζ, h_g_d_c, -⟩ :=
    hL K A σ Ω S rfl rfl sym_implies ⟨U, t, u, N, eval_ne_zero⟩ hS
  obtain ⟨F, _, _, ρ, φ, hρ, hcomp⟩ := h_mem_t_3 _ hM z_sub_x_ne_zero K A σ Ω sym_implies ⟨U, t, u, N, eval_ne_zero⟩ L j i y hi hy h_g_d_c
  have h_ih_result_5 := closed_under_d _ hM z_sub_x_ne_zero K A σ Ω U t u N sym_implies eval_ne_zero L j i y hi hy h_g_d_c
  obtain ⟨n, co_intertwining, hcf, ball_image_subset⟩ := lifting_property_x A.dim K L A.functionField_abelian_scheme_morphisms _ φ hcomp m
  obtain ⟨n', h_validity, h_witness_78, h_remainder_15⟩ := lifting_property_x A.dim K L A.functionField_abelian_scheme_morphisms _ φ hcomp m'
  have hn : transcendence_basis_data_gaussian_theta_transformations.place_good_condition n := fun s => by rw [ball_image_subset s]; exact hm _
  have hn' : transcendence_basis_data_gaussian_theta_transformations.place_good_condition n' := fun s => by rw [h_remainder_15 s]; exact hm' _
  have hh := hBC A.dim K L A.functionField_abelian_scheme_morphisms _ φ hcomp (h_range_membership K A) m n hm hn co_intertwining hcf ball_image_subset
  have hh' := hBC A.dim K L A.functionField_abelian_scheme_morphisms _ φ hcomp (h_range_membership K A) m' n' hm' hn' h_validity h_witness_78 h_remainder_15
  have hu := h₂ _ hM d₂ Ω sym_implies L i y hy hζ h_ih_result_5 F ρ hρ n n' hn hn'
  have hk : (0 : ℝ) < finrank K L := Nat.cast_pos.mpr Module.finrank_pos
  exact ereal_mul_cancel_left hk (by rw [← hh, ← hh', hu])

end bounded_height_framework.gaussian_theta_transformations
