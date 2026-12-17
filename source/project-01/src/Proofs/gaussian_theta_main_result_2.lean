module
public import Proofs.gaussian_theta_kernel_transfer
public import Proofs.bounded_real_part_conjecture
public import Proofs.adelic_height_formula

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

theorem main_result_step_six_hypotheses (h₁ : finite_measure_condition) (h₂ : change_of_variables_bound)
    (h₃ : lattice_cover_condition) (h₄ : periodicity_up_to_scalar_gaussian_theta_transformations) (h₅ : lattice_cover_to_fiber_bound_implication)
    (h₆ : triple_implication_to_measure_bound) : measure_bound_inequality :=
  h₆ h₁ h₂ (h₅ h₃ h₄)

theorem main_result_full_hypotheses_gaussian_theta_transformations_3
    (hNF : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → twisted_period_function_convergence g M hM)
    (twisted_period_cond : ∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M → twisted_period_equivalence g M hM)
    (hIn : main_existence_statement_gaussian_theta_transformations_4) (h_span_ideal : polynomial_span_of_ideal_vanishing) (h_homogeneous_in_ideal_2 : homogeneous_component_in_ideal_gaussian_theta_transformations_2)
    (h_zero_monomial : zero_monomial_not_in_ideal_gaussian_theta_transformations_4) (h_galois_factorization : galois_embedding_factorization_gaussian_theta_transformations_3) (h_intro_38 : embedding_extension_exists_gaussian_theta_transformations_3)
    (h_equivariant_perm : equivariant_permutation_exists_gaussian_theta_transformations_2) (hTS : norm_and_identity_conditions) (const_fn_bound : constant_function_bound)
    (evaluate_at_onepoint : finite_measure_condition) (transfer_equiv : transfer_equivalence)
    (height_bound_witness : main_implication_gaussian_theta_transformations_3) (hK : nonvanishing_scalar)
    (h_module_ext : module_element_extension) (h_measure_bound_6 : measure_bound_inequality) (h_nonzero_degree_zero : existence_nonzero_degree_zero) :
    existence_module_element_divisibility := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hNF g
  obtain ⟨M₂, hM₂, h₂⟩ := twisted_period_cond g
  obtain ⟨M₃, h_m3_exists, h₃⟩ := hIn g
  obtain ⟨M₄, m4_exists, h₄⟩ := h_span_ideal g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity,
    fun M hM hdvd τ hτ L _ _ i y hy hζ h_ih_result_6 F _ _ ρ hρ => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * M₄, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * M₄, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₄, by ring⟩ hdvd
  have h_dvd_trans : M₄ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  have hx0 : ρ (X (zero_cocycle hM)) ≠ 0 := by
    intro h
    have hmem : X (zero_cocycle hM) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h
    rw [hρ] at hmem
    exact h_zero_monomial g M hM L i τ hτ hmem
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact h_nonzero_degree_zero M hM L F ρ hx0
  obtain ⟨m₀, hm₀⟩ := h₁ M hM d₁ τ hτ L i y hy hζ F ρ hρ
  obtain ⟨m, -, hypothesis_name, hcoeff, eventually_near_zero⟩ := h_module_ext g M hM L F ρ hx0 m₀
  obtain ⟨N₁, δ, b₀, -, hb₀, -, h_last_component_16, -, -, h_last_5⟩ := h₃ M hM d₃
  refine ⟨m, fun s => ?_⟩
  obtain ⟨⟨ζ, zeta_prop⟩, k, hk, homomorphism_lift_via_surjection⟩ := h_galois_factorization M hM L i s hζ
  obtain ⟨σ, hσ⟩ := h_equivariant_perm g M hM k hk
  obtain ⟨φ, hφ⟩ := h_intro_38 L i s
  have h_root_unity_map : φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k := by
    rw [← zeta_prop, hφ]
    exact homomorphism_lift_via_surjection ζ zeta_prop
  obtain ⟨τ', κ₁, hτ', hconst, hiff⟩ := h₂ M hM d₂ φ k hk h_root_unity_map σ hσ τ hτ
  obtain ⟨hrel, hconst'⟩ := transfer_equiv g M L i s φ τ τ' σ (twisting_factor M k) hφ hiff
  obtain ⟨infinite_place_coefficient_data, h_second_component_14⟩ := hy
  have existence_of_differentiable_determinant_function : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ (twisting_factor M k) :=
    hρ.trans hrel
  have h_const_apply := hconst' y infinite_place_coefficient_data κ₁ h_second_component_14 hconst
  have hε : ∀ c, ‖twisting_factor M k c‖ = 1 := (hTS g M hM k).1
  have hd₀ := hm₀ s k hk homomorphism_lift_via_surjection σ hσ τ' (κ₁ * φ infinite_place_coefficient_data) hτ' existence_of_differentiable_determinant_function h_const_apply
  have hfd : twisted_jacobian_determinant_eval hM m s τ' σ (twisting_factor M k) =
      twisted_jacobian_determinant_eval hM m₀ s τ' σ (twisting_factor M k) := by
    funext z
    simp only [twisted_jacobian_determinant_eval, ← hypothesis_name, ← hcoeff]
  have hd : ∀ᵐ z, twisted_jacobian_determinant_eval hM m s τ' σ (twisting_factor M k) z =
      (κ₁ * φ infinite_place_coefficient_data) ^ 2 * (2 * Real.pi * Complex.I) ^ g := by
    rw [hfd]
    exact hd₀
  have hκ : κ₁ * φ infinite_place_coefficient_data ≠ 0 :=
    hK g M τ' σ (twisting_factor M k) (s ∘ y) (κ₁ * φ infinite_place_coefficient_data) b₀ hb₀ hε (h_last_component_16 τ' hτ') h_const_apply
  have hc : (κ₁ * φ infinite_place_coefficient_data) ^ 2 * (2 * Real.pi * Complex.I) ^ g ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ hκ) (pow_ne_zero _ ?_)
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · have hsep := h_last_5 τ hτ L i y ⟨infinite_place_coefficient_data, h_second_component_14⟩ F ρ hρ s τ' σ (twisting_factor M k) hτ' hε existence_of_differentiable_determinant_function
    have independent_on_Z := const_fn_bound g M hM L F ρ s τ' σ (twisting_factor M k) m _ hτ' hε existence_of_differentiable_determinant_function hsep hd
    refine lt_of_lt_of_le ?_ independent_on_Z
    have det_bound_divisibility : 0 < (τ'.map Complex.im).det := hτ'.2.det_pos
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr det_bound_divisibility).ne' (pow_ne_zero _ ?_)
    exact ENNReal.coe_ne_zero.mpr (nnnorm_ne_zero_iff.mpr hc)
  · have hε0 : ∀ c, twisting_factor M k c ≠ 0 := fun c h => by
      have h1 := hε c
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
    have twisting_factor_result := height_bound_witness g M L i s φ τ τ' σ (twisting_factor M k) hε0 hφ h_ih_result_6 hiff
      (fun p hp hP => h₄ M hM h_dvd_trans τ' hτ' p hp hP) F ρ hρ
    have hhom : ∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ := by
      intro P hP d
      rw [hρ] at hP ⊢
      exact h_homogeneous_in_ideal_2 g M hg L i τ hτ P hP d
    have hle := h_measure_bound_6 g M hM L F ρ s τ' σ (twisting_factor M k) m _ hτ' hε existence_of_differentiable_determinant_function hhom twisting_factor_result eventually_near_zero hd
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      (evaluate_at_onepoint g τ' M hτ').2)

theorem module_element_existence_from_height_and_real_valued (hR : existence_module_element_divisibility) (hH : bounded_real_part_conjecture) :
    existence_module_element_real_valued := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hR g
  obtain ⟨M₂, hM₂, h₂⟩ := hH g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ h_ih_result_6 F _ _ ρ hρ => ?_⟩
  obtain ⟨m, hm⟩ := h₁ M hM (Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd) τ hτ L i y hy hζ h_ih_result_6 F ρ hρ
  exact ⟨m, hm, h₂ M hM (Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd) τ hτ L i y hy hζ h_ih_result_6 F ρ hρ m hm⟩

end bounded_height_framework_2.gaussian_theta_transformations
