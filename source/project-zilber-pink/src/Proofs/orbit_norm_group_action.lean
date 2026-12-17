import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem int_to_rat_mul (A B : matrix_over g ℤ) : omega_is_good (A * B) = omega_is_good A * omega_is_good B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private theorem ring_hom_one_matrix_quadratic_form_bounds_2 : omega_is_good (1 : matrix_over g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem action_composition_matrix_quadratic_form_bounds (hL2 : symplectic_action_axiom) (γ δ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance (γ * δ).1 τ = multiplicative_action_instance γ.1 (multiplicative_action_instance δ.1 τ) := by
  obtain ⟨hact, exists_integer_valued_element_sharing_kernel, -, hQ⟩ := hL2 g
  simp only [hact]
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, int_to_rat_mul]
  exact ((hQ _ (exists_integer_valued_element_sharing_kernel δ).1).2 τ hτ).2.2 _ (exists_integer_valued_element_sharing_kernel γ).1

private theorem group_action_identity_group_action_lie_algebra_3 (hL2 : symplectic_action_axiom) (τ : triplet_structure g) : multiplicative_action_instance (1 : multiplicative_submultiplicative g).1 τ = τ := by
  obtain ⟨hact, -, house_one_le_one_house_function_and_theta_polynomials, -⟩ := hL2 g
  rw [hact, show (1 : multiplicative_submultiplicative g).1 = 1 from rfl, ring_hom_one_matrix_quadratic_form_bounds_2]
  exact (house_one_le_one_house_function_and_theta_polynomials τ).1

private theorem orbit_map_monotone {Γ : Subgroup (multiplicative_submultiplicative g)} {X Y : Set (triplet_structure g)} (h : X ⊆ Y) : jet_universe_contains_special_set Γ X ⊆ jet_universe_contains_special_set Γ Y :=
  fun _ ⟨s, hs, x, hx, e⟩ => ⟨s, hs, x, h hx, e⟩

private theorem normal_orbit_commute (hL2 : symplectic_action_axiom) {Γ : Subgroup (multiplicative_submultiplicative g)} (hΓ : Γ.Normal) (γ : multiplicative_submultiplicative g)
    {X : Set (triplet_structure g)} (hX : X ⊆ symm_implies g) : multiplicative_action_instance γ.1 '' jet_universe_contains_special_set Γ X = jet_universe_contains_special_set Γ (multiplicative_action_instance γ.1 '' X) := by
  ext τ
  constructor
  · rintro ⟨_, ⟨s, hs, x, hx, rfl⟩, rfl⟩
    refine ⟨γ * s * γ⁻¹, hΓ.conj_mem s hs γ, multiplicative_action_instance γ.1 x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← action_composition_matrix_quadratic_form_bounds hL2 γ s (hX hx), ← action_composition_matrix_quadratic_form_bounds hL2 (γ * s * γ⁻¹) γ (hX hx),
      inv_mul_cancel_right]
  · rintro ⟨s, hs, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨multiplicative_action_instance (γ⁻¹ * s * γ).1 x, ⟨γ⁻¹ * s * γ, by simpa using hΓ.conj_mem s hs γ⁻¹, x, hx, rfl⟩, ?_⟩
    rw [← action_composition_matrix_quadratic_form_bounds hL2 γ _ (hX hx), ← action_composition_matrix_quadratic_form_bounds hL2 s γ (hX hx),
      show γ * (γ⁻¹ * s * γ) = s * γ by group]

private theorem orbit_invariant_under_subgroup_element (hL2 : symplectic_action_axiom) {Γ : Subgroup (multiplicative_submultiplicative g)} {s : multiplicative_submultiplicative g} (hs : s ∈ Γ)
    {X : Set (triplet_structure g)} (hX : X ⊆ symm_implies g) : jet_universe_contains_special_set Γ (multiplicative_action_instance s.1 '' X) = jet_universe_contains_special_set Γ X := by
  ext τ
  constructor
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨t * s, Γ.mul_mem ht hs, x, hx, (action_composition_matrix_quadratic_form_bounds hL2 t s (hX hx)).symm⟩
  · rintro ⟨t, ht, x, hx, rfl⟩
    refine ⟨t * s⁻¹, Γ.mul_mem ht (Γ.inv_mem hs), multiplicative_action_instance s.1 x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← action_composition_matrix_quadratic_form_bounds hL2 _ _ (hX hx), inv_mul_cancel_right]

private theorem exponential_image_in_domain (𝔥 : Lie g) : h_omega_set 𝔥 ⊆ symm_implies g := fun _ hx => hx.1

private theorem projection_monotone {𝔥 witness_lie : Lie g} (h : 𝔥 ≤ witness_lie) : real_span_lie 𝔥 ≤ real_span_lie witness_lie :=
  Submodule.span_mono (Set.image_mono fun _ hx => h hx)

private theorem monotone_matrix_quadratic_form_bounds_3 {𝔥 witness_lie : Lie g} (h : 𝔥 ≤ witness_lie) : h_omega_set 𝔥 ⊆ h_omega_set witness_lie :=
  fun _ ⟨hτ, J, left_kernel_of_one_minus_eps, hc⟩ => ⟨hτ, J, projection_monotone h left_kernel_of_one_minus_eps, hc⟩

private theorem orbit_char_lie_algebra {Γ : Subgroup (multiplicative_submultiplicative g)} {S : Set (triplet_structure g)} :
    schneider_transcendence_height Γ S ↔ ∃ 𝔥 : Lie g, (h_omega_set 𝔥).Nonempty ∧ S = jet_universe_contains_special_set Γ (h_omega_set 𝔥) :=
  Iff.rfl

private theorem action_preserves_lie_structure (hL2 : symplectic_action_axiom) (lie_decomp : axiom_dimension_formula) (axiom_equivariance_3 : axiom_equivariance) (γ : multiplicative_submultiplicative g) {𝔥 : Lie g}
    {τ : triplet_structure g} (h : good_sequence_properties 𝔥 τ) : ∃ witness_lie : Lie g, good_sequence_properties witness_lie (multiplicative_action_instance γ.1 τ) ∧ multiplicative_action_instance γ.1 '' h_omega_set 𝔥 = h_omega_set witness_lie ∧
      ∀ N, valuation_divisibility_property_bounded_integer_matrix_constructions (𝔥 : Set (matrix_over g ℚ)) N → valuation_divisibility_property_bounded_integer_matrix_constructions (witness_lie : Set (matrix_over g ℚ)) N := by
  obtain ⟨hact, exists_integer_valued_element_sharing_kernel, -, -⟩ := hL2 g
  obtain ⟨hcj, -, hT⟩ := axiom_equivariance_3 g _ (exists_integer_valued_element_sharing_kernel γ).1
  obtain ⟨witness_lie, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hT'⟩ := hT 𝔥 witness_lie h'
  obtain ⟨-, -, hadm, hws, -⟩ := hT' τ h.1
  have e : multiplicative_action_instance γ.1 = mobius_transform_matrix_quadratic_form_bounds (omega_is_good γ.1) := funext (hact γ.1)
  rw [e]
  refine ⟨witness_lie, hadm h, ?_, hden γ rfl⟩
  rw [((lie_decomp g τ).2.1 𝔥 h).2.1, ((lie_decomp g _).2.1 witness_lie (hadm h)).2.1, hws]

private theorem orbit_point_lie_lift (hL2 : symplectic_action_axiom) (lie_decomp : axiom_dimension_formula) (axiom_equivariance_3 : axiom_equivariance) {Γ : Subgroup (multiplicative_submultiplicative g)}
    {𝔥 : Lie g} {τ₀ p : triplet_structure g} (h : good_sequence_properties 𝔥 τ₀) (hp : p ∈ jet_universe_contains_special_set Γ (h_omega_set 𝔥)) :
    ∃ witness_lie : Lie g, good_sequence_properties witness_lie p ∧ jet_universe_contains_special_set Γ (h_omega_set 𝔥) = jet_universe_contains_special_set Γ (h_omega_set witness_lie) ∧
      ∀ N, valuation_divisibility_property_bounded_integer_matrix_constructions (𝔥 : Set (matrix_over g ℚ)) N → valuation_divisibility_property_bounded_integer_matrix_constructions (witness_lie : Set (matrix_over g ℚ)) N := by
  obtain ⟨s, hs, τ, hτ, rfl⟩ := hp
  obtain ⟨witness_lie, h', h_zero_locus_prop, hden⟩ :=
    action_preserves_lie_structure hL2 lie_decomp axiom_equivariance_3 s ((((lie_decomp g τ₀).2.1 𝔥 h).2.2.2.1 τ).1 hτ)
  refine ⟨witness_lie, h', ?_, hden⟩
  rw [← h_zero_locus_prop, orbit_invariant_under_subgroup_element hL2 hs (exponential_image_in_domain 𝔥)]

private theorem orbit_point_lie_existence (hL2 : symplectic_action_axiom) (lie_decomp : axiom_dimension_formula) (axiom_equivariance_3 : axiom_equivariance) {Γ : Subgroup (multiplicative_submultiplicative g)}
    {S : Set (triplet_structure g)} (hS : schneider_transcendence_height Γ S) {p : triplet_structure g} (hp : p ∈ S) :
    ∃ 𝔥 : Lie g, good_sequence_properties 𝔥 p ∧ S = jet_universe_contains_special_set Γ (h_omega_set 𝔥) := by
  obtain ⟨𝔥, -, rfl⟩ := orbit_char_lie_algebra.1 hS
  obtain ⟨s, hs, τ, hτ, rfl⟩ := hp
  obtain ⟨w_exists, h₁, e⟩ := (lie_decomp g τ).1 𝔥 hτ
  obtain ⟨witness_lie, h', he, -⟩ := orbit_point_lie_lift hL2 lie_decomp axiom_equivariance_3 (Γ := Γ) h₁
    ⟨s, hs, τ, by rw [e]; exact hτ, rfl⟩
  exact ⟨witness_lie, h', by rw [← he, e]⟩

end matrix_quadratic_form_bounds

open matrix_quadratic_form_bounds in
theorem matrix_quadratic_form_bounds.group_action_height_bounds.main_theorem_implication_chain_3 : matrix_quadratic_form_bounds.symplectic_action_axiom → matrix_quadratic_form_bounds.analytic_coordinate_subalgebra → matrix_quadratic_form_bounds.galois_gl_finite_fiber → matrix_quadratic_form_bounds.axiom_dimension_formula → matrix_quadratic_form_bounds.axiom_equivariance → matrix_quadratic_form_bounds.differential_order → matrix_quadratic_form_bounds.primality_on_support → matrix_quadratic_form_bounds.spec_condition_b := by
  intro hL2 analytic_coord_subalg galois_gl_finite_fiber_4 lie_decomp axiom_equivariance_3 hA2 h_intro_127 g M 𝒯 hl
  have hΓ : (lift_matrix_invariance g M).Normal := (hA2 g M 𝒯 hl).2.1
  have h_bound_93 : lie_module_dimension_condition g M := (h_intro_127 g M 𝒯 hl).1
  have hdom : ∀ {𝔥 : Lie g} {τ : triplet_structure g}, good_sequence_properties 𝔥 τ → h_omega_set 𝔥 = shifted_set 𝔥 τ :=
    fun h => ((lie_decomp g _).2.1 _ h).2.1
  have hmem : ∀ {𝔥 : Lie g} {τ : triplet_structure g}, good_sequence_properties 𝔥 τ → τ ∈ h_omega_set 𝔥 :=
    fun h => (((lie_decomp g _).2.1 _ h).2.2.2.1 _).2 h
  have hdim : ∀ {𝔥 : Lie g} {τ : triplet_structure g}, good_sequence_properties 𝔥 τ →
      dim (unrestricted_homogeneous_eval_set M) (jet_universe_contains_special_set (lift_matrix_invariance g M) (h_omega_set 𝔥)) = product_height 𝔥 τ := fun h => by
    rw [hdom h]
    exact (h_bound_93 _ _ ((lie_decomp g _).2.1 _ h).1).2
  refine ⟨fun S => ⟨fun hS => ?_, fun ⟨𝔥, τ, h, hS⟩ => ?_⟩, fun S hS γ => ?_, fun p hp => ?_⟩
  · obtain ⟨𝔥, ⟨τ, hτ⟩, rfl⟩ := orbit_char_lie_algebra.1 hS
    obtain ⟨w_exists, h₁, e⟩ := (lie_decomp g τ).1 𝔥 hτ
    exact ⟨w_exists, τ, h₁, by rw [← e, hdom h₁]⟩
  · exact orbit_char_lie_algebra.2 ⟨𝔥, ⟨τ, hmem h⟩, by rw [hS, hdom h]⟩
  · obtain ⟨𝔥, ⟨τ, hτ⟩, rfl⟩ := orbit_char_lie_algebra.1 hS
    obtain ⟨w_exists, h₁, e⟩ := (lie_decomp g τ).1 𝔥 hτ
    obtain ⟨witness_action, h₂, h_zero_locus_prop, -⟩ := action_preserves_lie_structure hL2 lie_decomp axiom_equivariance_3 γ h₁
    refine orbit_char_lie_algebra.2 ⟨witness_action, ⟨_, hmem h₂⟩, ?_⟩
    rw [← e, normal_orbit_commute hL2 hΓ γ (exponential_image_in_domain w_exists), h_zero_locus_prop]
  · have hmt : good_sequence_properties (minimal_sub_object p) p := ((analytic_coord_subalg g).2.2.2.2 p hp).1
    have h_cover_4 : ∀ 𝔥 : Lie g, good_sequence_properties 𝔥 p → minimal_sub_object p ≤ 𝔥 := fun 𝔥 h => ((analytic_coord_subalg g).2.2.2.2 p hp).2 𝔥 h.2.2
    have hpS : p ∈ neighborhood_set_construction M p := ⟨1, (lift_matrix_invariance g M).one_mem, p, hmem hmt, (group_action_identity_group_action_lie_algebra_3 hL2 p).symm⟩
    have h_dim_eq_sd : dim (unrestricted_homogeneous_eval_set M) (neighborhood_set_construction M p) = sd p := hdim hmt
    refine ⟨⟨⟨orbit_char_lie_algebra.2 ⟨minimal_sub_object p, ⟨p, hmem hmt⟩, rfl⟩, hpS⟩, ?_⟩, h_dim_eq_sd, fun N => ⟨?_, ?_⟩⟩
    · intro S ⟨hS, h_pair_3⟩
      obtain ⟨𝔥, h, rfl⟩ := orbit_point_lie_existence hL2 lie_decomp axiom_equivariance_3 hS h_pair_3
      exact orbit_map_monotone (monotone_matrix_quadratic_form_bounds_3 (h_cover_4 𝔥 h))
    · rintro ⟨𝔥, τ, h, hN, hS⟩
      rw [hS] at hpS
      obtain ⟨witness_lie, h', he, hden⟩ := orbit_point_lie_lift hL2 lie_decomp axiom_equivariance_3 h hpS
      refine ⟨witness_lie, h', ?_, hden N hN⟩
      rw [← hdim h', ← he, ← hS, h_dim_eq_sd]
    · rintro ⟨𝔥, h, h_half_dim, hN⟩
      refine ⟨𝔥, p, h, hN, ?_⟩
      have hws : shifted_set (minimal_sub_object p) p = shifted_set 𝔥 p :=
        (((galois_gl_finite_fiber_4 g (minimal_sub_object p) p ((lie_decomp g p).2.1 _ hmt).1).2.2.2.1 𝔥 ((lie_decomp g p).2.1 _ h).1).2
          (fun τ hτ => ⟨hτ.1, projection_monotone (h_cover_4 𝔥 h) hτ.2⟩)).2 h_half_dim.le
      show jet_universe_contains_special_set _ (h_omega_set (minimal_sub_object p)) = _
      rw [hdom hmt, hws, ← hdom h]
