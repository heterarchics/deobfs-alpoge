module
public import Proofs.lattice_scaling_weierstrass
public import Proofs.matrix_quadratic_rigidity
public import Proofs.lattice_torsion_points
public import Proofs.tau_isogeny_weierstrass
public import Proofs.alg_closed_field_iso
public import Proofs.weierstrass_lattice_hom
public import Proofs.weierstrass_p_differential

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private lemma weierstrass_param_periodic {W' : WeierstrassCurve ℂ} {Λ : PeriodPair}
    (hΛ : period_pair_matches_invariants W' Λ) {u w : ℂ} (h : u - w ∈ Λ.lattice) :
    shift_vector W' Λ u = shift_vector W' Λ w := by
  have e := additivity_main_theorem weierstrass_p_main_result hΛ (u - w) w
  rwa [sub_add_cancel, (kernel_equals_lattice weierstrass_p_main_result hΛ _).2 h, zero_add] at e

private lemma isogeny_compatibility_with_torsion_map {τ₁ τ₂ : ℍ} {X : Matrix (Fin 2) (Fin 2) ℤ}
    (hX : perm_preserves_agreement_sets X τ₁ τ₂) {W₁ W₂ : WeierstrassCurve ℂ} {Λ₁ Λ₂ : PeriodPair} {c₁ c₂ γ : ℂ}
    (def_x : period_pair_matches_invariants W₂ Λ₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (lattice_char : ∀ z, z ∈ Λ₂.lattice ↔ ∃ ω ∈ (period_pair_from_tau τ₂).lattice, z = c₂ * ω)
    (hγ : γ = c₂ * determinant_over_linear_form X τ₁ / c₁) {Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (shift_vector W₁ Λ₁ z) = shift_vector W₂ Λ₂ (γ * z))
    {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}
    (he₁ : ∀ v, e₁ v = shift_vector W₁ Λ₁ (c₁ * combined_index_map p v τ₁))
    (he₂ : ∀ v, e₂ v = shift_vector W₂ Λ₂ (c₂ * combined_index_map p v τ₂)) (v : Fin 2 → ZMod p) :
    Ψ (e₁ v) = e₂ (X.map ((↑) : ℤ → ZMod p) *ᵥ v) := by
  rw [he₁, hΨ, he₂]
  refine weierstrass_param_periodic def_x ((lattice_char _).2 ⟨_, congruence_mod_p hX p v, ?_⟩)
  rw [hγ]
  field_simp

omit [NumberField F] in
theorem frame_matrix_scalar_relation (f : Frame W p L) (hΔ : W.Δ ≠ 0) (hj : j_invariant_variant W ≠ 0)
    (hj' : j_invariant_variant W ≠ 1728) (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a b : F →+* L)
    {X X' : Matrix (Fin 2) (Fin 2) ℤ} (hX : perm_preserves_agreement_sets X (f.τ a) (f.τ b))
    (hgen : ∀ Z, perm_preserves_agreement_sets Z (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) → ∃ k : ℤ, Z = k • X') :
    ∃ k : ℤ, f.S s b * X.map ((↑) : ℤ → ZMod p) =
      (k : ZMod p) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
  have hF := weierstrass_p_main_result
  obtain ⟨τ, hτ⟩ := exists_ring_equiv_conjugating_embeddings f.ι (f.ι.comp (s : L →+* L))
  have hτ' : ∀ x, τ (f.ι x) = f.ι (s x) := hτ
  have height_invariance_under_field_embedding : ∀ c : F →+* L, (W.map (f.ι.comp c)).map (τ : ℂ →+* ℂ) =
      W.map (f.ι.comp ((s : L →+* L).comp c)) := by
    intro c
    rw [WeierstrassCurve.map_map]
    congr 1
    ext x
    simp [hτ']
  obtain ⟨period_pair_2, mv_poly_add_coeff, h_analytic_at_5, hca, h_scaling⟩ := period_pair_lattice_scaling f hΔ a
  obtain ⟨h_good_structure, tuple_x, h_scaled_2, hcb, h_period_pair⟩ := period_pair_lattice_scaling f hΔ b
  obtain ⟨lattice_scaling_result_2, ca', h_scaling_5, h_bound_45, lattice_scaling_result⟩ := period_pair_lattice_scaling f hΔ ((s : L →+* L).comp a)
  obtain ⟨period_pair_result, shifted_computable_monotone_is, period_pair_exists, h_coeff_bound_7, term_fiylvh⟩ := period_pair_lattice_scaling f hΔ ((s : L →+* L).comp b)
  obtain ⟨idempotent_commutes_with_a, -, h_remainder_6⟩ := torsion_points_via_scaled_lattice (f.τ a) p h_analytic_at_5 hca h_scaling
  obtain ⟨matrix_dim, -, h_remainder_21⟩ := torsion_points_via_scaled_lattice (f.τ b) p h_scaled_2 hcb h_period_pair
  obtain ⟨ea', -, h_point_eq_2⟩ := torsion_points_via_scaled_lattice (f.τ ((s : L →+* L).comp a)) p h_scaling_5 h_bound_45 lattice_scaling_result
  obtain ⟨eb', hbb', point_smul_eq⟩ := torsion_points_via_scaled_lattice (f.τ ((s : L →+* L).comp b)) p period_pair_exists h_coeff_bound_7 term_fiylvh
  obtain ⟨tau_twist_witness, h_pos_product_4, h_pair_4⟩ := tau_twist_weierstrass_coord f hj hj' hp s a τ hτ' h_analytic_at_5 hca h_scaling h_scaling_5 h_bound_45
    lattice_scaling_result (height_invariance_under_field_embedding a)
  obtain ⟨h_extra_15, h_free_module_equiv, h_exists_bound⟩ := tau_twist_weierstrass_coord f hj hj' hp s b τ hτ' h_scaled_2 hcb h_period_pair period_pair_exists h_coeff_bound_7
    term_fiylvh (height_invariance_under_field_embedding b)
  have hμ : ∀ ω ∈ (period_pair_from_tau (f.τ a)).lattice, determinant_over_linear_form X (f.τ a) * ω ∈
      (period_pair_from_tau (f.τ b)).lattice := in_coset hX
  have beta_ne_zero_2 : tuple_x * determinant_over_linear_form X (f.τ a) / mv_poly_add_coeff ≠ 0 :=
    div_ne_zero (mul_ne_zero hcb (nonzero_j_invariant_torsion hX)) hca
  have hβ : ∀ ω ∈ period_pair_2.lattice, tuple_x * determinant_over_linear_form X (f.τ a) / mv_poly_add_coeff * ω ∈ h_good_structure.lattice := by
    intro ω hω
    obtain ⟨omega_singleton, h_extra_60, rfl⟩ := (h_scaling ω).1 hω
    refine (h_period_pair _).2 ⟨_, hμ omega_singleton h_extra_60, ?_⟩
    field_simp
  obtain ⟨Ψ, hΨ⟩ := weierstrass_lattice_hom_induced_by_scalar hF h_analytic_at_5 h_scaled_2 hβ
  obtain ⟨h_tau_fixed_2, hcomm⟩ :=
    tau_commutes_with_isogeny_on_points hF τ (height_invariance_under_field_embedding a) (height_invariance_under_field_embedding b) h_analytic_at_5 h_scaled_2 h_scaling_5 period_pair_exists beta_ne_zero_2 hβ
  obtain ⟨ker_cod_restrict, injectivity_proof⟩ := weierstrass_lattice_hom_induced_by_scalar hF h_scaling_5 period_pair_exists h_tau_fixed_2
  have nonzero_poly_exists : ca' * τ (tuple_x * determinant_over_linear_form X (f.τ a) / mv_poly_add_coeff) / shifted_computable_monotone_is ≠ 0 :=
    div_ne_zero (mul_ne_zero h_bound_45 ((map_ne_zero τ).2 beta_ne_zero_2)) h_coeff_bound_7
  have hμ' : ca' * τ (tuple_x * determinant_over_linear_form X (f.τ a) / mv_poly_add_coeff) / shifted_computable_monotone_is ∈
      annihilator_set (period_pair_from_tau (f.τ ((s : L →+* L).comp a))) (period_pair_from_tau (f.τ ((s : L →+* L).comp b))) := by
    change ∀ ω ∈ (period_pair_from_tau (f.τ ((s : L →+* L).comp a))).lattice, _ * ω ∈
      (period_pair_from_tau (f.τ ((s : L →+* L).comp b))).lattice
    intro omega_singleton h_extra_60
    obtain ⟨ω₁, hω₁, h1⟩ := (term_fiylvh _).1 (h_tau_fixed_2 _ ((lattice_scaling_result _).2 ⟨omega_singleton, h_extra_60, rfl⟩))
    convert hω₁ using 1
    rw [div_mul_eq_mul_div, div_eq_iff h_coeff_bound_7]
    linear_combination h1
  obtain ⟨Z, morphism_evaluation_at_points, h_matrix_existence⟩ := existence_of_matrix_for_target hμ' nonzero_poly_exists
  obtain ⟨k, rfl⟩ := hgen Z morphism_evaluation_at_points
  have h_psi_factorization := isogeny_compatibility_with_torsion_map hX h_scaled_2 hca hcb h_period_pair rfl hΨ h_remainder_6 h_remainder_21
  have hγ : τ (tuple_x * determinant_over_linear_form X (f.τ a) / mv_poly_add_coeff) =
      shifted_computable_monotone_is * determinant_over_linear_form (k • X') (f.τ ((s : L →+* L).comp a)) / ca' := by
    rw [h_matrix_existence]
    field_simp
  have h_isogeny_compat := isogeny_compatibility_with_torsion_map morphism_evaluation_at_points period_pair_exists h_bound_45 h_coeff_bound_7 term_fiylvh hγ injectivity_proof h_point_eq_2 point_smul_eq
  have key : ∀ v, eb' ((h_extra_15 • f.S s b) *ᵥ (X.map ((↑) : ℤ → ZMod p) *ᵥ v)) =
      eb' ((k • X').map ((↑) : ℤ → ZMod p) *ᵥ ((tau_twist_witness • f.S s a) *ᵥ v)) := by
    intro v
    calc eb' ((h_extra_15 • f.S s b) *ᵥ (X.map ((↑) : ℤ → ZMod p) *ᵥ v))
        = point_map_of_curve_eq (τ : ℂ →+* ℂ) (height_invariance_under_field_embedding b) (matrix_dim (X.map ((↑) : ℤ → ZMod p) *ᵥ v)) := by
          rw [point_smul_eq, h_remainder_21, h_exists_bound]
      _ = point_map_of_curve_eq (τ : ℂ →+* ℂ) (height_invariance_under_field_embedding b) (Ψ (idempotent_commutes_with_a v)) := by rw [h_psi_factorization]
      _ = ker_cod_restrict (point_map_of_curve_eq (τ : ℂ →+* ℂ) (height_invariance_under_field_embedding a) (idempotent_commutes_with_a v)) := hcomm Ψ ker_cod_restrict hΨ injectivity_proof _
      _ = ker_cod_restrict (ea' ((tau_twist_witness • f.S s a) *ᵥ v)) := by rw [h_point_eq_2, h_remainder_6, h_pair_4]
      _ = eb' ((k • X').map ((↑) : ℤ → ZMod p) *ᵥ ((tau_twist_witness • f.S s a) *ᵥ v)) := h_isogeny_compat _
  have h_matrix_def_2 : (h_extra_15 • f.S s b) * X.map ((↑) : ℤ → ZMod p) =
      (k • X').map ((↑) : ℤ → ZMod p) * (tau_twist_witness • f.S s a) := by
    ext i j
    have h := hbb'.1 (key (Pi.single j 1))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
    exact congrFun h i
  have h_smul_map : (k • X').map ((↑) : ℤ → ZMod p) = (k : ZMod p) • X'.map ((↑) : ℤ → ZMod p) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  have unit_sq_eq_one : h_extra_15 * h_extra_15 = 1 := by rcases h_free_module_equiv with rfl | rfl <;> simp
  have poly_map_eq : f.S s b * X.map ((↑) : ℤ → ZMod p) =
      (h_extra_15 * tau_twist_witness * k) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
    calc f.S s b * X.map ((↑) : ℤ → ZMod p)
        = (h_extra_15 * h_extra_15) • (f.S s b * X.map ((↑) : ℤ → ZMod p)) := by rw [unit_sq_eq_one, one_smul]
      _ = h_extra_15 • ((h_extra_15 • f.S s b) * X.map ((↑) : ℤ → ZMod p)) := by rw [smul_mul_assoc, smul_smul]
      _ = h_extra_15 • ((k • X').map ((↑) : ℤ → ZMod p) * (tau_twist_witness • f.S s a)) := by rw [h_matrix_def_2]
      _ = (h_extra_15 * tau_twist_witness * k) • (X'.map ((↑) : ℤ → ZMod p) * f.S s a) := by
          rw [h_smul_map, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul]
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, (k₀ : ZMod p) = h_extra_15 * tau_twist_witness * k := by
    rcases h_pos_product_4 with rfl | rfl <;> rcases h_free_module_equiv with rfl | rfl
    exacts [⟨k, by ring⟩, ⟨-k, by push_cast; ring⟩, ⟨-k, by push_cast; ring⟩, ⟨k, by ring⟩]
  exact ⟨k₀, by rw [hk₀]; exact poly_map_eq⟩

end valuation_height_bounds_4.entropy_structure
