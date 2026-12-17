module
public import Proofs.galois_torsion_weierstrass
public import Proofs.elliptic_invariants_lattice
public import Proofs.inertia_galois_action
public import Proofs.galois_height_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Order

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem height_one_val_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation_log_at w (x * y) = valuation_log_at w x + valuation_log_at w y := by
  unfold valuation_log_at
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem height_one_homogeneous_on_power (x : L) (k : ℤ) : valuation_log_at w (x ^ k) = k * valuation_log_at w x := by
  unfold valuation_log_at
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem height_one_inverse_negation (x : L) : valuation_log_at w x⁻¹ = -valuation_log_at w x := by
  simpa using height_one_homogeneous_on_power w x (-1)

private theorem height_one_nonneg_iff_valuation_le_one {x : L} (hx : x ≠ 0) : 0 ≤ valuation_log_at w x ↔ w.valuation L x ≤ 1 := by
  unfold valuation_log_at
  rw [neg_nonneg, ← WithZero.exp_le_exp, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx),
    WithZero.exp_zero]

private theorem height_one_valuation_of_product (s : Finset L) (hs : ∀ x ∈ s, x ≠ 0) :
    valuation_log_at w (∏ x ∈ s, x) = ∑ x ∈ s, valuation_log_at w x := by
  induction s using Finset.induction_on with
  | empty => simp [valuation_log_at]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      height_one_val_mul w (hs a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun x hx => hs x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hs x (Finset.mem_insert_of_mem hx)]

end Order
section Inertia

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]

private theorem valuation_fixed_by_galois_valuation_height_bounds_5.height_one_valuation_invariant_under_galois {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : valuation_fixed_by_galois_valuation_height_bounds_5 w σ) {x : L} (hx : w.valuation L x ≤ 1) : w.valuation L (σ x) ≤ 1 := by
  have h : σ x = x + (σ x - x) := by ring
  rw [h]
  exact Valuation.map_add_le _ hx (hσ x hx).le

private theorem valuation_fixed_by_galois_valuation_height_bounds_5.valuation_lt_one_preserved_by_galois {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : valuation_fixed_by_galois_valuation_height_bounds_5 w σ) {x : L} (hx : w.valuation L x < 1) : w.valuation L (σ x) < 1 := by
  have h : σ x = x + (σ x - x) := by ring
  rw [h]
  exact Valuation.map_add_lt _ hx (hσ x hx.le)

private theorem valuation_fixed_by_galois_valuation_height_bounds_5.mul {w : HeightOneSpectrum (𝓞 L)} {σ τ : L ≃ₐ[F] L}
    (hσ : valuation_fixed_by_galois_valuation_height_bounds_5 w σ) (hτ : valuation_fixed_by_galois_valuation_height_bounds_5 w τ) : valuation_fixed_by_galois_valuation_height_bounds_5 w (σ * τ) := by
  intro x hx
  have h : (σ * τ) x - x = σ (τ x - x) + (σ x - x) := by
    rw [AlgEquiv.mul_apply, map_sub]
    ring
  rw [h]
  exact Valuation.map_add_lt _ (hσ.valuation_lt_one_preserved_by_galois (hτ x hx)) (hσ x hx)

private theorem valuation_stabilizer_one (w : HeightOneSpectrum (𝓞 L)) : valuation_fixed_by_galois_valuation_height_bounds_5 w (1 : L ≃ₐ[F] L) :=
  fun x _ => by simp

private def galois_stabilizer_subgroup [FiniteDimensional F L] (w : HeightOneSpectrum (𝓞 L)) : Subgroup (L ≃ₐ[F] L) where
  carrier := {σ | valuation_fixed_by_galois_valuation_height_bounds_5 w σ}
  one_mem' := valuation_stabilizer_one w
  mul_mem' hσ hτ := valuation_fixed_by_galois_valuation_height_bounds_5.mul hσ hτ
  inv_mem' := by
    intro σ hσ
    have house_pow_le_pow_house : ∀ n : ℕ, valuation_fixed_by_galois_valuation_height_bounds_5 w (σ ^ n) := by
      intro n
      induction n with
      | zero => exact valuation_stabilizer_one w
      | succ n ih => rw [pow_succ]; exact ih.mul hσ
    have h : σ ^ (orderOf σ - 1) = σ⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel (orderOf_pos σ),
        pow_orderOf_eq_one]
    show valuation_fixed_by_galois_valuation_height_bounds_5 w σ⁻¹
    rw [← h]
    exact house_pow_le_pow_house _

private theorem valuation_of_transformed_element_valuation_height_bounds_5 {w : HeightOneSpectrum (𝓞 L)} {τ : L ≃ₐ[F] L}
    (hτ : ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (τ x) ≤ 1) {ϖ : L}
    (hϖ : valuation_log_at w ϖ = 1) {x : L} (hx : x ≠ 0) : valuation_log_at w (τ x) = valuation_log_at w x * valuation_log_at w (τ ϖ) := by
  have h_varpi_ne_zero : ϖ ≠ 0 := by
    rintro rfl
    simp [valuation_log_at] at hϖ
  have transition_matrix_existence : ϖ ^ valuation_log_at w x ≠ 0 := zpow_ne_zero _ h_varpi_ne_zero
  set u := x * (ϖ ^ valuation_log_at w x)⁻¹ with h_u_exists_2
  have hu0 : u ≠ 0 := mul_ne_zero hx (inv_ne_zero transition_matrix_existence)
  have tau_u_ne_zero : τ u ≠ 0 := by simpa using hu0
  have hu : valuation_log_at w u = 0 := by
    rw [height_one_val_mul w hx (inv_ne_zero transition_matrix_existence), height_one_inverse_negation, height_one_homogeneous_on_power, hϖ]
    ring
  have h_bool_weight : valuation_log_at w (τ u) = 0 := by
    have h1 : 0 ≤ valuation_log_at w (τ u) :=
      (height_one_nonneg_iff_valuation_le_one w tau_u_ne_zero).2 (hτ u ((height_one_nonneg_iff_valuation_le_one w hu0).1 hu.ge))
    have hu' : valuation_log_at w u⁻¹ = 0 := by rw [height_one_inverse_negation, hu, neg_zero]
    have h2 : 0 ≤ valuation_log_at w (τ u⁻¹) :=
      (height_one_nonneg_iff_valuation_le_one w (by simpa using hu0)).2
        (hτ _ ((height_one_nonneg_iff_valuation_le_one w (inv_ne_zero hu0)).1 hu'.ge))
    rw [map_inv₀, height_one_inverse_negation] at h2
    omega
  have hx' : x = u * ϖ ^ valuation_log_at w x := by
    rw [h_u_exists_2, mul_assoc, inv_mul_cancel₀ transition_matrix_existence, mul_one]
  conv_lhs => rw [hx']
  rw [map_mul, map_zpow₀, height_one_val_mul w tau_u_ne_zero (zpow_ne_zero _ (by simpa using h_varpi_ne_zero)), h_bool_weight,
    height_one_homogeneous_on_power]
  ring

private theorem stabilizer_preserves_normalized_valuation [FiniteDimensional F L] {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ galois_stabilizer_subgroup w) (x : L) : valuation_log_at w (σ x) = valuation_log_at w x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨ϖ, max_image_witness⟩ := w.valuation_exists_uniformizer L
  have hϖ : valuation_log_at w ϖ = 1 := by simp [valuation_log_at, max_image_witness]
  have h_varpi_ne_zero : ϖ ≠ 0 := by
    rintro rfl
    simp [valuation_log_at] at hϖ
  have hσ' : valuation_fixed_by_galois_valuation_height_bounds_5 w σ⁻¹ := (galois_stabilizer_subgroup w).inv_mem hσ
  have hc : valuation_log_at w (σ ϖ) * valuation_log_at w (σ⁻¹ ϖ) = 1 := by
    have h := valuation_of_transformed_element_valuation_height_bounds_5 (τ := σ⁻¹) (fun y hy => hσ'.height_one_valuation_invariant_under_galois hy) hϖ
      (x := σ ϖ) (by simpa using h_varpi_ne_zero)
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply, hϖ] at h
    exact h.symm
  have hc0 : 0 ≤ valuation_log_at w (σ ϖ) :=
    (height_one_nonneg_iff_valuation_le_one w (by simpa using h_varpi_ne_zero)).2
      ((show valuation_fixed_by_galois_valuation_height_bounds_5 w σ from hσ).height_one_valuation_invariant_under_galois ((height_one_nonneg_iff_valuation_le_one w h_varpi_ne_zero).1 (by omega)))
  have hc1 : valuation_log_at w (σ ϖ) = 1 := Int.eq_one_of_mul_eq_one_right hc0 hc
  rw [valuation_of_transformed_element_valuation_height_bounds_5 (fun y hy => (show valuation_fixed_by_galois_valuation_height_bounds_5 w σ from hσ).height_one_valuation_invariant_under_galois hy) hϖ hx, hc1,
    mul_one]

end Inertia
section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L] {W : WeierstrassCurve F} {p : ℕ}

private theorem galois_action_on_torsion_valuation_height_bounds_5.matrix_representation_unique
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    {σ : L ≃ₐ[F] L} {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : galois_action_on_torsion_valuation_height_bounds_5 e σ M)
    (h' : galois_action_on_torsion_valuation_height_bounds_5 e σ M') : M = M' := by
  have boolean_component_weight : ∀ v, M.mulVec v = M'.mulVec v := fun v => he ((h v).symm.trans (h' v))
  ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (boolean_component_weight (Pi.single j 1)) i

private theorem identity_matrix_representation (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) :
    galois_action_on_torsion_valuation_height_bounds_5 e (1 : L ≃ₐ[F] L) 1 := by
  intro v
  rw [Matrix.one_mulVec]
  generalize e v = P
  cases P <;> rfl

private theorem galois_action_on_torsion_valuation_height_bounds_5.mul {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point}
    {σ τ : L ≃ₐ[F] L} {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : galois_action_on_torsion_valuation_height_bounds_5 e σ M)
    (hτ : galois_action_on_torsion_valuation_height_bounds_5 e τ N) : galois_action_on_torsion_valuation_height_bounds_5 e (σ * τ) (M * N) := by
  intro v
  have hc : ((σ * τ : L ≃ₐ[F] L) : L →ₐ[F] L) = (σ : L →ₐ[F] L).comp (τ : L →ₐ[F] L) :=
    AlgHom.ext fun _ => rfl
  rw [hc, ← WeierstrassCurve.Affine.Point.map_map, hτ v, hσ, Matrix.mulVec_mulVec]

private theorem weierstrass_curve_torsion_matrix_conjugacy [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (coroot_commutes_with_other_e : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), galois_action_on_torsion_valuation_height_bounds_5 e σ M := by
  set φ := WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L)
  have hmem : ∀ v, φ (e v) ∈ e.range := by
    intro v
    refine coroot_commutes_with_other_e _ ?_
    have boolean_component_weight : p • v = 0 := by
      ext i
      simp
    rw [← map_nsmul, ← map_nsmul, boolean_component_weight, map_zero, map_zero]
  choose g hg using hmem
  have bound_add_diophantine_approximation_bounds_7 : ∀ a b, g (a + b) = g a + g b := by
    intro a b
    apply he
    rw [hg, map_add, map_add, map_add, hg, hg]
  let f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := g
      map_zero' := he (by rw [hg, map_zero, map_zero])
      map_add' := bound_add_diophantine_approximation_bounds_7 }
  refine ⟨LinearMap.toMatrix' (f.toZModLinearMap p), fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hg v).symm

private noncomputable def galois_to_matrix_homomorphism [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (coroot_commutes_with_other_e : ∀ T, p • T = 0 → T ∈ e.range) : (L ≃ₐ[F] L) →* (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun σ => (weierstrass_curve_torsion_matrix_conjugacy he coroot_commutes_with_other_e σ).choose
      map_one' := (weierstrass_curve_torsion_matrix_conjugacy he coroot_commutes_with_other_e 1).choose_spec.matrix_representation_unique he
        (identity_matrix_representation e)
      map_mul' := fun σ τ => (weierstrass_curve_torsion_matrix_conjugacy he coroot_commutes_with_other_e (σ * τ)).choose_spec.matrix_representation_unique he
        ((weierstrass_curve_torsion_matrix_conjugacy he coroot_commutes_with_other_e σ).choose_spec.mul
          (weierstrass_curve_torsion_matrix_conjugacy he coroot_commutes_with_other_e τ).choose_spec) }

private theorem matrix_homomorphism_satisfies_representation [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (coroot_commutes_with_other_e : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    galois_action_on_torsion_valuation_height_bounds_5 e σ (galois_to_matrix_homomorphism he coroot_commutes_with_other_e σ : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  (weierstrass_curve_torsion_matrix_conjugacy he coroot_commutes_with_other_e σ).choose_spec

end Torsion
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem existence_of_order_p_galois_element
    (det_bound : theta_modular_covariance) (h_w_le_lift : existence_of_beta_sequence_valuation_height_bounds_5) (power_ineq_hy1 : galois_compatibility_of_beta_valuation_height_bounds_5) (noetherian_implies_local_constancy : theta_cubic_identities)
    (h_tau : distinct_vectors_ratio_approximation) (h_intro_var_14 : sl2_action_polynomial_identity) (h_jacobian_comp : matrix_factorization_finite_set) (h_gen_membership : j_invariant_surjective_equiv)
    (h_all_in_o : j_invariant_ramification_order_valuation_height_bounds_5_2) (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (beta_divisibility : beta_difference_divisibility_valuation_height_bounds_5) (h_vars_subset : valuation_root_bound_valuation_height_bounds_5)
    (h_q_plus_one_bound : single_function_q_expansion_conjecture_valuation_height_bounds_5_3) (h_q_lt_two_pow : vector_q_expansion_conjecture_valuation_height_bounds_5_3) (card_lower_bound_2 : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : Weierstrass_cyclotomic_data F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : lies_over_height_one w v) (le_self_pow_six : valuation_log_at v (6 * p : F) = 0)
    (boolean_component_weight : 0 < -valuation_log_at v (j_invariant_variant W) ∧ -valuation_log_at v (j_invariant_variant W) < p) :
    ∃ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)), valuation_fixed_by_galois_valuation_height_bounds_5 w σ ∧
      galois_action_on_torsion_valuation_height_bounds_5 P.e σ M ∧ orderOf M = p := by
  obtain ⟨y, hy0, h_height_bound_2, m, hm, integrality_result⟩ := main_theorem_height_bound det_bound h_w_le_lift power_ineq_hy1 noetherian_implies_local_constancy h_tau
    h_intro_var_14 h_jacobian_comp h_gen_membership h_all_in_o left_kernel_of_one_minus_eps beta_divisibility h_vars_subset h_q_plus_one_bound h_q_lt_two_pow card_lower_bound_2 hΔ hp hζ P hwv le_self_pow_six boolean_component_weight
  by_contra kernel_nonzero
  set I := galois_stabilizer_subgroup (F := F) w with hI
  set ρ := (galois_to_matrix_homomorphism P.e_injective_3 P.torsion_in_range).comp I.subtype with hρ
  have hcard : ¬ p ∣ Nat.card ρ.range := by
    intro hd
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
    obtain ⟨σ, hσ⟩ := g.2
    have add_order_eq_n : orderOf ((ρ σ : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) = p := by
      rw [orderOf_units, hσ, Subgroup.orderOf_coe, hg]
    exact kernel_nonzero ⟨σ, _, σ.2, matrix_homomorphism_satisfies_representation P.e_injective_3 P.torsion_in_range (σ : L ≃ₐ[F] L),
      add_order_eq_n⟩
  have existence_of_differentiable_determinant_function : ρ.ker ≤ MulAction.stabilizer I y := by
    intro σ hσ
    rw [MulAction.mem_stabilizer_iff]
    have h1 : (galois_to_matrix_homomorphism P.e_injective_3 P.torsion_in_range (σ : L ≃ₐ[F] L) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 := by
      rw [MonoidHom.mem_ker] at hσ
      exact congrArg Units.val hσ
    have h2 := matrix_homomorphism_satisfies_representation P.e_injective_3 P.torsion_in_range (σ : L ≃ₐ[F] L)
    rw [h1] at h2
    exact h_height_bound_2 _ h2
  have hk : ¬ p ∣ (MulAction.orbit I y).ncard := by
    rw [← MulAction.index_stabilizer]
    exact fun h => hcard ((Subgroup.index_ker ρ) ▸ h.trans (Subgroup.index_dvd_of_le existence_of_differentiable_determinant_function))
  have hfin : (MulAction.orbit I y).Finite := Set.finite_range fun g : I => g • y
  set s := hfin.toFinset with h_s_def
  have hmem : ∀ x, x ∈ s ↔ ∃ g : I, (g : L ≃ₐ[F] L) y = x := by
    intro x
    rw [Set.Finite.mem_toFinset, MulAction.mem_orbit_iff]
    rfl
  have hs : ∀ x ∈ s, x ≠ 0 ∧ valuation_log_at w x = valuation_log_at w y := by
    intro x hx
    obtain ⟨g, rfl⟩ := (hmem x).1 hx
    exact ⟨by simpa using hy0, stabilizer_preserves_normalized_valuation g.2 y⟩
  have h_base_change_zero : valuation_log_at w (∏ x ∈ s, x) = s.card * valuation_log_at w y := by
    rw [height_one_valuation_of_product w s fun x hx => (hs x hx).1, Finset.sum_congr rfl fun x hx => (hs x hx).2,
      Finset.sum_const, nsmul_eq_mul]
  have hfix : ∀ σ ∈ I, σ (∏ x ∈ s, x) = ∏ x ∈ s, x := by
    intro σ hσ
    rw [map_prod]
    refine Finset.prod_nbij' (fun x => σ x) (fun x => σ.symm x) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro x hx
      obtain ⟨g, rfl⟩ := (hmem x).1 hx
      exact (hmem _).2 ⟨⟨σ, hσ⟩ * g, rfl⟩
    · intro x hx
      obtain ⟨g, rfl⟩ := (hmem x).1 hx
      exact (hmem _).2 ⟨⟨σ, hσ⟩⁻¹ * g, rfl⟩
    · intro x _
      simp
    · intro x _
      simp
  have hN : 0 < ramification_index_of_height_one (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have product_rule_arg : ¬ (ramification_index_of_height_one (F := F) w : ℤ) ∣ valuation_log_at w (∏ x ∈ s, x) := by
    rw [h_base_change_zero]
    rintro ⟨t, ht⟩
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    have h1 : (ramification_index_of_height_one (F := F) w : ℤ) * (s.card * m) =
        ramification_index_of_height_one (F := F) w * (p * t) := by
      linear_combination (-(s.card : ℤ)) * integrality_result + (p : ℤ) * ht
    have h2 := mul_left_cancel₀ (by exact_mod_cast hN.ne') h1
    rcases hpz.dvd_or_dvd ⟨t, h2⟩ with h3 | h3
    · rw [← Set.ncard_eq_toFinset_card _ hfin] at h3
      exact hk (Int.natCast_dvd_natCast.mp h3)
    · exact hm h3
  obtain ⟨σ, hσ, h_sigma_cond⟩ := nonfixed_element_under_inertia hwv _ product_rule_arg
  exact h_sigma_cond (hfix σ hσ)

end valuation_height_bounds_4
