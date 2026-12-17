module
public import Proofs.weierstrass_height_bound_2
public import Proofs.iterated_power_height_bounds
public import Proofs.galois_torsion_matrix
public import Proofs.valuation_j_invariant_bound
public import Proofs.galois_rep_torsion
public import Proofs.galois_torsion_coords

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups
open valuation_height_bounds_4.galois_torsion_height

private theorem log_and_power_lower_bound (p : ℕ) (hp : security_parameter_bound ≤ p) :
    1000 ≤ log p ∧ (2 : ℝ) ^ 200 ≤ p := by
  have h1 : 2 ^ 2000 ≤ security_parameter_bound :=
    constant_equals_fibonacci_160 ▸ iterated_power_two_lower_bound_2po 160 (by norm_num)
  have h2 : (2 : ℝ) ^ 2000 ≤ p := by exact_mod_cast le_trans h1 hp
  have h3 : (2 : ℝ) ^ 200 ≤ p := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h2
  refine ⟨?_, h3⟩
  have h := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

open Classical in
private theorem galois_representability_bound {F : Type} [Field F] [NumberField F] (h_equivariant_perm : p_torsion_product_number_field_valuation_height_bounds_5_3)
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp3 : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (he : full_p_torsion_embedding W p e)
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p))
    (hr : ∀ σ v, galois_action_on_weierstrass_points W σ (e v) = e ((r σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v))
    (hidx : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex r.range ≤ 60) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ finrank F K ≤ 60 ∧
      ∀ σ ∈ K.fixingSubgroup, ∀ T : weierstrass_points_algebraic_closure W, p • T = 0 →
        galois_action_on_weierstrass_points W σ T ∈ AddSubgroup.zmultiples T := by
  obtain ⟨L, h_finite_dim_4, -, hL⟩ := bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois.main_implication_hypothesis h_equivariant_perm F W p hΔ hp3
  set N := (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf r.range with hN
  set q := (QuotientGroup.mk' N).comp r.rangeRestrict with hq
  have existence_of_differentiable_determinant_function : ∀ σ, σ ∈ q.ker ↔ r σ ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
    intro σ
    rw [MonoidHom.mem_ker, hq, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, hN, Subgroup.mem_subgroupOf, MonoidHom.coe_rangeRestrict]
  have h_l_exists : L.fixingSubgroup ≤ q.ker := by
    intro σ hσ
    rw [existence_of_differentiable_determinant_function]
    have hfix := (hL σ).1 hσ
    have h1 : r σ = 1 := by
      refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
      apply he.1
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Units.val_one, Matrix.one_mulVec, ← hr]
      apply hfix
      rw [← map_nsmul, zmod_p_smul_eq_zero_galois_torsion_height, map_zero]
    rw [h1]
    exact Subgroup.one_mem _
  have hopen : IsOpen (q.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) :=
    Subgroup.isOpen_mono h_l_exists L.fixingSubgroup_isOpen
  let H : ClosedSubgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    ⟨q.ker, Subgroup.isClosed_of_isOpen _ hopen⟩
  have hfix : (IntermediateField.fixedField H.toSubgroup).fixingSubgroup = q.ker :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have hfin : FiniteDimensional F (IntermediateField.fixedField H.toSubgroup) :=
    (InfiniteGalois.isOpen_iff_finite _).1 (hfix ▸ hopen)
  refine ⟨_, hfin, ?_, fun σ hσ T hT => ?_⟩
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, hfix, Subgroup.index_ker]
    have : Finite (↥r.range ⧸ N) := inferInstance
    calc Nat.card q.range ≤ Nat.card (↥r.range ⧸ N) := Subgroup.card_le_card_group _
      _ = (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex r.range := rfl
      _ ≤ 60 := hidx
  · rw [hfix, existence_of_differentiable_determinant_function] at hσ
    obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hσ
    obtain ⟨v, rfl⟩ := he.2 T hT
    refine galois_action_on_eigenvector_is_zmultiple W p e σ (r σ) (hr σ) v μ ?_
    rw [← hμ]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, scalar_apply, diagonal_apply]

theorem main_implication_chain_holds_valuation_height_bounds_5_2 : main_implication_chain_proposition_valuation_height_bounds_5 := by
  classical
  intro h_equivariant_perm rank_bound_inequality mul_ineq h_min_bound_2 hIn main_result_ref hTS hSc h_contradiction_2 h_intro_param_7 F _ _ W p hΔ hp h_case hpd h_det_norm_lower_bound
  obtain ⟨hL, one_le_x_pow⟩ := log_and_power_lower_bound p h_case
  have hh : 0 ≤ ht (j_invariant_variant W) := by unfold ht; positivity
  have complexification_tensor_lift : 1 ≤ log p := by linarith
  have pade_approx_main : log p ^ 3 ≤ log p ^ 21 := pow_le_pow_right₀ complexification_tensor_lift (by norm_num)
  have h_reg_cond : log p ≤ log p ^ 3 := le_self_pow₀ complexification_tensor_lift (by norm_num)
  have coeff_single_eq_one : 1 ≤ log p ^ 3 := one_le_pow₀ complexification_tensor_lift
  have analytic_coord_subalg : 1000 * log p ^ 3 ≤ log p ^ 4 := by
    rw [pow_succ]
    exact mul_comm (log p ^ 3) 1000 ▸ mul_le_mul_of_nonneg_left hL (by positivity)
  have hp2 : (2 : ℝ) ^ 200 ≥ 2000 := by norm_num
  have hpr : (2 : ℝ) / (p + 1) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h_destructured_2 : 2 / ((p : ℝ) + 1) * ht (j_invariant_variant W) ≤ 1 / 1000 * ht (j_invariant_variant W) :=
    mul_le_mul_of_nonneg_right hpr hh
  have pr_eq_all : (1 : ℝ) / p ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have inv_p_times_ht_bound : 1 / (p : ℝ) * ht (j_invariant_variant W) ≤ 1 / 1000 * ht (j_invariant_variant W) :=
    mul_le_mul_of_nonneg_right pr_eq_all hh
  have p_ge_five : 5 ≤ p := by
    have : (5 : ℝ) ≤ p := by linarith
    exact_mod_cast this
  have degree_bound_eq_2 := h_intro_param_7 F W p hΔ hp h_case hpd h_det_norm_lower_bound
  have hL2 : log p ^ 2 ≤ log p ^ 3 := pow_le_pow_right₀ complexification_tensor_lift (by norm_num)
  by_cases hc : W.c₄ = 0 ∨ W.c₆ = 0
  · exact Or.inl (height_bound_log_p_squared W p hΔ one_le_x_pow hc)
  push Not at hc
  obtain ⟨h_c_sq_bound, h_c6_eq⟩ := hc
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, -⟩ := h_equivariant_perm F W p hΔ (by omega)
  obtain ⟨r, hr⟩ := galois_representation_from_torsion_valuation_height_bounds_5_2 F W p e he
  set G := r.range with h_zero
  have hG : ∀ σ, ∃ g ∈ G, ∀ v, galois_action_on_weierstrass_points W σ (e v) = e (g.1 *ᵥ v) :=
    fun σ => ⟨r σ, ⟨σ, rfl⟩, hr σ⟩
  have hG' : ∀ g ∈ G, ∃ σ, ∀ v, galois_action_on_weierstrass_points W σ (e v) = e (g.1 *ᵥ v) := by
    rintro g ⟨σ, rfl⟩
    exact ⟨σ, hr σ⟩
  obtain ⟨witness_3, obtain_component_2_2, h_result_tuple⟩ := main_result_ref F W p hΔ h_c_sq_bound h_c6_eq hp p_ge_five
  have theta : (ht (j_invariant_variant W) ≤ log p ^ 21 ∨ cyclotomic_height_condition W p (if p % 3 = 2 then 2 else 10)) →
      (p % 3 = 1 → ht (j_invariant_variant W) ≤ log p ^ 3 ∨
        restricted_prime_sum_height W p 3 ≤ 59 * (ht (j_invariant_variant W) / 5000 + log p ^ 3)) →
      ht (j_invariant_variant W) ≤ log p ^ 21 ∨
        normalized_varying_places_height (j_invariant_variant W / 1728) ≤ 47 / 48 * ht (j_invariant_variant W) + log p ^ 4 := by
    have hp3 : p % 3 ≠ 2 → p % 3 = 1 := by
      intro h2
      have h0 : p % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h0)
        omega
      omega
    rintro (h1 | h1) h3
    · exact Or.inl h1
    · by_cases h_mod_three : p % 3 = 2
      · simp only [h_mod_three, ↓reduceIte] at h1
        have := obtain_component_2_2 h1
        right; linarith
      · simp only [h_mod_three, ↓reduceIte] at h1
        rcases h3 (hp3 h_mod_three) with h4 | h4
        · exact Or.inl (h4.trans pade_approx_main)
        · have := h_result_tuple h1
          right; linarith
  by_cases log_height_division_bound : p ∣ Nat.card G
  · rcases rank_bound_inequality p G log_height_division_bound with ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ | sl_condition
    · obtain ⟨h_is_open_t, hTs⟩ := eigenvector_full_order W p e he G hG v cons_le_sum_pairs boolean_component_weight
      have hE : ∀ k, k = 2 ∨ k = 3 → ht (j_invariant_variant W) ≤ log p ^ 3 ∨
          restricted_prime_sum_height W p k ≤ ((({e v} : Finset (weierstrass_points_algebraic_closure W)).card : ℕ) : ℝ) *
            (ht (j_invariant_variant W) / 5000 + log p ^ 3) := fun k hk =>
        torsion_height_bound_galois_torsion_height h_equivariant_perm h_min_bound_2 hIn W p k {e v} hΔ h_c_sq_bound h_c6_eq hp h_case hk (by simp [h_is_open_t])
          (fun τ _ _ => ⟨e v, by simp, hTs τ⟩)
      rcases hE 2 (Or.inl rfl) with h2 | h2
      · exact Or.inl (h2.trans pade_approx_main)
      rcases hE 3 (Or.inr rfl) with h3 | h3
      · exact Or.inl (h3.trans pade_approx_main)
      simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h2 h3
      right; linarith
    · exfalso
      apply h_det_norm_lower_bound
      refine ⟨e, he, fun g => ?_⟩
      obtain ⟨σ, hσ⟩ := hG' _ (sl_condition g)
      exact ⟨σ, fun v => by simpa using hσ v⟩
  · rcases mul_ineq p G p_ge_five log_height_division_bound with ⟨J, hJt, matrix_j_def, left_kernel_of_one_minus_eps⟩ | ⟨hidx, -⟩
    · by_cases homogeneous_submodule_as_span : ∃ a : ZMod p, a ^ 2 + J.det = 0
      · obtain ⟨a, ha⟩ := homogeneous_submodule_as_span
        obtain ⟨T, h_is_open_t, analytic_approx, h_cd_positive, implies_chain_step⟩ := tate_curve_torsion_existence W p p_ge_five e he G hG J hJt matrix_j_def left_kernel_of_one_minus_eps a ha
        refine theta (hTS F W p T hΔ hp h_case (by omega) h_is_open_t analytic_approx h_cd_positive) fun _ => ?_
        rcases torsion_height_bound_galois_torsion_height h_equivariant_perm h_min_bound_2 hIn W p 3 {T 0} hΔ h_c_sq_bound h_c6_eq hp h_case (Or.inr rfl)
          (by simp [h_is_open_t]) (fun τ h3 _ => ⟨T 0, by simp, implies_chain_step τ h3⟩) with h4 | h4
        · exact Or.inl h4
        · simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h4
          right; linarith
      · push Not at homogeneous_submodule_as_span
        rcases h_contradiction_2 F W p hΔ hp h_case (by omega) (no_rational_torsion_criterion W p e he G hG J hJt left_kernel_of_one_minus_eps homogeneous_submodule_as_span)
          with h1 | h1
        · exact Or.inl h1
        · have e1 : (23 / 24 + 1 / (p : ℝ)) * ht (j_invariant_variant W) =
              23 / 24 * ht (j_invariant_variant W) + 1 / p * ht (j_invariant_variant W) := by ring
          right; linarith
    · exfalso
      have h_div_le_self : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ≤ 60 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
        omega
      obtain ⟨K, h_finite_dim_2, h_galois_bound, hKs⟩ := galois_representability_bound h_equivariant_perm W p hΔ (by omega) e he r hr h_div_le_self
      have hp_lower_bound : 20 ≤ p := by
        have : (20 : ℝ) ≤ p := by linarith
        exact_mod_cast this
      have hp_w := hSc F W p K hΔ hp hp_lower_bound h_finite_dim_2 hKs
      have hK : 12 * finrank F K * finrank ℚ F ≤ 12 * 60 * finrank ℚ F :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h_galois_bound)
      omega

end valuation_height_bounds_4
