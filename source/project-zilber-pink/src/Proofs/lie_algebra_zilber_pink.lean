import Proofs.automorphic_forms_symplectic
set_option autoImplicit false
noncomputable section
namespace automorphic_forms.unitary_finite_order_is_real
open Matrix matrix_quadratic_form_bounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev ψ : matrix_over g ℚ →+* matrix_over g ℝ := (Rat.castHom ℝ).mapMatrix
theorem psi_injective : Function.Injective (ψ (g := g)) := Matrix.map_injective (Rat.cast_injective (α := ℝ))
theorem psi_smul_rat (q : ℚ) (a : matrix_over g ℚ) : ψ (q • a) = q • ψ a := by ext i j; simp [Rat.smul_def]

theorem gamma_in_level3_implies_L_property {𝔥 : Lie g} {u v : matrix_over g ℝ} (u1 : u * v = 1) (h : seminorm_structure 𝔥 u) (h' : seminorm_structure 𝔥 v) :
    ∃ φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥, ∀ A : 𝔥, u * ψ A.1 * v = ψ (φ A).1 := by
  have double_submodule_via_product := mul_eq_one_comm.1 u1
  choose B hB e using fun A : 𝔥 => h A.1 A.2
  have e' : ∀ A, ψ (B A) = u * ψ A.1 * v := fun A => by rw [show u * ψ A.1 = ψ (B A) * u from e A, mul_assoc, u1, mul_one]
  let f : 𝔥 →ₗ⁅ℚ⁆ 𝔥 :=
    { toFun := fun A => ⟨B A, hB A⟩
      map_add' := fun a b => Subtype.ext (psi_injective (by
        change ψ (B (a + b)) = ψ (B a + B b)
        rw [map_add, e', e', e', ← add_mul, ← mul_add, ← map_add]; rfl))
      map_smul' := fun q a => Subtype.ext (psi_injective (by
        change ψ (B (q • a)) = ψ (q • B a)
        rw [psi_smul_rat, e', e', ← smul_mul_assoc, ← mul_smul_comm, ← psi_smul_rat]; rfl))
      map_lie' := fun {a b} => Subtype.ext (psi_injective (by
        change ψ (B ⁅a, b⁆) = ψ (B a * B b - B b * B a)
        rw [e', show (⁅a, b⁆ : 𝔥).1 = a.1 * b.1 - b.1 * a.1 from rfl, map_sub, map_sub, map_mul, map_mul, map_mul,
          map_mul, e', e']
        linear_combination (norm := noncomm_ring) u * ψ b.1 * double_submodule_via_product * ψ a.1 * v - u * ψ a.1 * double_submodule_via_product * ψ b.1 * v)) }
  refine ⟨LieEquiv.ofBijective f ⟨fun a b hab => Subtype.ext (psi_injective ?_), fun a => ?_⟩, fun A => (e' A).symm⟩
  · have : u * ψ a.1 * v = u * ψ b.1 * v := (e' a).symm.trans ((congrArg (fun x : 𝔥 => ψ x.1) hab).trans (e' b))
    linear_combination (norm := noncomm_ring) v * this * u - double_submodule_via_product * (ψ a.1 - ψ b.1) * (v * u) - (ψ a.1 - ψ b.1) * double_submodule_via_product
  · obtain ⟨b, hb, e⟩ := h' a.1 a.2
    refine ⟨⟨b, hb⟩, Subtype.ext (psi_injective ((e' _).trans ?_))⟩
    rw [mul_assoc, ← show v * ψ a.1 = ψ b * v from e, ← mul_assoc, u1, one_mul]

theorem zilber_pink_proved (l1 : inverse_sq_list) : main_implication_chain_automorphic_forms_2 := by
  classical
  rintro act h_act g 𝔥 Γ exists_integer_valued_element_sharing_kernel kernel_nonzero hn ⟨F, hF⟩ ⟨N₀, triangular_action_conditions, hN⟩
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := act g
  have h_chain_boxes : ∀ τ ∈ symm_implies g, ∀ A, is_eigenvalue_condition τ A ↔ A = cast_to_complex τ := fun τ hτ => ((l1 g).1 τ hτ).2.2.2.2
  have inverse_right_mul_eq_one : ∀ u : Γ, u.1.1 * u⁻¹.1.1 = 1 := fun u => congrArg (fun x : Γ => x.1.1) (mul_inv_cancel u)
  have rat : ∀ u : Γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (θ : matrix_over g ℝ →ₗ[ℝ] matrix_over g ℝ), (∀ A : 𝔥, θ (ψ A.1) = ψ (φ A).1) ∧
      ∀ τ ∈ h_omega_set 𝔥, ∀ Y, is_eigenvalue_condition τ Y → is_eigenvalue_condition (extend_y_to_sum_type u.1.1 τ) (θ Y) := fun u => by
    obtain ⟨φ, hφ⟩ := gamma_in_level3_implies_L_property (inverse_right_mul_eq_one u) (hn _ u.2) (hn _ u⁻¹.2)
    refine ⟨φ, LinearMap.mulLeftRight ℝ (u.1.1, u⁻¹.1.1), hφ, fun τ hτ Y hY => ?_⟩
    obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := (a_le_t_minus_invR_times_J_with_Q _ u.1.2).2.2 τ hτ.1
    rw [h_chain_boxes _ bound_iterated, k_leq_R_bound, (h_chain_boxes τ hτ.1 Y).1 hY, inv_eq_right_inv (inverse_right_mul_eq_one u)]
    rfl
  let ι : multiplicative_submultiplicative g →* symplecticGroup (Fin g) ℝ := MonoidHom.mk' (fun δ => ⟨delta_to_real_matrix δ, a2 δ⟩) fun _ _ =>
    Subtype.ext (Matrix.map_mul (f := Int.castRingHom ℝ))
  let H : Subgroup Γ := ι.range.comap Γ.subtype
  have hH : ∀ (u : Γ) (δ : multiplicative_submultiplicative g), u.1.1 = delta_to_real_matrix δ → u ∈ H := fun u δ e => ⟨δ, Subtype.ext e.symm⟩
  have rep : ∀ (u : Γ) (δ : multiplicative_submultiplicative g), u.1.1 = delta_to_real_matrix δ →
      structure_lt_m 𝔥 (fun u : Γ => extend_y_to_sum_type u.1.1) (fun u τ => (lower_left_block_action u.1.1 τ).det) 1 u δ := fun u δ e τ _ => by
    dsimp only
    rw [e, (a1 δ τ).1, (a1 δ τ).2, pow_one]
    exact ⟨rfl, rfl⟩
  haveI : Finite (Γ ⧸ H) := Finite.of_surjective (fun v : F => ((v.1⁻¹ : Γ) : Γ ⧸ H)) fun q => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨v, boolean_component_weight, δ, e⟩ := hF u⁻¹
    exact ⟨⟨v, boolean_component_weight⟩, (QuotientGroup.eq.2 (hH _ δ e)).symm⟩
  haveI : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨τ₀, t1, Y, t2, sum_bounded_by_next_growth⟩ := id kernel_nonzero
  choose n n0 hc using fun v : Γ => h_act g 𝔥 τ₀ ⟨t1, exists_integer_valued_element_sharing_kernel, (h_chain_boxes τ₀ t1 Y).1 sum_bounded_by_next_growth ▸ t2⟩ v.1.1 v.1.2 (hn _ v.2)
  refine ⟨exists_integer_valued_element_sharing_kernel, kernel_nonzero, one_pos, fun τ hτ => ⟨a3 τ, fun γ => ⟨⟨((a_le_t_minus_invR_times_J_with_Q _ γ.1.2).2.2 τ hτ.1).1, ?_⟩, fun δ => ?_⟩⟩,
    fun γ => ⟨(a_le_t_minus_invR_times_J_with_Q _ γ.1.2).1.mono fun _ h => h.1, fun p q => ((a_le_t_minus_invR_times_J_with_Q _ γ.1.2).2.1 p q).mono fun _ h => h.1⟩, rat,
    fun γ τ hτ => ?_, H.normalCore, N₀ * ∏ v ∈ F, n v, inferInstance, inferInstance,
    mul_pos triangular_action_conditions (Finset.prod_pos fun v _ => n0 v), fun γ hγ => ?_, fun δ hδ h_degree_bound_12 => ?_⟩
  · obtain ⟨φ, θ, h1, h2⟩ := rat γ
    obtain ⟨Y, one_le_y_x, y2⟩ := hτ.2
    refine ⟨θ Y, (Submodule.span_le (p := (real_span_lie 𝔥).comap θ)).2 ?_ one_le_y_x, h2 τ hτ Y y2⟩
    rintro _ ⟨A, hA, rfl⟩
    exact Submodule.subset_span ⟨_, (φ ⟨A, hA⟩).2, (h1 ⟨A, hA⟩).symm⟩
  · obtain ⟨bound_iterated, k_leq_R_bound⟩ := ((a_le_t_minus_invR_times_J_with_Q _ γ.1.2).2.2 τ hτ.1).2.2.2 _ δ.1.2
    exact ⟨bound_iterated, (congrArg det k_leq_R_bound).trans (det_mul _ _)⟩
  · rw [pow_one, pow_one]
    exact ((a_le_t_minus_invR_times_J_with_Q _ γ.1.2).2.2 τ hτ.1).2.2.1
  · obtain ⟨δ, e⟩ := H.normalCore_le hγ
    exact ⟨δ, rep γ δ (congrArg Subtype.val e).symm⟩
  · obtain ⟨γ, e⟩ := hN δ (fun p q => (Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)).trans (hδ p q)) h_degree_bound_12
    refine ⟨γ, fun b => ?_, rep γ δ e⟩
    obtain ⟨v, boolean_component_weight, ε, e1⟩ := hF b
    obtain ⟨δ', e2⟩ := hc v δ (fun p q => (Int.natCast_dvd_natCast.2
      ((Finset.dvd_prod_of_mem n boolean_component_weight).mul_left _)).trans (hδ p q)) h_degree_bound_12
    have m1 := hH _ ε e1
    have double_poly_map := hH (v * γ * v⁻¹) δ' (by
      change v.1.1 * γ.1.1 * v⁻¹.1.1 = _
      rw [show γ.1.1 = delta_to_real_matrix δ from e, e2, mul_assoc, inverse_right_mul_eq_one, mul_one])
    convert H.mul_mem (H.mul_mem m1 double_poly_map) (H.inv_mem m1) using 1
    group
end automorphic_forms.unitary_finite_order_is_real
