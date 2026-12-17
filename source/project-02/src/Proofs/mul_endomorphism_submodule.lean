import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private noncomputable def mul_linear_endomorphism (x : F) : (valuation_subring_data_reduced_basis_valuation k F → F) →ₗ[k] (valuation_subring_data_reduced_basis_valuation k F → F) where
  toFun α := fun P => x * α P
  map_add' α β := by funext P; simp [mul_add]
  map_smul' c α := by funext P; simp

private theorem apply_eq_mul (x : F) (α : valuation_subring_data_reduced_basis_valuation k F → F) :
    mul_linear_endomorphism x α = fun P => x * α P := rfl

private theorem mem_submodule_x [alg_closed_char_zero_with_transcendental_ext k F] (hM : valuation_multiplicative_reduced_basis_valuation) (morphism_evaluation_at_points : valuation_finite_support) (x : F)
    {α : valuation_subring_data_reduced_basis_valuation k F → F} (hα : α ∈ finite_support_valuations_span k F) : mul_linear_endomorphism x α ∈ finite_support_valuations_span k F := by
  by_cases hx : x = 0
  · have h0 : mul_linear_endomorphism x α = 0 := by funext P; simp [apply_eq_mul, hx]
    rw [h0]
    exact Submodule.zero_mem _
  have hle : finite_support_valuations_span k F ≤ (finite_support_valuations_span k F).comap (mul_linear_endomorphism x) := by
    unfold finite_support_valuations_span
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine Submodule.subset_span ?_
    show {P : valuation_subring_data_reduced_basis_valuation k F | ¬ P.upper_tail_sup 0 (x * β P)}.Finite
    have hβ' : {P : valuation_subring_data_reduced_basis_valuation k F | ¬ P.upper_tail_sup 0 (β P)}.Finite := hβ
    refine ((morphism_evaluation_at_points k F x hx).union hβ').subset fun P hP => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    apply hP
    have hx0 : P.upper_tail_sup 0 x := Or.inr (by omega)
    simpa using P.field_valuation_mul hM hx0 h.2
  exact hle hα

private theorem mem_annihilator_add [alg_closed_char_zero_with_transcendental_ext k F] (hM : valuation_multiplicative_reduced_basis_valuation) {x : F} {D E : divisor_data k F}
    (hx : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (-(D P)) x) {α : valuation_subring_data_reduced_basis_valuation k F → F} (hα : α ∈ bounded_by_divisor_span E) :
    mul_linear_endomorphism x α ∈ bounded_by_divisor_span (D + E) := by
  have hle : bounded_by_divisor_span E ≤ (bounded_by_divisor_span (D + E)).comap (mul_linear_endomorphism x) := by
    unfold bounded_by_divisor_span
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine Submodule.subset_span ?_
    intro P
    have hβ' : P.upper_tail_sup (-(E P)) (β P) := hβ P
    refine P.val_mono_valuation_algebraic_properties_3 ?_ (P.field_valuation_mul hM (hx P) hβ')
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  exact hle hα

private theorem mem_reduced_basis_valuation (x : F) {α : valuation_subring_data_reduced_basis_valuation k F → F} (hα : α ∈ const_map_witt_vector_valuation_filtration_2 k F) :
    mul_linear_endomorphism x α ∈ const_map_witt_vector_valuation_filtration_2 k F := by
  simp only [const_map_witt_vector_valuation_filtration_2, LinearMap.mem_range] at hα ⊢
  obtain ⟨f, rfl⟩ := hα
  exact ⟨x * f, by funext P; simp [apply_eq_mul]⟩

private theorem mem_annihilator_join [alg_closed_char_zero_with_transcendental_ext k F] (hM : valuation_multiplicative_reduced_basis_valuation) {x : F} {D E : divisor_data k F}
    (hx : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (-(D P)) x) {α : valuation_subring_data_reduced_basis_valuation k F → F} (hα : α ∈ bounded_by_divisor_span E ⊔ const_map_witt_vector_valuation_filtration_2 k F) :
    mul_linear_endomorphism x α ∈ bounded_by_divisor_span (D + E) ⊔ const_map_witt_vector_valuation_filtration_2 k F := by
  have hle : bounded_by_divisor_span E ⊔ const_map_witt_vector_valuation_filtration_2 k F ≤ (bounded_by_divisor_span (D + E) ⊔ const_map_witt_vector_valuation_filtration_2 k F).comap (mul_linear_endomorphism x) :=
    sup_le (fun β hβ => Submodule.mem_sup_left (mem_annihilator_add hM hx hβ))
      (fun β hβ => Submodule.mem_sup_right (mem_reduced_basis_valuation x hβ))
  exact hle hα

private noncomputable def swap_properties [alg_closed_char_zero_with_transcendental_ext k F] (hI : valuation_ring_membership_char) (hM : valuation_multiplicative_reduced_basis_valuation)
    (lam : (valuation_subring_data_reduced_basis_valuation k F → F) →ₗ[k] k) (E B : divisor_data k F)
    (is_homogeneous_2 : ∀ α ∈ bounded_by_divisor_span E ⊔ const_map_witt_vector_valuation_filtration_2 k F, lam α = 0) :
    bounded_element_submodule k (E + B) →ₗ[k] Module.Dual k (principal_divisor_class_type k (-B)) where
  toFun x := Submodule.liftQ _ (lam ∘ₗ mul_linear_endomorphism (x : F) ∘ₗ (finite_support_valuations_span k F).subtype) (by
    intro β hβ
    rw [LinearMap.mem_ker]
    have h := mem_annihilator_join hM ((hI k F (E + B) x).mp x.2) (Submodule.mem_comap.mp hβ)
    rw [add_neg_cancel_right] at h
    exact is_homogeneous_2 _ h)
  map_add' x y := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.liftQ_apply, LinearMap.add_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.coe_add, apply_eq_mul]
    rw [← map_add]
    congr 1
    funext P
    simp [add_mul]
  map_smul' c x := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.liftQ_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, SetLike.val_smul, apply_eq_mul, RingHom.id_apply]
    rw [← map_smul]
    congr 1
    funext P
    simp

private theorem lift_quotient_eval [alg_closed_char_zero_with_transcendental_ext k F] (hI : valuation_ring_membership_char) (hM : valuation_multiplicative_reduced_basis_valuation)
    (lam : (valuation_subring_data_reduced_basis_valuation k F → F) →ₗ[k] k) (E B : divisor_data k F)
    (is_homogeneous_2 : ∀ α ∈ bounded_by_divisor_span E ⊔ const_map_witt_vector_valuation_filtration_2 k F, lam α = 0) (x : bounded_element_submodule k (E + B)) (β : finite_support_valuations_span k F) :
    swap_properties hI hM lam E B is_homogeneous_2 x (Submodule.Quotient.mk β) = lam (mul_linear_endomorphism (x : F) β) := rfl

private theorem lift_quotient_injective [alg_closed_char_zero_with_transcendental_ext k F] (hI : valuation_ring_membership_char) (hM : valuation_multiplicative_reduced_basis_valuation) (morphism_evaluation_at_points : valuation_finite_support)
    (lam : (valuation_subring_data_reduced_basis_valuation k F → F) →ₗ[k] k) (E B : divisor_data k F)
    (is_homogeneous_2 : ∀ α ∈ bounded_by_divisor_span E ⊔ const_map_witt_vector_valuation_filtration_2 k F, lam α = 0) (kernel_nonzero : ∃ α ∈ finite_support_valuations_span k F, lam α ≠ 0) :
    Function.Injective (swap_properties hI hM lam E B is_homogeneous_2) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  by_contra h0
  have hx0 : (x : F) ≠ 0 := fun h => h0 (Subtype.ext h)
  obtain ⟨α, hα, h_kernel_nonzero_3⟩ := kernel_nonzero
  apply h_kernel_nonzero_3
  have hβ : mul_linear_endomorphism (x : F)⁻¹ α ∈ finite_support_valuations_span k F := mem_submodule_x hM morphism_evaluation_at_points _ hα
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (Submodule.Quotient.mk ⟨_, hβ⟩)
  rw [lift_quotient_eval, LinearMap.zero_apply] at h
  simpa [apply_eq_mul, mul_inv_cancel_left₀ hx0] using h

private theorem neg_B_quotient_trivial [alg_closed_char_zero_with_transcendental_ext k F] (hI : valuation_ring_membership_char) (morphism_evaluation_at_points : valuation_finite_support) (hD : valuation_separation)
    {B : divisor_data k F} (hB : 0 < B.degree_2) : bounded_element_submodule k (-B) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra h0
  rw [hI k F] at hf
  have hle : ∀ P : valuation_subring_data_reduced_basis_valuation k F, B P ≤ property_closed_under_division k f P := by
    intro P
    rw [valuation_agrees_with morphism_evaluation_at_points h0]
    have h := (P.iff_le_valuation h0).mp (hf P)
    simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at h
    exact h
  have hnn : 0 ≤ (property_closed_under_division k f - B).degree_2 := by
    unfold divisor_data.degree_2
    rw [Finsupp.sum]
    exact Finset.sum_nonneg fun P _ => by
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      linarith [hle P]
  rw [divisor_data.degree_sub, hD k F f h0] at hnn
  omega

theorem main_result_reduced_basis_valuation_2 : implication_chain_ten_props := by
  intro h_matrix_eq _ _ hI hD morphism_evaluation_at_points hM _ _ _ k F _ _ _ _ lam mu E E' is_homogeneous_2 h_mu_bound_2 kernel_nonzero
  by_cases h_v_mu_nonneg : ∀ α ∈ finite_support_valuations_span k F, mu α = 0
  · refine ⟨0, fun α hα => ?_⟩
    have h0 : (fun P : valuation_subring_data_reduced_basis_valuation k F => (0 : F) * α P) = 0 := by funext P; simp
    rw [h_v_mu_nonneg α hα, h0, map_zero]
  push Not at h_v_mu_nonneg
  have hP : Nonempty (valuation_subring_data_reduced_basis_valuation k F) := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨α, _, hα0⟩ := kernel_nonzero
    apply hα0
    have h0 : α = 0 := funext fun P => (IsEmpty.false P).elim
    rw [h0, map_zero]
  obtain ⟨γ, hγ⟩ := h_matrix_eq k F
  set n : ℕ := (3 * γ - E.degree_2 - E'.degree_2).toNat + 1 with hn
  have hn' : 3 * γ - E.degree_2 - E'.degree_2 ≤ ((3 * γ - E.degree_2 - E'.degree_2).toNat : ℤ) := Int.self_le_toNat _
  set B : divisor_data k F := Finsupp.single (Classical.arbitrary (valuation_subring_data_reduced_basis_valuation k F)) (n : ℤ) with b_def
  have h_choice_3 : B.degree_2 = n := by
    unfold divisor_data.degree_2
    rw [b_def, Finsupp.sum_single_index rfl]
  have neg_b_quotient_trivial : bounded_element_submodule k (-B) = ⊥ := neg_B_quotient_trivial hI morphism_evaluation_at_points hD (by rw [h_choice_3]; omega)
  have : FiniteDimensional k (principal_divisor_class_type k (-B)) := (hγ (-B)).1
  have hd : (Module.finrank k (Module.Dual k (principal_divisor_class_type k (-B))) : ℤ) = n + γ - 1 := by
    rw [Subspace.dual_finrank_eq]
    have h := (hγ (-B)).2
    rw [neg_b_quotient_trivial, finrank_bot, divisor_data.valuation_neg_reduced_basis_valuation, h_choice_3] at h
    unfold principal_divisor_class_rank at h
    push_cast at h
    omega
  have h1 : E.degree_2 + n + 1 - γ ≤ (Module.finrank k (bounded_element_submodule k (E + B)) : ℤ) := by
    have h := (hγ (E + B)).2
    rw [divisor_data.add_is_additive, h_choice_3] at h
    have : (0 : ℤ) ≤ principal_divisor_class_rank k (E + B) := Int.natCast_nonneg _
    omega
  have h2 : E'.degree_2 + n + 1 - γ ≤ (Module.finrank k (bounded_element_submodule k (E' + B)) : ℤ) := by
    have h := (hγ (E' + B)).2
    rw [divisor_data.add_is_additive, h_choice_3] at h
    have : (0 : ℤ) ≤ principal_divisor_class_rank k (E' + B) := Int.natCast_nonneg _
    omega
  have hi1 := lift_quotient_injective hI hM morphism_evaluation_at_points lam E B is_homogeneous_2 kernel_nonzero
  have norm_inv_two_i_complex_le_one := lift_quotient_injective hI hM morphism_evaluation_at_points mu E' B h_mu_bound_2 h_v_mu_nonneg
  set s := LinearMap.range (swap_properties hI hM lam E B is_homogeneous_2)
  set t := LinearMap.range (swap_properties hI hM mu E' B h_mu_bound_2)
  have hs : Module.finrank k s = Module.finrank k (bounded_element_submodule k (E + B)) :=
    LinearMap.finrank_range_of_inj hi1
  have ht : Module.finrank k t = Module.finrank k (bounded_element_submodule k (E' + B)) :=
    LinearMap.finrank_range_of_inj norm_inv_two_i_complex_le_one
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq s t
  have hsup : Module.finrank k ↥(s ⊔ t) ≤ Module.finrank k (Module.Dual k (principal_divisor_class_type k (-B))) :=
    Submodule.finrank_le _
  have hinf : s ⊓ t ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    have hsum' : (Module.finrank k ↥(s ⊔ t) : ℤ) =
        Module.finrank k (bounded_element_submodule k (E + B)) + Module.finrank k (bounded_element_submodule k (E' + B)) := by
      rw [← hs, ← ht]
      exact_mod_cast hsum
    have a_sup_morphism_eq_top : (Module.finrank k ↥(s ⊔ t) : ℤ) ≤ Module.finrank k (Module.Dual k (principal_divisor_class_type k (-B))) :=
      by exact_mod_cast hsup
    omega
  obtain ⟨v, frame_derivative_formula, cons_le_sum_pairs⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := Submodule.mem_inf.mp frame_derivative_formula
  have clopen_constant : (x₂ : F) ≠ 0 := by
    intro h
    have : x₂ = 0 := Subtype.ext h
    rw [this, map_zero] at hx₂
    exact cons_le_sum_pairs hx₂.symm
  refine ⟨x₁ / x₂, fun α hα => ?_⟩
  have hβ : mul_linear_endomorphism (x₂ : F)⁻¹ α ∈ finite_support_valuations_span k F := mem_submodule_x hM morphism_evaluation_at_points _ hα
  have h := LinearMap.congr_fun (hx₁.trans hx₂.symm) (Submodule.Quotient.mk ⟨_, hβ⟩)
  rw [lift_quotient_eval, lift_quotient_eval] at h
  have e1 : mul_linear_endomorphism (x₂ : F) (mul_linear_endomorphism (x₂ : F)⁻¹ α) = α := by
    funext P
    simp [apply_eq_mul, mul_inv_cancel_left₀ clopen_constant]
  have e2 : mul_linear_endomorphism (x₁ : F) (mul_linear_endomorphism (x₂ : F)⁻¹ α) = fun P => (x₁ : F) / x₂ * α P := by
    funext P
    simp only [apply_eq_mul]
    rw [div_eq_mul_inv, mul_assoc]
  rw [e1, e2] at h
  exact h.symm

end bounded_height_framework.reduced_basis_valuation
