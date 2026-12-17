module
public import Proofs.diagram_isomorphism_measure

public section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : geometric_data_bundle R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

private theorem submodule_le_span {ι : Type} (y : ι → K) (m : ℕ) :
    span_power B y m ≤ Submodule.span B (Set.range fun γ : Fin m → ι => finsupp_single_sum y γ) := by
  induction m with
  | zero =>
    rw [span_power, pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨Fin.elim0, by simp [finsupp_single_sum]⟩
  | succ m ih =>
    rw [span_power, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [finsupp_single_sum, Fin.prod_univ_castSucc]⟩

private theorem element_in_span_of_its_elements {ι : Type} (y : ι → K) (m : ℕ) (p : span_power B y m) :
    p ∈ Submodule.span B (Set.range fun γ : Fin m → ι =>
      (⟨finsupp_single_sum y γ, finsupp_single_sum_in_chart_scheme_span B y γ⟩ : span_power B y m)) := by
  have key := submodule_le_span y m p.2
  rw [show (Set.range fun γ : Fin m → ι => finsupp_single_sum y γ) = (span_power B y m).subtype ''
    Set.range fun γ : Fin m → ι => (⟨finsupp_single_sum y γ, finsupp_single_sum_in_chart_scheme_span B y γ⟩ : span_power B y m)
    by rw [← Set.range_comp]; rfl, ← Submodule.map_span] at key
  obtain ⟨q, hq, hqp⟩ := key
  rwa [← Subtype.ext hqp]

omit [Algebra R B] in
private theorem onFun_respects_scalar_multiplication {𝒟 : base_changed_data_type F B T} (φ : 𝒟.morphism_of_descent_data 𝒟) (r : T)
    (z : T ⊗[B] normalized_weyl_element B F.coord) : φ.onFun (r • z) = φ.map_coeff_addHom r • φ.onFun z := by
  rw [Algebra.smul_def, map_mul, φ.map_alg_hom_2, ← Algebra.smul_def]

omit [Algebra R B] in
private theorem phi_preserves_monomial_basis {𝒟 : base_changed_data_type F B T} {t : Tˣ} {φ : 𝒟.morphism_of_descent_data 𝒟}
    (hφ : twist_property_def t φ) (a : F.base_type) :
    φ.onFun (base_change_pole_unit F B T a) = base_change_pole_unit F B T a := by
  have h := hφ.1 0 1 (ratio_is_unit B F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin a)
    (by simp [ratio_is_unit, map_div₀, F.scale_coord_eq])
  simpa [base_change_pole_unit, tensor_right_unit] using h

private theorem derivation_scaling_on_tensor_elements [IsScalarTower R B K] {𝒟 : base_changed_data_type F B T} {t : Tˣ}
    {φ : 𝒟.morphism_of_descent_data 𝒟} (hφ : twist_property_def t φ)
    (hR : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      φ.map_coeff_addHom (algebraMap B T (algebraMap R B r)) =
        (t : T) ^ d * algebraMap B T (algebraMap R B r))
    (π : framed_variety_data F B) (l : F.monic_homogeneous_degree_condition) (s : T ⊗[B] span_power B F.coord (F.order + 2)) :
    ∃ s', φ.onFun (base_change_linear_map F B T _ s) = base_change_linear_map F B T _ s' ∧
      φ.map_coeff_addHom (linear_map_tensor_base_change B T (π.form l) s) =
        (t : T) ^ F.helper_composition_qt * linear_map_tensor_base_change B T (π.form l) s' := by
  induction s using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ =>
    obtain ⟨s₁', e₁, f₁⟩ := h₁
    obtain ⟨s₂', e₂, f₂⟩ := h₂
    exact ⟨s₁' + s₂', by rw [map_add, map_add, e₁, e₂, map_add],
      by rw [map_add, map_add, f₁, f₂, map_add, mul_add]⟩
  | tmul r p =>
    refine Submodule.span_induction (p := fun p _ => ∀ r : T, ∃ s',
      φ.onFun (base_change_linear_map F B T _ (r ⊗ₜ p)) = base_change_linear_map F B T _ s' ∧
      φ.map_coeff_addHom (linear_map_tensor_base_change B T (π.form l) (r ⊗ₜ p)) =
        (t : T) ^ F.helper_composition_qt * linear_map_tensor_base_change B T (π.form l) s') ?_ ?_ ?_ ?_
      (element_in_span_of_its_elements F.coord _ p) r
    · rintro _ ⟨γ, rfl⟩ r
      refine ⟨φ.map_coeff_addHom r ⊗ₜ ⟨finsupp_single_sum F.coord γ, finsupp_single_sum_in_chart_scheme_span B F.coord γ⟩, ?_,
        ?_⟩
      · have h := hφ.1 0 r (graded_component_map_valuation_ring_division_transfer B F.coord F.origin _
          ⟨finsupp_single_sum F.coord γ, finsupp_single_sum_in_chart_scheme_span B F.coord γ⟩)
          (by simp [graded_component_map_valuation_ring_division_transfer, finsupp_single_sum, map_div₀, map_prod, F.scale_coord_eq])
        simpa using h
      · simp only [linear_map_tensor_base_change, LinearMap.comp_apply, LinearMap.baseChange_tmul,
          LinearEquiv.coe_coe, AlgebraTensorModule.rid_tmul, π.form_eq, Algebra.smul_def,
          map_mul, hR _ _ (F.forall_l_gamma l γ)]
        ring
    · intro r
      exact ⟨0, by simp⟩
    · intro p q _ _ hp hq r
      obtain ⟨p', e₁, f₁⟩ := hp r
      obtain ⟨q', e₂, f₂⟩ := hq r
      exact ⟨p' + q', by rw [tmul_add, map_add, map_add, e₁, e₂, map_add],
        by rw [tmul_add, map_add, map_add, f₁, f₂, map_add, mul_add]⟩
    · intro b p _ hp r
      rw [← smul_tmul]
      exact hp _

private theorem exists_preimage_in_divisor {π : framed_variety_data F B} {𝒟 : base_changed_data_type F B T} (hs : π.canonical_base_change_spec 𝒟)
    (hg : base_change_condition_prop F B T) {z : T ⊗[B] normalized_weyl_element B F.coord} (hz : z ∈ 𝒟.degree_submodule (F.order + 2)) :
    ∃ s, base_change_linear_map F B T (F.order + 2) s = z := by
  refine LinearMap.mem_range.1 (((hg.2.2.2.2 _ (Nat.le_add_right _ 2)).2 z).1 fun c => ?_)
  have h := hz c
  rwa [hs.2.2.2.1, hs.2.2.2.2.1] at h

theorem scaling_implies_measure_det_formula_valuation_ring_division_transfer_3 : scaling_implies_measure_det_formula_valuation_ring_division_transfer_2 := by
  intro hL R K _ _ _ g F B T _ _ _ _ _ _ π 𝒟 μ t φ hg cone_satisfaction_2 hs hμ hR hφ
  obtain ⟨f, hf⟩ : ∃ f : ℤ, f = F.degree_field + (g - 1 : ℤ) * F.natural_number_field := ⟨_, rfl⟩
  obtain ⟨half_dim_intersection, h_half_dim⟩ : ∃ half_dim_intersection : ℕ, half_dim_intersection = F.degree_field + g * F.natural_number_field := ⟨_, rfl⟩
  refine ⟨⟨fun β => ?_, fun x ω => ?_⟩, ?_⟩
  · rw [hμ.1 β, one_smul, map_prod]
    exact Finset.prod_congr rfl fun i _ => phi_preserves_monomial_basis hφ (β i)
  · obtain ⟨E, j, l⟩ := x
    have hu : IsUnit (algebraMap B T (π.graded_localization.minor π.base)) := π.h_minor_is_unit.map _
    have h_det_formula : ∀ E', φ.map_coeff_addHom (algebraMap B T (π.graded_localization.minor E')) =
        ((t ^ (half_dim_intersection : ℤ) : Tˣ) : T) * algebraMap B T (π.graded_localization.minor E') := fun E' => by
      rw [π.as_determinant, hR half_dim_intersection _ (h_half_dim ▸ (hL R K g F B π).1 E'), zpow_natCast,
        Units.val_pow_eq_pow_val]
    have h_push_eq : ∀ i, φ.onFun ((ω : Fin g → T ⊗[B] normalized_weyl_element B F.coord) i) =
        ((t ^ cyclic_index_weight F i : Tˣ) : T) • (φ.push ω : Fin g → T ⊗[B] normalized_weyl_element B F.coord) i := by
      intro i
      simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.push, hφ.2, Matrix.diagonal_apply, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_smul, ← Units.val_mul, ← zpow_add,
        add_neg_cancel, zpow_zero, Units.val_one, one_smul]
    have log_height_bound_2 : ∀ i, φ.map_coeff_addHom (algebraMap B T (π.iterate_residue E j i)) •
        φ.onFun ((ω : Fin g → T ⊗[B] normalized_weyl_element B F.coord) i) = ((t ^ ((half_dim_intersection : ℤ) + f) : Tˣ) : T) •
          (algebraMap B T (π.iterate_residue E j i) • (φ.push ω : Fin g → T ⊗[B] normalized_weyl_element B F.coord) i) := by
      intro i
      rw [h_push_eq, smul_smul, smul_smul]
      congr 1
      simp only [framed_variety_data.iterate_residue, framed_variety_data.action_2, first_entry_indicator, cyclic_index_weight]
      split_ifs <;> simp only [map_mul, mul_one, h_det_formula]
      · rw [← hf, zpow_add, Units.val_mul]
        ring
      · rw [show (half_dim_intersection : ℤ) + f = half_dim_intersection + half_dim_intersection + -F.natural_number_field by rw [hf, h_half_dim]; push_cast; ring,
          zpow_add, zpow_add, Units.val_mul, Units.val_mul]
        ring
    obtain ⟨s, hs₀⟩ := exists_preimage_in_divisor hs cone_satisfaction_2 (Submodule.smul_mem _ (↑hu.unit⁻¹ : T)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (algebraMap B T (π.iterate_residue E j i))
        (ω.2 i trivial)))
    have h_minor_smul : algebraMap B T (π.graded_localization.minor π.base) • base_change_linear_map F B T _ s =
        ∑ i, algebraMap B T (π.iterate_residue E j i) • (ω : Fin g → T ⊗[B] normalized_weyl_element B F.coord) i := by
      rw [hs₀, smul_smul, IsUnit.mul_val_inv, one_smul]
    obtain ⟨s', h_cast_add_eq_t, s_prime_eq_shift⟩ := derivation_scaling_on_tensor_elements hφ hR π l s
    have h₁ := congrArg φ.onFun h_minor_smul
    rw [onFun_respects_scalar_multiplication, h_cast_add_eq_t, h_det_formula, map_sum] at h₁
    simp only [onFun_respects_scalar_multiplication, log_height_bound_2, ← Finset.smul_sum] at h₁
    have h_algebra_map_smul : algebraMap B T (π.graded_localization.minor π.base) •
        base_change_linear_map F B T _ (((t ^ (-f) : Tˣ) : T) • s') =
          ∑ i, algebraMap B T (π.iterate_residue E j i) • (φ.push ω : Fin g → T ⊗[B] normalized_weyl_element B F.coord) i := by
      calc _ = ((t ^ (-((half_dim_intersection : ℤ) + f)) : Tˣ) : T) • ((((t ^ (half_dim_intersection : ℤ) : Tˣ) : T) *
            algebraMap B T (π.graded_localization.minor π.base)) • base_change_linear_map F B T _ s') := by
            rw [map_smul, smul_smul, smul_smul, ← mul_assoc, ← Units.val_mul, ← zpow_add,
              show -((half_dim_intersection : ℤ) + f) + half_dim_intersection = -f by ring, mul_comm]
        _ = _ := by
            rw [h₁, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
              Units.val_one, one_smul]
    rw [hμ.2 E j l ω s h_minor_smul, hμ.2 E j l (φ.push ω) _ h_algebra_map_smul, s_prime_eq_shift, map_smul, smul_eq_mul,
      ← mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 1
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hf]
    congr 2
    ring
  · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [hφ.2, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp only [cyclic_index_weight, Fin.val_zero, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte,
      neg_neg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 2
    push_cast
    ring

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
