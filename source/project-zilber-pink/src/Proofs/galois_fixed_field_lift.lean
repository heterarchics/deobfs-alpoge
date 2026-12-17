import Proofs.hensel_lifting_deformation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open IntermediateField

theorem fixed_element_in_adjoin (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ a ∈ K, σ a = a := by
  obtain ⟨z, hz⟩ := Field.exists_primitive_element ℚ K
  refine ⟨z, (Algebra.IsAlgebraic.isAlgebraic z).algHom K.val, fun σ h a ha => ?_⟩
  exact DFunLike.congr_fun (algHom_ext_of_eq_adjoin ℚ hz.symm (φ₁ := (σ.toRingHom.toRatAlgHom.comp K.val).comp (val ⊤))
    (φ₂ := K.val.comp (val ⊤)) fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact h) ⟨⟨a, ha⟩, mem_top⟩
theorem Loc.lower_tail_sup {p : ℕ} (e : Loc p) {x : ℂ} : e.w.V.valuation x < 1 ↔ e.v.ν x < 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ ((Valuation.pos_iff _).2 h), ← inv_le_one₀ (e.v.ν.pos h), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e.valuation_power_set_bound]
theorem uniform_liftability_of_valid_section (S : zeta_measure_structure) (mod : matrix_degree_bounded.global_system_existence S) (all : matrix_degree_bounded.is_valid_section S) (tower_one_lower_bound : matrix_degree_bounded.prime_field_extension) (leaf_2 : loc_global_hypotheses) (approximation_main_estimate : auxiliary_field_reduction) : uniform_liftability S := fun D ite_choice => by
  obtain ⟨𝔱, b⟩ := tower_one_lower_bound D ite_choice
  obtain ⟨s, l, H, μ, r, N₀, K, 𝒢, h1, h2, h3, h4, minimum_exponential_sum_implies_zero_derivative, h5, reduction_coordinate_height_dichotomy, h7, N₂, shift_two, z_sub_x_ne_zero⟩ := mod D _ 𝔱 b 1 one_pos
  obtain ⟨N₁, h_sub_ne_zero, eval_sum_result⟩ := all D D
  haveI := h7.fin.2.1
  obtain ⟨-, l₀, H₀, P₀, product_height⟩ := approximation_main_estimate D 𝔱 ite_choice b
  haveI : FiniteDimensional ℚ (adjoin ℚ (Set.range fun i : _ × _ => P₀ i.1 i.2)) :=
    finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (product_height.2.2.1 _ _).isIntegral)
  obtain ⟨ζ, integer_matrix_one, power_p_minus_one_in_closure⟩ := fixed_element_in_adjoin (K ⊔ adjoin ℚ (Set.range fun i : _ × _ => P₀ i.1 i.2))
  have total_scale := fun σ h a (ha : a ∈ K) => power_p_minus_one_in_closure σ h a ((le_sup_left : K ≤ _) ha)
  refine ⟨⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, r, N₀, K, 𝒢, 𝔱, b, ⟨h4, h5, reduction_coordinate_height_dichotomy, h7⟩, l₀, H₀, P₀, product_height⟩, N₀ + N₁ + N₂, ζ, integer_matrix_one, fun p hp v hc cp hz => ?_⟩
  obtain ⟨⟨sh, v', coeff_in_f, w, valuation_power_set_bound, K₀, σ, hK, ϖ, hϖ⟩, rfl, rfl⟩ := leaf_2.1 p v ⟨s, l, H, μ, h2, h1.symm, h3⟩ cp
  have n0 : ¬ p ∣ N₀ := fun e => (Nat.le_of_dvd h5 e).not_gt (by omega)
  let e : Loc p := ⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, v', coeff_in_f, w, valuation_power_set_bound, K₀, σ, hK, ϖ, hϖ⟩
  obtain ⟨δ, sp, cr⟩ := (z_sub_x_ne_zero p (fun e => (Nat.le_of_dvd shift_two e).not_gt (by omega)) w).2 fun a ha boolean_component_weight => e.lower_tail_sup.2 (by
    have := (v'.fr a).2 ((valuation_power_set_bound a).1 boolean_component_weight)
    rwa [total_scale _ hz a ha, AbsoluteValue.map_sub] at this)
  obtain ⟨𝒜, Φ, cr⟩ := cr ⟨(leaf_2.2 p e).2.2.1.2, v', coeff_in_f, valuation_power_set_bound⟩
  have a := (eval_sum_result p hp.out (fun e => (Nat.le_of_dvd h_sub_ne_zero e).not_gt (by omega)) w).2
  exact ⟨⟨e, r, N₀, K, 𝒢, 𝔱, b, ⟨h4, h5, reduction_coordinate_height_dichotomy, h7⟩, l₀, H₀, P₀, product_height, δ, 𝒜, Φ, ⟨n0, total_scale _ hz, fun i j =>
    power_p_minus_one_in_closure _ hz _ ((le_sup_right : _ ≤ K ⊔ _) (subset_adjoin _ _ ⟨(i, j), rfl⟩))⟩, sp, cr, a.1, a.2, minimum_exponential_sum_implies_zero_derivative⟩, rfl, rfl⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
