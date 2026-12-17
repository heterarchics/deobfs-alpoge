import Proofs.irreducibility_framework

set_option autoImplicit false
noncomputable section

open MvPolynomial Set

namespace ideal_saturation_main_theorems.mv_polynomial_subalgebra_lift
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem fin {σ : Type} (f : MvPolynomial σ E) : (range f.coeff).Finite :=
  ((f.support.finite_toSet.image f.coeff).insert 0).subset (range_subset_iff.2 fun m =>
    (eq_or_ne (f.coeff m) 0).imp id fun h => ⟨m, mem_support_iff.2 h, rfl⟩)

theorem lift {σ : Type} (A : Subalgebra k E) (f : MvPolynomial σ E) (h : range f.coeff ⊆ A) : ∃ g : MvPolynomial σ A, map (A.val : A →+* E) g = f :=
  ⟨∑ m ∈ f.support, monomial m ⟨f.coeff m, h ⟨m, rfl⟩⟩, by
    rw [map_sum]
    exact (Finset.sum_congr rfl fun m _ => map_monomial _ _ _).trans f.as_sum.symm⟩

theorem project_x (A : Subalgebra k E) (δ : Derivation k E E) (h : ∀ x ∈ A, δ x ∈ A) : ∃ δ' : Derivation k A A, ∀ x : A, (δ' x : E) = δ x :=
  ⟨Derivation.mk' { toFun := fun x => ⟨δ x, h x x.2⟩, map_add' := fun a b => Subtype.ext (map_add δ (a : E) b), map_smul' := fun c a => Subtype.ext (δ.map_smul c (a : E)) }
    fun a b => Subtype.ext (δ.leibniz (a : E) b), fun _ => rfl⟩

theorem zero_ab {N n d a b : ℕ} {A J : Type} [CommRing A] {G : J → exponential_map_posdef N A} (h : homogeneous_effective_property n d a b G) : homogeneous_effective_property n d 0 0 G := by
  obtain ⟨h1, h2, e, γ, -, h3⟩ := h
  refine ⟨h1, h2, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one (Fin N) A, fun K _ φ x x0 hx => ?_⟩
  obtain ⟨w, -, li, sp, -⟩ := h3 K φ x x0 hx
  exact ⟨w, 1, li, sp, one_ne_zero, fun _ _ => by simp⟩

theorem commutes_with_map_mv_polynomial_subalgebra_lift (tb : d_operator_axioms) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (F : approximate_eigen_valuation s N A) : span_2 φ (logHeight_sum_bound d F) = logHeight_sum_bound d (map φ F) := by
  obtain ⟨⟨ε, -, hε⟩, -⟩ := tb s N d
  funext β
  ext α
  rw [span_2, hε, coeff_map, coeff_map, hε]

theorem le_of_le_default {x z ψ w B R v : ℝ} {u u₁ p : ℕ} (hx : 0 ≤ x) (hψ : 0 ≤ ψ) (hw : 0 ≤ w) (h1 : ψ * w = 1) (h2 : w ≤ R)
    (h : x * ψ ^ (u * 1) ≤ (B * R ^ u₁ * (p * v * R)) ^ 1 * z) : x ≤ B * p * R ^ (u₁ + u + 1) * v * z := by
  rw [mul_one, pow_one] at h
  calc x = x * ψ ^ u * w ^ u := by rw [mul_assoc, ← mul_pow, h1, one_pow, mul_one]
    _ ≤ B * R ^ u₁ * (p * v * R) * z * R ^ u :=
      mul_le_mul h (pow_le_pow_left₀ hw h2 u) (pow_nonneg hw u) ((mul_nonneg hx (pow_nonneg hψ u)).trans h)
    _ = _ := by ring
end ideal_saturation_main_theorems.mv_polynomial_subalgebra_lift

namespace ideal_saturation_main_theorems
open mv_polynomial_subalgebra_lift
attribute [local irreducible] column_degree_d_exponent_finset matrix_substitution_polynomial reconstruct_from_coefficients_ideal_saturation_main_theorems logHeight_sum_bound

theorem opaque_implication_chain_conclusion_ideal_saturation_main_theorems : auxiliary_data_spectral_sl2_analytic → transcendence_prop_statement → witt_vector_bound → finite_set_extension_ideal_saturation_main_theorems → existence_of_auxiliary_solution → descent_with_homogeneity_and_generation → descent_with_nonvanishing → descent_with_bounded_growth → descent_with_integral_bound → derivation_extension_property_ideal_saturation_main_theorems → inductive_norm_estimate → bounded_height_number_field_conditions → finite_subalgebra_reduction := by
  intro o ratio_le_sum_cross det_nonzero_adjoin m_theorem pa substitution_hom sum_of_coefficients pu pm sl interleave_sequences_arithmetical_definability mollified_bound s N n d a b p E _ _ τ δ F ha hb base holds_commutation_under_algebra_map inj _
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic E).injective
  obtain ⟨u, u', ratio_le_sum_cross⟩ := ratio_le_sum_cross N n d
  obtain ⟨el⟩ := o.nullstellensatz_exists s N (N - (n + 1)) d
  obtain ⟨u₁, interleave_sequences_arithmetical_definability⟩ := interleave_sequences_arithmetical_definability s N n d u u' el
  obtain ⟨t, ht⟩ := ((el.good E ⊤ F holds_commutation_under_algebra_map.additive_map_vanishes_on_closure).1 ((o.h_invariance_props s N n d a b E F).1 holds_commutation_under_algebra_map).2.2).2
  have combined_map_first_component : coefficient_extraction_ring_hom F (el.φ t) ≠ 0 := fun q => zero_ne_one (((congrArg _ q).trans (map_zero _)).symm.trans ht)
  obtain ⟨T₀, f₀, sp⟩ := o.prop_finite_descent N n d a b E _ _ holds_commutation_under_algebra_map.nice.1
  obtain ⟨⟨m, y, A₀, r₀, hy⟩, -⟩ := m_theorem algebraic_closure_Q_galois_stabilizer_arithmetic E p τ δ (insert (coefficient_extraction_ring_hom F (el.φ t))⁻¹ (T₀ ∪ (range F.coeff ∪ ⋃ i, δ i '' range F.coeff))) base
    ((f₀.union ((fin F).union (finite_iUnion fun i => (fin F).image _))).insert _)
  have y_coord : range y ⊆ A₀ := r₀.gen ▸ Algebra.subset_adjoin
  have fg_implies_finite_span : ∀ A : Subalgebra algebraic_closure_Q_galois_stabilizer_arithmetic E, A₀ ≤ A → ∃ F₁ : approximate_eigen_valuation s N A, map (A.val : A →+* E) F₁ = F ∧ span_2 (A.val : A →+* E) (logHeight_sum_bound d F₁) = logHeight_sum_bound d F ∧ homogeneous_effective_property n d a b (logHeight_sum_bound d F₁) := fun A h => by
    obtain ⟨F₁, e⟩ := lift A F fun x m => h (y_coord (hy (.inr (.inr (.inl m)))))
    have e' := (commutes_with_map_mv_polynomial_subalgebra_lift o.logHeight_sum_bound (d := d) _ F₁).trans (congrArg _ e)
    exact ⟨F₁, e, e', sp A _ _ Subtype.val_injective (fun x m => ⟨⟨x, h (y_coord (hy (.inr (.inl m))))⟩, rfl⟩) e'⟩
  obtain ⟨F₀, -, g₀, -, -, e₀, γ₀, can⟩ := fg_implies_finite_span A₀ le_rfl
  choose δ₀ hδ₀ using fun i => project_x A₀ (δ i) (r₀.keep i)
  let τ₀ : Fin p → A₀ := fun i => ⟨τ i, y_coord (r₀.mem ⟨i, rfl⟩)⟩
  let y₀ : Fin m → A₀ := fun i => ⟨y i, y_coord ⟨i, rfl⟩⟩
  obtain ⟨κ, mollified_bound⟩ := mollified_bound algebraic_closure_Q_galois_stabilizer_arithmetic E p m A₀ τ₀ δ δ₀ y₀ base r₀ hδ₀ (u₁ + u' + 1)
  obtain ⟨r, L, _, _, _, _, l₀, S₀, x, D, ω, modified_energy_functional⟩ := det_nonzero_adjoin s N n d a b p E τ δ F ha hb base holds_commutation_under_algebra_map inj m e₀ κ y A₀ _ γ₀ r₀ g₀ can
  obtain ⟨N', d', q, e, q', l, S, G', P, z, approx_of_leq_R⟩ := pa algebraic_closure_Q_galois_stabilizer_arithmetic E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) holds_commutation_under_algebra_map.nice.1.1 can modified_energy_functional
  obtain ⟨T₁, f₁, substitution_hom⟩ := substitution_hom algebraic_closure_Q_galois_stabilizer_arithmetic E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) holds_commutation_under_algebra_map.nice.1.1 can modified_energy_functional N' d' q e q' l S G' P z approx_of_leq_R
  obtain ⟨T₂, f₂, sum_of_coefficients⟩ := sum_of_coefficients algebraic_closure_Q_galois_stabilizer_arithmetic E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) holds_commutation_under_algebra_map.nice.1.1 can modified_energy_functional N' d' q e q' l S G' P z approx_of_leq_R
  obtain ⟨T₃, f₃, pu⟩ := pu algebraic_closure_Q_galois_stabilizer_arithmetic E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) holds_commutation_under_algebra_map.nice.1.1 can modified_energy_functional N' d' q e q' l S G' P z approx_of_leq_R
  obtain ⟨h_rho_bound_3, f₄, pm⟩ := pm algebraic_closure_Q_galois_stabilizer_arithmetic E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) holds_commutation_under_algebra_map.nice.1.1 can modified_energy_functional N' d' q e q' l S G' P z approx_of_leq_R
  obtain ⟨c, θ, ϑ, ν, lattice_admits_trivialization, iter⟩ := ratio_le_sum_cross ⟨N, n, d, N', d', r, q, e, l, S⟩ (index_data_structure s N d) (Fin q') rfl rfl rfl
  refine ⟨N', d', r, q, e, q', u, u', l, S, c, θ, ϑ, ν, G', lattice_admits_trivialization, approx_of_leq_R.fg_implies_finite_span, fun T param_power => ?_⟩
  obtain ⟨Δ, A, delta_ne_zero, r₁, hT⟩ := (m_theorem algebraic_closure_Q_galois_stabilizer_arithmetic E p τ δ ((T ∪ (T₁ ∪ T₂ ∪ (T₃ ∪ h_rho_bound_3))) ∪ (((⋃ j, range (G' j).coeff) ∪ ⋃ β, range (P.h β).coeff) ∪
    ((⋃ β, range (P.u β).coeff) ∪ ⋃ β, ⋃ i, ⋃ j, range (P.ψ β i j).coeff))) base ((param_power.union ((f₁.union f₂).union (f₃.union f₄))).union
      (((finite_iUnion fun _ => fin _).union (finite_iUnion fun _ => fin _)).union ((finite_iUnion fun _ => fin _).union
        (finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => fin _))))).2 m y A₀ r₀
  simp only [union_subset_iff, iUnion_subset_iff] at hT
  obtain ⟨⟨t0, ⟨t1, t2⟩, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en⟩, ⟨c1, c2⟩, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector⟩ := hT
  have eA : A = Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic (insert (aeval τ Δ)⁻¹ (A₀ : Set E)) := by
    rw [r₁.gen, Fin.range_cons, r₀.gen, Algebra.adjoin_insert_adjoin]
  have h : A₀ ≤ A := fun w m => eA ▸ Algebra.subset_adjoin (.inr m)
  have fg : A.FG := Subalgebra.fg_def.2 ⟨_, finite_range _, r₁.gen.symm⟩
  obtain ⟨F₁, lift_upper_half_plane, g₁, term_irkuwq⟩ := fg_implies_finite_span A h
  choose δ₁ hδ₁ using fun i => project_x A (δ i) (r₁.keep i)
  choose G₁ gb_result using fun j => lift A _ (c1 j)
  choose is_real_differentiable algebra_extension_property_valuation_approximation_main using fun β => lift A _ (c2 β)
  choose theta_operator_algebra exists_derivative_operator using fun β => lift A _ (matrix_divisibility_implies_subspace_preservation β)
  choose h_patch_data h_homogeneous_psi using fun β i j => lift A _ (four_element_fin_vector β i j)
  let P₁ : algebraic_patch_data ⟨N, n, d, N', d', r, q, e, l, S⟩ A := ⟨is_real_differentiable, theta_operator_algebra, h_patch_data⟩
  have eisenstein_e2 : P₁.span_2 (A.val : A →+* E) = P := by simp only [algebraic_patch_data.span_2, P₁, algebra_extension_property_valuation_approximation_main, exists_derivative_operator, h_homogeneous_psi]
  have g_def : span_2 (A.val : A →+* E) G₁ = G' := funext gb_result
  let τ₁ : Fin p → A := fun i => Subalgebra.inclusion h (τ₀ i)
  let y₁ : Fin m → A := fun i => Subalgebra.inclusion h (y₀ i)
  let y₂ : Fin (m + 1) → A := fun i => ⟨(Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) i, r₁.gen.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have substitution_hom := substitution_hom A τ₁ y₁ _ G₁ P₁ fg t1 (fun _ => rfl) (fun _ => rfl) g₁ g_def eisenstein_e2
  have coeff_map_sum : iterative_bound_structure algebraic_closure_Q_galois_stabilizer_arithmetic u u' θ ϑ ν (logHeight_sum_bound d F₁) G₁ P₁ := ⟨iter, zero_ab term_irkuwq, substitution_hom.1, substitution_hom.2, sum_of_coefficients A τ₁ y₁ _ G₁ P₁ fg t2 (fun _ => rfl) (fun _ => rfl) g₁ g_def eisenstein_e2⟩
  have m1 : matrix_substitution_polynomial (1 : GL (Fin N) A).val F₁ = F₁ := (o.matrix_substitution_polynomial s N A F₁).1
  obtain ⟨B₁, interleave_sequences_arithmetical_definability⟩ := interleave_sequences_arithmetical_definability algebraic_closure_Q_galois_stabilizer_arithmetic E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ N' d' r q e l S (Fin q') θ ϑ ν F₁ G₁ P₁ 1 coeff_map_sum
    ((support_map_of_injective F₁ (f := (A.val : A →+* E)) Subtype.val_injective).ge.trans (lift_upper_half_plane.symm ▸ holds_commutation_under_algebra_map.additive_map_vanishes_on_closure)) (m1.symm ▸ zero_ab term_irkuwq)
  rw [m1] at interleave_sequences_arithmetical_definability
  obtain ⟨B, hB⟩ := mollified_bound Δ A h δ₁ _ _ _ u u' θ ϑ ν _ G₁ P₁ (B₁ * p) delta_ne_zero eA (fun U Φ sh => (sl algebraic_closure_Q_galois_stabilizer_arithmetic E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ U Φ sh).1) coeff_map_sum
    (pu A τ₁ y₁ _ G₁ P₁ fg bound_on_bind_one_pow_height_bound_parameters (fun _ => rfl) (fun _ => rfl) g₁ g_def eisenstein_e2) (pm A τ₁ y₁ _ G₁ P₁ fg symplectic_action_implies_matrix_en (fun _ => rfl) (fun _ => rfl) g₁ g_def eisenstein_e2) fun φ R v good_pair_condition_algebraic_independence_heights_3 hR => by
      have le : ∀ w : A, (w : E) ∈ range y → ‖φ w‖ ≤ R := fun w ⟨i, e⟩ => (show y₁ i = w from Subtype.ext e) ▸ hR i
      have cf : ∀ α, (F₁.coeff α : E) = F.coeff α := fun α => lift_upper_half_plane ▸ (coeff_map (A.val : A →+* E) F₁ α).symm
      rcases eq_or_ne v 0 with rfl | v0
      · rw [iterate_bounded_function_transfer, MultilinearMap.map_coord_zero _ 0 (by simp [one_point_from_gamma])]
        simp
      have p0 : 0 < p := Nat.pos_of_ne_zero fun e => v0 (funext fun i => (e ▸ i : Fin 0).elim0)
      have w : coefficient_extraction_ring_hom F₁ (el.φ t) * ⟨(coefficient_extraction_ring_hom F (el.φ t))⁻¹, h (y_coord (hy (.inl rfl)))⟩ = 1 := Subtype.ext (by
        have := ((o.matrix_substitution_polynomial s N A F₁).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 (el.φ t)
        rw [lift_upper_half_plane] at this
        exact (congrArg (· * _) this.symm).trans (mul_inv_cancel₀ combined_map_first_component))
      refine le_of_le_default (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by rw [← norm_mul, ← map_mul, w, map_one, norm_one]) (le _ (hy (.inl rfl)))
        (interleave_sequences_arithmetical_definability φ t 1 ![v] R (p * ‖v‖ * R) good_pair_condition_algebraic_independence_heights_3 (by have := norm_pos_iff.2 v0; positivity) fun α => ⟨le _ (hy (.inr (.inr (.inl ⟨α, (cf α).symm⟩)))), fun i => ?_⟩)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖v‖ * R) fun j _ => ?_).trans_eq (by simp [mul_assoc]))
      rw [norm_mul, Subsingleton.elim i 0]
      exact mul_le_mul (norm_le_pi_norm v j) (le _ (hy (.inr (.inr (.inr (mem_iUnion.2 ⟨j, _, ⟨α, rfl⟩, by rw [hδ₁, cf]⟩)))))) (norm_nonneg _) (norm_nonneg _)
  exact ⟨m + 1, A, τ₁, y₂, δ₁, F₁, G₁, P₁, B, rfl, r₁, t0, hδ₁, lift_upper_half_plane, g_def, coeff_map_sum, hB⟩

end ideal_saturation_main_theorems
