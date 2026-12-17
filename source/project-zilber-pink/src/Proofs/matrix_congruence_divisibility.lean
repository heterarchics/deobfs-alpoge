import Proofs.coefficient_evaluation_powers

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans reindexed_product_function unit_factor_of_two zeta_measure_structure complex_exponential_at_rational unit_coefficient_in_valuation_ring)
variable {g r : ℕ}

lemma matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds {G N : ℕ} {A B : matrix_over G ℤ} : approx_mod_integer N A B ↔
    (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub, sub_eq_zero]; rfl
lemma inner_product_mod_n_approximation {G N : ℕ} {a : matrix_over G ℤ} (h : approx_mod_integer N (aᵀ * J (Fin G) ℤ * a) (J (Fin G) ℤ)) (x y : lie_algebra_basis_structure G) :
    ∃ n, closure_transfer_across_spans (a *ᵥ x) (a *ᵥ y) = closure_transfer_across_spans x y + N * n := by
  obtain ⟨C, hC⟩ := equiv_mod_iff_map_eq.1 h
  refine ⟨x ⬝ᵥ C *ᵥ y, ?_⟩
  rw [closure_transfer_across_spans, closure_transfer_across_spans, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hC, add_mulVec,
    dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
lemma exists_right_inverse_mod_N {G N : ℕ} {a : matrix_over G ℤ} (h : approx_mod_integer N (aᵀ * J (Fin G) ℤ * a) (J (Fin G) ℤ)) : ∃ a', approx_mod_integer N (a * a') 1 := by
  refine ⟨-(J (Fin G) ℤ * aᵀ * J (Fin G) ℤ), ?_⟩
  rw [matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds, map_mul, map_one, mul_eq_one_comm, ← map_mul, neg_mul, mul_assoc, mul_assoc, map_neg, map_mul,
    ← mul_assoc aᵀ, matrix_congruence_mod_n_iff_trace_identities_and_valuation_bounds.1 h, ← map_mul, J_squared, map_neg, map_one, neg_neg]
lemma product_preserves_p_adic_condition (a : matrix_over (g + r) ℤ) (c : lie_algebra_basis_structure g) : pp (a *ᵥ p_is_unit c) = submatrix_top_left_sum_type a *ᵥ c := by
  ext i
  change ∑ j, a (g_inverse_lipschitz g r (.inl i)) j * p_is_unit c j = ∑ j, submatrix_top_left_sum_type a i j * c j
  rw [← (g_inverse_lipschitz g r).sum_comp, Fintype.sum_sum_type]
  simp only [p_is_unit, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases i with i | i <;> rcases j with j | j <;> rfl
lemma matrix_vec_mul_divisibility {κ : Type} {n : ℤ} {x : κ → ℤ} (h : ∀ i, n ∣ x i) : ∃ z, x = n • z := by
  choose z hz using h
  exact ⟨z, funext hz⟩

section
variable {L : ℕ} {a : matrix_over (g + r) ℤ}
lemma weight_preserved_by_unit_action (h : matrix_mv_polynomial_entries L a) (x : lie_algebra_basis_structure (g + r)) : wt (a *ᵥ x) = wt x := by
  ext j
  change a (.inr (Fin.natAdd g j)) ⬝ᵥ x = x (.inr (Fin.natAdd g j))
  rw [(h.2.2 j).1, single_one_dotProduct]
lemma divisibility_of_low_part_difference (h : matrix_mv_polynomial_entries L a) (j : Fin r) (i : fin_g_coproduct (g + r)) : ((32 * L ^ 2 : ℕ) : ℤ) ∣ (a *ᵥ low ℤ g j - low ℤ g j) i := by
  obtain ⟨a', ha⟩ := exists_right_inverse_mod_N h.2.1
  obtain ⟨C, hC⟩ := equiv_mod_iff_map_eq.1 ha
  refine divisibility_of_component_valuation_gauss_sum_transcendence (fun z => ?_) i
  have e : z = a *ᵥ (a' *ᵥ z) - ((32 * L ^ 2 : ℕ) : ℤ) • C *ᵥ z := by
    rw [mulVec_mulVec, hC, add_mulVec, one_mulVec, smul_mulVec, add_sub_cancel_right]
  obtain ⟨n, hn⟩ := inner_product_mod_n_approximation h.2.1 (a' *ᵥ z) (low ℤ g j)
  have t : closure_transfer_across_spans (a *ᵥ (a' *ᵥ z)) (low ℤ g j) = closure_transfer_across_spans (a' *ᵥ z) (low ℤ g j) := by
    simp only [pairing_decomposition_trace_identities_and_valuation_bounds, weight_preserved_by_unit_action h, proj_free_of_low_zero, torsion2_of_low_zero, symplectic_form_zero_right_arg, dotProduct_zero]
  rw [e, symplectic_form_sub_left, symplectic_form_sub_right, hn, t, symplectic_form_smul_left_valuation_gauss_sum_transcendence, add_sub_cancel_left]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
lemma projection_decomposition_identity (h : matrix_mv_polynomial_entries L a) (x : lie_algebra_basis_structure (g + r)) (i : fin_g_coproduct g) : (16 : ℤ) ∣ pp (a *ᵥ x - x) i := by
  have : a *ᵥ x - x = (a - 1) *ᵥ x := by rw [sub_mulVec, one_mulVec]
  rw [this]
  change (16 : ℤ) ∣ ∑ j, (a - 1) (g_inverse_lipschitz g r (.inl i)) j * x j
  refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left ?_ _
  obtain ⟨j | j | j, rfl⟩ := (g_inverse_lipschitz g r).surjective j
  · refine dvd_trans (by norm_num) ((h.1 i j).trans (dvd_of_eq ?_))
    simp only [Matrix.sub_apply, one_apply, Equiv.apply_eq_iff_eq, Sum.inl.injEq]
    rcases i with i | i <;> rcases j with j | j <;> rfl
  · refine dvd_trans ⟨2 * L ^ 2, by push_cast; ring⟩ ((divisibility_of_low_part_difference h j (g_inverse_lipschitz g r (.inl i))).trans (dvd_of_eq ?_))
    simp [low_as_pi_single]
  · rw [Matrix.sub_apply, one_apply_ne (by simp), sub_zero]; exact (h.2.2 j).2 i
lemma characterization_of_trace_identities_and_valuation_bounds {x : lie_algebra_basis_structure (g + r)} : bounded_strip_region L x ↔ ∃ (o : optional_ordered_pair r) (μ : ℤ), |μ| ≤ L ∧ wt x = (4 * μ) • indicator_index o := by
  constructor
  · rintro ⟨a, ⟨o, μ, h1, h2⟩, h3⟩
    refine ⟨o, μ, h1, funext fun j => (h3 j).trans ?_⟩
    have := h2 j
    rw [← indicator_cast_eq] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]; congr 1; exact_mod_cast this
  · rintro ⟨o, μ, h1, h2⟩
    have e : ∀ j, embed_torsion g (μ • indicator_index o) (.inr (Fin.natAdd g j)) = μ * indicator_index o j := fun j => congrFun (torsion2_of_embed_id (g := g) (μ • indicator_index o)) j
    exact ⟨embed_torsion g (μ • indicator_index o), ⟨o, μ, h1, fun j => by rw [e, ← indicator_cast_eq]; push_cast; rfl⟩, fun j => by
      rw [e, ← mul_assoc]; exact congrFun h2 j⟩
lemma weight_invariant {x y : lie_algebra_basis_structure (g + r)} (h : bounded_strip_region L x) (e : wt y = wt x) : bounded_strip_region L y := characterization_of_trace_identities_and_valuation_bounds.2 (e ▸ characterization_of_trace_identities_and_valuation_bounds.1 h)
lemma zero_weight_implies {x : lie_algebra_basis_structure (g + r)} (e : wt x = 0) : bounded_strip_region L x := characterization_of_trace_identities_and_valuation_bounds.2 ⟨none, 0, by simp, by simp [e]⟩
lemma sum_decomposition_under_matrix_action {F : Type} [Field F] {ζ : ℤ → F} {u : lie_algebra_basis_structure (g + r) → F} (S : theta_function_properties_trace_identities_and_valuation_bounds (2 * L) ζ u) (h : matrix_mv_polynomial_entries L a) (y : lie_algebra_basis_structure (g + r))
    (c : lie_algebra_basis_structure g) : u (a *ᵥ (p_is_unit ((L : ℤ) • c) + y)) = ζ (closure_transfer_across_spans (p_is_unit ((L : ℤ) • c)) y) * structure_jordan_hom_data ζ u (a *ᵥ y) ((L : ℤ) • c) := by
  obtain ⟨C, hC⟩ := equiv_mod_iff_map_eq.1 h.1
  obtain ⟨n, hn⟩ := inner_product_mod_n_approximation h.2.1 (p_is_unit ((L : ℤ) • c)) y
  have p : pp (a *ᵥ p_is_unit ((L : ℤ) • c) - p_is_unit ((L : ℤ) • c)) = (4 * (2 * L) : ℤ) • (4 : ℤ) • C *ᵥ c := by
    rw [map_sub, product_preserves_p_adic_condition, proj_free_of_inl, hC, add_mulVec, one_mulVec, smul_mulVec, mulVec_smul]; push_cast; module
  have := S.mem_open_map_mul (p_is_unit ((L : ℤ) • c) + a *ᵥ y) _ p (by rw [map_sub, weight_preserved_by_unit_action h, sub_self])
  rw [symplectic_form_add_right_valuation_gauss_sum_transcendence, pairing_embedding_right_adjunction, p, symplectic_form_sub_left, hn] at this
  rw [mulVec_add, structure_jordan_hom_data, ← mul_assoc, ← S.pure.add_bound_bounded_arithmetic_instances_2, symplectic_form_antisymmetry (p_is_unit _) (a *ᵥ y)]
  refine Eq.trans (by congr 1; module) (this.trans ?_)
  congr 1
  refine zeta_periodic_mod S.pure (closure_transfer_across_spans (C *ᵥ c) c + n) ?_
  rw [symplectic_form_smul_left_valuation_gauss_sum_transcendence, symplectic_form_smul_left_valuation_gauss_sum_transcendence, symplectic_form_smul_right_valuation_gauss_sum_transcendence]; push_cast; ring
end

theorem main_theorem_23 (H : theta_function_existence_statement) : main_approximation_statement_height_bounds_and_theta_series_approximation := by
  intro g r M L c₀ hM hL T hT κ O a b v1 v_fixes_kappa G ha hb e
  obtain ⟨unit_divisor, matrix_to_pair_linear_map⟩ := valuation_power_ratio_eq_one O.valuation (valuation_of_natural_le_one_valuation_gauss_sum_transcendence _ M) (valuation_of_natural_le_one_valuation_gauss_sum_transcendence _ L) v1
  obtain ⟨k, hk⟩ : ∃ k, M = 4 * k := dvd_trans (by norm_num) hM
  have kappa_injective : k ≠ 0 := by rintro rfl; simp [hk] at unit_divisor
  have h_zero_smul : L ≠ 0 := hL.pos.ne'
  have v2 : O.valuation 2 = 1 := (valuation_power_ratio_eq_one O.valuation (by simpa using valuation_of_natural_le_one_valuation_gauss_sum_transcendence O.valuation 2) (valuation_of_natural_le_one_valuation_gauss_sum_transcendence _ (2 * k)) (by
    rw [← unit_divisor, hk]; congr 1; push_cast; ring)).1
  obtain ⟨S, -⟩ := co_nonvanishing_power H h_zero_smul hT (coefficient_nonzero_from_G G)
  have ga := valuation_bound_under_O H hT hk kappa_injective v2 G h_zero_smul
  have hP := gauss_sum_nonvanishing_at_2l h_zero_smul
  generalize units_map_matrix L c₀ T = u at e S ga ⊢
  generalize complex_exponential_at_rational (2 * L) = ζ at S hP
  generalize O.valuation = v at *
  have z := valuation_of_zeta_is_one v S.pure (by omega)
  have supported_by_K_only : IsCoprime (L : ℤ) 2 := by obtain ⟨k, hk⟩ := hL; exact ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have main_result_step_three : IsCoprime (L : ℤ) 4 := by simpa using supported_by_K_only.pow_right (n := 2)
  have h_level7 : IsCoprime (L : ℤ) 16 := by simpa using supported_by_K_only.pow_right (n := 4)
  have w_is_grade_zero : ∀ x, wt (a *ᵥ x - b *ᵥ x) = 0 := fun x => by rw [map_sub, weight_preserved_by_unit_action ha, weight_preserved_by_unit_action hb, sub_self]
  have s1 : ∀ x, bounded_strip_region L x → ∀ i, (L : ℤ) ∣ pp (a *ᵥ x - b *ᵥ x) i := fun x hx => by
    let ζ' : ℤ → v.valuationSubring := fun n => ⟨ζ n, (z n).le⟩
    let u' : lie_algebra_basis_structure (g + r) → v.valuationSubring := fun a => ⟨u a, (ga a).1⟩
    have S' : theta_function_properties_trace_identities_and_valuation_bounds (2 * L) ζ' u' := theta_function_properties_trace_identities_and_valuation_bounds.preimage_2 v.valuationSubring.subtype Subtype.val_injective S
    let ρ := IsLocalRing.residue v.valuationSubring
    have S'' := S'.map ρ
    refine divisibility_of_pole_part L hL S'' (fun a => ?_) (fun c => ?_) (fun n hn => hP n ?_) (w_is_grade_zero x) (κ := ρ ⟨κ, v_fixes_kappa.le⟩) fun c => ?_
    · obtain ⟨m, hm⟩ := (ga a).2
      exact ⟨m, fun c => ((coeff_vanishes_at_zero v _).1 c).ne hm⟩
    · have : ρ 2 = 0 := by rw [map_ofNat]; exact c
      exact ((coeff_vanishes_at_zero v _).1 this).ne v2
    · refine root_of_unity_close_to_one_is_one v matrix_to_pair_linear_map ?_ ((coeff_vanishes_at_zero v (ζ' _ - 1)).1 (by rw [map_sub, map_one]; exact sub_eq_zero.2 hn))
      rw [← zeta_mul_pow S.pure, ← zeta_eight_h_sq_eq_one S.pure n]; congr 1; ring
    · refine mul_left_cancel₀ (zeta_is_unit_valuation_gauss_sum_transcendence S''.pure (closure_transfer_across_spans (p_is_unit ((L : ℤ) • c)) x)).ne_zero ?_
      rw [mul_left_comm, ← sum_decomposition_under_matrix_action S'' ha, ← sum_decomposition_under_matrix_action S'' hb, ← sub_eq_zero, ← map_mul, ← map_sub]
      exact (coeff_vanishes_at_zero v _).2 (e _ (weight_invariant hx (by simp)))
  have s2 : ∀ x, bounded_strip_region L x → ∃ n, pp (a *ᵥ x - b *ᵥ x) = (16 * L : ℤ) • n := fun x hx => matrix_vec_mul_divisibility fun i =>
    h_level7.symm.mul_dvd (by
      have := dvd_sub (projection_decomposition_identity ha x i) (projection_decomposition_identity hb x i)
      rwa [← Pi.sub_apply, ← map_sub, sub_sub_sub_cancel_right] at this) (s1 x hx i)
  have cancellation_mod_three : ∀ x, bounded_strip_region L x → u (a *ᵥ x) = ζ (closure_transfer_across_spans (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) * u (b *ᵥ x) := fun x hx => by
    obtain ⟨n, hn⟩ := s2 x hx
    rw [← S.mem_open_map_mul (b *ᵥ x) ((2 : ℤ) • n) (by rw [hn]; module) (w_is_grade_zero x), add_sub_cancel]
  have witt_trunc_lift : ∀ x y, ∃ n : ℤ, closure_transfer_across_spans (a *ᵥ x - b *ᵥ x) (b *ᵥ y) = closure_transfer_across_spans (a *ᵥ y - b *ᵥ y) (b *ᵥ x) -
      closure_transfer_across_spans (pp (a *ᵥ x - b *ᵥ x)) (pp (a *ᵥ y - b *ᵥ y)) + 32 * L ^ 2 * n := fun x y => by
    obtain ⟨n, hn⟩ := inner_product_mod_n_approximation ha.2.1 x y
    obtain ⟨n', hn'⟩ := inner_product_mod_n_approximation hb.2.1 x y
    have t := pairing_decomposition_trace_identities_and_valuation_bounds (a *ᵥ x - b *ᵥ x) (a *ᵥ y - b *ᵥ y)
    rw [w_is_grade_zero, w_is_grade_zero, zero_dotProduct, dotProduct_zero, sub_zero, add_zero] at t
    refine ⟨n - n', ?_⟩
    rw [← t]
    simp only [symplectic_form_sub_left, symplectic_form_sub_right, symplectic_form_antisymmetry (b *ᵥ x) (a *ᵥ y), symplectic_form_antisymmetry (b *ᵥ x) (b *ᵥ y), hn, hn']
    push_cast; ring
  have pr : ∀ x y, wt y = 0 → closure_transfer_across_spans (a *ᵥ x - b *ᵥ x) (b *ᵥ y) = closure_transfer_across_spans (pp (a *ᵥ x - b *ᵥ x)) (pp (b *ᵥ y)) := fun x y hy => by
    rw [pairing_decomposition_trace_identities_and_valuation_bounds, w_is_grade_zero, weight_preserved_by_unit_action hb, hy, zero_dotProduct, dotProduct_zero, sub_zero, add_zero]
  have existence_bound_nat_param : ∀ x, bounded_strip_region L x → v (ζ (closure_transfer_across_spans (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) - κ) < 1 := fun x hx => by
    obtain ⟨m, hm⟩ := (ga (b *ᵥ x)).2
    have hx' : bounded_strip_region L (x + (2 * L : ℤ) • p_is_unit m) := weight_invariant hx (by rw [map_add, map_smul, torsion2_of_inl_zero, smul_zero, add_zero])
    have := e _ hx'
    obtain ⟨n, hn⟩ := matrix_vec_mul_divisibility (projection_decomposition_identity hb (p_is_unit m))
    have u1 : v (u (b *ᵥ (x + (2 * L : ℤ) • p_is_unit m))) = 1 := by
      have := S.mem_open_map_mul (b *ᵥ x + (2 * L : ℤ) • p_is_unit m) (d := (2 * L : ℤ) • (b *ᵥ p_is_unit m - p_is_unit m)) ((4 : ℤ) • n)
        (by rw [map_smul, hn]; module) (by rw [map_smul, map_sub, weight_preserved_by_unit_action hb, sub_self, smul_zero])
      rw [mulVec_add, mulVec_smul, show b *ᵥ x + (2 * L : ℤ) • b *ᵥ p_is_unit m =
        b *ᵥ x + (2 * L : ℤ) • p_is_unit m + (2 * L : ℤ) • (b *ᵥ p_is_unit m - p_is_unit m) by module, this, map_mul, z, hm, one_mul]
    rw [cancellation_mod_three _ hx', ← sub_mul, map_mul, u1, mul_one] at this
    obtain ⟨n1, h1⟩ := s2 x hx
    obtain ⟨shift_two, h2⟩ := s2 (p_is_unit m) (zero_weight_implies (torsion2_of_inl_zero m))
    obtain ⟨degree_triple, h3⟩ := witt_trunc_lift (p_is_unit m) x
    have p1 := pr x (p_is_unit m) (torsion2_of_inl_zero m)
    have p2 := pr (p_is_unit m) (p_is_unit m) (torsion2_of_inl_zero m)
    rw [h1, symplectic_form_smul_left_valuation_gauss_sum_transcendence] at p1
    rw [h2, symplectic_form_smul_left_valuation_gauss_sum_transcendence] at p2
    rw [p1, h1, h2, symplectic_form_smul_left_valuation_gauss_sum_transcendence, symplectic_form_smul_right_valuation_gauss_sum_transcendence] at h3
    rwa [zeta_periodic_mod S.pure (b := closure_transfer_across_spans (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) (2 * closure_transfer_across_spans n1 (pp (b *ᵥ p_is_unit m)) - 16 * L * closure_transfer_across_spans shift_two n1 + 2 * L * degree_triple +
      2 * L * closure_transfer_across_spans shift_two (pp (b *ᵥ p_is_unit m))) (by
        rw [show a *ᵥ (x + (2 * L : ℤ) • p_is_unit m) - b *ᵥ (x + (2 * L : ℤ) • p_is_unit m) =
          a *ᵥ x - b *ᵥ x + (2 * L : ℤ) • (a *ᵥ p_is_unit m - b *ᵥ p_is_unit m) by simp only [mulVec_add, mulVec_smul]; module,
          mulVec_add, mulVec_smul]
        simp only [symplectic_form_add_left_valuation_gauss_sum_transcendence, symplectic_form_add_right_valuation_gauss_sum_transcendence, symplectic_form_smul_left_valuation_gauss_sum_transcendence, symplectic_form_smul_right_valuation_gauss_sum_transcendence, p1, p2, h3]; ring)] at this
  have h_kappa_witness : v (κ - 1) < 1 := by
    have := existence_bound_nat_param 0 (zero_weight_implies (map_zero _))
    rwa [mulVec_zero (A := b), symplectic_form_zero_right_arg, S.pure.z0, Valuation.map_sub_swap] at this
  have iterated_ack_right_bound : ∀ x, bounded_strip_region L x → ζ (closure_transfer_across_spans (a *ᵥ x - b *ᵥ x) (b *ᵥ x)) = 1 := fun x hx =>
    root_of_unity_close_to_one_is_one v (n := 2 ^ 5 * L ^ 2) (by push_cast; rw [show (32 : ℂ) = 2 ^ 5 by norm_num]; simp [v2, matrix_to_pair_linear_map])
      (by rw [← zeta_mul_pow S.pure, ← zeta_eight_h_sq_eq_one S.pure (closure_transfer_across_spans (a *ᵥ x - b *ᵥ x) (b *ᵥ x))]; congr 1; push_cast; ring)
      (by rw [← sub_add_sub_cancel _ κ]; exact v.map_add_lt (existence_bound_nat_param x hx) h_kappa_witness)
  refine ⟨?_, fun ⟨n, hn⟩ x hx => ?_⟩
  swap
  · rw [root_of_unity_close_to_one_is_one v (n := (M * L) ^ n) (by push_cast; rw [map_pow, v1, one_pow]) hn h_kappa_witness, cancellation_mod_three x hx, iterated_ack_right_bound x hx]
  have L1 : |(1 : ℤ)| ≤ L := by rw [abs_one]; omega
  have t1 : ∀ o x, wt x = indicator_index o → ∃ n, pp (a *ᵥ x - b *ᵥ x) = (L : ℤ) • n := fun o x hx => matrix_vec_mul_divisibility fun i => by
    have := s1 ((4 : ℤ) • x) (characterization_of_trace_identities_and_valuation_bounds.2 ⟨o, 1, L1, by rw [map_smul, hx, mul_one]⟩) i
    rw [mulVec_smul, mulVec_smul, ← smul_sub, map_smul, Pi.smul_apply, smul_eq_mul] at this
    exact main_result_step_three.dvd_of_dvd_mul_left this
  have t2 : ∀ o x, wt x = indicator_index o → (L : ℤ) ∣ closure_transfer_across_spans (a *ᵥ x - b *ᵥ x) (b *ᵥ x) := fun o x hx => hP _ (by
    have := iterated_ack_right_bound ((4 : ℤ) • x) (characterization_of_trace_identities_and_valuation_bounds.2 ⟨o, 1, L1, by rw [map_smul, hx, mul_one]⟩)
    rw [mulVec_smul, mulVec_smul, ← smul_sub, symplectic_form_smul_left_valuation_gauss_sum_transcendence, symplectic_form_smul_right_valuation_gauss_sum_transcendence] at this
    rw [← mul_bound_bounded_arithmetic_instances_2 S.pure this (2 * L)]; congr 1; ring)
  have bas : ∀ p : fin_g_coproduct (g + r), wt (Pi.single p 1) = 0 ∨ ∃ j, p = g_inverse_lipschitz g r (.inr (.inr j)) ∧
      wt (Pi.single p 1) = Pi.single j 1 := fun p => by
    obtain ⟨p | p | p, rfl⟩ := (g_inverse_lipschitz g r).surjective p
    · exact .inl (by ext j; simp [wt])
    · exact .inl (by ext j; simp [wt])
    · exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
  intro i p
  have col : (a - b) i p = (a *ᵥ Pi.single p 1 - b *ᵥ Pi.single p 1) i := by simp
  rw [col]
  obtain ⟨o, ho⟩ : ∃ o, wt (Pi.single p 1 : lie_algebra_basis_structure (g + r)) = indicator_index o := by
    rcases bas p with h | ⟨j, -, h⟩
    · exact ⟨none, h⟩
    · obtain ⟨o, e⟩ := indicator_single_exists j; exact ⟨o, h.trans e.symm⟩
  obtain ⟨n, hn⟩ := t1 o _ ho
  obtain ⟨i | j | j, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  · exact ⟨n i, congrFun hn i⟩
  swap
  · exact ⟨0, (congrFun (w_is_grade_zero _) j).trans (mul_zero _).symm⟩
  obtain ⟨o', ho'⟩ := indicator_single_exists j
  have rotated_exponential : wt (embed_torsion g (indicator_index o')) = indicator_index o' := torsion2_of_embed_id _
  have lo : (L : ℤ) ∣ closure_transfer_across_spans (a *ᵥ Pi.single p 1 - b *ᵥ Pi.single p 1) (b *ᵥ embed_torsion g (indicator_index o')) := by
    by_cases c : wt (Pi.single p 1 : lie_algebra_basis_structure (g + r)) = indicator_index o'
    · have := t2 o' _ c
      rw [pairing_decomposition_trace_identities_and_valuation_bounds, w_is_grade_zero, weight_preserved_by_unit_action hb, hn, symplectic_form_smul_left_valuation_gauss_sum_transcendence, zero_dotProduct] at this ⊢
      rw [c] at this; rw [rotated_exponential]
      exact dvd_add (dvd_mul_right _ _) ((dvd_add_right (dvd_mul_right _ _)).1 this)
    obtain ⟨h_compat_residue, h''⟩ : ∃ h_compat_residue, wt (Pi.single p 1 + embed_torsion g (indicator_index o')) = indicator_index h_compat_residue := by
      rw [map_add, rotated_exponential]
      rcases bas p with h | ⟨j', -, h⟩
      · exact ⟨o', by rw [h, zero_add]⟩
      · obtain ⟨o, e⟩ := exists_single_sum_decomposition (i := j') (i' := j) (by rintro rfl; exact c (h.trans ho'.symm))
        exact ⟨o, by rw [h, ho', e]⟩
    obtain ⟨q_bracket_bound, h1⟩ := t2 _ _ h''
    obtain ⟨pm_identity, h2⟩ := t2 _ _ ho
    obtain ⟨ev_negation_identity, h3⟩ := t2 _ _ rotated_exponential
    obtain ⟨four_arg_typed_product, h4⟩ := witt_trunc_lift (embed_torsion g (indicator_index o')) (Pi.single p 1)
    rw [hn, symplectic_form_smul_right_valuation_gauss_sum_transcendence] at h4
    rw [mulVec_add, mulVec_add, add_sub_add_comm, symplectic_form_add_left_valuation_gauss_sum_transcendence, symplectic_form_add_right_valuation_gauss_sum_transcendence, symplectic_form_add_right_valuation_gauss_sum_transcendence, h2, h3, h4] at h1
    exact supported_by_K_only.dvd_of_dvd_mul_left ⟨q_bracket_bound - pm_identity - ev_negation_identity + closure_transfer_across_spans (pp (a *ᵥ embed_torsion g (indicator_index o') - b *ᵥ embed_torsion g (indicator_index o'))) n - 32 * L * four_arg_typed_product,
      by linear_combination h1⟩
  rw [pairing_decomposition_trace_identities_and_valuation_bounds, w_is_grade_zero, weight_preserved_by_unit_action hb, hn, symplectic_form_smul_left_valuation_gauss_sum_transcendence, zero_dotProduct, rotated_exponential, ho', dotProduct_single_one, zero_sub] at lo
  exact dvd_neg.1 ((dvd_add_right (dvd_mul_right _ _)).1 lo)

end theta_series_lie_algebra.valuation_gauss_sum_transcendence
