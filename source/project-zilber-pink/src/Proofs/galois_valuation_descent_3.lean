import Proofs.galois_descent_vanishing_transfer
import Proofs.integer_matrix_mod_equivalence
import Proofs.valuation_roots_unity
import Proofs.integral_closure_valuation_subring
import Proofs.complex_exp_torus
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure
open Matrix Complex matrix_quadratic_form_bounds.number_theoretic_transfer matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {ζ : ℤ → L} {u : lie_algebra_basis_structure g → L}

theorem root_of_unity_fixes_u (l : ℕ) (hl : Odd l) (S : zeta_measure_structure (2 * l) ζ u) (H : nonvanishing_on_set_homogeneous_polynomial_nonvanishing (2 * l) u) (inv_fun_decode : ∀ n : ℕ, n ≠ 0 → v n = 1) (P : unit_coefficient_in_valuation_ring l ζ)
    (G : good_function_structure_probabilistic_independence_bounds v l u) {A : matrix_over g ℤ} (hA : approx_mod_integer 32 A 1) {κ : L} {n : ℕ} (n0 : n ≠ 0) (hκ : κ ^ n = 1)
    (e : ∀ a, v (κ * u (A *ᵥ a) - u a) < 1) (a : lie_algebra_basis_structure g) : κ * u (A *ᵥ a) = u a := by
  have h2 : v 2 = 1 := by simpa using inv_fun_decode 2 two_ne_zero
  have p_adic_prime_nonzero : l ≠ 0 := hl.pos.ne'
  have c := uniform_valuation_injectivity v l hl S H h2 (inv_fun_decode l p_adic_prime_nonzero) P G (poly_q.mod_equiv_refl 32 1) hA (valuation_of_root_of_unity v n0 hκ).le fun a => by
    rw [one_mulVec, v.map_sub_swap]; exact e a
  have distance_bound_for_approximants_probabilistic_independence_bounds : IsCoprime ((32 : ℕ) : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_two_left.2 hl).pow_left 5)
  choose B hB using fun i j => distance_bound_for_approximants_probabilistic_independence_bounds.mul_dvd (hA i j) (poly_q.mod_equiv_symm c i j)
  have b : (4 * (2 * l) * 4 : ℤ) • of B = A - 1 := Matrix.ext fun i j => by
    rw [hB, Matrix.smul_apply, of_apply, smul_eq_mul]; push_cast; ring
  have p : ∀ a, u (A *ᵥ a) = ζ (32 * l * closure_transfer_across_spans (of B *ᵥ a) a) * u a := fun a => by
    have : A *ᵥ a = a + (4 * (2 * l) : ℤ) • (4 : ℤ) • of B *ᵥ a := by
      rw [smul_smul, ← smul_mulVec, b, sub_mulVec, one_mulVec]; abel
    rw [this, u_shift_by_smul S, closure_transfer_across_spans, closure_transfer_across_spans, smul_dotProduct, smul_eq_mul]
    congr 2; ring
  obtain ⟨-, m, hm⟩ := ratio_bound_implies_condition v S H (Int.natCast_ne_zero.2 p_adic_prime_nonzero) h2 G a
  have x := e (a + (2 * l : ℤ) • m)
  rw [p, ← mul_assoc, ← sub_one_mul, map_mul, hm, mul_one, zeta_periodic_mod S (b := 32 * l * closure_transfer_across_spans (of B *ᵥ a) a)
    (2 * closure_transfer_across_spans (of B *ᵥ a) m + 2 * closure_transfer_across_spans (of B *ᵥ m) a + 4 * l * closure_transfer_across_spans (of B *ᵥ m) m) (by
      simp only [closure_transfer_across_spans, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring)] at x
  rw [p, ← mul_assoc, root_of_unity_close_to_one_is_one v (inv_fun_decode (n * (8 * (2 * l : ℤ).natAbs ^ 2))
    (mul_ne_zero n0 (mul_ne_zero (by norm_num) (pow_ne_zero 2 (by omega)))))
    (by rw [mul_pow, pow_mul, hκ, one_pow, pow_mul', power_eight_h_sq_is_one S, one_pow, one_mul]) x, one_mul]

theorem valuation_product_unit {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a * b) = 1) : v a = 1 :=
  le_antisymm ha (h.ge.trans ((map_mul v a b).trans_le (mul_le_of_le_one_right' hb)))

theorem galois_descent_fixed_points (field_automorphism_transfer_instance : field_automorphism_transfer) (sys : uniform_growth_bound) {M l : ℕ} (lv : OpSubgroupStructure g M) (hl : Odd l) (inv_fun_decode : ∀ n : ℕ, n ≠ 0 → v n = 1) (j : L →+* ℂ)
    {c₀ : separating_model_data g M} {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (h0 : rational_theta_series M τ c₀ ≠ 0) (hζ : ∀ k, j (ζ k) = complex_exponential_at_rational (2 * l) k)
    (hu : ∀ a, j (u a) = pair_well_formed l c₀ τ a) {x : separating_model_data g M → L} (hx : ∀ c, j (x c) = growth_factor_growth_sequence_moments M c₀ τ c) {ω : L}
    (hω : j ω = ex (1 / (8 * M ^ 2))) {σ : L → L} {s : ℂ ≃+* ℂ} (hs : ∀ a, s (j a) = j (σ a)) (f1 : σ ω = ω)
    (f2 : ∀ c, σ (x c) = x c) (b : ∀ a, v (u a) ≤ 1) {T : Finset (separating_model_data g M)} (q : covering_set_property T) (t : ∀ c ∈ T, v (x c) = 1)
    (e : ∀ a, v (σ (u a) - u a) < 1) (a : lie_algebra_basis_structure g) : σ (u a) = u a := by
  have p_adic_prime_nonzero := hl.pos
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p_adic_prime_nonzero.ne'
  have bounded_by_rho : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  obtain ⟨A, mk, c, k, hk⟩ := field_automorphism_transfer_instance g M lv s c₀ τ hτ τ hτ h0 (by rw [← hω, hs, f1]) fun c => by rw [← hx, hs, f2]
  have triangular_action_conditions : 0 < 32 * l ^ 2 * (2 * M) := by positivity
  have r : ∀ a, σ (u a) = ω ^ k * u (A (32 * l ^ 2 * (2 * M)) *ᵥ a) := fun a => j.injective (by
    rw [← hs, map_mul, map_pow, hu, hu, hω, hk l _ triangular_action_conditions (dvd_mul_right _ _)])
  have S := sys g (2 * l) (by omega) τ hτ
  rw [Nat.cast_mul, Nat.cast_ofNat] at S
  simp only [r] at e ⊢
  refine root_of_unity_fixes_u (ζ := ζ) v l hl (structure_of_map_injective j j.injective ?_) (fun a => (S.2 a).imp fun m h z => ?_) inv_fun_decode (fun n h => ?_)
    (fun c => ⟨b _, ?_⟩) (poly_q.rel_dvd_of_dvd (mul_dvd_mul_left 2 lv.1)
      (poly_q.mod_equiv_trans (poly_q.mod_equiv_symm (mk.galois_equivariant_pair_implies_approx_sequence _ _ triangular_action_conditions (dvd_mul_left _ _))) c)) (n := 8 * M ^ 2) (by positivity)
    (j.injective ?_) e a
  · simpa only [hζ, hu, pair_well_formed, div_eq_inv_mul] using structure_scale_u S.1 (rational_theta_series M τ c₀)⁻¹
  · exact div_ne_zero h h0 ((hu _).symm.trans ((congrArg j z).trans j.map_zero))
  · obtain ⟨r, hr⟩ := torus_fourier_theta_series.complex_exp_eq_one_iff_int ((hζ _).symm.trans ((congrArg j h).trans j.map_one))
    refine ⟨r, Int.cast_injective (α := ℂ) (mul_left_cancel₀ lc ?_)⟩
    push_cast at hr ⊢
    rw [div_eq_iff (by simpa using lc)] at hr
    linear_combination hr / 32
  · obtain ⟨c', h, cl⟩ := q.2 c
    choose m hm using cl
    refine ⟨m, (congrArg v (j.injective ?_)).trans (t c' h)⟩
    rw [hu, hx, pair_well_formed, growth_factor_growth_sequence_moments, complex_span_of_rational_lattice, rational_theta_series]
    congr 2
    funext i
    have := congrArg (Int.cast : ℤ → ℚ) (hm i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at this ⊢
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(l : ℚ)) * this
  · rw [← pow_mul, map_pow, hω, map_one, ← zpow_natCast, ← torus_fourier_theta_series.exp_mul_int]
    exact (congrArg ex (by push_cast; field_simp)).trans (torus_fourier_theta_series.exp_int_one k)
end

theorem main_result_assembly_galois_descent_theta_functions (field_automorphism_transfer_instance : field_automorphism_transfer) (sys : uniform_growth_bound) (transcendence_basis_implies_intermediate_field_generation : intermediate_field_generation) (aut : F.structural_axioms) : solution_space_is_ideal := by
  intro g M m n lv L _ _ _ I c₀ t τ τ' S X Z T ξ ev N Y J 𝒮 Γ ρ l G D C _ hl ok O one_le_I_one one_le_two_pow_nat positive_definite_preserved_by ι ι' ne
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  obtain ⟨c, transcendence_basis_implies_intermediate_field_generation⟩ := transcendence_basis_implies_intermediate_field_generation g M m n lv.1 M0
  obtain ⟨integer_matrix_one, total_scale, -⟩ := transcendence_basis_implies_intermediate_field_generation L I c₀ S X Z T ξ ev N l G D.mod D.two hl ok
  have al : Algebra.IsAlgebraic (kernel_sub T) L := D.mod.basis.isAlgebraic_field
  have : IsAlgClosure (kernel_sub T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K T ξ →ₐ[kernel_sub T] L, ∃ σ : L ≃ₐ[kernel_sub T] L, ∀ b : G.K T ξ, σ b = ι b := fun ι =>
    ⟨.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), ι.liftNormal_commutes L⟩
  obtain ⟨σ₁, h1⟩ := ext ι
  obtain ⟨σ₂, h2⟩ := ext ι'
  have image_in_domain : ∀ i, T i ∈ kernel_sub T := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have fx : ∀ σ : L ≃ₐ[kernel_sub T] L, ∀ a ∈ kernel_sub T, σ a = a := fun σ a h => σ.commutes ⟨a, h⟩
  have map_int_poly_to_rat : ∀ σ : L ≃ₐ[kernel_sub T] L, ∀ a ∈ integral_closure_with_rationals T, σ a ∈ integral_closure_with_rationals T := fun σ a => ringHom_maps_adjoin_set (σ : L →+* L) fun i => fx σ _ (image_in_domain i)
  obtain ⟨v, boolean_component_weight⟩ : ∃ v : Valuation L O.ValueGroup, ∀ a, v a = O.valuation (σ₂ a) := ⟨O.valuation.comap (σ₂ : L →+* L), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[kernel_sub T] L, ∀ a, σ₂ (σ a) = σ₁ a := ⟨σ₁.trans σ₂.symm, fun a => σ₂.apply_symm_apply _⟩
  have le : ∀ a ∈ integral_closure_with_rationals T, v a ≤ 1 := fun a h => (boolean_component_weight a).trans_le ((O.valuation_le_one_iff _).2 (mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 (map_int_poly_to_rat σ₂ a h) O one_le_I_one one_le_two_pow_nat))
  have dvd_map : ∀ (k : ℕ) (a : L), k ≠ 0 → k * a ∈ over_element_in_subring T → a ∈ integral_closure_with_rationals T := fun k a kappa_injective h => by
    have := mul_mem (mem_adjoin_of_ratCast T (k : ℚ)⁻¹) (subset_transcendence_valuation_bounds h)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 kappa_injective)] at this
  have inv_fun_decode : ∀ k : ℕ, k ≠ 0 → v k = 1 := fun k kappa_injective => valuation_product_unit v (valuation_of_natural_le_one_valuation_gauss_sum_transcendence v k) (le _ (mem_adjoin_of_ratCast T (k : ℚ)⁻¹)) (by
    rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 kappa_injective), map_one])
  have h_intro_param_3 : ∀ i, ξ i ∈ integral_closure_with_rationals T := fun i => dvd_map N _ D.mod.pos.ne' (D.mod.hs i).1
  have kappa_injective : 2 ^ g * N ≠ 0 := mul_ne_zero (by positivity) D.mod.pos.ne'
  have denominator_nonzero_modular_units_actions : ∀ a, G.U a ∈ integral_closure_with_rationals T ∧ G.U' a ∈ integral_closure_with_rationals T := fun a =>
    ⟨dvd_map _ _ kappa_injective (by push_cast; exact (total_scale a).1), dvd_map _ _ kappa_injective (by push_cast; exact (total_scale a).2)⟩
  have w : v (T 0 * eval_ring_hom_transcendence_valuation_bounds_3 T J) = 1 := (boolean_component_weight _).trans ((congrArg _ (fx _ _ (mul_mem (image_in_domain 0) (aeval_in_subfield (kernel_sub T) image_in_domain J)))).trans positive_definite_preserved_by)
  by_contra! H
  have lt : ∀ a ∈ Set.range ξ ∪ Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U', a ∈ integral_closure_with_rationals T → v (σ a - a) < 1 := fun a h b =>
    (le _ (sub_mem (map_int_poly_to_rat σ a b) b)).lt_of_ne fun e => H ⟨a, IntermediateField.subset_adjoin _ _ h⟩ b (by
      rw [← h1, ← h2, ← hσ, ← map_sub, ← boolean_component_weight]; exact e)
  have stabilizer_fixed_3 : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, bound_iterated, k, k_leq_R_bound⟩ := C.sep σ i e
    have x := lt _ (.inl (.inl (.inl ⟨i, rfl⟩))) (h_intro_param_3 i)
    exact x.ne (valuation_product_unit v x.le (le b bound_iterated) (by rw [k_leq_R_bound, map_pow, w, one_pow]))
  have large_bound_formula : Countable (kernel_sub T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have supported_by_K_only : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (kernel_sub T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨s, hs⟩ := (aut G.j.fieldRange G.j.rangeRestrictFieldEquiv.symm.injective.countable).1
    (G.j.comp ((σ : L →+* L).comp G.j.rangeRestrictFieldEquiv.symm.toRingHom))
  replace hs : ∀ a, s (G.j a) = G.j (σ a) := fun a => (hs (G.j.rangeRestrictFieldEquiv a)).trans
    (congrArg (fun x => G.j (σ x)) (G.j.rangeRestrictFieldEquiv.symm_apply_apply a))
  obtain ⟨Q, q, u1, double_submodule_via_product⟩ : ∃ Q, covering_set_property Q ∧ (∀ c ∈ Q, v (ξ (I.u c)) = 1) ∧ ∀ c ∈ Q, v (ξ (I.u' c)) = 1 := by
    classical
    have ty := D.ty
    rcases t with ⟨Q, c₁⟩ | ⟨W, a, c₁⟩
    · have : ∀ (χ : Fin m) (y : separating_model_data g M → Fin m), ξ χ * ∏ c ∈ Q, ξ (y c) = 1 → ∀ c ∈ Q, v (ξ (y c)) = 1 := fun χ y e c h =>
        valuation_product_unit v (le _ (h_intro_param_3 _)) (le _ (mul_mem (h_intro_param_3 χ) (prod_mem (t := Q.erase c) fun c _ => h_intro_param_3 (y c)))) (by
          rw [mul_left_comm, Finset.mul_prod_erase Q (fun c => ξ (y c)) h, e, map_one])
      exact ⟨Q, ty.1, this _ _ ty.2.1, this _ _ ty.2.2.1⟩
    · obtain ⟨-, a0, -, -, e, -, r, ⟨Q, q, d⟩, -⟩ := ty
      obtain ⟨P, -, hP⟩ := D.div
      have z : v (ξ I.z) = 1 := valuation_product_unit v (le _ (h_intro_param_3 _)) (le _ (aeval_in_subfield (integral_closure_with_rationals T) h_intro_param_3 P))
        (hP ▸ valuation_product_unit v (le _ (mem_adjoin_of_mem_transcendence_valuation_bounds T 0)) (le _ (aeval_in_subfield (integral_closure_with_rationals T) (mem_adjoin_of_mem_transcendence_valuation_bounds T) J)) w)
      have : ∀ c ∈ Q, v (ξ (I.u c)) = 1 := fun c h => (pow_eq_one_iff_of_nonneg zero_le' a0.ne').1 (by
        have r := r c (Finset.disjoint_left.1 d h)
        rw [← map_pow, r.1, map_mul, map_pow, z, one_pow, one_mul]
        exact valuation_product_unit v (le _ (h_intro_param_3 _)) (le _ (h_intro_param_3 _)) ((congrArg v r.2).trans v.map_one))
      exact ⟨Q, q, this, fun c h => (congrArg v (e c)).trans (this c h)⟩
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := ok.loc
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact stabilizer_fixed_3 i
  · have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.pos.ne'
    have n0 : 32 * l ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hl.pos.ne')
    have r : G.ζ k ^ (32 * l ^ 2) = 1 := G.j.injective (by
      rw [map_pow, ok.root, map_one, complex_exponential_at_rational, ← zpow_natCast, ← torus_fourier_theta_series.exp_mul_int, ← torus_fourier_theta_series.exp_int_one k]
      congr 1; push_cast; field_simp; ring)
    have r1 := valuation_of_root_of_unity v n0 r
    have height_zero_real : G.ζ k ≠ 0 := fun e => by simp [e] at r1
    refine (div_eq_one_iff_eq height_zero_real).1 (root_of_unity_close_to_one_is_one v (inv_fun_decode _ n0) (by rw [div_pow, ← map_pow, r, map_one, div_one]) ?_)
    rw [div_sub_one height_zero_real, map_div₀, r1, div_one]
    exact lt _ (.inl (.inl (.inr ⟨k, rfl⟩))) (subset_transcendence_valuation_bounds (integer_matrix_one k))
  · exact galois_descent_fixed_points v field_automorphism_transfer_instance sys lv hl inv_fun_decode G.j a1 a3 ok.root (fun a => (ok.sys a).1) (fun c => (iterate_ack_four_le_ack_six c).1) ackermann_bound_by_A hs (stabilizer_fixed_3 _) (fun _ => stabilizer_fixed_3 _)
      (fun a => le _ (denominator_nonzero_modular_units_actions a).1) q u1 (fun a => lt _ (.inl (.inr ⟨a, rfl⟩)) (denominator_nonzero_modular_units_actions a).1) a
  · exact galois_descent_fixed_points v field_automorphism_transfer_instance sys lv hl inv_fun_decode G.j a2 a_le_t_minus_invR_times_J_with_Q ok.root (fun a => (ok.sys a).2) (fun c => (iterate_ack_four_le_ack_six c).2) ackermann_bound_by_A hs (stabilizer_fixed_3 _) (fun _ => stabilizer_fixed_3 _)
      (fun a => le _ (denominator_nonzero_modular_units_actions a).2) q double_submodule_via_product (fun a => lt _ (.inr ⟨a, rfl⟩) (denominator_nonzero_modular_units_actions a).2) a

end matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure
