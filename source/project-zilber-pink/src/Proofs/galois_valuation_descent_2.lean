import Proofs.symplectic_intertwining_eta
import Proofs.galois_valuation_descent_3
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.compatible_complex_real_algebra_structure
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure complex_exponential_at_rational)
open matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure (valuation_product_unit)
variable {g r M : ℕ}

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
theorem valuation_subring_containment_theta_galois_valuation_bounds (j : L →+* ℂ) : ∃ O : ValuationSubring ℂ, ∀ a, v a ≤ 1 → j a ∈ O ∧ (O.valuation (j a) = 1 ↔ v a = 1) := by
  obtain ⟨O, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (j.comp v.valuationSubring.subtype)
  exact ⟨O, fun a b => ⟨h ⟨a, b⟩, (O.valuation_eq_one_iff ⟨_, h ⟨a, b⟩⟩).symm.trans
    ((isUnit_map_iff ((j.comp v.valuationSubring.subtype).codRestrict O.toSubring h) ⟨a, b⟩).trans
      ((v.valuationSubring.valuation_eq_one_iff ⟨a, b⟩).trans v.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.symm))⟩⟩

theorem idempotent_element_predicate_at_one (l : ℕ) : matrix_mv_polynomial_entries l (1 : matrix_over (g + r) ℤ) :=
  ⟨(submatrix_one _ fin_sum_inclusion_injective_theta_galois_valuation_bounds).symm.subst
    (motive := (approx_mod_integer 32 · 1)) (poly_q.mod_equiv_refl _ _), by rw [transpose_one, one_mul, mul_one]; exact poly_q.mod_equiv_refl _ _,
    fun j => ⟨funext fun i => by simp [Matrix.one_apply, Pi.single_apply, eq_comm], fun i =>
      ⟨0, one_apply_ne ((g_inverse_lipschitz g r).injective.ne (a₂ := .inr (.inr j)) (by simp))⟩⟩⟩

theorem galois_descent_fixed_points (field_automorphism_transfer_instance : galois_equivariance_statement_height_bounds_and_theta_series_approximation) (fderiv_re_eq_mul_re : main_approximation_statement_height_bounds_and_theta_series_approximation) {l : ℕ} (lw : Lw g M) (M0 : 0 < M) (hl : Odd l) (inv_fun_decode : ∀ n : ℕ, n ≠ 0 → v n = 1)
    (j : L →+* ℂ) {c₀ : separating_model_data g M} {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (h0 : theta_series_lie_algebra.co M T (none, c₀) ≠ 0) {u : lie_algebra_basis_structure (g + r) → L}
    (hu : ∀ a, j (u a) = units_map_matrix l c₀ T a) {x : coefficient_sum_type g r M → L} (hx : ∀ c, j (x c) = F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c) {σ : L → L}
    {s : ℂ ≃+* ℂ} (hs : ∀ a, s (j a) = j (σ a)) (s1 : s (height_bounds_and_theta_series_approximation.epsilon_M M) = height_bounds_and_theta_series_approximation.epsilon_M M) (s2 : s (complex_exponential_at_rational (2 * l) 1) = complex_exponential_at_rational (2 * l) 1)
    (f : ∀ c, σ (x c) = x c) (b : ∀ c, v (x c) ≤ 1) {Q : Finset (coefficient_sum_type g r M)} (q : is_valid_cover Q) (t : ∀ c ∈ Q, v (x c) = 1)
    (e : ∀ a, bounded_strip_region l a → v (σ (u a) - u a) < 1) (a : lie_algebra_basis_structure (g + r)) (ha : bounded_strip_region l a) : σ (u a) = u a := by
  have p_adic_prime_nonzero := hl.pos
  obtain ⟨O, hO⟩ := valuation_subring_containment_theta_galois_valuation_bounds v j
  obtain ⟨A, -, k, hk⟩ := field_automorphism_transfer_instance g r M lw s c₀ T hT T hT h0 s1 fun c => by rw [← hx, hs, f]
  obtain ⟨p, hk⟩ := hk l _ (by positivity) dvd_rfl
  obtain ⟨d, hd⟩ := lw.1
  have z : (height_bounds_and_theta_series_approximation.epsilon_M M ^ k) ^ (M * l) ^ 3 = 1 := by
    have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← pow_mul, height_bounds_and_theta_series_approximation.epsilon_M, exp_pow_eq_exp_mul_theta_galois_valuation_bounds, hd]
    exact (congrArg ex (by push_cast; field_simp; ring)).trans (torus_fourier_theta_series.exp_int_one (8 * k * d * l ^ 3))
  have y := inv_fun_decode (M * l) (by positivity)
  have := (fderiv_re_eq_mul_re g r M l c₀ lw.1 hl T hT _ O 1 _ (by simpa using (hO _ y.le).2.2 y) (valuation_of_root_of_unity _ (by positivity) z)
    ⟨fun c => hx c ▸ (hO _ (b c)).1, Q, q, fun c h => hx c ▸ (hO _ (b c)).2.2 (t c h)⟩ (idempotent_element_predicate_at_one l) (p s2) fun a h => by
      have := hO _ (e a h).le
      rw [one_mulVec, ← hk, ← hu, hs, Valuation.map_sub_swap, ← map_sub]
      exact ((O.valuation_le_one_iff _).2 this.1).lt_of_ne fun x => (e a h).ne (this.2.1 x)).2 ⟨3, z⟩ a ha
  rw [one_mulVec, ← hk, ← hu, hs] at this
  exact (j.injective this).symm
end

theorem kernel_evaluation_property_from_transfer (field_automorphism_transfer_instance : galois_equivariance_statement_height_bounds_and_theta_series_approximation) (fderiv_re_eq_mul_re : main_approximation_statement_height_bounds_and_theta_series_approximation) (transcendence_basis_implies_intermediate_field_generation : field_extension_bound_statement) (aut : F.structural_axioms) : kernel_evaluation_property := by
  intro g r M m n lw L _ _ _ I c₀ _ t S X Z T ξ ev N _ Y J 𝒮 Γ ρ G l D C hl ok O one_le_I_one one_le_two_pow_nat positive_definite_preserved_by ι ι' ne
  have M0 : 0 < M := (lw.2.1 g (.inl rfl)).elim fun _ h => h.elim fun _ h => h.1.compatible_structure_canonical_family.1
  obtain ⟨c, transcendence_basis_implies_intermediate_field_generation⟩ := transcendence_basis_implies_intermediate_field_generation g r M m n lw
  obtain ⟨integer_matrix_one, total_scale, -⟩ := transcendence_basis_implies_intermediate_field_generation L I c₀ _ t S X Z T ξ ev N G l D hl ok
  have al : Algebra.IsAlgebraic (kernel_sub T) L := D.mod.basis.isAlgebraic_field
  have : IsAlgClosure (kernel_sub T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K l T ξ →ₐ[kernel_sub T] L, ∃ σ : L ≃ₐ[kernel_sub T] L, ∀ b : G.K l T ξ, σ b = ι b := fun ι =>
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
  have kappa_injective : (2 * N) ^ X ^ c ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero D.mod.pos.ne')
  have denominator_nonzero_modular_units_actions : ∀ a, bounded_strip_region l a → T 0 ^ X ^ c * G.U l a ∈ integral_closure_with_rationals T ∧ T 0 ^ X ^ c * G.U' l a ∈ integral_closure_with_rationals T := fun a h =>
    ⟨dvd_map _ _ kappa_injective (by rw [← mul_assoc]; push_cast; exact (total_scale a h _ (.inr le_rfl)).1),
      dvd_map _ _ kappa_injective (by rw [← mul_assoc]; push_cast; exact (total_scale a h _ (.inr le_rfl)).2)⟩
  have w : v (T 0 * eval_ring_hom_transcendence_valuation_bounds_3 T J) = 1 := (boolean_component_weight _).trans ((congrArg _ (fx _ _ (mul_mem (image_in_domain 0) (aeval_in_subfield (kernel_sub T) image_in_domain J)))).trans positive_definite_preserved_by)
  have w_is_grade_zero := valuation_product_unit v (le _ (mem_adjoin_of_mem_transcendence_valuation_bounds T 0)) (le _ (aeval_in_subfield (integral_closure_with_rationals T) (mem_adjoin_of_mem_transcendence_valuation_bounds T) J)) w
  by_contra! H
  have lt : ∀ e : ℕ, ∀ a ∈ Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | bounded_strip_region l a} ∪ G.U' l '' {a | bounded_strip_region l a},
      T 0 ^ e * a ∈ integral_closure_with_rationals T → v (σ a - a) < 1 := fun e a h b => by
    have := (le _ (sub_mem (map_int_poly_to_rat σ _ b) b)).lt_of_ne fun x => H ⟨T 0 ^ e * a, mul_mem (pow_mem
      (IntermediateField.algebraMap_mem _ (⟨T 0, image_in_domain 0⟩ : kernel_sub T)) e) (IntermediateField.subset_adjoin _ _ h)⟩ b (by
        rw [← h1, ← h2, ← hσ, ← map_sub, ← boolean_component_weight]; exact x)
    rwa [map_mul, map_pow, fx σ _ (image_in_domain 0), ← mul_sub, map_mul, map_pow, w_is_grade_zero, one_pow, one_mul] at this
  have stabilizer_fixed_3 : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, bound_iterated, k, k_leq_R_bound⟩ := C.sep σ i e
    have x := lt 0 _ (.inl (.inl (.inl ⟨i, rfl⟩))) (mul_mem (pow_mem (mem_adjoin_of_mem_transcendence_valuation_bounds T 0) 0) (h_intro_param_3 i))
    exact x.ne (valuation_product_unit v x.le (le b bound_iterated) (by rw [k_leq_R_bound, map_pow, w, one_pow]))
  have large_bound_formula : Countable (kernel_sub T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have supported_by_K_only : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (kernel_sub T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨s, hs⟩ := (aut G.j.fieldRange G.j.rangeRestrictFieldEquiv.symm.injective.countable).1
    (G.j.comp ((σ : L →+* L).comp G.j.rangeRestrictFieldEquiv.symm.toRingHom))
  replace hs : ∀ a, s (G.j a) = G.j (σ a) := fun a => (hs (G.j.rangeRestrictFieldEquiv a)).trans
    (congrArg (fun x => G.j (σ x)) (G.j.rangeRestrictFieldEquiv.symm_apply_apply a))
  obtain ⟨Q, q, u1, double_submodule_via_product⟩ : ∃ Q, is_valid_cover Q ∧ (∀ c ∈ Q, v (ξ (I.u c)) = 1) ∧ ∀ c ∈ Q, v (ξ (I.u' c)) = 1 := by
    classical
    have ty := D.ty
    rcases t with ⟨Q, c₁⟩ | ⟨W, a, c₁⟩
    · have : ∀ (χ : Fin m) (y : coefficient_sum_type g r M → Fin m), ξ χ * ∏ c ∈ Q, ξ (y c) = 1 → ∀ c ∈ Q, v (ξ (y c)) = 1 := fun χ y e c h =>
        valuation_product_unit v (le _ (h_intro_param_3 _)) (le _ (mul_mem (h_intro_param_3 χ) (prod_mem (t := Q.erase c) fun c _ => h_intro_param_3 (y c)))) (by
          rw [mul_left_comm, Finset.mul_prod_erase Q (fun c => ξ (y c)) h, e, map_one])
      exact ⟨Q, ty.1, this _ _ ty.2.1, this _ _ ty.2.2.1⟩
    · obtain ⟨-, a0, -, -, e, -, r, ⟨Q, q, d⟩, -⟩ := ty
      obtain ⟨P, -, hP⟩ := D.div
      have z : v (ξ I.z) = 1 := valuation_product_unit v (le _ (h_intro_param_3 _)) (le _ (aeval_in_subfield (integral_closure_with_rationals T) h_intro_param_3 P)) (hP ▸ w_is_grade_zero)
      have : ∀ c ∈ Q, v (ξ (I.u c)) = 1 := fun c h => (pow_eq_one_iff_of_nonneg zero_le' a0.ne').1 (by
        have r := r c (Finset.disjoint_left.1 d h)
        rw [← map_pow, r.1, map_mul, map_pow, z, one_pow, one_mul]
        exact valuation_product_unit v (le _ (h_intro_param_3 _)) (le _ (h_intro_param_3 _)) ((congrArg v r.2).trans v.map_one))
      exact ⟨Q, q, this, fun c h => (congrArg v (e c)).trans (this c h)⟩
  obtain ⟨⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩, ok⟩ := ok
  obtain ⟨scaling_factor_existence, witt_trunc_lift⟩ := ok l hl
  have h_automorphism_fix : ∀ k, σ (G.ζ l k) = G.ζ l k := fun k => by
    have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.pos.ne'
    have n0 : 32 * l ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hl.pos.ne')
    have r : G.ζ l k ^ (32 * l ^ 2) = 1 := G.j.injective (by
      rw [map_pow, scaling_factor_existence, map_one, complex_exponential_at_rational, ← zpow_natCast, ← torus_fourier_theta_series.exp_mul_int, ← torus_fourier_theta_series.exp_int_one k]
      congr 1; push_cast; field_simp; ring)
    have r1 := valuation_of_root_of_unity v n0 r
    have height_zero_real : G.ζ l k ≠ 0 := fun e => by simp [e] at r1
    refine (div_eq_one_iff_eq height_zero_real).1 (root_of_unity_close_to_one_is_one v (inv_fun_decode _ n0) (by rw [div_pow, ← map_pow, r, map_one, div_one]) ?_)
    rw [div_sub_one height_zero_real, map_div₀, r1, div_one]
    exact lt 0 _ (.inl (.inl (.inr ⟨k, rfl⟩))) (mul_mem (pow_mem (mem_adjoin_of_mem_transcendence_valuation_bounds T 0) 0) (subset_transcendence_valuation_bounds (integer_matrix_one k)))
  have s1 : s (height_bounds_and_theta_series_approximation.epsilon_M M) = height_bounds_and_theta_series_approximation.epsilon_M M := ackermann_bound_by_A ▸ (hs _).trans (congrArg G.j (stabilizer_fixed_3 _))
  have s2 : s (complex_exponential_at_rational (2 * l) 1) = complex_exponential_at_rational (2 * l) 1 := scaling_factor_existence 1 ▸ (hs _).trans (congrArg G.j (h_automorphism_fix 1))
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, h, rfl⟩) | ⟨a, h, rfl⟩
  exacts [stabilizer_fixed_3 i, h_automorphism_fix k, galois_descent_fixed_points v field_automorphism_transfer_instance fderiv_re_eq_mul_re lw M0 hl inv_fun_decode G.j a1 a3 (fun a => (witt_trunc_lift a).1) (fun c => (iterate_ack_four_le_ack_six c).1) hs s1 s2 (fun _ => stabilizer_fixed_3 _)
      (fun _ => le _ (h_intro_param_3 _)) q u1 (fun a h => lt _ _ (.inl (.inr ⟨a, h, rfl⟩)) (denominator_nonzero_modular_units_actions a h).1) a h,
    galois_descent_fixed_points v field_automorphism_transfer_instance fderiv_re_eq_mul_re lw M0 hl inv_fun_decode G.j a2 a_le_t_minus_invR_times_J_with_Q (fun a => (witt_trunc_lift a).2) (fun c => (iterate_ack_four_le_ack_six c).2) hs s1 s2 (fun _ => stabilizer_fixed_3 _)
      (fun _ => le _ (h_intro_param_3 _)) q double_submodule_via_product (fun a h => lt _ _ (.inr ⟨a, h, rfl⟩) (denominator_nonzero_modular_units_actions a h).2) a h]

end theta_series_lie_algebra.compatible_complex_real_algebra_structure
