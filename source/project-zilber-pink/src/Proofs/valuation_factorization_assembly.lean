import Proofs.analytic_deformation_zeros

set_option autoImplicit false
noncomputable section
namespace good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7.valuation_and_factorization_assembly
open Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra Filter Topology
open MvPolynomial (aeval X rename)
open approximation_growth_bounds (growth_param_conditions iterated_power_tower_bounded_height_finiteness Le)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions algebraic_structure_data_centralizer_adjoin_approximation poly_size_bound coercion_difference)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
open good_triples_height.H (unit_conjugate)

theorem monotone_in_Y_valuation_and_factorization_assembly {γ γ' ν ν' : Type} [Fintype ν] [Fintype ν'] {Y Y' : ℕ} {κ : γ → ℂ} {κ' : γ' → ℂ} {x v : ν' → ℂ}
    (h : is_good_embedding_p_adic_galois_framework Y' κ' x v) (l : Y ≤ Y') (hκ : ∀ i, ∃ j, κ' j = κ i) (e : ν → ν') : is_good_embedding_p_adic_galois_framework Y κ (x ∘ e) (v ∘ e) := by
  obtain ⟨y, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h
  choose b hb using hκ
  have k : ∀ w : ν' → ℂ, Sum.elim κ' w ∘ Sum.map b e = Sum.elim κ (w ∘ e) := fun w => by
    rw [Sum.elim_comp_map, show κ' ∘ b = κ from funext hb]
  refine ⟨fun s => y s ∘ e, analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 a1 (e i), congrArg (· ∘ e) a2,
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.1 a3 (e i), fun f s h0 => ?_⟩
  simpa only [MvPolynomial.aeval_rename, k] using
    a_le_t_minus_invR_times_J_with_Q _ (rank_preserved_under_injective_rename (s.mono l) (Sum.map b e)) (by rwa [MvPolynomial.aeval_rename, k])

variable {ι κ : Type} [Fintype ι] {Y : ℕ}
theorem preserves_valuation_and_factorization_assembly {k : vector_field_and_frame_conditions} {z v : ι → k} (h : v ∈ derivative_vanishing_submodule Y z) : unit_conjugate v ∈ derivative_vanishing_submodule Y (unit_conjugate z) := fun f s h0 =>
  (derivative_ring_hom_compatibility (algebraMap k ℂ) f).2.symm.trans ((congrArg _ (h f s ((algebraMap k ℂ).injective
    ((derivative_ring_hom_compatibility (v := v) (algebraMap k ℂ) f).1.trans (h0.trans (map_zero _).symm))))).trans (map_zero _))

variable {z v : ι → ℂ}
theorem single_variable {j : ι} (h : z j ≠ 0) (a : ℕ) : dvd_map z v (X j ^ a) = z j ^ a * (a * ((z j)⁻¹ * v j)) := by
  induction a with
  | zero => simpa using lambda_action_on_constant (z := z) (v := v) 1
  | succ a ih =>
    rw [pow_succ, frechet_deriv_mul, ih, derivation_sum_on_variable, map_pow, MvPolynomial.aeval_X]
    push_cast; field_simp; ring
theorem product_formula_valuation_and_factorization_assembly (s : Finset κ) {m : κ → ι} (h : ∀ i, z (m i) ≠ 0) (a : κ → ℕ) :
    dvd_map z v (∏ i ∈ s, X (m i) ^ a i) = (∏ i ∈ s, z (m i) ^ a i) * ∑ i ∈ s, a i * ((z (m i))⁻¹ * v (m i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using lambda_action_on_constant (z := z) (v := v) 1
  | cons i s hi ih =>
    simp only [Finset.prod_cons, Finset.sum_cons, frechet_deriv_mul, ih, single_variable (h i), map_pow, map_prod, MvPolynomial.aeval_X]
    ring
omit [Fintype ι] in
theorem monomial_integral_element_bounds (s : Finset κ) (m : κ → ι) (a : κ → ℕ) : integer_matrix_properties (∏ i ∈ s, X (m i) ^ a i) (∑ i ∈ s, a i) 1 := by
  induction s using Finset.cons_induction with
  | empty => exact integer_matrix_properties.one_2
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (((integer_matrix_properties.X _).pow _).mul ih).mono (by simp) (by simp)

theorem sign_type_int_pair [Fintype κ] (h : v ∈ derivative_vanishing_submodule Y z) (m : κ → ι) (n : κ → ℤ) {N : ℕ} (hn : ∀ i, (n i).natAbs ≤ N)
    (l : Fintype.card κ * N + 1 ≤ Y) (h0 : ∀ i, z (m i) ≠ 0) (e : ∏ i, z (m i) ^ n i = 1) :
    ∑ i, n i * ((z (m i))⁻¹ * v (m i)) = 0 := by
  have p : ∀ a : κ → ℕ, (∀ i, a i ≤ N) → integer_matrix_properties (∏ i, X (m i) ^ a i) Y 1 := fun a ha => (monomial_integral_element_bounds _ m a).mono
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ha i).trans (Nat.le_of_succ_le l)) le_rfl
  have q : ∏ i, z (m i) ^ (n i).toNat = ∏ i, z (m i) ^ (-n i).toNat := by
    rw [← one_mul (∏ i, z (m i) ^ (-n i).toNat), ← e, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (h0 i)]; congr 1; omega
  have := h _ (((p (fun i => (n i).toNat) fun i => by have := hn i; omega).sub_2
    (p (fun i => (-n i).toNat) fun i => by have := hn i; omega)).mono le_rfl
      (one_add_one_eq_two.le.trans (le_self_pow₀ one_le_two (by omega))))
    (by simp only [map_sub, map_prod, map_pow, MvPolynomial.aeval_X, q, sub_self])
  rw [det_divisible_sub, product_formula_valuation_and_factorization_assembly _ h0, product_formula_valuation_and_factorization_assembly _ h0, q, ← mul_sub, ← Finset.sum_sub_distrib] at this
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h0 i)))
  rw [← sub_mul]
  congr 1
  exact_mod_cast (Int.toNat_sub_toNat_neg (n i)).symm
theorem single_index_weighted_sum_identity [Fintype κ] (h : v ∈ derivative_vanishing_submodule Y z) (j : ι) (a : ℤ) (m : κ → ι) (n : κ → ℤ) {N : ℕ} (ha : a.natAbs ≤ N)
    (hn : ∀ i, (n i).natAbs ≤ N) (l : (Fintype.card κ + 1) * N + 1 ≤ Y) (hj : z j ≠ 0) (h0 : ∀ i, z (m i) ≠ 0)
    (e : z j ^ a = ∏ i, z (m i) ^ n i) : a * ((z j)⁻¹ * v j) = ∑ i, n i * ((z (m i))⁻¹ * v (m i)) := by
  have := sign_type_int_pair h (fun o : Option κ => o.elim j m) (fun o => o.elim (-a) n) (N := N)
    (Option.forall.2 ⟨(Int.natAbs_neg a).le.trans ha, hn⟩) (by rwa [Fintype.card_option]) (Option.forall.2 ⟨hj, h0⟩) (by
      simp only [Fintype.prod_option, Option.elim, ← e, _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero a hj)])
  simp only [Fintype.sum_option, Option.elim, Int.cast_neg] at this
  linear_combination -this

theorem complex_pow_sum_to_prod {x : ℂ} (h : x ≠ 0) (s : Finset κ) (e : κ → ℤ) : x ^ ∑ i ∈ s, e i = ∏ i ∈ s, x ^ e i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ h, ih]

variable {g r M : ℕ}
theorem partial_fraction_decomposition_valuation_and_factorization_assembly {τ : triplet_structure g} (h : τ ∈ symm_implies g) {c₀ c₁ : separating_model_data g M} {z : Fin g → ℂ} (w : Fin g → ℂ) (h0 : poly_size_bound M τ c₀ z ≠ 0)
    (h1 : poly_size_bound M τ c₁ z ≠ 0) (e : separating_model_data g M) :
    coercion_difference M τ c₀ z w e = poly_size_bound M τ e z / poly_size_bound M τ c₁ z * coercion_difference M τ c₀ z w c₁ + poly_size_bound M τ c₁ z / poly_size_bound M τ c₀ z * coercion_difference M τ c₁ z w e := by
  have k : ∀ c e : separating_model_data g M, poly_size_bound M τ c z ≠ 0 → coercion_difference M τ c z w e = (deriv (fun s : ℂ => poly_size_bound M τ e (z + s • w)) 0 * poly_size_bound M τ c z -
      poly_size_bound M τ e z * deriv (fun s : ℂ => poly_size_bound M τ c (z + s • w)) 0) / poly_size_bound M τ c z ^ 2 := fun c e hc => by
    have := ((differentiable_ultrametric_germ_davenport h e z w 0).hasDerivAt.fun_div (differentiable_ultrametric_germ_davenport h c z w 0).hasDerivAt (by rwa [zero_smul, add_zero])).deriv
    rwa [zero_smul, add_zero] at this
  rw [k _ _ h0, k _ _ h0, k _ _ h1]
  field_simp
  ring
theorem symmetric_plus_shift_preserves_properties {Δ : triplet_structure (g + r)} {S : triplet_structure r} (h : Δ.IsSymm) (h0 : delta_i Δ = 0) (hS : S.IsSymm) :
    (Δ + corner_pair g S).IsSymm ∧ delta_i (Δ + corner_pair g S) = 0 ∧ ∀ o, cross_block_apply (Δ + corner_pair g S) o = cross_block_apply Δ o ∧
      quadratic_form_bottom_block (Δ + corner_pair g S) o = quadratic_form_bottom_block Δ o + imag_det_def S o := by
  have a2 : twist_unit (Δ + corner_pair g S) = twist_unit Δ := by ext i j; simp [twist_unit, corner_pair]
  have a3 : (Δ + corner_pair g S).submatrix (Fin.natAdd g) (Fin.natAdd g) = Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) + S := by
    ext i j; simp [corner_pair]
  refine ⟨h.add ((IsSymm.fromBlocks isSymm_zero transpose_zero hS).submatrix _), ?_, fun o => ⟨by rw [cross_block_apply, a2, cross_block_apply], ?_⟩⟩
  · rw [← h0]; ext i j; simp [delta_i, corner_pair]
  · simp only [quadratic_form_bottom_block, a3, imag_det_def, add_mulVec, dotProduct_add, add_div]

theorem matrix_exp_vanishing (analytic_deformation_from_algebraic_subvariety : analytic_deformation_from_algebraic) : torus_eigenvalue_factorization_condition := by
  classical
  intro g r M k _ 𝒳 α γ _ _ _ D N κ ok hκ X' Y hN st v boolean_component_weight
  have hx : ∀ c j, unit_conjugate D.x (c, j) = combined_gauge_map c.1 D.e D.T j := ok.x
  obtain ⟨Δ, d1, d2, d3⟩ := ok.tan (unit_conjugate v ∘ fun p => (D.c₀, .inl p)) (by
    have := monotone_in_Y_valuation_and_factorization_assembly (κ := fun o : Option (separating_model_data g M) => o.elim (height_bounds_and_theta_series_approximation.epsilon_M M) (growth_factor_growth_sequence_moments M (D.c₀.1 none) (delta_i D.T)))
      (analytic_deformation_from_algebraic_subvariety _ _ k X' Y κ D.x st v boolean_component_weight) (hN.trans ((approximation_growth_bounds.iterate_extensive 4 X').trans st.le)) (Option.forall.2
        ⟨(hκ ⟨.inr none, rfl⟩).imp fun j e => (congrArg Subtype.val e).trans ok.ζ,
          fun c => (hκ ⟨.inr (some (0, c)), rfl⟩).imp fun j e => (congrArg Subtype.val e).trans (ok.u c)⟩)
      fun p => (D.c₀, .inl p)
    rwa [show (unit_conjugate D.x ∘ fun p => (D.c₀, .inl p)) = fun p => theta_series_lie_algebra.co M D.T p / theta_series_lie_algebra.co M D.T (p.1, D.c₀.1 p.1) from
      funext fun p => hx _ _] at this)
  have trace_sequence : unit_conjugate v ∈ derivative_vanishing_submodule (iterated_power_tower_bounded_height_finiteness 4 X') (unit_conjugate D.x) := preserves_valuation_and_factorization_assembly (mem_set_precompose (membership_via_inclusion.1 boolean_component_weight) Sum.inr)
  have mk_indexed_function : ∀ (c : congruent_mod_n M D.T) o, poly_size_bound M (delta_i D.T) (c.1 o) (cross_block_apply D.T o) ≠ 0 := fun c o =>
    left_ne_zero_of_mul (co_gaussian_formula (M := M) ok.mem.1 o _ ▸ c.2 o)
  have x1 : ∀ (c : congruent_mod_n M D.T) o b, unit_conjugate D.x (c, .inl (o, b)) =
      poly_size_bound M (delta_i D.T) b (cross_block_apply D.T o) / poly_size_bound M (delta_i D.T) (c.1 o) (cross_block_apply D.T o) := fun c o b => by
    rw [hx, combined_gauge_map, Sum.elim_inl, co_gaussian_formula ok.mem.1, co_gaussian_formula ok.mem.1, mul_div_mul_right _ _ (torus_fourier_theta_series.complex_exp_ne_zero_torus_fourier_theta_series _)]
  have c0_prime_bound : ∀ (c : congruent_mod_n M D.T) χ, unit_conjugate D.x (c, .inr χ) = ∏ o, theta_series_lie_algebra.co M D.T (o, c.1 o) ^ D.e χ o := fun c χ => hx c _
  have n0_times_c0_cubed_bound : ∀ (c : congruent_mod_n M D.T) χ, unit_conjugate D.x (c, .inr χ) ≠ 0 := fun c χ =>
    c0_prime_bound c χ ▸ Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (c.2 o)
  have triangular_action_conditions : 65536 ≤ N := ok.tower_one_lower_bound
  have c_in_o : Fintype.card (optional_ordered_pair r) ≤ N := (Fintype.card_le_of_injective (β := α ⊕ has_base_supp g r M 𝒳)
    (fun o => .inr (.inl (o, true, none))) fun a b e => by simpa using e).trans ((Nat.le_add_left _ _).trans ok.card)
  have sz : (N + 2) * N + 1 ≤ iterated_power_tower_bounded_height_finiteness 4 X' := (Le.add (Le.mul (Le.add (Le.le_of_le_R hN) Le.rational_num_bound) (Le.le_of_le_R hN)) Le.rational_num_bound : Le 4 X' _) st.tower_one_lower_bound
  have sz' : ∀ a ≤ N + 1, (a + 1) * N + 1 ≤ iterated_power_tower_bounded_height_finiteness 4 X' := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_right N (Nat.succ_le_succ h))).trans sz
  obtain ⟨n, s, b, n0, n1, shift_two⟩ := ok.cons
  obtain ⟨f, hf⟩ : ∃ f : congruent_mod_n M D.T → 𝒳 → ℂ, ∀ c χ, f c χ = (unit_conjugate D.x (c, .inr χ))⁻¹ * unit_conjugate v (c, .inr χ) := ⟨_, fun _ _ => rfl⟩
  have A : ∀ c χ, f c χ = f D.c₀ χ + ∑ o, D.e χ o * (bracket_scaled M D.T Δ (c.1 o) o 0 0 - bracket_scaled M D.T Δ (D.c₀.1 o) o 0 0) := fun c χ => by
    have := single_index_weighted_sum_identity trace_sequence (c, .inr χ) 1 (fun o : Option (optional_ordered_pair r) => o.elim (D.c₀, .inr χ) fun o => (D.c₀, .inl (o, c.1 o)))
      (fun o => o.elim 1 (D.e χ)) (N := N) (le_trans (by norm_num) triangular_action_conditions)
      (Option.forall.2 ⟨le_trans (by norm_num) triangular_action_conditions, (ok.e χ).2⟩)
      (sz' _ (Fintype.card_option.le.trans (Nat.succ_le_succ c_in_o))) (n0_times_c0_cubed_bound c χ)
      (Option.forall.2 ⟨n0_times_c0_cubed_bound _ χ, fun o => (x1 _ o _).trans_ne (div_ne_zero (mk_indexed_function c o) (mk_indexed_function _ o))⟩) (by
        rw [Fintype.prod_option]
        simp only [Option.elim_none, Option.elim_some, zpow_one, c0_prime_bound]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun o _ => by rw [← mul_zpow, hx, combined_gauge_map, Sum.elim_inl, mul_div_cancel₀ _ (D.c₀.2 o)])
    rw [Fintype.sum_option] at this
    simp only [Option.elim_none, Option.elim_some, Int.cast_one, one_mul, ← hf] at this
    refine this.trans (congrArg _ (Finset.sum_congr rfl fun o _ => congrArg _ ?_))
    have l := difference_of_log_derivatives ok.mem.2 (cross_block_apply D.T o) (cross_block_apply Δ o) (s := 0) (c₁ := D.c₀.1 o) (e := c.1 o)
      (by rw [zero_smul, add_zero]; exact mk_indexed_function _ o) (by rw [zero_smul, add_zero]; exact mk_indexed_function c o)
    rw [zero_smul, add_zero] at l
    rw [x1, show unit_conjugate v (D.c₀, .inl (o, c.1 o)) = _ from d3 (o, c.1 o), bracket_scaled, bracket_scaled, add_sub_add_right_eq_sub]
    exact l
  have B : ∀ χ, n * f D.c₀ χ = ∑ μ ∈ s, D.e χ (some μ) * f D.c₀ (b μ) := fun χ => by
    have := single_index_weighted_sum_identity trace_sequence (D.c₀, .inr χ) n (fun μ : s => (D.c₀, .inr (b μ))) (fun μ => D.e χ (some μ)) n1 (fun _ => (ok.e χ).2 _)
      (sz' _ ((Fintype.card_le_of_injective (β := optional_ordered_pair r) (fun μ : s => some μ.1)
        fun a b e => Subtype.ext (Option.some.inj e)).trans (c_in_o.trans N.le_succ))) (n0_times_c0_cubed_bound _ _) (fun _ => n0_times_c0_cubed_bound _ _) (by
        rw [Finset.prod_coe_sort s fun μ => unit_conjugate D.x (D.c₀, .inr (b μ)) ^ D.e χ (some μ)]
        simp only [c0_prime_bound, ← Finset.prod_zpow, ← _root_.zpow_mul]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun o _ => ?_
        rw [mul_comm, shift_two, complex_pow_sum_to_prod (D.c₀.2 o)]
        exact Finset.prod_congr rfl fun μ _ => by rw [mul_comm])
    simp only [← hf] at this
    exact this.trans (Finset.sum_coe_sort s fun μ => (D.e χ (some μ) : ℂ) * f D.c₀ (b μ))
  obtain ⟨φ, hφ⟩ : ∃ φ : 𝒳 → ℂ, ∀ χ, φ χ = f D.c₀ χ - ∑ o, D.e χ o * bracket_scaled M D.T Δ (D.c₀.1 o) o 0 0 := ⟨_, fun _ => rfl⟩
  have C : ∀ χ, n * φ χ = ∑ μ ∈ s, D.e χ (some μ) * φ (b μ) := fun χ => by
    simp only [hφ, mul_sub, B, Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc, ← Int.cast_mul, shift_two, Int.cast_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  obtain ⟨S, s1, s2⟩ := exists_symmetric_matrix_for_orbit_form (fun o : optional_ordered_pair r => o.elim 0 fun μ => if μ ∈ s then φ (b μ) / (n * (2 * Real.pi * I)) else 0) rfl
  have F : ∀ χ, ∑ o, D.e χ o * (2 * Real.pi * I * imag_det_def S o) = φ χ := fun χ => by
    have n' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 n0
    have := two_pi_I_ne_zero
    refine mul_left_cancel₀ n' ?_
    rw [C, Fintype.sum_option, s2, Option.elim_none, mul_zero, mul_zero, zero_add, Finset.mul_sum,
      ← Finset.sum_subset s.subset_univ fun μ _ h => by rw [s2, Option.elim_some, if_neg h]; ring]
    refine Finset.sum_congr rfl fun μ h => ?_
    rw [s2, Option.elim_some, if_pos h]
    generalize 2 * (Real.pi : ℂ) * I = p at this ⊢
    field_simp
  obtain ⟨e1, e2, g_inverse_lipschitz⟩ := symmetric_plus_shift_preserves_properties d1 d2 s1
  refine ⟨_, e1, e2, fun c => ⟨fun ⟨o, p⟩ => ?_, fun χ => ?_⟩⟩
  · have := trace_sequence (X (c, .inl (o, p)) * X (D.c₀, .inl (o, c.1 o)) - X (D.c₀, .inl (o, p)))
      (theta_function_properties_trace_identities_and_valuation_bounds.mono (Y := 2) ((((integer_matrix_properties.X _).mul (integer_matrix_properties.X _)).sub_2 ((integer_matrix_properties.X _).mono one_le_two le_rfl)).mono le_rfl (by norm_num))
        (le_trans (by nlinarith) sz))
      (by simp only [map_sub, map_mul, MvPolynomial.aeval_X, x1, div_mul_div_cancel₀ (mk_indexed_function c o), sub_self])
    rw [det_divisible_sub, frechet_deriv_mul, derivation_sum_on_variable, derivation_sum_on_variable, derivation_sum_on_variable, MvPolynomial.aeval_X, MvPolynomial.aeval_X, x1, x1,
      show unit_conjugate v (D.c₀, .inl (o, c.1 o)) = _ from d3 (o, c.1 o), show unit_conjugate v (D.c₀, .inl (o, p)) = _ from d3 (o, p)] at this
    rw [(g_inverse_lipschitz _).1]
    refine mul_left_cancel₀ (div_ne_zero (mk_indexed_function c o) (mk_indexed_function D.c₀ o)) ?_
    have q := partial_fraction_decomposition_valuation_and_factorization_assembly (show delta_i D.T ∈ symm_implies g from ok.mem.2) (cross_block_apply Δ o) (mk_indexed_function D.c₀ o) (mk_indexed_function c o) p
    change _ * unit_conjugate v (c, .inl (o, p)) = _
    dsimp only at this ⊢
    linear_combination this + q
  · have l : ∀ o, bracket_scaled M D.T (Δ + corner_pair g S) (c.1 o) o 0 0 = bracket_scaled M D.T Δ (c.1 o) o 0 0 + 2 * Real.pi * I * imag_det_def S o := fun o => by
      rw [bracket_scaled, bracket_scaled, (g_inverse_lipschitz o).1, (g_inverse_lipschitz o).2]; ring
    refine (hf c χ).symm.trans ?_
    simp only [A c χ, l, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, F, hφ]
    ring

end good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7.valuation_and_factorization_assembly
