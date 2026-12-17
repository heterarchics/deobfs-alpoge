import Proofs.root_of_unity_valuation
import Proofs.triangular_lie_ideal
import Proofs.valuation_height_reduction

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans complex_exponential_at_rational p_adic_valuation_bound_spectral_decomposition_core)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma rational_matrix_denominator_bound {ι ι' : Type} [Finite ι] [Finite ι'] (f : Matrix ι ι' ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ z : Matrix ι ι' ℤ, ∀ i j, (z i j : ℚ) = d * f i j := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : ι × ι' => f p.1 p.2
  choose z hz using hb
  exact ⟨b, nonZeroDivisors.coe_ne_zero b, fun i j => z (i, j), fun i j => by simpa using hz (i, j)⟩
lemma submodule_closure_under_l_power_approximation {G l : ℕ} (l1 : 1 < l) (U : Submodule ℚ (matrix_over G ℚ)) (A : matrix_over G ℤ)
    (h : ∀ n, ∃ B, omega_is_good B ∈ U ∧ approx_mod_integer (l ^ n) A B) : omega_is_good A ∈ U := by
  by_contra c
  obtain ⟨φ, h1, h2⟩ := U.exists_dual_map_eq_bot_of_notMem c inferInstance
  obtain ⟨d, d0, z, hz⟩ := rational_matrix_denominator_bound fun i j => φ (single i j 1)
  have k : ∀ C : matrix_over G ℤ, ((∑ i, ∑ j, C i j * z i j : ℤ) : ℚ) = d * φ (omega_is_good C) := fun C => by
    rw [matrix_eq_sum_single (omega_is_good C)]
    simp only [map_sum, Finset.mul_sum, Int.cast_sum, Int.cast_mul, hz]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show single i j (omega_is_good C i j) = (C i j : ℚ) • single i j (1 : ℚ) by simp [omega_is_good], map_smul, smul_eq_mul]; ring
  have threshold_k := k A
  generalize ∑ i, ∑ j, A i j * z i j = t at threshold_k
  obtain ⟨B, hB, e⟩ := h t.natAbs
  obtain ⟨C, rfl⟩ := equiv_mod_iff_map_eq.1 e
  have b : φ (omega_is_good B) = 0 := (Submodule.mem_bot ℚ).1 (h2 ▸ Submodule.mem_map_of_mem hB)
  have t0 : t ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (Int.cast_ne_zero.2 d0) h1 (threshold_k.symm.trans Int.cast_zero)
  rw [int_to_rat_add, int_to_rat_smul, map_add, b, zero_add, map_smul, smul_eq_mul, mul_left_comm, ← k, ← Int.cast_mul,
    Int.cast_inj] at threshold_k
  have := Nat.le_of_dvd (Int.natAbs_pos.2 t0) (Int.natCast_dvd.1 ⟨_, threshold_k⟩ : l ^ t.natAbs ∣ t.natAbs)
  exact (Nat.lt_pow_self l1).not_ge this

def ceil_t_pow (g : ℕ) (S : neighborhood_structure r ℤ) : matrix_over (g + r) ℤ := reindex (g_inverse_lipschitz g r) (g_inverse_lipschitz g r) (fromBlocks 0 0 0 (fromBlocks 0 S 0 0))
lemma block_embed_action_formula (S : neighborhood_structure r ℤ) (x : lie_algebra_basis_structure (g + r)) : ceil_t_pow g S *ᵥ x = ∑ i, (S *ᵥ wt x) i • low ℤ g i := by
  have e : ∀ p, (ceil_t_pow g S *ᵥ x) (g_inverse_lipschitz g r p) = ∑ q, fromBlocks 0 0 0 (fromBlocks 0 S 0 0) p q * x (g_inverse_lipschitz g r q) := fun p => by
    change ∑ q, ceil_t_pow g S (g_inverse_lipschitz g r p) q * x q = _
    rw [← (g_inverse_lipschitz g r).sum_comp]; simp [ceil_t_pow]
  refine end_ext ?_ ?_ ?_
  · simp only [map_sum, map_smul, proj_free_of_low_zero, smul_zero, Finset.sum_const_zero]
    ext i; exact (e (.inl i)).trans (by simp [Fintype.sum_sum_type])
  · simp only [map_sum, map_smul, torsion1_of_low_single]
    rw [← pi_eq_sum_univ']
    ext i; exact (e (.inr (.inl i))).trans (by simp [Fintype.sum_sum_type, mulVec, dotProduct, wt])
  · simp only [map_sum, map_smul, torsion2_of_low_zero, smul_zero, Finset.sum_const_zero]
    ext i; exact (e (.inr (.inr i))).trans (by simp [Fintype.sum_sum_type])
lemma block_embed_bilinear_form (S : neighborhood_structure r ℤ) (x y : lie_algebra_basis_structure (g + r)) : closure_transfer_across_spans (ceil_t_pow g S *ᵥ x) y = -(wt y ⬝ᵥ S *ᵥ wt x) := by
  rw [pairing_decomposition_trace_identities_and_valuation_bounds, block_embed_action_formula]
  simp only [map_sum, map_smul, proj_free_of_low_zero, torsion2_of_low_zero, torsion1_of_low_single, smul_zero, Finset.sum_const_zero]
  rw [← pi_eq_sum_univ', symplectic_form_zero_left_arg, zero_dotProduct, zero_add, zero_sub, dotProduct_comm]
lemma scaled_matrix_vector_eq_smul {S : neighborhood_structure r ℤ} {κ : neighborhood_structure r ℚ} {d : ℤ} (h : ∀ i j, (S i j : ℚ) = d * κ i j) :
    omega_is_good (ceil_t_pow g S) = (d : ℚ) • submodule_of_sub 0 0 0 κ := by
  ext p q
  obtain ⟨p | p | p, rfl⟩ := (g_inverse_lipschitz g r).surjective p <;> obtain ⟨q | q | q, rfl⟩ := (g_inverse_lipschitz g r).surjective q <;>
    simp [omega_is_good, ceil_t_pow, submodule_of_sub, fromBlocks_2, h]
lemma ad_L_anticommutes_with {G : ℕ} (N : matrix_over G ℤ) (x y : lie_algebra_basis_structure G) :
    closure_transfer_across_spans (N *ᵥ x) y + closure_transfer_across_spans x (N *ᵥ y) = x ⬝ᵥ (Nᵀ * J (Fin G) ℤ + J (Fin G) ℤ * N) *ᵥ y := by
  rw [closure_transfer_across_spans, closure_transfer_across_spans, ← vecMul_transpose N x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, add_mulVec, dotProduct_add]
lemma weight_single_element_cases (p : fin_g_coproduct (g + r)) : wt (Pi.single p 1) = 0 ∨ ∃ j, p = g_inverse_lipschitz g r (.inr (.inr j)) ∧
    wt (Pi.single p 1) = Pi.single j 1 := by
  obtain ⟨p | p | p, rfl⟩ := (g_inverse_lipschitz g r).surjective p
  · exact .inl (by ext j; simp [wt])
  · exact .inl (by ext j; simp [wt])
  · exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
lemma prime_divisibility_matrix {L : ℤ} (c2 : IsCoprime L 2) {N : matrix_over (g + r) ℤ} (h1 : ∀ x y, L ∣ closure_transfer_across_spans (N *ᵥ x) y - closure_transfer_across_spans (N *ᵥ y) x)
    (h2 : ∀ x o, wt x = indicator_index o → L ∣ closure_transfer_across_spans (N *ᵥ x) x) (i p : fin_g_coproduct (g + r)) : L ∣ N i p := by
  have one : ∀ p : fin_g_coproduct (g + r), ∃ o, wt (Pi.single p 1 : lie_algebra_basis_structure (g + r)) = indicator_index o := fun p => by
    rcases weight_single_element_cases p with h | ⟨j, -, h⟩
    · exact ⟨none, h⟩
    · obtain ⟨o, e⟩ := indicator_single_exists j; exact ⟨o, h.trans e.symm⟩
  have k : ∀ q, L ∣ closure_transfer_across_spans (N *ᵥ Pi.single p 1) (Pi.single q 1) := fun q => by
    obtain ⟨o, ho⟩ := one p
    obtain ⟨o', ho'⟩ := one q
    by_cases c : p = q
    · subst c; exact h2 _ o ho
    obtain ⟨h_compat_residue, h⟩ : ∃ o, wt (Pi.single p 1 + Pi.single q 1 : lie_algebra_basis_structure (g + r)) = indicator_index o := by
      rw [map_add]
      rcases weight_single_element_cases p with a | ⟨j, a, a'⟩
      · exact ⟨o', by rw [a, zero_add, ho']⟩
      rcases weight_single_element_cases q with b | ⟨j', b, b'⟩
      · exact ⟨o, by rw [b, add_zero, ho]⟩
      obtain ⟨o, e⟩ := exists_single_sum_decomposition (i := j) (i' := j') (by rintro rfl; exact c (a.trans b.symm))
      exact ⟨o, by rw [a', b', e]⟩
    have := dvd_add (dvd_sub (dvd_sub (h2 _ _ h) (h2 _ _ ho)) (h2 _ _ ho')) (h1 (Pi.single p 1) (Pi.single q 1))
    rw [mulVec_add, symplectic_form_add_left_valuation_gauss_sum_transcendence, symplectic_form_add_right_valuation_gauss_sum_transcendence, symplectic_form_add_right_valuation_gauss_sum_transcendence] at this
    exact c2.dvd_of_dvd_mul_left (by convert this using 1; ring)
  have := divisibility_of_component_valuation_gauss_sum_transcendence (l := L) (d := N *ᵥ Pi.single p 1) (fun n => by
    rw [closure_transfer_across_spans]
    refine Finset.dvd_sum fun q _ => dvd_mul_of_dvd_right ?_ _
    have := (k q).neg_right
    rwa [← symplectic_form_antisymmetry, closure_transfer_across_spans, single_one_dotProduct] at this) i
  simpa using this
lemma nonzero_determinant_implies_nonzero_low_vector {T : triplet_structure (g + r)} (h : (lifted_char_poly_eval T).det ≠ 0) (j : Fin r) : to_onnf_abbrev T *ᵥ low ℂ g j ≠ 0 := by
  have e : lifted_char_poly_eval T *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 = low ℂ g j := by ext a; simp [lifted_char_poly_eval]
  have e' : (fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) : matrix_over (g + r) ℂ) *ᵥ Pi.single (.inr (Fin.natAdd g j)) 1 =
      -Complex.I • Pi.single (.inr (Fin.natAdd g j)) 1 := by
    ext (a | a) <;> simp [one_apply, Pi.single_apply]
    split_ifs <;> simp
  intro c
  rw [← e, mulVec_mulVec, to_onnf_abbrev, nonsing_inv_mul_cancel_right _ _ (Ne.isUnit h), ← mulVec_mulVec, e', mulVec_smul, e] at c
  simpa [low] using congrFun c (.inl (Fin.natAdd g j))

theorem entropy_bound_function (sys : theta_function_existence_statement) (eval_bivariate_to_mv : prime_valuation_divisibility_statement) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) : bilinear_evaluation_property := by
  intro g M lw r T k _ y O π c κ a special_mu_set unit_divisor combined_gauge_map h_step_2 pi_ne_zero_3 sym max_bound_bounded_arithmetic_instances_3_2 boolean_component_weight
  obtain ⟨d, d0, S, hS⟩ := rational_matrix_denominator_bound κ
  have directional_log_derivative : (d : ℚ) ≠ 0 := by exact_mod_cast d0
  rw [← inv_smul_smul₀ directional_log_derivative (submodule_of_sub 0 0 0 κ), ← scaled_matrix_vector_eq_smul hS]
  refine (theta_series_lie_algebra.minimal_sub_object T).smul_mem _ ?_
  rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨j₀⟩⟩
  · rw [scaled_matrix_vector_eq_smul (κ := κ) (d := 0) fun i => hr.elim i, Int.cast_zero, zero_smul]; exact zero_mem _
  have hT := special_mu_set.1
  have away_ring_map : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero_3
  have h_val_ne_zero_2 := (Valuation.ne_zero_iff O.valuation).2 away_ring_map
  have n0 : theta_series_lie_algebra.co M T (none, c none) ≠ 0 := fun e => by
    have := (boolean_component_weight ⟨(j₀, j₀), le_rfl⟩).2
    rw [e, div_zero, map_zero] at this
    exact zpow_ne_zero _ h_val_ne_zero_2 this.symm
  have inv_fun_decode := zero_lt_iff.2 ((Valuation.ne_zero_iff O.valuation).2 n0)
  obtain ⟨κ', kappa_witness, hκ, v2, -, -⟩ := tag_of (L := 1) (O := O) lw.1 (by simpa using unit_divisor)
  have h_d'_prop : ∀ o c', O.valuation (coefficient_evaluation_trace_identities_and_valuation_bounds (c none) T (o, c')) ≤ O.valuation (coefficient_evaluation_trace_identities_and_valuation_bounds (c none) T (o, c o)) := fun o c' => by
    simp only [coefficient_evaluation_trace_identities_and_valuation_bounds, F.proportional_entries_from, map_div₀]; exact (div_le_div_iff_of_pos_right inv_fun_decode).2 (max_bound_bounded_arithmetic_instances_3_2 o c')
  have one : O.valuation (coefficient_evaluation_trace_identities_and_valuation_bounds (c none) T (none, c none)) = 1 := by rw [coefficient_evaluation_trace_identities_and_valuation_bounds, F.proportional_entries_from, div_self n0, map_one]
  have G := val_condition_from_bounds O.valuation sys hT n0 hκ kappa_witness (fun c' => (h_d'_prop none c').trans one.le) fun b => by
    obtain ⟨c', h1, h2⟩ := combined_gauge_map b
    refine ⟨c', h1, le_antisymm ((h_d'_prop none c').trans one.le) ?_⟩
    rw [coefficient_evaluation_trace_identities_and_valuation_bounds, F.proportional_entries_from, map_div₀, one_le_div₀ inv_fun_decode]; exact h2 _
  have hv' : ∀ o : optional_ordered_pair r, ∃ j : ℤ, O.valuation (coefficient_evaluation_trace_identities_and_valuation_bounds (c none) T (o, c o)) = O.valuation (π : ℂ) ^ j ∧
      indicator_index o ⬝ᵥ S *ᵥ indicator_index o = d * j := by
    rintro (_ | o)
    · exact ⟨0, by rw [one, zpow_zero], by rw [mul_zero]; exact zero_dotProduct _⟩
    · refine ⟨a o, (boolean_component_weight o).2, Int.cast_injective (α := ℚ) ?_⟩
      rw [Int.cast_mul, ← (boolean_component_weight o).1]
      simp only [mod_p_map, dotProduct, mulVec, Int.cast_sum, Int.cast_mul, hS, indicator_cast_eq, Finset.mul_sum, fin_enum_to_poly_ring,
        Option.elim_some]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have eta_to_fourth : Sᵀ = S := by
    ext i j
    exact Int.cast_injective (α := ℚ) (by rw [transpose_apply, hS, hS, sym.apply])
  obtain ⟨p, p0, vp⟩ := valuation_lt_one_implies_natural_lt_one O (elements_of_k_are_algebraic k π.2) away_ring_map h_step_2
  obtain ⟨u, E⟩ := exists_equiv_height_one_spectrum (O.comap (algebraMap k ℂ)) p0 (by rw [valuation_lt_one_comap_iff]; simpa using vp)
  obtain ⟨ϖ, hϖ⟩ := u.valuation_exists_uniformizer k
  have lt : ∀ x : k, O.valuation (x : ℂ) < 1 ↔ u.valuation k x < 1 := fun x =>
    (valuation_lt_one_comap_iff O (algebraMap k ℂ) x).symm.trans E.lt_one_iff_lt_one
  obtain ⟨a₁, a0, ha⟩ : ∃ a₁ : ℕ, 0 < a₁ ∧ u.valuation k π = u.valuation k (ϖ ^ a₁) := by
    have z := (Valuation.ne_zero_iff (u.valuation k)).2 pi_ne_zero_3
    have := (lt π).1 h_step_2
    rw [← WithZero.exp_log z, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    refine ⟨(-WithZero.log (u.valuation k π)).toNat, by omega, ?_⟩
    rw [map_pow, hϖ, ← WithZero.exp_nsmul, nsmul_eq_mul, Int.toNat_of_nonneg (by omega), mul_neg_one, neg_neg,
      WithZero.exp_log z]
  obtain ⟨l, hl, lp⟩ := Nat.exists_infinite_primes (a₁ + p + M + 2 * (g + r) + 1)
  have smul_linear_map : O.valuation (l : ℂ) = 1 := le_antisymm (valuation_of_natural_le_one_valuation_gauss_sum_transcendence _ l) (not_lt.1 fun c => by
    have := Nat.le_of_dvd (by omega) (prime_divides_if_small_valuation _ lp c vp); omega)
  have top_divides_y0 : ∀ A : matrix_over (g + r) ℤ, omega_is_good A ∈ lie_subalgebra_construction ⊥ T → omega_is_good (ceil_t_pow g S * A - A * ceil_t_pow g S) ∈ lie_subalgebra_construction ⊥ T := fun A hA =>
    submodule_closure_under_l_power_approximation lp.one_lt (lie_subalgebra_construction ⊥ T).toSubmodule _ fun n => by
      obtain ⟨N, s, cs, ⟨coordinate_cell, -⟩, fiber_norm_scaling, hq⟩ := eval_bivariate_to_mv g r M lw (c none) T k y ⊥ l n a₁ O π ϖ special_mu_set n0
        (fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero) lp (by omega)
        (by rw [map_mul, unit_divisor, smul_linear_map, one_mul]) ϖ.2
        (fun e => WithZero.exp_ne_zero (hϖ.symm.trans (by rw [show ϖ = 0 from Subtype.ext e, map_zero])))
        ((lt ϖ).2 (by rw [hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num))
        (fun x hx h => (valuation_le_comap_iff O (algebraMap k ℂ) ⟨x, hx⟩ ϖ).1 ((E _ _).2 (by
          simpa [hϖ] using power_bound_exp_neg ((lt ⟨x, hx⟩).1 h) 1)))
        (by simpa using (comap_valuation_eq_iff_valuation_gauss_sum_transcendence O (algebraMap k ℂ) _ _).1 (E.eq_iff.2 ha))
        (fun e => by have := Nat.le_of_dvd a0 e; omega)
      have lo : Odd (l ^ n) := (lp.odd_of_ne_two (by omega)).pow
      generalize l ^ n = L at cs coordinate_cell fiber_norm_scaling hq lo ⊢
      have h_zero_smul := lo.pos.ne'
      obtain ⟨nonvanishing_power, h_nonvanishing_4⟩ := co_nonvanishing_power sys h_zero_smul hT n0
      obtain ⟨ψ, t⟩ := nonvanishing_power.witt_vector_twist O.valuation h_nonvanishing_4 (by omega) v2
      obtain ⟨C, hC⟩ := (equiv_mod_iff_map_eq (N := L) (A := Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N) (B := 0)).1
        fun i j => by rw [sub_zero]; exact coordinate_cell i j
      have z := prime_divisibility_matrix (L := L) (N := d • N + s • ceil_t_pow g S)
        (by obtain ⟨k, hk⟩ := lo; exact ⟨1, -k, by rw [hk]; push_cast; ring⟩) (fun x y => by
          have := ad_L_anticommutes_with N x y
          rw [hC, zero_add, smul_mulVec, dotProduct_smul, smul_eq_mul, symplectic_form_antisymmetry (N *ᵥ y) x] at this
          have s2 : wt y ⬝ᵥ S *ᵥ wt x = wt x ⬝ᵥ S *ᵥ wt y := by
            rw [dotProduct_mulVec, ← mulVec_transpose, eta_to_fourth, dotProduct_comm]
          simp only [add_mulVec, smul_mulVec, symplectic_form_add_left_valuation_gauss_sum_transcendence, symplectic_form_smul_left_valuation_gauss_sum_transcendence, block_embed_bilinear_form]
          exact ⟨d * (x ⬝ᵥ C *ᵥ y), by linear_combination d * this - s * s2⟩) fun x o hx => by
          obtain ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ := hv' o
          obtain ⟨η, hη⟩ := t.ex ((4 : ℤ) • x)
          obtain ⟨b, t', matrix_entry_bound_conjTranspose, e⟩ := hq x η (L ^ 2) j ⟨by positivity, by
            rw [hη, t.wt_eq (by omega) (character_trivial_on_embedding _ sys hT n0 v2 G h_zero_smul t) (b := (4 : ℤ) • embed_torsion g (indicator_index o))
              (by rw [map_smul, map_smul, torsion2_of_embed_id, hx]), character_power_equals_valuation _ sys hT n0 hκ kappa_witness v2 G h_zero_smul t o _ (h_d'_prop o), delta_x_expansion_sum]⟩
          obtain ⟨w, hw⟩ := matrix_entry_bound_conjTranspose.symm.dvd_of_dvd_mul_left (z := s * j - closure_transfer_across_spans (N *ᵥ x) x) ⟨b, mul_left_cancel₀
            (pow_ne_zero 2 (by omega : (L : ℤ) ≠ 0)) (by push_cast at e; linear_combination e)⟩
          simp only [add_mulVec, smul_mulVec, symplectic_form_add_left_valuation_gauss_sum_transcendence, symplectic_form_smul_left_valuation_gauss_sum_transcendence, block_embed_bilinear_form, hx]
          exact ⟨-(d * w), by linear_combination (-d) * hw - s * delta_eq_difference⟩
      obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := (equiv_mod_iff_map_eq (N := L) (A := d • N + s • ceil_t_pow g S) (B := 0)).1 fun i j => by rw [sub_zero]; exact z i j
      obtain ⟨B, hB, e⟩ := fiber_norm_scaling A hA
      obtain ⟨Y, hY⟩ := equiv_mod_iff_map_eq.1 e
      obtain ⟨α, β, ad_orthogonality⟩ := cs
      refine ⟨(-(α * d)) • B, int_to_rat_smul _ B ▸ (lie_subalgebra_construction ⊥ T).smul_mem _ hB,
        equiv_mod_iff_map_eq.2 ⟨α • (Z * A - A * Z - d • Y) + β • (ceil_t_pow g S * A - A * ceil_t_pow g S), ?_⟩⟩
      have h1 := congrArg (· * A) one_point_weighted_sum_probabilistic_independence_bounds
      have h2 := congrArg (A * ·) one_point_weighted_sum_probabilistic_independence_bounds
      simp only [add_mul, mul_add, zero_add, smul_mul_assoc, mul_smul_comm] at h1 h2
      have h3 := congrArg (· • (ceil_t_pow g S * A - A * ceil_t_pow g S)) ad_orthogonality
      linear_combination (norm := module) α • h1 - α • h2 - (α * d) • hY - h3
  have adm := ((transfer_integral_closure g r).2.2 T hT).1
  obtain ⟨A', hA', ne⟩ : ∃ A ∈ theta_series_lie_algebra.minimal_sub_object T, A *ᵥ low ℚ g j₀ ≠ 0 := by
    by_contra! c
    refine nonzero_determinant_implies_nonzero_low_vector (galois_division_valuation g r T hT).1 j₀ (Submodule.span_induction (p := fun X _ => X *ᵥ low ℂ g j₀ = 0) ?_ (zero_mulVec _)
      (fun X Y _ _ a b => by rw [add_mulVec, a, b, add_zero]) (fun t X _ a => by rw [smul_mulVec, a, smul_zero]) adm.2.2)
    rintro _ ⟨A, hA, rfl⟩
    ext i
    have := congrFun (c A hA) i
    simpa [low, theta_series_lie_algebra.toC] using this
  obtain ⟨e, e0, A, hA⟩ := rational_matrix_denominator_bound A'
  have eA : omega_is_good A = (e : ℚ) • A' := by ext i j; exact hA i j
  have A_j_le_F : omega_is_good A ∈ theta_series_lie_algebra.minimal_sub_object T := eA ▸ (theta_series_lie_algebra.minimal_sub_object T).smul_mem _ hA'
  obtain ⟨root_property_holds, t, ht⟩ := adm.2.1 _ A_j_le_F
  have t0 : t ≠ 0 := fun c => ne (by
    have := ht j₀
    rw [c, zero_smul, eA, smul_mulVec, smul_eq_zero] at this
    exact this.resolve_left (by exact_mod_cast e0))
  obtain ⟨t, rfl⟩ : ∃ t' : ℤ, (t' : ℚ) = t :=
    ⟨A (.inl (Fin.natAdd g j₀)) (.inl (Fin.natAdd g j₀)), by simpa [low, omega_is_good] using congrFun (ht j₀) (.inl (Fin.natAdd g j₀))⟩
  have a1 : ∀ j, A *ᵥ low ℤ g j = t • low ℤ g j := fun j => funext fun i => Int.cast_injective (α := ℚ) (by
    simpa [low, omega_is_good, Pi.single_apply] using congrFun (ht j) i)
  have diagonal_torus_element_root_group_frobenius : ∀ X : matrix_over (g + r) ℤ, omega_is_good X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have a2 : Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A = 0 :=
    Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change omega_is_good _ = omega_is_good _
      have pair_element : omega_is_good (J (Fin (g + r)) ℤ) = J (Fin (g + r)) ℚ := by
        ext (i | i) (j | j) <;> simp [omega_is_good, J, one_apply]
      rw [diagonal_torus_element_root_group_frobenius, diagonal_torus_element_root_group_frobenius, map_add, map_mul, map_mul, map_zero, ← diagonal_torus_element_root_group_frobenius (J _ _), pair_element]; exact root_property_holds)
  have a3 : ∀ x, wt (A *ᵥ x) = (-t) • wt x := fun x => funext fun j => by
    have := ad_L_anticommutes_with A x (low ℤ g j)
    rw [a2, zero_mulVec, dotProduct_zero, a1, symplectic_form_smul_right_valuation_gauss_sum_transcendence] at this
    simp only [pairing_decomposition_trace_identities_and_valuation_bounds, proj_free_of_low_zero, torsion2_of_low_zero, torsion1_of_low_single, symplectic_form_zero_right_arg, dotProduct_zero, dotProduct_single_one] at this
    rw [Pi.smul_apply, smul_eq_mul]; linear_combination this
  have commutator_x : ceil_t_pow g S * A - A * ceil_t_pow g S = (-(2 * t)) • ceil_t_pow g S := ext_iff_mulVec.2 fun x => by
    have bound_iterated : A *ᵥ (ceil_t_pow g S *ᵥ x) = t • ceil_t_pow g S *ᵥ x := by
      simp only [block_embed_action_formula, mulVec_sum, mulVec_smul, a1, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    have k_leq_R_bound : ceil_t_pow g S *ᵥ (A *ᵥ x) = (-t) • ceil_t_pow g S *ᵥ x := by
      simp only [block_embed_action_formula, a3, mulVec_smul, Finset.smul_sum, Pi.smul_apply, smul_assoc]
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, bound_iterated, k_leq_R_bound, smul_mulVec]; module
  have back : ∀ 𝔥 : Lie (g + r), omega_is_good (ceil_t_pow g S * A - A * ceil_t_pow g S) ∈ 𝔥 → omega_is_good (ceil_t_pow g S) ∈ 𝔥 := fun 𝔥 h => by
    have := 𝔥.smul_mem ((-(2 * t) : ℤ) : ℚ)⁻¹ h
    rwa [commutator_x, int_to_rat_smul, inv_smul_smul₀ (by push_cast; exact neg_ne_zero.2 (mul_ne_zero two_ne_zero t0))] at this
  have mu : combined_lie_algebra ⊥ T = theta_series_lie_algebra.minimal_sub_object T := sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp))
  have matrix_right_inverse := ((LieSubalgebra.mem_inf _ _ _).1 (back _ (top_divides_y0 A ((LieSubalgebra.mem_inf _ _ _).2
    ⟨(combined_lie_algebra ⊥ T).le_normalizer (mu.ge A_j_le_F), LieSubalgebra.subset_lieSpan (adm.2.1 _ A_j_le_F)⟩)))).1
  rw [mu] at matrix_right_inverse
  refine back _ ?_
  rw [diagonal_torus_element_root_group_frobenius, map_sub, map_mul, map_mul]
  exact (LieSubalgebra.mem_normalizer_iff _ _).1 matrix_right_inverse _ A_j_le_F

end theta_series_lie_algebra.valuation_gauss_sum_transcendence
