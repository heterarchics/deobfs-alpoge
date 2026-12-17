import Proofs.coordinate_height_dichotomy
import Proofs.gauss_sum_transcendence_2
import Proofs.lie_algebra_inclusion_map
import Proofs.valuation_height_approximation_4

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans reindexed_product_function unit_factor_of_two complex_exponential_at_rational covering_set_property)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting lattice_reindexing_linear_maps integer_matrix_properties shift_le_out rho_structure one_le_two_pow_nat)
open MvPolynomial (aeval)
variable {g r M m : ℕ}

theorem valuation_subring_extension_valuation_height_approximation {A : Type} [CommRing A] (j φ : A →+* ℂ) (hj : Function.Injective j) (w : A) (h1 : j w ≠ 0)
    (h2 : φ w ≠ 0) : ∃ (A' : Subring ℂ) (ψ : A' →+* ℂ),
      (∀ x, (∀ O : ValuationSubring ℂ, (∀ a, j a ∈ O) → (j w)⁻¹ ∈ O → x ∈ O) → x ∈ A') ∧ ∀ a, val ψ (j a) = φ a := by
  let R := Localization.Away w
  let j' : R →+* ℂ := IsLocalization.Away.lift w (g := j) h1.isUnit
  let φ' : R →+* ℂ := IsLocalization.Away.lift w (g := φ) h2.isUnit
  have e1 : ∀ a, j' (algebraMap A R a) = j a := IsLocalization.Away.lift_eq w _
  have e2 : ∀ a, φ' (algebraMap A R a) = φ a := IsLocalization.Away.lift_eq w _
  let alg_hom_to_integral_closure : R →+* linear_recurrence_and_polynomial_bounds.IC (Set.range j') := j'.codRestrict _ fun x => linear_recurrence_and_polynomial_bounds.mem_integral_closure_iff_valuation_subring.2 fun O h => h _ ⟨x, rfl⟩
  obtain ⟨ψ, hψ⟩ := linear_recurrence_and_polynomial_bounds.algebraic_extension_properties.ext _ _ ℂ alg_hom_to_integral_closure φ' (fun b => by
    obtain ⟨Q, hQ, h0⟩ := (linear_recurrence_and_polynomial_bounds.integral_elem_iff_range_membership j').1 b.2
    exact ⟨Q, hQ, Subtype.ext ((Polynomial.hom_eval₂ Q alg_hom_to_integral_closure (linear_recurrence_and_polynomial_bounds.IC _).subtype _).trans h0)⟩) fun x hx => by
      obtain ⟨n, a, h⟩ := IsLocalization.Away.surj w x
      have a1 := congrArg j' h
      have a2 := congrArg φ' h
      rw [map_mul, show j' x = 0 from congrArg Subtype.val hx, zero_mul, e1, ← map_zero j] at a1
      rw [map_mul, map_pow, e2, e2, ← hj a1, map_zero] at a2
      exact (mul_eq_zero.1 a2).resolve_right (pow_ne_zero n h2)
  refine ⟨_, ψ, fun x hx => linear_recurrence_and_polynomial_bounds.mem_integral_closure_iff_valuation_subring.2 fun O h => hx O (fun a => h _ ⟨_, e1 a⟩) (h _ ⟨IsLocalization.Away.invSelf w, ?_⟩),
    fun a => by rw [← e1, ← e2]; exact (linear_recurrence_and_polynomial_bounds.val_finite_eq_eval ψ (alg_hom_to_integral_closure _)).trans (RingHom.congr_fun hψ _)⟩
  have := congrArg j' (IsLocalization.Away.mul_invSelf (S := R) w)
  rw [map_mul, e1, map_one] at this
  exact eq_inv_of_mul_eq_one_right this

theorem eq_of_forall_mul_equiv {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : 0 < a) (h1 : a ≤ 1) {k Y : ℕ} (h : k ≤ Y) :
    a ^ Y * a⁻¹ ^ k ≤ 1 :=
  (mul_le_mul' (pow_le_pow_of_le_one zero_le' h1 h) le_rfl).trans_eq (by rw [← mul_pow, mul_inv_cancel₀ h0.ne', one_pow])

theorem even_power_in_valuation_subring {l : ℕ} (hl : 0 < l) (k : ℤ) (O : ValuationSubring ℂ) : complex_exponential_at_rational (2 * l) k ∈ O :=
  (O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le' (n := 32 * l ^ 2) (by positivity)).1 (by
    rw [← map_pow, inverse_left_action hl, map_one])).le

theorem main_approximation_bound_existence (witt_trunc_lift : theta_function_existence_statement) (tr : lie_algebra_padic_definitions) (r : ℕ) : ∃ E : ℕ, ∀ g M m (c₀ : separating_model_data g M), 4 ∣ M → 0 < M → ∀ T₁ ∈ extended_siegel_domain g r,
    theta_series_lie_algebra.co M T₁ (none, c₀) ≠ 0 → ∀ (σ 𝕃 : Type) [Field 𝕃] [CharZero 𝕃] (T : σ → 𝕃) (ξ : Fin m → 𝕃) (j : 𝕃 →+* ℂ)
    (x : coefficient_sum_type g r M → Fin m) (w : 𝕃) (N X D Y : ℕ), (∀ c, j (ξ (x c)) = F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T₁ c) → 0 < N →
    N ≤ 2 ^ X → (∀ i, lattice_reindexing_linear_maps T (N * ξ i) X (2 ^ X)) → w ≠ 0 → lattice_reindexing_linear_maps T w 1 1 → 0 < D →
    (∃ U, is_valid_cover U ∧ ∀ c ∈ U, ∃ f, integer_matrix_properties f D (2 ^ D) ∧ ξ (x c) * aeval ξ f = w ^ X) → (D + g + X) * E ≤ Y →
    ∀ (L : ℕ) (a : lie_algebra_basis_structure (g + r)) (y : 𝕃), 0 < L → ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r → j y = units_map_matrix L c₀ T₁ a →
    (2 * N) ^ Y * w ^ Y * y ∈ over_element_in_subring T ∧ lattice_reindexing_linear_maps T (w * ((2 * N) ^ Y * w ^ Y * y)) (Y + 1 + X * Y) (2 ^ ((2 * X + 3) * Y)) := by
  obtain ⟨e, e2_product_positive⟩ := e2_product_positive witt_trunc_lift tr
  obtain ⟨e', gb⟩ := coeff_lift_derivations_and_valuations witt_trunc_lift tr
  refine ⟨(e + e') * (r ^ 2 + 1), ?_⟩
  rintro g M m c₀ h4 hM T₁ hT n0 σ 𝕃 _ _ T ξ j x w N X D Y hx triangular_action_conditions h_bracket_n_x hξ w_is_grade_zero hw zero_pos_def ⟨U, hU, inv⟩ hY L a y hL ha hy
  have option_eval_selector : j w ≠ 0 := (map_ne_zero j).2 w_is_grade_zero
  have ja : ∀ f : MvPolynomial (Fin m) ℤ, j (aeval ξ f) = eval_ring_hom_transcendence_valuation_bounds_3 (fun i => j (ξ i)) f := fun f =>
    MvPolynomial.comp_aeval_apply ξ j.toIntAlgHom f
  have pos : ∀ (O : ValuationSubring ℂ) {z : ℂ}, z ≠ 0 → 0 < O.valuation z := fun O z h =>
    zero_lt_iff.2 (O.valuation.ne_zero_iff.2 h)
  have height_bound_implications : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 triangular_action_conditions.ne'
  have vb := fun (O : ValuationSubring ℂ) (h1 : ∀ i, j (N * ξ i) ∈ O) (h2 : j w ∈ O) => by
    have bound_iterated : 1 ≤ (O.valuation N)⁻¹ := (one_le_inv₀ (pos O height_bound_implications)).2 (linear_recurrence_and_polynomial_bounds.valuation_nat_le_one_transcendence_valuation_bounds _ N)
    have k_leq_R_bound : 1 ≤ (O.valuation (j w))⁻¹ ^ X :=
      one_le_pow₀ ((one_le_inv₀ (pos O option_eval_selector)).2 ((O.valuation_le_one_iff _).2 h2))
    have card_le_two_pow_T : ∀ i, O.valuation (j (ξ i)) ≤ (O.valuation N)⁻¹ := fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ (pos O height_bound_implications), ← map_mul, ← map_natCast j, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (h1 i)
    exact e2_product_positive g r M c₀ h4 hM T₁ hT n0 L hL O ((O.valuation N)⁻¹ ^ D * (O.valuation (j w))⁻¹ ^ X)
      (one_le_mul (one_le_pow₀ bound_iterated) k_leq_R_bound) (fun c => hx c ▸ (card_le_two_pow_T _).trans
        ((le_self_pow₀ bound_iterated zero_pos_def.ne').trans (le_mul_of_one_le_right' k_leq_R_bound))) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, eval_shifted⟩ := inv c hc
      rw [mul_comm (_ ^ D), mul_assoc, inv_pow _ X, le_inv_mul_iff₀ (pow_pos (pos O option_eval_selector) X), mul_one, ← map_pow,
        ← map_pow j, ← eval_shifted, map_mul j, map_mul, hx, mul_comm, ja]
      exact mul_le_mul' (linear_recurrence_and_polynomial_bounds.multivar_poly_valuation_bound bound_iterated card_le_two_pow_T (linear_recurrence_and_polynomial_bounds.form_preservation_diophantine.poly_q_is _ _ _ _ sf).1) le_rfl⟩
  rw [add_mul e, mul_add, add_mul, add_mul, add_mul, add_mul] at hY
  generalize hE : e * (r ^ 2 + 1) = E at hY
  generalize h_k_exists_3 : e' * (r ^ 2 + 1) = E' at hY
  have x_right_var : (2 * N) ^ Y * w ^ Y * y ∈ over_element_in_subring T := linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_2.2 fun O hO => by
    obtain ⟨O, rfl⟩ := valuation_gauss_sum_transcendence.valuation_subring_comap_exists_valuation_gauss_sum_transcendence j O
    have h2 : j w ∈ O := linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 hw.1 _ hO
    have := (vb O (fun i => linear_recurrence_and_polynomial_bounds.mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 (hξ i).1 _ hO) h2 _ r (scalar_mul_preserves_l1_bound M ha)).1
    rw [eval_scale_invariant hM, hE, ← hy] at this
    rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
    simp only [map_mul, map_pow, mul_pow, map_natCast, map_ofNat j, ← pow_mul] at this ⊢
    refine (mul_le_mul' le_rfl this).trans (le_of_eq_of_le (by ac_rfl) (mul_le_one' (mul_le_one'
      (eq_of_forall_mul_equiv (pos O two_ne_zero) ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) (show g * E ≤ Y by omega))
      (eq_of_forall_mul_equiv (pos O height_bound_implications) (linear_recurrence_and_polynomial_bounds.valuation_nat_le_one_transcendence_valuation_bounds _ N) (show D * E ≤ Y by omega)))
      (eq_of_forall_mul_equiv (pos O option_eval_selector) ((O.valuation_le_one_iff _).2 h2) (show X * E ≤ Y by omega))))
  refine ⟨x_right_var, mul_mem hw.1 x_right_var, fun φ ρ r1 r2 => ?_⟩
  by_cases f_i_nonzero : val φ w = 0
  · rw [linear_recurrence_and_polynomial_bounds.val_map_mul φ hw.val_in_ring_of_int (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds x_right_var), f_i_nonzero, zero_mul, norm_zero]; positivity
  obtain ⟨A, ψ, mem, hψ⟩ := valuation_subring_extension_valuation_height_approximation (j.comp (integral_closure_with_rationals T).subtype) φ (j.injective.comp Subtype.val_injective) ⟨w, hw.val_in_ring_of_int⟩ option_eval_selector
    (by rwa [← linear_recurrence_and_polynomial_bounds.for_all_F_S])
  replace hψ : ∀ b ∈ integral_closure_with_rationals T, j b ∈ A ∧ val ψ (j b) = val φ b := fun b hb =>
    ⟨mem _ fun O h _ => h ⟨b, hb⟩, (hψ ⟨b, hb⟩).trans (linear_recurrence_and_polynomial_bounds.for_all_F_S φ hb).symm⟩
  have p_adic_prime_nonzero : 0 < M * L := Nat.mul_pos hM hL
  have one : ∀ (O : ValuationSubring ℂ), (∀ b : integral_closure_with_rationals T, j b ∈ O) → (j w)⁻¹ ∈ O → ∀ a : lie_algebra_basis_structure (g + r), units_map_matrix (M * L) c₀ T₁ a ∈ O ∧
      ∃ m : lie_algebra_basis_structure g, 1 ≤ O.valuation (units_map_matrix (M * L) c₀ T₁ (a + ((M * L : ℕ) : ℤ) • p_is_unit m)) := fun O h1 h2 a => by
    have u : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1 := fun n hn => linear_recurrence_and_polynomial_bounds.unit_valuation_is_one_transcendence_valuation_bounds (Nat.cast_ne_zero.2 hn) (natCast_mem O n)
      (by simpa using h1 ⟨_, linear_recurrence_and_polynomial_bounds.mem_adjoin_of_ratCast T (n : ℚ)⁻¹⟩)
    have := vb O (fun i => h1 ⟨_, (hξ i).val_in_ring_of_int⟩) (h1 ⟨w, hw.val_in_ring_of_int⟩) a (∑ j, |a (.inr (Fin.natAdd g j))|).toNat
      ((Int.self_le_toNat _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ 4 * (M * L)))))
    simp only [u N triangular_action_conditions.ne', show O.valuation 2 = 1 by exact_mod_cast u 2 two_ne_zero,
      linear_recurrence_and_polynomial_bounds.unit_valuation_is_one_transcendence_valuation_bounds option_eval_selector (h1 ⟨w, hw.val_in_ring_of_int⟩) h2, inv_one, one_pow, one_mul] at this
    exact ⟨(O.valuation_le_one_iff _).1 this.1, this.2⟩
  have pi_pow_mem_A : ∀ a, units_map_matrix (M * L) c₀ T₁ a ∈ A := fun a => mem _ fun O h1 h2 => (one O h1 h2 a).1
  have xi_in_closure : ∀ i, ξ i ∈ integral_closure_with_rationals T := fun i => linear_recurrence_and_polynomial_bounds.mem_of_nat_mul triangular_action_conditions (hξ i).val_in_ring_of_int
  have t0 : 0 < ‖val φ w‖ := norm_pos_iff.2 f_i_nonzero
  have t1 : ‖val φ w‖ ≤ ρ := by simpa using hw.2 φ ρ r1 r2
  have h_beta_le_iterate : 1 ≤ 2 ^ X * ρ ^ X := one_le_mul_of_one_le_of_one_le (one_le_two_pow_nat X) (one_le_pow₀ r1)
  have beta_plus_one_le_iter : ∀ i, ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := fun i => (linear_recurrence_and_polynomial_bounds.valuation_norm_le_scaled φ triangular_action_conditions (xi_in_closure i)).trans ((hξ i).2 φ ρ r1 r2)
  obtain ⟨ω, omega_embed_inl_zero, hω⟩ : ∃ ω, 1 ≤ ω ∧ ω * ‖val φ w‖ = ρ := ⟨_, (one_le_div t0).2 t1, div_mul_cancel₀ _ t0.ne'⟩
  obtain ⟨B, hB⟩ : ∃ B : NNReal, (B : ℝ) = 2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X := ⟨⟨_, by positivity⟩, rfl⟩
  have eval_rename_sum_exists : 2 ^ X * ρ ^ X ≤ B := hB ▸ ((le_self_pow₀ h_beta_le_iterate zero_pos_def.ne').trans (le_mul_of_one_le_left (by positivity) (one_le_two_pow_nat D))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ omega_embed_inl_zero))
  have := (gb g r M c₀ h4 hM T₁ hT n0 L hL NNReal (fun z => ‖val ψ z‖₊) A (2 ^ g) B (one_le_pow₀ one_le_two)
    (NNReal.coe_le_coe.1 (h_beta_le_iterate.trans eval_rename_sum_exists)) pi_pow_mem_A (fun k => by
      have one_point_measure_def := mem _ fun O _ _ => even_power_in_valuation_subring p_adic_prime_nonzero k O
      exact ⟨one_point_measure_def, NNReal.eq (norm_eq_one_of_pow_eq_one (n := 32 * (M * L) ^ 2)
        (by rw [← linear_recurrence_and_polynomial_bounds.val_map_pow ψ one_point_measure_def, inverse_left_action p_adic_prime_nonzero, linear_recurrence_and_polynomial_bounds.val_phi_one]) (by positivity))⟩)
    (fun p hp q hq => by simp only [linear_recurrence_and_polynomial_bounds.val_map_mul ψ hp hq, nnnorm_mul]) (fun p hp f hf e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖val ψ (f i)‖₊
      have := congrArg (fun z => ‖val ψ z‖₊) e
      simp only [show (2 : ℂ) ^ g = (2 ^ g : ℕ) by push_cast; rfl, linear_recurrence_and_polynomial_bounds.val_map_mul ψ (natCast_mem A _) hp, linear_recurrence_and_polynomial_bounds.val_phi_nat_cast,
        linear_recurrence_and_polynomial_bounds.val_phi_finset_sum ψ _ fun i _ => hf i, nnnorm_mul, Complex.nnnorm_natCast] at this
      refine ⟨i, le_of_mul_le_mul_left (this.trans_le ((nnnorm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hi k).trans_eq ?_))) (by positivity)⟩
      simp [pow_add, mul_assoc]) (fun a => by
      obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψ) (RingHom.ker_ne_top ψ)
      obtain ⟨m, hm⟩ := (one O (fun b => h1 (hψ b b.2).1) (h1 (mem _ fun _ _ h => h)) a).2
      exact ⟨m, fun h => absurd (O.mem_nonunits_iff.1 (h2 ⟨⟨_, pi_pow_mem_A _⟩,
        (linear_recurrence_and_polynomial_bounds.for_all_F_S ψ (pi_pow_mem_A _)).symm.trans (nnnorm_eq_zero.1 h), rfl⟩)) (not_lt.2 hm)⟩)
    (fun c => NNReal.coe_le_coe.1 (by rw [← hx, (hψ _ (xi_in_closure _)).2]; exact (beta_plus_one_le_iter _).trans eval_rename_sum_exists)) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, eval_shifted⟩ := inv c hc
      have := congrArg (fun z => ‖val φ z‖) eval_shifted
      simp only [linear_recurrence_and_polynomial_bounds.val_map_mul φ (xi_in_closure _) (linear_recurrence_and_polynomial_bounds.aeval_in_subfield _ xi_in_closure f), linear_recurrence_and_polynomial_bounds.val_phi_aeval φ xi_in_closure, linear_recurrence_and_polynomial_bounds.val_map_pow φ hw.val_in_ring_of_int, norm_mul,
        norm_pow] at this
      rw [← NNReal.coe_le_coe, ← hx, (hψ _ (xi_in_closure _)).2, NNReal.coe_mul, hB, coe_nnnorm, NNReal.coe_one]
      refine (one_le_pow₀ r1 (n := X)).trans ?_
      conv_lhs => rw [← hω, mul_pow, ← this, ← mul_assoc, mul_comm, ← mul_assoc]
      gcongr
      exact sf _ _ h_beta_le_iterate beta_plus_one_le_iter⟩ _ r (scalar_mul_preserves_l1_bound M ha)).1
  have y_coord := pi_pow_mem_A ((M : ℤ) • a)
  rw [eval_scale_invariant hM, ← hy] at this y_coord
  rw [h_k_exists_3, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow, NNReal.coe_mul, hB, NNReal.coe_pow, NNReal.coe_two] at this
  have combined_param : w * (((2 * N) ^ Y : ℕ) * w ^ Y) ∈ integral_closure_with_rationals T := mul_mem hw.val_in_ring_of_int (mul_mem (natCast_mem _ _) (pow_mem hw.val_in_ring_of_int Y))
  rw [← (hψ _ (mul_mem hw.val_in_ring_of_int (linear_recurrence_and_polynomial_bounds.subset_transcendence_valuation_bounds x_right_var))).2, show w * ((2 * N) ^ Y * w ^ Y * y) = w * (((2 * N) ^ Y : ℕ) * w ^ Y) * y
    by push_cast; ring, map_mul, linear_recurrence_and_polynomial_bounds.val_map_mul ψ (hψ _ combined_param).1 y_coord, (hψ _ combined_param).2, linear_recurrence_and_polynomial_bounds.val_map_mul φ hw.val_in_ring_of_int (mul_mem (natCast_mem _ _)
    (pow_mem hw.val_in_ring_of_int Y)), linear_recurrence_and_polynomial_bounds.val_map_mul φ (natCast_mem _ _) (pow_mem hw.val_in_ring_of_int Y), linear_recurrence_and_polynomial_bounds.val_map_pow φ hw.val_in_ring_of_int, linear_recurrence_and_polynomial_bounds.val_phi_nat_cast, norm_mul,
    norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have a1 : (((2 * N) ^ Y : ℕ) : ℝ) ≤ (2 * 2 ^ X) ^ Y := by exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h_bracket_n_x) Y
  have a2 : (2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X * 2 ^ g) ^ E' ≤ 2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y := by
    generalize 2 ^ X * ρ ^ X = β at h_beta_le_iterate
    simp only [mul_pow, ← pow_mul]
    gcongr <;> first | exact one_le_two | omega
  calc _ ≤ ‖val φ w‖ * ((2 * 2 ^ X) ^ Y * ‖val φ w‖ ^ Y) * (2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y) :=
        mul_le_mul (by gcongr) (this.trans a2) (norm_nonneg _) (by positivity)
    _ = 2 ^ ((2 * X + 3) * Y) * ((ω * ‖val φ w‖) ^ (Y + 1) * ρ ^ (X * Y)) := by ring
    _ = _ := by rw [hω, ← pow_add]

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
