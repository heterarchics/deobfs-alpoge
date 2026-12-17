module
public import Proofs.localization_lift_prime_ideal
public import Proofs.localization_denominator_clearing
public import Proofs.ball_containment_poly_bounds
public import Proofs.poly_root_transfer
public import Proofs.ideal_map_polynomial_eval
public import Proofs.reduce_mod_p_polynomial
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding prime_ideal_localization
open scoped Nat

section
variable {K ι : Type} [Field K]

theorem prime_ideal_localization.transfer_algebraicity {d : ℕ} (w : ι → K) (u : MvPolynomial ι ℤ) (base : Fin d → MvPolynomial ι ℤ)
    (P : MvPolynomial ι ℤ) (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (W : Polynomial (MvPolynomial (Option (Fin d)) ℤ))
    (hW : minimal_polynomial_condition_prime_ideal_localization (aeval w u) (fun j => aeval w (base j)) (aeval w P) W)
    (hnum : ∀ l, aeval (fun j => aeval w (base j)) den * w l =
      (num l).eval₂ (aeval fun j => aeval w (base j)).toRingHom (aeval w P))
    (k : Type) [Field k] (ω : k) (hω : root_implies_root (aeval w u) ω) :
    rational_point_structure (lead_from_matrix w u ω) (fun j => int_to_ring_map k (base j)) (int_to_ring_map k P) (int_to_ring_map k den) (fun l => (num l).map (int_to_ring_map k))
      (W.map (spec k ω)) := by
  have key := clearing_denominators_with_witness w (aeval w u) (fun j => aeval w (base j)) (aeval w P) den num W hW hnum k ω hω
  refine ⟨?_, fun l => ?_, fun F hF => ?_, fun j => ?_, ?_⟩
  · have h := reduce_mod_p_remainder_in_ideal w u base P k ω 0 W (by rw [map_zero, hW.2.2.1])
    simpa using neg_mem h
  · have h := reduce_mod_p_remainder_in_ideal w u base P k ω (aeval base den * X l) ((num l).map (rename some).toRingHom) (by
      have e1 : ((aeval (R := ℤ) fun o : Option (Fin d) => o.elim (aeval w u) fun j => aeval w (base j)).toRingHom.comp
          (rename (R := ℤ) some).toRingHom) = (aeval fun j => aeval w (base j)).toRingHom := by
        refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp
      rw [map_mul, aeval_X, eval_at_derivation, Polynomial.eval₂_map, e1, ← hnum l, MvPolynomial.comp_aeval_apply])
    rwa [map_mul, reduce_mod_p_commutes_aeval, reduce_mod_p_map_specialize, map_X] at h
  · have hle : lead_from_matrix w u ω ≤ RingHom.ker (eval_num_over_den (W.map (spec k ω)) (int_to_ring_map k den) fun l => (num l).map (int_to_ring_map k)) := by
      refine sup_le (Ideal.map_le_iff_le_comap.2 fun F hF => ?_) ((Ideal.span_le).2 ?_)
      · rw [Ideal.mem_comap, RingHom.mem_ker, key F 0 (by rw [eval_at_derivation, Polynomial.eval₂_zero]; exact hF)]
        rw [Polynomial.map_zero, map_zero]
      · rintro _ rfl
        rw [SetLike.mem_coe, RingHom.mem_ker, map_sub,
          key u (Polynomial.C (X none)) (by simp [eval_at_derivation])]
        have hC : eval_num_over_den (W.map (spec k ω)) (int_to_ring_map k den) (fun l => (num l).map (int_to_ring_map k)) (C ω) =
            quotient_to_away_prime_ideal_localization (W.map (spec k ω)) (int_to_ring_map k den) (Polynomial.C (C ω)) := by
          rw [eval_num_over_den, MvPolynomial.eval₂Hom_C]; rfl
        rw [hC, Polynomial.map_C, sub_eq_zero]
        simp [spec]
    exact hle hF
  · rw [key (base j) (Polynomial.C (X (some j))) (by simp [eval_at_derivation])]
    simp
  · rw [key P Polynomial.X (by simp [eval_at_derivation])]
    simp
end

theorem lift_preserves_structural_properties : lift_preserves_bounded_integral_presentation_8 := by
  intro G G' hGG' hS hL h_one_le_max hR theta_spanning i_eq_map E g ι _ w u Φ hw hu hΦ total_coeff_degree hcoeff h_aeval_in_ideal hC k _ ω hk hω
  have hG : good_function_structure_probabilistic_independence_bounds G := hGG'.1
  have fac : ∀ j ≤ 99, ((G^[j] g)! : k) ≠ 0 := fun j hj =>
    factorial_nonzero_in_char (hGG'.le (i := j) le_rfl hj) hk
  obtain ⟨M⟩ := h_one_le_max E g ι w hw
  have h_aeval_zero_8 : Polynomial.aeval (aeval w u) Φ = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    exact RingHom.mem_ker.1 h_aeval_in_ideal
  have hζ : IsAlgebraic ℚ (aeval w u) :=
    ⟨Φ.map (algebraMap ℤ ℚ), (hΦ.map _).ne_zero, by rw [Polynomial.aeval_map_algebraMap]; exact h_aeval_zero_8⟩
  obtain ⟨N, W, den, num, -, -, h_bound_91, numerator_bound, h_denom_witness, exists_orthogonal_nilpotent_element, hnum⟩ :=
    main_approximation_existence_prime_ideal_localization G hG hS theta_spanning E g ι w u hw hu hζ M
  obtain ⟨c, h_coprime, hc'⟩ := main_construction_with_derivative_nonvanishing G hG hS hL E g ι w u Φ hw hu hΦ total_coeff_degree hcoeff h_aeval_in_ideal hC
  set P : MvPolynomial ι ℤ := C (N : ℤ) * M.prim
  have hxP : aeval w P = (N : E.K) * aeval w M.prim := by simp [P]
  rw [← hxP] at exists_orthogonal_nilpotent_element hnum
  have maps := fun (k' : Type) [Field k'] (ω' : k') (hr : root_implies_root (aeval w u) ω') =>
    transfer_algebraicity w u M.base P den num W exists_orthogonal_nilpotent_element hnum k' ω' hr
  have bounded_integral_power_and_root := root_transfer_to_extension w u Φ hΦ h_aeval_in_ideal hC k ω hω
  have irreducible_map : ∀ ω' : ℂ, Polynomial.aeval ω' Φ = 0 → Irreducible (W.map (spec ℂ ω')) := by
    intro ω' h_omega_ge_half
    refine (maps ℂ ω' (root_transfer_to_extension w u Φ hΦ h_aeval_in_ideal hC ℂ ω' h_omega_ge_half)).irreducible (exists_orthogonal_nilpotent_element.1.map _) ?_ ?_ (hC ω' h_omega_ge_half)
    · rw [exists_orthogonal_nilpotent_element.1.natDegree_map]; exact exists_orthogonal_nilpotent_element.2.1
    · exact fun h => h_denom_witness (MvPolynomial.map_injective _ (Int.castRingHom ℂ).injective_int (by rw [h, map_zero]))
  have ha : g ≤ G^[40] g := hG.le_iterate_self 40 g
  have dim_le_of_subset : M.dim ≤ G^[40] g := le_trans M.size.1 (hG.lift_iterate_monotone (i := 1) (j := 40) (by norm_num) le_rfl)
  have h_factorial_ne_zero : ((G (G^[40] g))! : k) ≠ 0 := by
    rw [← Function.iterate_succ_apply' G 40 g]; exact fac 41 (by norm_num)
  have hirr : Irreducible (W.map (spec k ω)) :=
    i_eq_map (G^[40] g) (Fin M.dim) Φ W (by rw [Fintype.card_fin]; exact dim_le_of_subset) (total_coeff_degree.trans ha)
      (fun i => (hcoeff i).trans (Nat.pow_le_pow_right (by norm_num) ha)) exists_orthogonal_nilpotent_element.1 h_bound_91 irreducible_map k ω h_factorial_ne_zero hω
  have ring_map_ne_zero : int_to_ring_map k den ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 h_denom_witness
    have hle : (den.coeff m).natAbs ≤ 2 ^ (G^[40] g) :=
      le_trans (Finset.single_le_sum (f := fun a => (den.coeff a).natAbs) (fun _ _ => Nat.zero_le _) (mem_support_iff.2 hm)) numerator_bound.2
    have kernel_nonzero : ((den.coeff m : ℤ) : k) ≠ 0 :=
      int_cast_nonzero_in_char hm (hle.trans (hG.two_pow_le_next_iterate (i := 40) le_rfl)) (fac 41 (by norm_num))
    intro h0
    apply kernel_nonzero
    have := congrArg (fun p : MvPolynomial (Fin M.dim) k => p.coeff m) h0
    simpa [coeff_map] using this
  set s := G^[42] g with h_s_def
  have hs : G g + g + 2 ≤ s := by
    have h1 : G g + (g + 2) ≤ G^[2] g := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 1) le_rfl (hG.g_lower_bound_linear g)
    have h2 : G^[2] g ≤ G^[42] g := hG.lift_iterate_monotone (by norm_num) le_rfl
    omega
  have hgs : g ≤ s := hG.le_iterate_self 42 g
  have h_q_2 : ((G s)! : k) ≠ 0 := by
    rw [h_s_def, ← Function.iterate_succ_apply' G 42 g]; exact fac 43 (by norm_num)
  have h_c_is_root : Polynomial.aeval ω c = 0 := bounded_integral_power_and_root c h_coprime
  have h_hc_apply := hc' k ω (fac 10 (by norm_num)) hω
  have bounded_height_poly_2 : ∀ h₀ h' : MvPolynomial ι ℤ, main_estimates_and_descent s h₀ → main_estimates_and_descent s h' →
      (∀ x : MvPolynomial ι ℚ, int_to_ring_map ℚ h' * x ∈
          RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {int_to_ring_map ℚ h₀} →
        x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {int_to_ring_map ℚ h₀}) →
      ∀ x, int_to_ring_map k h' * x ∈ lead_from_matrix w u ω ⊔ Ideal.span {int_to_ring_map k h₀} →
        x ∈ lead_from_matrix w u ω ⊔ Ideal.span {int_to_ring_map k h₀} :=
    fun h₀ h' hh₀ hh' hq x hx => generalized_ideal_membership_transfer G hG hL hR E g s ι w u hw hs c h_coprime h₀ h' hh₀ hh' hq k ω h_q_2 h_c_is_root h_hc_apply x hx
  have exists_semi_regular_element : ∀ h' : MvPolynomial ι ℤ, main_estimates_and_descent s h' → aeval w h' ≠ 0 →
      ∀ x, int_to_ring_map k h' * x ∈ lead_from_matrix w u ω → x ∈ lead_from_matrix w u ω := by
    intro h' hb kernel_nonzero x hx
    have hq : ∀ x : MvPolynomial ι ℚ, int_to_ring_map ℚ h' * x ∈
        RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {int_to_ring_map ℚ (0 : MvPolynomial ι ℤ)} →
        x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {int_to_ring_map ℚ (0 : MvPolynomial ι ℤ)} := by
      intro y hy
      rw [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq] at hy ⊢
      rw [RingHom.mem_ker, map_mul] at hy
      rw [RingHom.mem_ker]
      rcases mul_eq_zero.1 hy with h1 | h1
      · exact absurd (by rwa [aeval_int_to_field_commutes_prime_ideal_localization] at h1) kernel_nonzero
      · exact h1
    have corollary_Q : main_estimates_and_descent s (0 : MvPolynomial ι ℤ) := (bounded_poly_closure_properties_holds ι ι s s 0 0).2.1
    have := bounded_height_poly_2 0 h' corollary_Q hb hq x (by rwa [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq])
    rwa [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq] at this
  have hbase : ∀ j, main_estimates_and_descent (G^[40] g) (M.base j) := fun j =>
    poly_degree_monotone_algebraic_independence_bounding (hG.lift_iterate_monotone (i := 1) (j := 40) (by norm_num) le_rfl) (M.size.2.2.1 j)
  have bounded_height_number_field : main_estimates_and_descent s (aeval M.base den) := by
    have h1 := (bounded_poly_closure_properties_holds (Fin M.dim) ι (G^[40] g) (G^[40] g) den den).2.2.2.2.2.2.2.2.2.2.2.1 numerator_bound M.base hbase
    refine poly_degree_monotone_algebraic_independence_bounding ?_ h1
    have h2 : G^[40] g * G^[40] g ≤ G^[41] g := hG.dual_scalar_mul_le le_rfl le_rfl
    have h3 : G^[40] g ≤ G^[41] g := hG.lift_iterate_monotone (by norm_num) le_rfl
    have h4 : G^[40] g + G^[40] g * G^[40] g ≤ G^[42] g := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h3 h2
    exact h4
  have aeval_ne_zero_3 : aeval w (aeval M.base den) ≠ 0 := by
    rw [MvPolynomial.comp_aeval_apply, ← aeval_int_to_field_commutes_prime_ideal_localization]
    intro h0
    exact h_denom_witness (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (M.indep (by rw [h0]; simp)))
  have hprime : (lead_from_matrix w u ω).IsPrime := by
    refine (maps k ω bounded_integral_power_and_root).ideal_is_prime_prime_ideal_localization (exists_orthogonal_nilpotent_element.1.map _) hirr ring_map_ne_zero fun x hx => ?_
    refine exists_semi_regular_element (aeval M.base den) bounded_height_number_field aeval_ne_zero_3 x ?_
    rwa [reduce_mod_p_commutes_aeval]
  refine ⟨hprime, fun h hh h_mem_proof_2 => ⟨fun hmem => ?_, fun h' hh' H x hx => ?_⟩⟩
  · have kernel_nonzero : aeval w h ≠ 0 := fun h0 => h_mem_proof_2 (RingHom.mem_ker.2 h0)
    have h1 := exists_semi_regular_element h (poly_degree_monotone_algebraic_independence_bounding hgs hh) kernel_nonzero 1 (by rw [mul_one]; exact hmem)
    exact hprime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · have kernel_nonzero : aeval w h ≠ 0 := fun h0 => h_mem_proof_2 (RingHom.mem_ker.2 h0)
    exact bounded_height_poly_2 h h' (poly_degree_monotone_algebraic_independence_bounding hgs hh) (poly_degree_monotone_algebraic_independence_bounding hgs hh') (kernel_ideal_membership_over_char_zero w h h' kernel_nonzero H) x hx

end bounded_height_framework.bounded_integral_presentation
