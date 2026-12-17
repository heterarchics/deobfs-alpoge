import Proofs.transcendence_height_bounds
import Proofs.polynomial_growth_valuation_injectivity
import Proofs.bounded_presentation_valuation

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.H.valuation_injectivity_ring_hom
open MvPolynomial matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2 almost_complex_lattice_automorphic.H.countability_and_automorphisms almost_complex_lattice_automorphic.H.galois_vanishing_ratios almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds hiding rho_structure
open matrix_quadratic_form_bounds.F (proportional_entries_from)
attribute [local irreducible] fast_growing_bounds_algebraic.A approximation_growth_bounds.E
open fast_growing_bounds_algebraic.bounded_growth_height_transcendence (transcendental_witness)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {ζ : ℂ} {c₀ : Fin (C.r 3)}
theorem valuation_injectivity_valuation_injectivity_ring_hom (hm : h_linear_dependence_transfer) (rational_theta_series : fast_growing_bounds_algebraic.bounded_growth_height_transcendence.growth_bound_analytic_matrix_symplectic) (hz : is_admissible_algebraic_number C ζ) (m : ℕ) (G : isomorphism_data_affine_map_intertwining (Option (Option (Fin (C.r 3))))) {Z : ℕ} (f_preserves_bound : approximation_growth_bounds.growth_param_conditions Z)
    (l1 : G.n ≤ Z) (choice_q_H_pi_bound : G.M ≤ Z) (m_divisible_by_three : m ≤ Z) (choice_cp_log_q_bound : C.r 3 ≤ Z) (int : ∀ i, fast_growing_bounds_algebraic.bounded_growth_height_transcendence.theta_function_properties_trace_identities_and_valuation_bounds G.x (G.M * G.ξ i) Z) (g1 : G.j (G.ξ (some none)) = ζ)
    (hG : ∀ s : _ → ℂ, s (some none) = ζ → (∀ f : MvPolynomial _ ℤ, aeval G.ξ f = 0 → aeval s f = 0) →
      ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ ∀ o, s (some o) = root_of_unity_or_theta C ζ c₀ x o) : ∀ Y (Λ : Σ l, AuxiliaryDataStructure C ζ m l Y), 2 ≤ Y →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ approximation_growth_bounds.E 1 (approximation_growth_bounds.E 2 Z) ∧ ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → ∀ (O : ValuationSubring ℂ) (φ : integral_closure_with_rationals G.x →+* ℂ),
      (∀ o, val φ (G.ξ (some o)) = root_of_unity_or_theta C ζ c₀ x o) → (∀ i, val φ (G.ξ i) ∈ O) → O.valuation (N : ℂ) = 1 →
      ∀ ω ω', (∀ a, O.valuation (Λ.2.U c₀ x (a, ω) - Λ.2.U c₀ x (a, ω')) < 1) → ω = ω' := by
  obtain ⟨p, hp, p0, h1⟩ := hG (fun i => G.j (G.ξ i)) g1 fun f e => by rw [← ring_hom_commutes_aeval_valuation_injectivity_ring_hom, e, map_zero]
  obtain ⟨q, hq, eq⟩ := fast_growing_bounds_algebraic.bounded_growth_height_transcendence.exists_annihilating_poly_finite_family f_preserves_bound ((Fintype.card_fin _).trans_le choice_cp_log_q_bound) fun c => int (some (some c))
  replace rational_theta_series := rational_theta_series G.n Z f_preserves_bound l1
  have bound_iterated : approximation_growth_bounds.E 1 Z ≤ approximation_growth_bounds.E 2 Z := approximation_growth_bounds.up le_rfl
  have k_leq_R_bound : G.n ^ G.n + (m + 2) ≤ approximation_growth_bounds.E 1 Z := fast_growing_bounds_algebraic.bounded_growth_height_transcendence.single_index f_preserves_bound
  have card_le_two_pow_T := approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 Z
  replace f_preserves_bound := f_preserves_bound.E 2
  generalize approximation_growth_bounds.E 2 Z = c2 at rational_theta_series bound_iterated f_preserves_bound ⊢
  generalize approximation_growth_bounds.E 1 Z = c1 at hq bound_iterated k_leq_R_bound card_le_two_pow_T
  have y := ((transcendental_witness.identity_is_polynomial_growth (X := c2)).add (transcendental_witness.const c1)).add (transcendental_witness.const G.M)
  have he := ((transcendental_witness.const (X := c2) G.M).add ((transcendental_witness.identity_is_polynomial_growth.mul transcendental_witness.identity_is_polynomial_growth).mul ((((transcendental_witness.const (X := c2) (m + 2)).add (y.scaling_factor_existence.scaling_factor_existence.add (transcendental_witness.const 1))).add
    ((((((transcendental_witness.const (X := c2) (G.n ^ G.n)).mul y).pow (Fintype.card (Fin (C.r 3))) (by rw [Fintype.card_fin]; omega)).mul y).pow 2).pow m)).pow
      c2))).ex f_preserves_bound
  clear bound_iterated k_leq_R_bound card_le_two_pow_T l1 choice_q_H_pi_bound m_divisible_by_three choice_cp_log_q_bound
  rintro Y ⟨l, Λ⟩ hY
  replace he := he Y hY
  obtain ⟨q', V, hq', hV⟩ := algebraically_closed_root_existence Λ hp p0 G.j fun c => h1 (some c)
  obtain ⟨R, r1, r2⟩ := two_polynomial_root_structure G.bas (Y := Y + c1 + G.M) (bound_monotonicity_diophantine_approximation_valuation_3 hq' (by omega)) (bound_monotonicity_diophantine_approximation_valuation_3 hq (by omega)) G.pos
    (up_integer_matrix_bound Nat.lt_two_pow_self.le (by omega)) (fun i => ⟨(lattice_reindexing_linear_maps.projection_2 i).mono (by omega) (one_le_pow_two _), mem_adjoin_range_T _ i⟩) eq
  generalize Y + c1 + G.M = Y' at *
  have M0 : (G.M : ℂ) ^ scaling_factor_existence Y' ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 G.pos.ne')
  have p_adic_val : ∀ a, V a ∈ integral_closure_with_rationals G.x := fun a => torsion_free_integral_domain (pow_pos G.pos (scaling_factor_existence Y')) (subset_transcendence_valuation_bounds (by simpa using (r2 _ (hV a).2).1))
  have ev : ∀ (φ : integral_closure_with_rationals G.x →+* ℂ) a b, val φ (G.M ^ scaling_factor_existence Y' * (V a - V b)) = G.M ^ scaling_factor_existence Y' * (val φ (V a) - val φ (V b)) := fun φ a b => by
    rw [val_map_mul φ (pow_mem (natCast_mem _ _) _) (sub_mem (p_adic_val a) (p_adic_val b)), val_map_pow φ (natCast_mem _ _), val_phi_nat_cast,
      val_map_sub φ (p_adic_val a) (p_adic_val b)]
  have sp := fun x a b => spec (x := x) (A := integral_closure_with_rationals G.x) hm hz Λ hp p0 a b G.j h1 fun a => (hV a).1
  have key : ∀ w : Fin Λ.k × Fin Λ.k, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ (m + 2 + (scaling_factor_existence (scaling_factor_existence Y') + 1) +
      (((G.n ^ G.n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2) ^ m) ^ c2 ∧ (w.1 ≠ w.2 → ∀ 𝔪 : Ideal (over_element_in_subring G.x), 𝔪.IsPrime →
        (∀ a h, ⟨G.M ^ scaling_factor_existence Y' * (V (a, w.1) - V (a, w.2)), h⟩ ∈ 𝔪) → (N : over_element_in_subring G.x) ∈ 𝔪) := fun w => by
    by_cases ne : w.1 = w.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun h => (h ne).elim⟩
    refine (rational_theta_series G.K G.x (Fin m) (fun a => G.M ^ scaling_factor_existence Y' * (V (a, w.1) - V (a, w.2))) _ G.bas (by omega) (by rw [Fintype.card_fin]; omega)
      (fun a => height_monotone_in_index ((r2 _ (hV _).2).2 _ (hV _).2).1 (by omega))
      ((adjoin_finite_rank_bound_integral_closure_denominator_clearing G.bas fun g a => ((r2 _ (hV _).2).2 _ (hV _).2).2 g).trans ((Fintype.card_fin m).symm ▸
        (Nat.pow_le_pow_left r1 m).trans (Nat.le_add_left _ _))) fun φ => ?_).imp fun N h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
    have nat_literal_bound : ∀ (φ : integral_closure_with_rationals G.x →+* ℂ) (f : MvPolynomial _ ℤ), aeval G.ξ f = 0 → aeval (fun i => val φ (G.ξ i)) f = 0 := fun φ f e => by
      rw [← val_phi_aeval φ G.val_in_ring_of_int, e, val_phi_zero]
    obtain ⟨s, hs⟩ := conjugate_root_automorphism_integral_closure_denominator_clearing hz.1 (b := val φ (G.ξ (some none))) (by
      have := nat_literal_bound φ (Polynomial.aeval (X (some none)) (minpoly ℤ ζ)) (G.j.injective (by
        rw [ring_hom_commutes_aeval_valuation_injectivity_ring_hom, ← Polynomial.aeval_algHom_apply, aeval_X, g1, minpoly.aeval, map_zero]))
      rwa [← Polynomial.aeval_algHom_apply, aeval_X] at this)
    obtain ⟨x, a, b, c⟩ := hG _ ((val_composition φ s.toRingHom _).trans hs) (nat_literal_bound _)
    obtain ⟨g, hg⟩ := sp x a b _ (fun _ => G.val_in_ring_of_int _) p_adic_val c
    by_contra! z
    refine ne (g.1.injective (U_injective_in_second_arg Λ a b fun i => (hg (i, w.1)).symm.trans (.trans ?_ (hg (i, w.2)))))
    rw [val_composition, val_composition, sub_eq_zero.1 ((mul_eq_zero.1 ((ev φ _ _).symm.trans (z i))).resolve_left M0)]
  choose N n0 n1 shift_two using key
  refine ⟨G.M * ∏ w, N w, mul_pos G.pos (Finset.prod_pos fun w _ => n0 w), up_integer_matrix_bound (product_of_powers_of_two_bound Nat.lt_two_pow_self.le (product_bound_by_power_valuation_injectivity_ring_hom n1))
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul Λ.card.1 Λ.card.1)) _) he),
    fun x a b O φ c d u ω ω' h => ?_⟩
  obtain ⟨g, hg⟩ := sp x a b φ (fun _ => G.val_in_ring_of_int _) p_adic_val c
  have q_map_matrix_ring_hom := divisor_valuation_is_unit (dvd_mul_right _ _) u
  have h_aeval_in_o : ∀ y : over_element_in_subring G.x, val φ y ∈ O := fun y => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 (ring_hom_preserves_integral_dependence φ (mem_adjoin_of_mem_transcendence_valuation_bounds _) (subset_transcendence_valuation_bounds y.2) y.2) O fun i => by
    obtain ⟨f, hf⟩ := G.to_mvpolynomial i
    refine ratfunc_membership q_map_matrix_ring_hom ?_
    rw [← val_phi_nat_cast φ, ← val_map_mul φ (natCast_mem _ _) (mem_adjoin_of_mem_transcendence_valuation_bounds _ i), ← hf]
    exact (val_phi_aeval φ G.val_in_ring_of_int f).symm ▸ aeval_in_subfield O d f
  let ψ : over_element_in_subring G.x →+* O := (φ.comp (Subring.inclusion fun _ => subset_transcendence_valuation_bounds)).codRestrict O fun y => for_all_F_S φ (subset_transcendence_valuation_bounds y.2) ▸ h_aeval_in_o y
  have hψ : ∀ y, y ∈ (IsLocalRing.maximalIdeal O).comap ψ ↔ O.valuation (val φ y) < 1 := fun y =>
    (O.valuation_lt_one_iff _).trans (by rw [for_all_F_S φ (subset_transcendence_valuation_bounds y.2)]; rfl)
  by_contra ne
  have := (hψ _).1 (shift_two (g.1⁻¹ ω, g.1⁻¹ ω') (g.1⁻¹.injective.ne ne) _ inferInstance fun i _ => (hψ _).2 (by
    show O.valuation (val φ (_ * _)) < 1
    rw [ev, map_mul, map_pow, q_map_matrix_ring_hom, one_pow, one_mul, hg, hg]
    simpa [AuxiliaryDataStructure.iterated_power_tower_bounded_height_finiteness] using h i))
  rw [SubringClass.coe_natCast, val_phi_nat_cast] at this
  exact this.ne (divisor_valuation_is_unit ((Finset.dvd_prod_of_mem N (Finset.mem_univ _)).mul_left _) u)
theorem general_property_under_hypotheses : fast_growing_bounds_algebraic.bounded_growth_height_transcendence.h_combined_implication := by
  intro idempotent_commutes_with_a _ val_power_bound rational_theta_series eqn hm D C ζ hz m R cast_vec_int_to_rat right_mul_end l Y Λ hY x a c₀ b
  classical
  have f_preserves_bound : approximation_growth_bounds.growth_param_conditions R := cast_vec_int_to_rat.1
  have commutator_x := cast_vec_int_to_rat.2.1
  have key : ∀ T : C.𝒯 3, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ approximation_growth_bounds.E 1 (approximation_growth_bounds.E 2 (approximation_growth_bounds.E ((0 + R + 9) * (R + 1)) R)) ∧
      ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 → (∀ c, proportional_entries_from (C.θ 3) c₀ x c ∈ O) →
        O.valuation (∏ c ∈ T.1, proportional_entries_from (C.θ 3) c₀ x c) = 1 → ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω' := by
    rintro ⟨T, t1⟩
    by_cases t0 : ∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ x c = 0
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun O _ _ t2 => by simp [t0] at t2⟩
    obtain ⟨G, φ, Z, integer_matrix_one, total_scale, -, g⟩ := val_power_bound _ (fun o : Option (Option _) => o.elim (∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ x c)⁻¹ (root_of_unity_or_theta C ζ c₀ x)) 0 R f_preserves_bound
      (by simp only [Fintype.card_option, Fintype.card_fin]; exact commutator_x)
    obtain ⟨p, p1, p2, hp⟩ := fast_growing_bounds_algebraic.bounded_growth_height_transcendence.existence_of_good_point_via_injective_embedding cast_vec_int_to_rat integer_matrix_one g (Option.some_injective _) a b fun _ => rfl
    have cd := T.card_le_univ.trans_eq (Fintype.card_fin _)
    have r := g.rel _ ((((integer_matrix_properties.X none).mul (matrix_quadratic_form_bounds.number_theoretic_transfer.I.product_card_bound_analytic_combinatorics T fun c => some (some c))).sub_2 (integer_matrix_properties.one_2.mono (Nat.zero_le _) le_rfl)).mono
      (by omega) (le_trans (by norm_num) (le_self_pow₀ one_le_two (by omega)))) (by simpa [sub_eq_zero] using inv_mul_cancel₀ t0)
    obtain ⟨N, n0, n1, shift_two⟩ := valuation_injectivity_valuation_injectivity_ring_hom (c₀ := c₀) hm rational_theta_series hz m G (f_preserves_bound.mono integer_matrix_one) g.le.1 g.le.2 (by omega) (by omega) g.int (hp none)
      (fun s s1 s2 => by
        obtain ⟨𝓔, e⟩ := eqn D C ζ hz c₀
        have u : s none * ∏ c ∈ T, s (some (some c)) = 1 := by simpa [sub_eq_zero] using s2 _ r
        have u' : G.j (G.ξ none) * ∏ c ∈ T, proportional_entries_from (C.θ 3) c₀ p c = 1 := by simpa [sub_eq_zero, hp] using congrArg G.j r
        obtain ⟨x, a, b, d⟩ := (e (fun c => s (some (some c))) ⟨_, t1, right_ne_zero_of_mul_eq_one u⟩).1 fun f hf => by
          have := s2 (rename some f) (G.j.injective (by
            rw [ring_hom_commutes_aeval_valuation_injectivity_ring_hom, aeval_rename, map_zero, show (fun i => G.j (G.ξ i)) ∘ some = root_of_unity_or_theta C ζ c₀ p from _root_.funext hp]
            exact (e _ ⟨_, t1, right_ne_zero_of_mul_eq_one u'⟩).2 ⟨p, p1, p2, rfl⟩ f hf))
          rw [← this, aeval_rename]
          congr 2; funext o; cases o <;> simp [s1]
        exact ⟨x, a, b, fun o => by cases o <;> simp [s1, d]⟩) Y ⟨l, Λ⟩ hY
    refine ⟨N, n0, up_integer_matrix_bound n1 (Nat.pow_le_pow_right (by omega) (approximation_growth_bounds.E_monotone 1 (approximation_growth_bounds.E_monotone 2 total_scale))), fun O u d t2 =>
      shift_two x a b O φ (fun o => g.ev _) (fun i => g.ev i ▸ ?_) u⟩
    rcases i with _ | _ | c
    · exact (O.valuation_le_one_iff _).1 (by rw [Option.elim, map_inv₀, t2, inv_one])
    · exact (den_one_iff_int_mul (Int.castRingHom ℂ)).1 hz.1 O (intCast_mem O)
    · exact d c
  choose N n0 n1 shift_two using key
  refine ⟨∏ T, N T, Finset.prod_pos fun T _ => n0 T, up_integer_matrix_bound (product_bound_by_power_valuation_injectivity_ring_hom n1) ?_, fun O u d ⟨T, t1, t2⟩ =>
    shift_two ⟨T, t1⟩ O (divisor_valuation_is_unit (Finset.dvd_prod_of_mem N (Finset.mem_univ _)) u) d t2⟩
  have c1 : Fintype.card (C.𝒯 3) ≤ Y ^ C.r 3 := (Fintype.card_subtype_le _).trans
    (by rw [Fintype.card_finset, Fintype.card_fin]; exact Nat.pow_le_pow_left hY _)
  refine (Nat.mul_le_mul_right _ c1).trans ((pow_add ..).ge.trans (Nat.pow_le_pow_right (by omega) ?_))
  rw [approximation_growth_bounds.E_add_cancel, approximation_growth_bounds.E_add_cancel]
  have := approximation_growth_bounds.E_geq_R_monotone_lower_bound (1 + 2 + (0 + R + 9) * (R + 1)) R
  exact (fast_growing_bounds_algebraic.bounded_growth_height_transcendence.single_index (f_preserves_bound.E (1 + 2 + (0 + R + 9) * (R + 1)))).trans ((approximation_growth_bounds.E_add_cancel ..).le.trans (idempotent_commutes_with_a _ R f_preserves_bound (fast_growing_bounds_algebraic.bounded_growth_height_transcendence.single_index f_preserves_bound)))
end almost_complex_lattice_automorphic.H.valuation_injectivity_ring_hom
