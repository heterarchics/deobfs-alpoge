import Proofs.good_valuation_transfer
import Proofs.lifted_relations_transfer
import Proofs.universal_hom_poly_system
import Proofs.valuation_diophantine_transfer
set_option autoImplicit false

namespace ideal_saturation_main_theorems.B
open MvPolynomial NumberField derivation_frame_existence derivation_frame_existence.completion_lipschitz_norm_bounds

theorem quaternionic_adjoin_extension.up {N n c c' : ℕ} {H H' : ℝ} {K J : Type} [Field K] [NumberField K] {G : J → exponential_map_posdef N K} (l : c ≤ c') (l' : H ≤ H') :
    existence_with_bounded_degree_polynomial n c H G → existence_with_bounded_degree_polynomial n c' H' G := fun ⟨L, R, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, choice_K_times_bound_choice_cardinality_bounds_2, choice_n0_cubic_bound, x, t, χ, a, b, d, e, f, g, h⟩ =>
  ⟨L, R, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, choice_K_times_bound_choice_cardinality_bounds_2, choice_n0_cubic_bound, x, t, χ, a.trans l, b, d, e, f, g.trans l, fun α => complex_direction_in_slice.equiv_fin_to_finsupp l' (h α)⟩

theorem quaternionic_adjoin_extension.commute_with_ring_hom {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → exponential_map_posdef N A) (P) : eval_coeff_hom_ambient_hypotheses_valuation_transfer (span_2 f G) P = f (eval_coeff_hom_ambient_hypotheses_valuation_transfer G P) :=
  DFunLike.congr_fun (ringHom_ext' (RingHom.ext_int _ _) fun u => by simp [eval_coeff_hom_ambient_hypotheses_valuation_transfer, span_2, coeff_map] : eval_coeff_hom_ambient_hypotheses_valuation_transfer (span_2 f G) = f.comp (eval_coeff_hom_ambient_hypotheses_valuation_transfer G)) P

theorem main_implication_10 : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → axiom_structure_exists → transcendence_degree_valuation_existence_ambient_hypotheses_valuation_transfer → height_bound_via_auxiliary_polynomial → good_point_uniqueness_and_base_change → specialization_property_ambient_hypotheses_valuation_transfer_3 → height_bound_property_ambient_hypotheses_valuation_transfer → height_bound_over_number_fields_ambient_hypotheses_valuation_transfer := by
  intro o e_anticommutation fb coefficient_true_branch gl_integral_lift gt sp N n d q r
  obtain ⟨ι, _, G, hom, cf, posdef_matrix_surjectivity⟩ := state_sequence_bound.valid_parameters (Fin N) (Fin q) d
  obtain ⟨e⟩ := e_anticommutation N (N - (n + 1)) d (Fin q)
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have gt_implies_trivial_gt : ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : ι → F), exists_lift_with_bounded_coeff (N - (n + 1)) O (ef G y) ↔
      (∀ j α, aeval y ((G j).coeff α) ∈ O) ∧ ∃ l, O.valuation (aeval y (eval_coeff_hom_ambient_hypotheses_valuation_transfer G (e.φ l))) = 1 := fun F _ _ O y => by
    rw [e.good F O (ef G y) fun j => (hom j).map _]
    exact and_congr (forall₂_congr fun j α => by rw [ef, span_2, coeff_map]; rfl) (exists_congr fun l => by rw [ef, quaternionic_adjoin_extension.commute_with_ring_hom]; rfl)
  obtain ⟨c, hc⟩ := o.finite_prime_ideal_witness ι (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → existence_good_point_of_degree_n n d (ef G y) →
    (E.exists_nonvanishing_homogeneous M fun O => exists_lift_with_bounded_coeff (N - (n + 1)) O (ef G y)) → existence_with_bounded_degree_polynomial n c (c * ((M : ℝ) * |(discr F : ℝ)|) ^ c) (ef G y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact quaternionic_adjoin_extension.up le (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le) (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg)
        (h hr M M0 p go)) (by
    intro K _ _ y top
    by_cases one_point_to_k : existence_good_point_of_degree_n n d (ef G y)
    swap
    · obtain ⟨u, u0, h⟩ := gt N n d K (Fin q) ι y G top hom
      exact ⟨u, 0, u0, fun F _ _ y' k ne _ _ _ p => absurd (h F y' k ne p) one_point_to_k⟩
    obtain ⟨fa, R, _, _, x, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := one_point_to_k
    obtain ⟨pt, -, -, up⟩ := gl_integral_lift N d K R (Fin q) _ x fa.1 g1
    obtain ⟨⟨R', _, _, j, det_valuation⟩, up⟩ := up (AlgebraicClosure K) (algebraMap K _)
    obtain ⟨p, m, τ, π, ind, pi_ne_zero_3, rel_iff_char_equiv, fr⟩ := fb N n d K R R' (Fin q) ι y _ x j top fa pt g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result det_valuation
    obtain ⟨u₀, w, u0, hw⟩ := iterate_growth_properties.den top τ
    replace hw : ∀ a, aeval y (w a) = aeval y u₀ * τ a := fun a => (hw a).symm.trans (mul_comm _ _)
    obtain ⟨u', a', primrec_snd_unpair, h1⟩ := coefficient_true_branch K ι e.t p m y (fun l => eval_coeff_hom_ambient_hypotheses_valuation_transfer G (e.φ l)) τ π top ind pi_ne_zero_3 (fun O v => by
      have t : ((∀ i, y i ∈ O) ∧ exists_lift_with_bounded_coeff (N - (n + 1)) O (ef G y)) ↔
          (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (eval_coeff_hom_ambient_hypotheses_valuation_transfer G (e.φ l))) = 1 :=
        and_congr_right fun h => (gt_implies_trivial_gt K O y).trans (and_iff_right fun _ _ => mem_2 v h _)
      have := fr O v
      rwa [t] at this) u₀ w r hw
    obtain ⟨u, u1, h2⟩ := sp N n d K (Fin q) ι y G top hom p τ u₀ w R' _ hw (up R' j eta2_over_eta3_cubed det_valuation).1 (det_valuation.2.2.trans g2) rel_iff_char_equiv
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨c, h_ceil_bound_5, h3⟩ := le_of_le_default a' one_pos b'
    refine ⟨u * u' * u₀, c, by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero u1 primrec_snd_unpair) u0, fun F _ _ y' h ne hr M M0 p' go => ?_⟩
    rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at ne
    obtain ⟨H, H1, l1, sum_type_cardinality_bound⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    refine quaternionic_adjoin_extension.up h_ceil_bound_5 sum_type_cardinality_bound (h2 F y' H hr H1 h (by rw [map_mul]; exact mul_ne_zero ne.1.1 ne.2) (fun a => complex_direction_in_slice.equiv_fin_to_finsupp (l1 _ (h1 F y' M hr M0 h
      (by rw [map_mul]; exact mul_ne_zero ne.1.2 ne.2) (fun O v => ((gt_implies_trivial_gt F O y').1 (go O v)).imp_left fun k i => ?_) a))
      (o.height_bound_14 F _).1) p')
    obtain ⟨j, α, t⟩ := cf i
    have := k j α
    rwa [t, aeval_X] at this)
  refine ⟨c, fun K _ _ hr M G' M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ := posdef_matrix_surjectivity K G' p.1.1
  exact hc K y hr M M0 p go

end ideal_saturation_main_theorems.B
