import Mathlib
import Proofs.bounded_growth_transcendence
import Proofs.effective_nullstellensatz

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.bounded_growth_height_transcendence.main_hypotheses_bundle_automorphic_transfer_framework_2
open Polynomial matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds almost_complex_lattice_automorphic.H.effective_nullstellensatz_bound

def recursive_sequence_seven_n_plus_two : ℕ → ℕ
  | 0 => 1
  | n + 1 => 7 * recursive_sequence_seven_n_plus_two n + 2

theorem effective_nullstellensatz_bound_by_induction : ∀ n, effective_nullstellensatz_bound_2 n (recursive_sequence_seven_n_plus_two n)
  | 0 => almost_complex_lattice_automorphic.H.effective_nullstellensatz_bound.lift_to_extended_index
  | n + 1 => almost_complex_lattice_automorphic.H.effective_nullstellensatz_bound.approximate_function (effective_nullstellensatz_bound_by_induction n)

theorem recursive_sequence_upper_bound (n : ℕ) : recursive_sequence_seven_n_plus_two n + 1 ≤ 2 * 7 ^ n := by
  induction n with
  | zero => simp [recursive_sequence_seven_n_plus_two]
  | succ n ih => rw [recursive_sequence_seven_n_plus_two, pow_succ]; omega

theorem recursive_sequence_times_five_leq_iterated_diagonal {n R : ℕ} (hR : 65536 ≤ R) (hn : n ≤ R) : 5 * recursive_sequence_seven_n_plus_two n ≤ approximation_growth_bounds.E 2 R := by
  have a1 := recursive_sequence_upper_bound n
  have a2 : 7 ^ n ≤ 16 ^ n := Nat.pow_le_pow_left (by norm_num) n
  have a3 : 5 * recursive_sequence_seven_n_plus_two n ≤ 2 ^ (4 * (n + 1)) := by
    rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num, pow_succ]
    omega
  have a_le_t_minus_invR_times_J_with_Q : 4 * (n + 1) ≤ 2 ^ R := by
    have := approximation_growth_bounds.sq_le_pow_three (x := R) hR
    nlinarith
  have ackermann_bound_by_A : 2 ^ 2 ^ R ≤ approximation_growth_bounds.E 2 R := by
    refine le_trans ?_ (approximation_growth_bounds.E_mono_left (show 1 ≤ 2 by norm_num) R)
    change 2 ^ 2 ^ R ≤ approximation_growth_bounds.E (0 + 1) R
    rw [approximation_growth_bounds.E_succ_eq, approximation_growth_bounds.E_zero_equals_identity]
    refine le_trans ?_ (approximation_growth_bounds.iterated_op_monotone (show 2 ≤ R by omega) R)
    exact le_of_eq rfl
  exact a3.trans ((Nat.pow_le_pow_right two_pos a_le_t_minus_invR_times_J_with_Q).trans ackermann_bound_by_A)

theorem transcendence_basis_ideal_bound_root_norm_valuation_ideal_bound {n c : ℕ} (h : effective_nullstellensatz_bound_2 n c) : ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
    (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.lattice_reindexing_linear_maps T (x i) Y (2 ^ Y)) →
    Module.finrank (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.kernel_sub T) (IntermediateField.adjoin (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.kernel_sub T) (Set.range x)) ≤ Y → (∀ φ : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.integral_closure_with_rationals T →+* ℂ, ∃ i, matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val φ (x i) ≠ 0) →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ (5 * c) ∧ ∀ 𝔪 : Ideal (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.over_element_in_subring T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.over_element_in_subring T) ∈ 𝔪 :=
  fun L _ _ _ T κ _ x Y hT hY hκ h1 h2 h3 => by
  classical
  haveI : Algebra.IsAlgebraic (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.kernel_sub T) L := hT.isAlgebraic_field
  let E := IntermediateField.adjoin (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.kernel_sub T) (Set.range x)
  haveI : FiniteDimensional (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.kernel_sub T) E := IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have x_i_in_e : ∀ i, x i ∈ E := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let w := fun i => (Fintype.equivFin κ i : ℕ)
  have w_of_EE_identity : ∀ i, w i ≤ Y := fun i => (Fintype.equivFin κ i).2.le.trans hκ
  let y := fun a : Fin (Y * Y + 1) => ∑ i, (((a : ℕ) ^ w i : ℕ) : L) * x i
  have one_le_y_x : ∀ a, matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.lattice_reindexing_linear_maps T (y a) Y ((2 ^ Y) ^ (2 * Y + 2)) := fun a => (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.lattice_reindexing_linear_maps.height_sum_le_bounded_arithmetic_instances_3 _ fun i _ => ((matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.lattice_reindexing_linear_maps.natCast _).mul (h1 i)).mono (zero_add _).le
    (mul_le_mul_of_nonneg_right (by simpa using (power_bounds hY a (w_of_EE_identity i) hκ).1) (by positivity))).mono le_rfl (power_bounds hY a le_rfl hκ).2
  have y2 : ∀ a, degree_2 T (y a) ≤ Y := fun a => by
    haveI : Module.Free (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.kernel_sub T) E := Module.Free.of_divisionRing _ _
    have : y a ∈ E := sum_mem fun i _ => mul_mem (natCast_mem _ _) (x_i_in_e i)
    exact ((congrArg natDegree (IntermediateField.minpoly_eq (⟨y a, this⟩ : E))).ge.trans (minpoly.natDegree_le _)).trans h2
  have h_zero_set_cover : ∀ (F : Type) [Field F] (A : Subring L) (φ : A →+* F) (v : κ → L), (∀ i, v i ∈ A) → ∀ a : ℕ,
      matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val φ (∑ i, ((a ^ w i : ℕ) : L) * v i) = ∑ i, (a : F) ^ w i * matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val φ (v i) := fun F _ A φ v boolean_component_weight a => by
    rw [val_phi_finset_sum φ _ fun i _ => mul_mem (natCast_mem _ _) (boolean_component_weight i)]
    exact Finset.sum_congr rfl fun i _ => by rw [val_map_mul φ (natCast_mem _ _) (boolean_component_weight i), val_phi_nat_cast, Nat.cast_pow]
  choose p p1 p2 two_pow_le_ack_three pow_four_le_two_pow using fun a => holds_free_lattice_evaluation.p_gt_three _ L T hT (y a) (one_le_y_x a).1
  have c1 : Y * Y + 1 ≤ Y ^ 5 ∧ (Y * (2 * Y + 2) + 1) * Y ≤ Y ^ 5 := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hY
    ring_nf
    omega
  have c2 : ∀ a, integer_matrix_properties ((p a).coeff 0) (Y ^ 5) (2 ^ Y ^ 5) := fun a => (pow_four_le_two_pow a _ _ (one_le_pow₀ (one_le_pow₀ one_le_two)) (one_le_y_x a) 0).mono
    ((Nat.mul_le_mul_right Y (y2 a)).trans (Nat.le_of_succ_le c1.1)) (by
      rw [← pow_mul, ← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul_left _ (y2 a)).trans c1.2))
  have abs_le_one_cases : ∀ t : Fin n → ℂ, ∃ a, MvPolynomial.aeval t ((p a).coeff 0) ≠ 0 := fun t => by
    obtain ⟨φ, hφ⟩ := (algebraic_extension_properties.h_nonzero _ L T hT ℂ).1 t
    obtain ⟨a, ha⟩ := scaled_product_sum (Fin.val_injective.comp (Fintype.equivFin κ).injective) w_of_EE_identity
      (Finset.univ.image fun (ι : E →ₐ[matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.kernel_sub T] L) i => matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val φ (ι ⟨x i, x_i_in_e i⟩))
      (Finset.card_image_le.trans ((AlgHom.card (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.kernel_sub T) E L).trans_le h2))
    refine ⟨a, fun e => ?_⟩
    obtain ⟨r, -, r1, r2⟩ := (algebraic_extension_properties.h_nonzero _ L T hT ℂ).2 φ ((p a).map (eval_ring_hom_transcendence_valuation_bounds_3 T)) 0 ((p1 a).map _)
      (fun k => by rw [coeff_map]; exact aeval_in_subfield _ (mem_adjoin_of_mem_transcendence_valuation_bounds T) _) (by
        rw [Finset.sum_range_succ', coeff_map, show matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val φ (eval_ring_hom_transcendence_valuation_bounds_3 T _) = _ from val_phi_aeval φ (mem_adjoin_of_mem_transcendence_valuation_bounds T) _, funext hφ, e]
        simp)
    obtain ⟨s, -, s1, s2⟩ := conjugates_as_galois_orbit (K := matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.kernel_sub T) (y a)
    rw [two_pow_le_ack_three, s1] at r1
    obtain ⟨g, rfl⟩ := s2 r (roots_multiset_prod_X_sub_C s ▸ (mem_roots (monic_multiset_prod_of_monic _ _
      fun _ _ => monic_X_sub_C _).ne_zero).2 r1)
    have g1 := fun b (hb : b ∈ matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.integral_closure_with_rationals T) => ringHom_maps_adjoin_set (g : L →+* L) (alg_equiv_fixes_T g) hb
    obtain ⟨i, hi⟩ := h3 (φ.comp ((g : L →+* L).restrict _ _ g1))
    refine hi (((for_all_F_S _ (h1 i).val_in_ring_of_int).trans (for_all_F_S φ (g1 _ (h1 i).val_in_ring_of_int)).symm).trans
      (congrFun (ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ (g.toAlgHom.comp E.val))) ?_) i))
    simp only [y, map_sum, map_mul, map_natCast] at r2
    exact (h_zero_set_cover ℂ _ φ _ (fun i => g1 _ (h1 i).val_in_ring_of_int) a).symm.trans r2
  obtain ⟨N, n1, shift_two, degree_triple⟩ := h _ _ (Y ^ 5) (hY.trans (Nat.le_self_pow (by norm_num) Y)) ((Fintype.card_fin _).trans_le c1.1) c2 abs_le_one_cases
  refine ⟨N, n1, pow_mul Y 5 c ▸ shift_two, fun 𝔪 h_ne_top_2 hx => ?_⟩
  let ψ := (algebraMap _ (FractionRing (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.over_element_in_subring T ⧸ 𝔪))).comp (Ideal.Quotient.mk 𝔪)
  have combined_map_normalized_theta_component : ∀ b, ψ b = 0 ↔ b ∈ 𝔪 := fun b => (map_eq_zero_iff _ (IsFractionRing.injective (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.over_element_in_subring T ⧸ 𝔪) _)).trans
    Ideal.Quotient.eq_zero_iff_mem
  refine (combined_map_normalized_theta_component _).1 ((map_natCast ψ N).trans (degree_triple _ (fun i => matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val ψ (T i)) fun a => ?_))
  have e1 : (p a).eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) (y a) = 0 := by rw [← eval_map, two_pow_le_ack_three, eval_map_algebraMap, minpoly.aeval]
  have e2 : ∀ k, eval_ring_hom_transcendence_valuation_bounds_3 T ((p a).coeff k) ∈ matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.over_element_in_subring T := fun k => aeval_in_subfield _ (T_i_in T) _
  have g_inverse_lipschitz : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val ψ (y a) = 0 := (h_zero_set_cover _ _ ψ x (fun i => (h1 i).1) a).trans (Finset.sum_eq_zero fun i _ => by
    rw [for_all_F_S ψ (h1 i).1, (combined_map_normalized_theta_component _).2 (hx i _), mul_zero])
  have eventually_property_c_at_top := congrArg (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.val ψ) e1
  rw [eval₂_eq_sum_range, val_phi_finset_sum ψ _ fun k _ => mul_mem (e2 k) (pow_mem (one_le_y_x a).1 k), Finset.sum_range_succ'] at eventually_property_c_at_top
  simp only [val_map_mul ψ (e2 _) (pow_mem (one_le_y_x a).1 _), val_map_pow ψ (one_le_y_x a).1, g_inverse_lipschitz] at eventually_property_c_at_top
  rw [← val_phi_aeval ψ (T_i_in T)]
  simpa using eventually_property_c_at_top

theorem transcendence_basis_ideal_bound_proved : growth_bound_analytic_matrix_symplectic := fun n R hR hn L _ _ _ T κ _ x Y hT hY hκ h1 h2 h3 => by
  obtain ⟨N, n1, shift_two, degree_triple⟩ := transcendence_basis_ideal_bound_root_norm_valuation_ideal_bound (effective_nullstellensatz_bound_by_induction n) L T κ x Y hT hY hκ h1 h2 h3
  exact ⟨N, n1, shift_two.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) (recursive_sequence_times_five_leq_iterated_diagonal hR hn))), degree_triple⟩

end fast_growing_bounds_algebraic.bounded_growth_height_transcendence.main_hypotheses_bundle_automorphic_transfer_framework_2
