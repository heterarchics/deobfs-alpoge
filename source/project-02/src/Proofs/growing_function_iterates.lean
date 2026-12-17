import Proofs.radical_mahler_measure
import Proofs.pairwise_root_product_bound
import Proofs.shifted_polynomial_homogenization
import Proofs.galois_roots_discriminant_height
import Proofs.vandermonde_divisibility
import Proofs.root_separation_bound
import Proofs.nonarchimedean_absval_divisibility
import Proofs.main_result_2
import Proofs.polynomial_root_approximation
import Proofs.roots_degree_combined
import Proofs.discriminant_height_conj
import Proofs.homogenization_discriminant
import Proofs.nonarchimedean_valuation_bounds_3
import Proofs.split_poly_discriminant
import Proofs.finite_place_valuation_lemma
import Proofs.place_multiplicity_product_formula
import Proofs.different_ideal_norm_bound
import Proofs.valuation_integral_element_2
import Proofs.unramified_valuation_criterion
import Proofs.dixon_vojta_bound
import Proofs.bivariate_poly_bounds
import Proofs.discriminant_ramified_bound
import Proofs.root_separation_lift

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open NumberField Height Module Polynomial bounded_height_framework.V.algebraic_independence_bounding
open adelic_structure

namespace growing_function_iterate_bounds_2

theorem lt_z_self {G : ℕ → ℕ} (hG : V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_add_of_pos_right two_pos)
    (Nat.le_self_pow (by omega) _)) (hG.2 b)

theorem iterate_monotone_in_argument {G : ℕ → ℕ} (hG : V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : Monotone fun n => G^[n] b := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [Function.iterate_succ_apply']
  exact (lt_z_self hG _).le

theorem g_dominates_double {g d : ℕ} (hd : d ≤ g) : 2 * g * d ^ d ≤ (g + 2) ^ (g + 2) := by
  have h1 : d ^ d ≤ (g + 2) ^ g :=
    le_trans (Nat.pow_le_pow_left (by omega) d) (Nat.pow_le_pow_right (by omega) hd)
  have h2 : 2 * g ≤ (g + 2) ^ 2 := by nlinarith
  calc 2 * g * d ^ d ≤ (g + 2) ^ 2 * (g + 2) ^ g := Nat.mul_le_mul h2 h1
    _ = (g + 2) ^ (g + 2) := by ring

theorem sum_log_terms_bounded {G G' : ℕ → ℕ} (hL : V.algebraic_independence_bounding.Lift G G') {g d : ℕ} (hd : d ≤ g) {ε : ℝ}
    (epsilon_minus_one_mem : ε ≤ 1) :
    (1 + ε) * g * Real.log ((d : ℝ) ^ d) + |((G (G g) : ℕ) : ℝ)| ≤ G' g := by
  have hG := hL.1
  have nonvanishing_log_representation : Real.log ((d : ℝ) ^ d) ≤ (d : ℝ) ^ d := Real.log_le_self (by positivity)
  have hn : 2 * g * d ^ d ≤ G (G g) :=
    le_trans (g_dominates_double hd) (le_trans (hG.2 g) (lt_z_self hG _).le)
  have hn' : ((2 * g * d ^ d : ℕ) : ℝ) ≤ (G (G g) : ℝ) := by exact_mod_cast hn
  push_cast at hn'
  have h2 : 2 * G (G g) ≤ G (G (G g)) := by
    have := hG.2 (G (G g))
    have h3 : 2 * G (G g) ≤ (G (G g) + 2) ^ (G (G g) + 2) := by
      calc 2 * G (G g) ≤ (G (G g) + 2) ^ 2 := by nlinarith
        _ ≤ (G (G g) + 2) ^ (G (G g) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h_iterate_bound_42 : G^[3] g ≤ G^[99] g := iterate_monotone_in_argument hG g (by norm_num)
  have h4 : G (G (G g)) ≤ G' g := le_trans h_iterate_bound_42 (hL.2 g)
  have h_a4_ne_zero : ((2 * G (G g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by exact_mod_cast le_trans h2 h4
  push_cast at h_a4_ne_zero
  rw [abs_of_nonneg (by positivity)]
  have e1 : (1 + ε) * g * Real.log ((d : ℝ) ^ d) ≤ 2 * g * (d : ℝ) ^ d := by
    have h_last_bound : 0 ≤ Real.log ((d : ℝ) ^ d) := by
      rcases Nat.eq_zero_or_pos d with rfl | moller_character_formula
      · simp
      · exact Real.log_nonneg (one_le_pow₀ (by exact_mod_cast moller_character_formula))
    have hg0 : (0 : ℝ) ≤ g := by positivity
    calc (1 + ε) * g * Real.log ((d : ℝ) ^ d) ≤ 2 * g * Real.log ((d : ℝ) ^ d) := by
          apply mul_le_mul_of_nonneg_right _ h_last_bound
          nlinarith
      _ ≤ 2 * g * (d : ℝ) ^ d := mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
  linarith

theorem discriminant_log_nonneg_growing_function_iterate_bounds_3 {F : Type} [Field F] [NumberField F] (S : Set (FinitePlace F)) :
    0 ≤ sum_log_abs_norm_places S + Real.log |(NumberField.discr F : ℝ)| := by
  have h1 : 0 ≤ sum_log_abs_norm_places S :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have h2 : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  linarith [Real.log_nonneg h2]

end growing_function_iterate_bounds_2

theorem growing_function_iterate_bounds_2 : lift_implication_main := by
  intro G G' hL hP g d hd
  have hG := hL.1
  have local_hypothesis_2 := main_result_140
  have frame_condition := different_ideal_norm_divisibility (gaussian_theta_transformations.different_bound_from_trace_ramification gaussian_theta_transformations.trace_congruence_mod_prime_power_holds
    gaussian_theta_transformations.main_result_opaque_proposition gaussian_theta_transformations.ramification_comap_bound_gaussian_theta_transformations_4 gaussian_theta_transformations.ramification_factorization_existence_gaussian_theta_transformations_3) local_hypothesis_2
  have cone_satisfaction := discriminant_root_separation_bound_chain resultant_vandermonde_product local_hypothesis_2
  have h_unramified_in := finite_place_valuation_ideal
  have group_morphism_eq_of_hom_eq := place_multiplicity_product_formula
  have hgg : g ≤ G g := (growing_function_iterate_bounds_2.lt_z_self hG g).le
  have total_coeff_degree : g * d ^ d ≤ G g := by
    have := growing_function_iterate_bounds_2.g_dominates_double hd
    have := hG.2 g
    nlinarith [Nat.zero_le (g * d ^ d)]
  set ε' : ℝ := 1 / ((G g : ℕ) + 1 : ℝ) with hε'
  have hε'0 : 0 < ε' := by positivity
  have h_eps_identity : ε' ≤ 1 := by
    rw [hε', div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ _)]
  have h_eps_sq_eq_one : ε' ≤ 1 / ((g : ℝ) + 1) := by
    rw [hε']
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hgg 1
  have hB' : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g * d ^ d →
      ∀ y : Fin d → L, Function.Injective y →
        pairwise_difference_log_height y ≤ (1 + ε') * (sum_log_abs_norm_places (minimal_difference_places y) + Real.log |(NumberField.discr L : ℝ)|) +
          ((G (G g) : ℕ) : ℝ) := by
    intro L _ _ hL y hy
    exact hP (G g) d (le_trans hd hgg) L (le_trans hL total_coeff_degree) y hy
  intro F E _ _ _ _ _ hF f α hinj hf
  classical
  have H_product_rule : (∏ i, (X - C (α i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hne' : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hf
    exact H_product_rule.ne_zero hf.symm
  have bounded_integral_power_and_root : f.rootSet E = Set.range α := by
    ext x
    rw [mem_rootSet_of_ne hne', aeval_def, eval₂_eq_eval_map, hf, eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  set K : IntermediateField F E := IntermediateField.adjoin F (f.rootSet E) with hK
  have hmem : ∀ i, α i ∈ K := fun i => IntermediateField.subset_adjoin F _ (bounded_integral_power_and_root ▸ ⟨i, rfl⟩)
  let β : Fin d → K := fun i => ⟨α i, hmem i⟩
  have h_injective_22 : Function.Injective β := fun i j h => hinj (congrArg Subtype.val h)
  have : NumberField K := NumberField.of_intermediateField K
  have : IsSplittingField F K f := IntermediateField.adjoin_rootSet_isSplittingField
    (by rw [hf]; exact Splits.prod fun i _ => Splits.X_sub_C _)
  have h_nonzero_c_implies : f.map (algebraMap F K) = ∏ i, (X - C (β i)) := by
    apply map_injective (algebraMap K E) (algebraMap K E).injective
    rw [map_map, ← IsScalarTower.algebraMap_eq, hf, Polynomial.map_prod]
    simp [β]
  have : IsGalois F K := IsGalois.of_separable_splitting_field (p := f)
    ((separable_map (algebraMap F K)).1 (by rw [h_nonzero_c_implies]; exact separable_prod_X_sub_C_iff.2 h_injective_22))
  have htop : IntermediateField.adjoin F (Set.range β) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    change IntermediateField.adjoin F (Set.range α) = K
    rw [← bounded_integral_power_and_root]
  have log_bound_2 := adelic_structure.main_theorem_23.root_sum_height_bound local_hypothesis_2 frame_condition cone_satisfaction h_unramified_in hε'0 hB' hF f β h_injective_22
    h_nonzero_c_implies htop
  have hh : pairwise_difference_log_height α = finrank K E * pairwise_difference_log_height β := by
    unfold pairwise_difference_log_height
    rw [← group_morphism_eq_of_hom_eq K E (Fin d × Fin d)]
    congr 1
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have hm : (0 : ℝ) < finrank K E := by exact_mod_cast Module.finrank_pos
  rw [hh, ← Module.finrank_mul_finrank F K E, Nat.cast_mul, mul_comm (finrank F K : ℝ),
    mul_div_mul_left _ _ hm.ne']
  have hc := growing_function_iterate_bounds_2.sum_log_terms_bounded hL hd h_eps_identity
  have hs := growing_function_iterate_bounds_2.discriminant_log_nonneg_growing_function_iterate_bounds_3 (F := F) {w : FinitePlace F | ¬ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w}
  have hx := mul_le_mul_of_nonneg_right h_eps_sq_eq_one hs
  nlinarith

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
