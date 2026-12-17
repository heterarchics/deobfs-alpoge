module

public import Proofs.truncated_binomial_matrix
public import Proofs.prime_factor_eisenstein
import Proofs.pairing_filtration_bounds
import Proofs.shift_measure_integrability
import Proofs.block_diagonal_submodule

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace entropy_decomposition_determinant
namespace eisenstein_lattice_construction
open adelic_structure matroid_structure_entropy_decomposition_determinant_2.Sub Matrix ring_like_structure_on_relation

theorem distance_bound_relative {T : ring_like_structure_on_relation} {S n : T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (hS : T.is_admissible_sub S) (hn : n ∈ T.L Unit) :
    T.limit_under_at_top_def S n - T.tonorm_structure_entropy_decomposition_determinant.atom_2 n ≤ (T.rel T.o (n ⊔ S)).toReal := by
  have ho : T.o ∈ T.L Unit := drop_distance_truncation.origin_in_lattice_drop_distance_truncation
  have lim := (evaluation_tendsto_limit_shift_lift_convexity hS hn).sub (evaluation_tendsto_limit_shift_lift_convexity hS ho)
  rw [limit_of_origin_is_zero hS, sub_zero] at lim
  refine le_of_tendsto (lim.sub_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  obtain ⟨scaled_bound_lower, hnφ⟩ := eval_sup_inf_decomposition hS hn φ
  obtain ⟨h_degree_bound_14, sup_inf_decomp⟩ := eval_sup_inf_decomposition hS ho φ
  have le : S ≤ T.power_2 (-φ) S := (shift_zero_eq_id_shift_lift_convexity hS.1).ge.trans (shift_antitone_in_t (neg_nonpos.2 hφ) hS.1)
  have h₁ := T.rel_join_le T.o (n ⊔ S) (T.power_2 (-φ) S)
  rw [sup_assoc, sup_eq_right.2 le] at h₁
  have h₂ := ENNReal.toReal_mono (drop_distance_truncation.rank_relation_finite (T.pointwise_bound _ ho)
    ((le_iff_rel_pow_ne_infinity ((T.C _).sup_mem (T.pointwise_bound _ hn) hS.1)).2
      (ne_top_of_le_ne_top (T.fin _ hn).2 (T.rel_antimono_right _ le_sup_left)))) h₁
  have h₃ := as_difference_of_potential h_degree_bound_14 scaled_bound_lower
  have h₄ : 0 ≤ (T.rel (n ⊔ T.power_2 (-φ) S) (T.o ⊔ T.power_2 (-φ) S)).toReal := ENNReal.toReal_nonneg
  rw [hnφ, sup_inf_decomp, norm_structure_entropy_decomposition_determinant.rank_of_zero_is_zero]
  simp only [top_index, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id] at h₃ ⊢
  linarith

variable {A : adelic_structure} (ℓ : Nat.Primes) {y z : A.M.F} {R₀ R₁ e : ℕ} {u : ℤ}

def energy_vector (q : ℕ) (y : A.M.F) (R₀ j : ℕ) : (A.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit :=
  (A.pl ℓ).T.power_2 (q * (R₀ - j)) ((A.pl ℓ).step_function_map ((q : ℝ≥0) • y)).pt.1

theorem scaled_point_in_level_set (q j : ℕ) : energy_vector ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := eval_of_le_member_in_le _ ((A.pl ℓ).step_function_map _).pt.2

theorem difference_formula_scaled_point (q j : ℕ) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.limit_under_at_top_def (A.map_stab ℓ S) (energy_vector ℓ q y R₀ j) - (A.pl ℓ).T.tonorm_structure_entropy_decomposition_determinant.atom_2 (energy_vector ℓ q y R₀ j) =
      A.local_weight_at_prime ℓ S ((A.pl ℓ).scale_selection ((q : ℝ≥0) • y)) + q * ((1 - finite_strict_complete_distance.log_cubed_bound S) * (R₀ - j - y.step_mean)) := by
  have hν := ((A.pl ℓ).scale_selection ((q : ℝ≥0) • y)).pt.2
  have e : energy_vector ℓ q y R₀ j = (A.pl ℓ).T.power_2 (-(-(q * (R₀ - j - y.step_mean)))) ((A.pl ℓ).scale_selection ((q : ℝ≥0) • y)).pt.1 := by
    rw [theory_with_continuous_lub.via_negation, ← power_additive_equiv _ _ ((A.pl ℓ).T.pointwise_bound _ ((A.pl ℓ).step_function_map _).pt.2), step_function_structure_entropy_decomposition_determinant.mass_smul, energy_vector]
    congr 1
    push_cast
    ring
  have atom_2 : (A.pl ℓ).T.tonorm_structure_entropy_decomposition_determinant.atom_2 ((A.pl ℓ).scale_selection ((q : ℝ≥0) • y)).pt.1 = 0 := ((A.pl ℓ).norm_map_lipschitz_and_bilinear_bounds _ y).2.1
  rw [e, limit_shift_by_phi (A.approx_dual_basis ℓ S).1 hν, eval_shifts_degree_by_card _ hν, atom_2, (A.approx_dual_basis ℓ S).2, local_weight_at_prime, Fintype.card_unit]
  push_cast
  ring

theorem step_matrix_bound (hy : A.finite_step_range_condition y) (hu : u ≠ 0) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) {i j : ℕ} {w : ℤ} (hw : u ^ (i - j) ∣ w) :
    (A.map_stab ℓ (y.step (R₀ - i))).map (w • (1 : Matrix Unit Unit ℤ)) ≤ energy_vector ℓ (padicValInt ℓ u) y R₀ j := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  set q := padicValInt ℓ u with hq
  have hq₀ : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 fun h => by
    simp [hq, padicValInt.eq_zero_iff, ℓ.2.ne_one, hu, hℓ] at h
  have hC := (A.approx_dual_basis ℓ (y.step (R₀ - i))).1.1
  obtain ⟨w, rfl⟩ := hw
  have val : padicValInt ℓ (u ^ (i - j)) = (i - j) * q := by
    rw [padicValInt, Int.natAbs_pow, padicValNat.pow, hq, padicValInt]
  have h₂ : (q : ℝ) * (R₀ - j) + -(q * (R₀ - i)) ≤ ((i - j) * q : ℕ) := by
    have : (i : ℝ) ≤ (i - j : ℕ) + j := by exact_mod_cast le_tsub_add
    have := mul_le_mul_of_nonneg_left this q.cast_nonneg
    push_cast
    linarith
  have h₃ := ((A.pl ℓ).range_finite_x _ (hy.smul q).1).1 ⟨q * (R₀ - i), rfl⟩
  simp only [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hq₀, NNReal.coe_natCast, ← A.uniform_avg_eq] at h₃
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hq₀)] at h₃
  rw [mul_comm, mul_smul]
  refine (sub_map_smul_le_submodule_lattice_operations_3 _ _ _).trans (le_trans ?_
    ((shift_le_iff _ ((A.pl ℓ).T.power_in_span _ _ hC) ((A.pl ℓ).T.pointwise_bound _ ((A.pl ℓ).step_function_map _).pt.2)).2 h₃))
  rw [← power_additive_equiv _ _ hC, A.cross_rel ℓ _ hC _ (pow_ne_zero _ hu), val]
  exact shift_antitone_in_t h₂ hC

theorem sub_module_membership_projection {ι : Type} [Fintype ι] {U : ι → A.M.Sub Unit} {x} (hx : x ∈ (A.map_stab ℓ (matrix_step_filtration_foundations.singletons_iInf U)).1) (j : ι) :
    (fun _ : Unit => x j) ∈ (A.map_stab ℓ (U j)).1 := by
  rw [lattice_map_diag] at hx
  exact sub_comap_pi_mem_iff.1 (submodule_inf_mem_iff_submodule_lattice_operations_3.1 hx j (Finset.mem_univ j))

theorem map_commutes_with_power {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    A.map_stab ℓ (twisted_filtration (matrix_map_int_to_ring ℚ g) y R₀ e) = (A.map_stab ℓ (step_submodule_eisenstein_lattice_construction y R₀ e)).map (matrix_step_filtration_foundations.matrix_to_companion_matrix g e) := by
  have split : matrix_step_filtration_foundations.matrix_to_companion_matrix g.adjugate e * matrix_step_filtration_foundations.matrix_to_companion_matrix g e = 1 := by
    rw [← matrix_step_filtration_foundations.charpoly_mul_reversal, mul_adjugate, hg, one_smul, matrix_step_filtration_foundations.charpoly_one_x]
  rw [← lattice_map_of_inverse ℓ split, twisted_filtration]
  exact congrArg (fun t => A.map_stab ℓ (matroid_structure_entropy_decomposition_determinant_2.Sub.map t _)) (matrix_step_filtration_foundations.charpoly_map_commute (Int.castRingHom ℚ) g e).symm

variable (d : entropy_structure A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ} {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

theorem main_inequality_padic (hΓ : A.sub_module_closure_inductive Γ) (hy : A.finite_step_range_condition y) (hz : A.finite_step_range_condition z) (hR : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R₁) (hg : g.det = 1)
    (le : Γ ≤ twisted_filtration (matrix_map_int_to_ring ℚ g) y R₀ e)
    (top : mapped_sub (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (sub_equiv_congr Γ (matrix_step_filtration_foundations.reverse_window_sequence z R₁)) = ⊤)
    (hu : u ≠ 0) (dvd : ∀ j i, u ^ (i.1 - j.1) ∣ (r * matrix_step_filtration_foundations.matrix_to_companion_matrix g e) j i) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).scale_selection ((padicValInt ℓ u : ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, sub_mod_rank z R₁ j * (R₀ - j - y.step_mean) ≤
      A.local_relative_measure ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (sub_equiv_congr Γ (matrix_step_filtration_foundations.reverse_window_sequence z R₁)) := by
  have fin := smith_invariant_finite_of_valuation_finite ℓ (d.summable (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) _
    (vanishing_product hΓ (vanishing_pi_subunit fun j : Fin (2 * R₁) => hz.2 (R₁ - j))))
  have image : (A.map_stab ℓ Γ).map r ≤ (A.map_stab ℓ (step_submodule_eisenstein_lattice_construction y R₀ e)).map (r * matrix_step_filtration_foundations.matrix_to_companion_matrix g e) := by
    rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ← map_commutes_with_power ℓ hg]
    exact sub_map_mono r ((A.map_stab ℓ).mono le)
  have coords := (A.pl ℓ).T.rel_pow_sum_bound (A.pl ℓ).T.o
    (fun j : Fin (2 * R₁) => energy_vector ℓ (padicValInt ℓ u) y R₀ j ⊔ A.map_stab ℓ (z.step (R₁ - j)))
    (X := (A.map_stab ℓ Γ).map r ⊔ A.map_stab ℓ (matrix_step_filtration_foundations.reverse_window_sequence z R₁)) fun x hx j => by
      obtain ⟨f, hf, s, hs, rfl⟩ := submodule_sup_mem_iff.1 hx
      obtain ⟨c, hc, rfl⟩ := image hf
      exact submodule_sup_mem_iff.2 ⟨_, single_col_in_submodule j (sub_module_membership_projection ℓ hc) fun i => step_matrix_bound ℓ hy hu hℓ (dvd j i), _,
        sub_module_membership_projection ℓ hs j, rfl⟩
  have tau : A.prime_local_relation_measure ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (sub_equiv_congr Γ (matrix_step_filtration_foundations.reverse_window_sequence z R₁)) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow _) ((A.map_stab ℓ Γ).map r ⊔ A.map_stab ℓ (matrix_step_filtration_foundations.reverse_window_sequence z R₁)) := by
    rw [prime_local_relation_measure, show matroid_structure_entropy_decomposition_determinant_2.Sub.map _ _ = _ from top, map_top_is_identity, A.sub_module_cond, sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]
  rw [← tau] at coords
  rw [local_bilinear_decomposition ℓ hR _ ((A.pl ℓ).norm_map_lipschitz_and_bilinear_bounds _ y).2.1, sum_Ioc_eq_sum_fin R₁ fun a => A.local_weight_at_prime ℓ (z.step a) _, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine le_trans ?_ (ENNReal.toReal_mono fin coords)
  rw [ENNReal.toReal_sum fun j hj => ne_top_of_le_ne_top fin
    ((Finset.single_le_sum (fun _ _ => zero_le) hj).trans coords)]
  exact Finset.sum_le_sum fun j _ => (difference_formula_scaled_point ℓ _ j _).ge.trans
    (distance_bound_relative (A.approx_dual_basis ℓ _).1 (scaled_point_in_level_set ℓ _ _))

theorem main_inequality_log (hΓ : A.sub_module_closure_inductive Γ) (hy : A.finite_step_range_condition y) (hz : A.finite_step_range_condition z) (hR : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R₁) (hg : g.det = 1)
    (le : Γ ≤ twisted_filtration (matrix_map_int_to_ring ℚ g) y R₀ e)
    (top : mapped_sub (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (sub_equiv_congr Γ (matrix_step_filtration_foundations.reverse_window_sequence z R₁)) = ⊤)
    {u : ℕ} (hu : u ≠ 0) (dvd : ∀ j i, (u : ℤ) ^ (i.1 - j.1) ∣ (r * matrix_step_filtration_foundations.matrix_to_companion_matrix g e) j i) :
    A.defect_term u z y + Real.log u * ∑ j, sub_mod_rank z R₁ j * (R₀ - j - y.step_mean) ≤ ∑ ℓ ∈ prime_count_in_range u, Real.log ℓ *
      A.local_relative_measure ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (sub_equiv_congr Γ (matrix_step_filtration_foundations.reverse_window_sequence z R₁)) := by
  rw [multiplicative_function_euler_product hu, ← log_factorization_identity_eisenstein_lattice_construction hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [local_log_bilinear_form, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (main_inequality_padic ℓ d hΓ hy hz hR hg le top (Int.natCast_ne_zero.2 hu) dvd
    (Int.natCast_dvd_natCast.2 ((mem_prime_factors_iff_dvd hu).1 hℓ))) (Real.log_natCast_nonneg _)

end eisenstein_lattice_construction
end entropy_decomposition_determinant
