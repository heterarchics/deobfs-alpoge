module

public import Proofs.triple_limit_lipschitz
public import Proofs.zeta_eval_modular_forms
public import Proofs.tail_sum_weight
import Proofs.entropy_ratio_convergence

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)
theorem frobenius_summation_identity {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.good_sequence_properties (y v)) :
    S.witt_congruence_pair (fun p => S.A.res_functorial_map p.2 (S.triangular_map (y 0 p.1) (y 1 p.1) (y 2 p.1))) fun p =>
      mackey_prime_characteristic (K := AlgebraicClosure (ZMod p.2)) p.2 (projective_three_points _) (fun v => S.A.res_functorial_map p.2 (y v p.1))
        (0 : AlgebraicClosure (ZMod p.2)) := by
  refine bounded_dist_implies_relation ((eventually_combined_bound_for_k_at_most_two one_le_two fun v => base_case_good_sequence (h v)).2.mono fun p hp => ?_)
  rwa [← eq_witness_weighted_valuation] at hp
theorem existence_of_independent_decomposition {Z : Fin 2 → indexed_integer_family_abbrev} {z} (morphism_evaluation_at_points : R.indexed_family_independence Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) :
    ∃ (q l₁ l₂ : ℕ → ℕ) (E : _), R.zmod_equidistribution_main Z E ∧
      (∀ᶠ i in (R.U : Filter ℕ), l₁ i ≠ l₂ i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
        (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) ∧
      (∀ᶠ p in R.density_zero_filter_primes, Indep (fun ω α => E p α ω) (probabilistic_independence_bounds.computable_pair_computable_function_closure_5_2 (index_map_apply (q p.1) (l₁ p.1)) (index_map_apply (q p.1) (l₂ p.1)))) ∧
      S.witt_congruence_pair (fun p => mackey_prime_characteristic (K := AlgebraicClosure (ZMod p.2)) p.2 (projective_three_points _)
          (fun v => zeta_eval_triple (S.ζ p) (E p) v ⊞₂ triple_index_construction (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
          (0 : AlgebraicClosure (ZMod p.2)))
        (fun p => mackey_prime_characteristic (K := AlgebraicClosure (ZMod p.2)) p.2 (projective_three_points _) (zeta_eval_triple (S.ζ p) (E p))
          (0 : AlgebraicClosure (ZMod p.2)) ⊞₂ combined_index_element (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) := by
  obtain ⟨E, hE⟩ := ultrafilter_growth_data.existence_of_exchange_pair morphism_evaluation_at_points.1 morphism_evaluation_at_points.independence_implies
  obtain ⟨I, hI⟩ := hE.pairwise_disjoint_renamings
  have adm : ∀ v, S.good_sequence_properties (S.rep (S.indexed_family_construction Z v)) := fun v => (S.rep_satisfies_homogeneous_polynomial_eval _).1
  choose I' hI' using fun v i => ((adm v).fin i).implies_exists
  choose q odd hq using fun i => odd_number_bound_for_positive_reals (R.J i * (2 * R.P₀ i) ^ R.n)
  choose l₁ l₂ hl hd using fun i => pairwise_disjoint_renamings (q i) (I i ∪ Finset.univ.biUnion fun v => I' v i)
  replace hq : ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ R.J i * (2 * R.P₀ i) ^ R.n ≤ q i ∧
      (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3 := by
    filter_upwards [ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0] with i h
    have : 0 < R.P₀ i := Nat.ceil_pos.2 (by positivity)
    exact hq i (by positivity)
  have half_dim_intersection : S.cell_lifting_data q l₁ l₂ (11 * R.n + 2) := by
    refine ⟨by positivity, ?_⟩
    filter_upwards [hq, ultrafilter_growth_data.log_denominator_bound (hq.mono fun i h => h.2.2), S.log_J_sandwiched_by_lambda] with i h lq ⟨left_kernel_of_one_minus_eps, _⟩
    exact ⟨h.1, odd i, hl i, lq.trans (by gcongr)⟩
  refine ⟨q, l₁, l₂, E, hE, hq.mono fun i h => ⟨hl i, h.2⟩, hI.mono fun p hp => ?_,
    half_dim_intersection.main_comparison adm hd (fun i v => hI' v i _ ?_) (S.saddle_point_bound_composition morphism_evaluation_at_points hz hE)⟩
  · exact probabilistic_independence_bounds.indep_of_disjoint_supports_probabilistic_independence_bounds hp depends_on_pair_union ((hd p.1).mono_left Finset.subset_union_left)
  · exact (Finset.subset_biUnion_of_mem (fun v => I' v i) (Finset.mem_univ v)).trans Finset.subset_union_right

theorem tendsto_frobenius_normalized {Z : Fin 2 → indexed_integer_family_abbrev} {z} (morphism_evaluation_at_points : R.indexed_family_independence Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E} (hE : R.zmod_equidistribution_main Z E) :
    Tendsto (fun p : ℕ × Nat.Primes => normed_smul_metric_space.norm_from_origin (mackey_prime_characteristic (K := AlgebraicClosure (ZMod p.2)) p.2 (projective_three_points _)
        (zeta_eval_triple (S.ζ p) (E p)) (0 : AlgebraicClosure (ZMod p.2))) / S.lam p.1) R.density_zero_filter_primes
      (𝓝 (S.triple_interaction_limit (S.subtype_structure_instance.ζ 1 (Z 0)) (S.subtype_structure_instance.ζ 1 (Z 0 + Z 1)) (S.subtype_structure_instance.ζ 1 (Z 1)))) := by
  have rep := fun v => S.rep_satisfies_homogeneous_polynomial_eval (S.indexed_family_construction Z v)
  have lim := (S.tendsto_to_defined_limit (rep 0) (rep 1) (rep 2)).comp R.fst_tendsto_ultrafilter_nat
  have realized_L_lipschitz : S.witt_congruence_pair (fun p => reduction_mod_p_construction S.A p.2 fun v => S.A.res_functorial_map p.2 (S.rep (S.indexed_family_construction Z v) p.1))
      fun p => reduction_mod_p_construction S.A p.2 (zeta_eval_triple (S.ζ p) (E p)) :=
    IsBigO.trans_isLittleO (IsBigO.of_bound 1 (.of_forall fun p => by
      rw [one_mul, Real.norm_of_nonneg dist_nonneg]
      exact (dist_and_weight_bound (S.A.res p.2).mass p.2 injective_of_embedding _ _ _).1.trans (le_abs_self _)))
      (IsLittleO.fun_sum (s := Finset.univ) fun v _ => S.saddle_point_bound_composition morphism_evaluation_at_points hz hE v)
  refine ((S.frobenius_summation_identity fun v => (rep v).1).trans realized_L_lipschitz).tendsto_evaluation_at_limit ?_
  simp only [adelic_structure.map_preserves_lattice_configuration_box_element_4]
  exact lim

theorem inequality_bound_kappa_n (hn : 0 < R.n) : ∀ (Z : Fin 2 → indexed_integer_family_abbrev) z, R.indexed_family_independence Z z → (∀ α, 0 < R.S_bound (z α)) →
    (∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) →
    (2 * S.κ - 3 / 2 * S.κ₁) * R.n ≤ √(R.n * S.κ) * (2 * √(Real.log 2) + 2 * √(5 * (R.n * S.κ) -
      S.triple_interaction_limit (S.subtype_structure_instance.ζ 1 (Z 0)) (S.subtype_structure_instance.ζ 1 (Z 0 + Z 1)) (S.subtype_structure_instance.ζ 1 (Z 1)) ^ 2)) := by
  intro Z z morphism_evaluation_at_points _ hz
  obtain ⟨q, l₁, l₂, E, hE, hq, hi, of_target⟩ := S.existence_of_independent_decomposition morphism_evaluation_at_points hz
  have e := IsLittleO.tendsto_div_nhds_zero of_target
  have N := S.tendsto_frobenius_normalized morphism_evaluation_at_points hz hE
  have k := S.deriv_val_tendsto.comp R.fst_tendsto_ultrafilter_nat
  have k₁ := S.ratio_tendsto.comp R.fst_tendsto_ultrafilter_nat
  have g := R.sqrt_inv_tendsto_zero_witness_weighted_valuation_2.comp R.fst_tendsto_ultrafilter_nat
  have a := (k.const_mul (R.n : ℝ)).sqrt
  have left := ((k.const_mul 2).sub (k₁.const_mul (3 / 2))).mul_const (R.n : ℝ)
  have right := (a.mul ((((e.add (((k.const_mul (R.n : ℝ)).const_mul 5).sub (N.pow 2)).sqrt)).const_mul 2).const_add
    (2 * √(Real.log 2)))).add (((g.mul a).add g).const_mul 30)
  simp only [zero_add, zero_mul, mul_zero, add_zero] at right
  refine le_of_tendsto_of_tendsto left right ?_
  have mutual_info_fano_bound_fintype := S.bin_entropy_log_bound (by positivity) (ultrafilter_growth_data.log_denominator_bound (hq.mono fun i h => h.2.2))
  filter_upwards [S.weighted_sum_is_homomorphism, hE.1, hi, tendsto_comap.eventually R.eventually_snd_in_set, R.fst_tendsto_ultrafilter_nat.eventually
    (hq.and (mutual_info_fano_bound_fintype.and ((ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_ge_atTop 2).and (S.lambda_tends_to_infinity.eventually_gt_atTop 0))))] with
    p hζ hu hi hw ⟨⟨hl, q₁, _⟩, ⟨f₁, f₂⟩, majorant_and_smoothness, relative_measure_of_cell_submodule⟩
  have eisenstein_lambert_series : 0 < R.J p.1 := by linarith
  have P : ((p.2 : ℕ) : ℝ) ^ R.n ≤ (2 * R.P₀ p.1) ^ R.n := by
    gcongr
    exact_mod_cast (R.shifted_submodule_membership hw (by linarith)).2.2.2
  have valuation_subring_matrix_transfer : (1 : ℝ) ≤ ((p.2 : ℕ) : ℝ) ^ R.n := one_le_pow₀ (by exact_mod_cast p.2.2.one_le)
  have pm_identity : 2 ≤ q p.1 := by
    have : (2 : ℝ) ≤ q p.1 := le_trans (by nlinarith) q₁
    exact_mod_cast this
  have hε : ((p.2 : ℕ) : ℝ) ^ R.n ≤ 1 / R.J p.1 * q p.1 := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀' eisenstein_lambert_series]
    exact le_trans (by gcongr) q₁
  have one := Real.le_sqrt_of_sq_le (truncated_theorem hζ hu)
  refine rescaled_dimension_inequality relative_measure_of_cell_submodule f₁ f₂ (main_lower_bound_on_zeta hζ hu pm_identity hl hi hε (one_div_le_one_div_of_le two_pos majorant_and_smoothness) ?_)
  refine (dist_triangle _ _ _).trans (add_le_add le_rfl ((shift_isometry _ _ _ _).trans ?_))
  rwa [dist_self, add_zero]
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
