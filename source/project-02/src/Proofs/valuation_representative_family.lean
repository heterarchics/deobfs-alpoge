module

public import Proofs.depth_height_properties
import Proofs.cauchy_semiclassical_embedding
import Proofs.log_ratio_factorization
import Proofs.ultrafilter_asymptotic_scaling

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space busemann_bundle_construction
namespace ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} (S : ramification_data_hahn_series_order_ramification R)

section canonical_submodule_pair
variable (u : ℕ → ℕ)
private abbrev seq_elem (i : ℕ) : partial_rref_form S.A := iterate_state S.A (u i)

variable {S u}
private def represents (q : ∀ i, weighted_l2_product_space S.A (u i)) (n : S.complex_points_of_subalgebra) : Prop := ∀ i ℓ, (q i).mv_polynomial_var_image ℓ = n i ℓ.1

private theorem represents.represents_dist_sq {q q' : ∀ i, weighted_l2_product_space S.A (u i)} {n n' : S.complex_points_of_subalgebra} (h : represents q n) (h' : represents q' n')
    (i : ℕ) : S.weighted_distance_sum_witness_weighted_valuation u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [asymptotic_bounds_and_scaling.inv_lam_mul_eq_div_lam, div_pow, weighted_l2_product_space.rep_distance_squared, weighted_distance_sum_witness_weighted_valuation, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, h', log_base_ratio]
  ring

private theorem represents.represents_log_sum {q : ∀ i, weighted_l2_product_space S.A (u i)} {n : S.complex_points_of_subalgebra} (h : represents q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ support_function_set (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      weighted_l2_product_space.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [weighted_l2_product_space.b, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, log_base_ratio]
  ring

private theorem trivial_represents : represents (S := S) (u := u) (fun _ => .lift_to_extended_index) fun _ _ => chain_of_boxes.o := fun _ _ => rfl

private theorem represents.represents_implies_valid {q : localization_hypothesis S (S.seq_elem u)} {n : S.complex_points_of_subalgebra} (h : represents q.val n)
    (atom_2 : ∀ i ℓ, (S.A.pl ℓ).atom_2 (n i ℓ) = 0) : S.admissible_sequence u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨atom_2, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [h.represents_dist_sq trivial_represents]
  exact pow_le_pow_left₀ (by positivity) hi 2

private theorem admissible_sequence.exists_representative {n : S.complex_points_of_subalgebra} (h : S.admissible_sequence u n) : ∃ q : localization_hypothesis S (S.seq_elem u), represents q.val n := by
  obtain ⟨atom_2, C, hC⟩ := h
  have coords : represents (u := u) (fun i => .mk (fun ℓ => n i ℓ.1) fun ℓ => atom_2 i ℓ.1) n := fun _ _ => rfl
  refine ⟨⟨_, √C, hC.mono fun i hi => ?_⟩, coords⟩
  rw [coords.represents_dist_sq trivial_represents] at hi
  exact Real.le_sqrt_of_sq_le hi

open Classical in
private def choose_representative (n : S.complex_points_of_subalgebra) : structure_good_function S (S.seq_elem u) :=
  if h : S.admissible_sequence u n then ultraproduct_metric_quotient.mk h.exists_representative.choose else ultraproduct_metric_quotient.mk localization_hypothesis.lift_to_extended_index

private theorem represents.choose_representative_eq {q : localization_hypothesis S (S.seq_elem u)} {n : S.complex_points_of_subalgebra} (h : represents q.val n) (hn : S.admissible_sequence u n) :
    choose_representative n = ultraproduct_metric_quotient.mk q := by
  rw [choose_representative, dite_eq_left hn]
  exact ultraproduct_metric_quotient.isov_data_eq_of_fields_eq (.of_forall fun i => weighted_l2_product_space.ext fun ℓ => (hn.exists_representative.choose_spec i ℓ).trans (h i ℓ).symm)

private theorem exists_represents_zero_val (q : ∀ i, weighted_l2_product_space S.A (u i)) :
    ∃ n : S.complex_points_of_subalgebra, represents q n ∧ ∀ i ℓ, (S.A.pl ℓ).atom_2 (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ support_function_set (u i) then (q i).mv_polynomial_var_image ⟨ℓ, h⟩ else chain_of_boxes.o,
    fun i ℓ => by simp only [dite_eq_left ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [(q i).component_vanishes_restricted_product_l2_action ⟨ℓ, h⟩, (S.A.pl ℓ).rank_of_zero_is_zero]

private theorem surjective_map (H : ∀ᶠ i in (R.U : Filter ℕ), (S.seq_elem u i).entropy_admissibility) :
    convergence_structure u (metric_space_construction H) choose_representative where
  surj p := by
    obtain ⟨q, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
    obtain ⟨n, h, atom_2⟩ := exists_represents_zero_val q.val
    exact ⟨n, h.represents_implies_valid atom_2, h.choose_representative_eq (h.represents_implies_valid atom_2)⟩
  embed_pair_l2_distance n n' hn hn' := by
    obtain ⟨q, h⟩ := hn.exists_representative
    obtain ⟨q', h'⟩ := hn'.exists_representative
    rw [h.choose_representative_eq hn, h'.choose_representative_eq hn']
    exact ((ultraproduct_metric_quotient.distance_tendsto q q').pow 2).congr fun i => (h.represents_dist_sq h' i).symm
  m_smul_in_image g n hn := by
    obtain ⟨q, h⟩ := hn.exists_representative
    have h' : represents (q.map_4 g).val fun i ℓ => g i • n i ℓ := fun i ℓ => congrArg (g i • ·) (h i ℓ)
    have hn' := h'.represents_implies_valid fun i ℓ => (S.A.degree_scalar_mult ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hn', ?_⟩
    rw [h.choose_representative_eq hn, h'.choose_representative_eq hn']
    exact smul_mk_commutes g q
  homogeneous_eval_relation x y rep := by
    obtain ⟨-, b, e⟩ := rep
    have h : represents (nu_point_construction H ⟨y, b⟩).val fun i ℓ => (S.A.pl ℓ).scale_selection (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := h.represents_implies_valid fun i ℓ => ((S.A.pl ℓ).norm_map_lipschitz_and_bilinear_bounds _ 0).2.1
    refine ⟨hn, ?_⟩
    rw [h.choose_representative_eq hn]
    exact (congrArg (lipschitz_map_choice H) e).trans (lipschitz_map_evaluates_nu H ⟨y, b⟩)
  tendsto_condition x y n rep hn := by
    obtain ⟨-, b, e⟩ := rep
    obtain ⟨q, h⟩ := hn.exists_representative
    rw [h.choose_representative_eq hn]
    change Tendsto _ _ (𝓝 (distance_function x.1 (ultraproduct_metric_quotient.mk q)))
    rw [e]
    exact (tendsto_distance_function H ⟨y, b⟩ q).congr fun i => (h.represents_log_sum (y i) i).symm
end canonical_submodule_pair

theorem exists_structure_with_map (u : ℕ → ℕ) :
    ∃ v : S.embedding_data_witness_weighted_valuation_2, ∃ pt : S.complex_points_of_subalgebra → v.B, (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R → v.entropy_admissibility ∧ convergence_structure u v pt := by
  by_cases h : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.seq_elem u i).entropy_admissibility := h.1.mono fun i hi => tower_step_satisfies_box_twist_len_condition S.A hi
    exact ⟨metric_space_construction H, choose_representative, fun _ => ⟨instance_main_construction H, surjective_map H⟩⟩
  · let : katet_metric_space PUnit := { triangle_ineq_2 := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ideal_saturation_main_theorems PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, eval_right_branch := fun _ _ => 0 }, fun _ => ⟨⟩, fun h' => absurd h' h⟩
end ramification_data_hahn_series_order_ramification

end entropy_decomposition_determinant.measure_minkowski_constructions
