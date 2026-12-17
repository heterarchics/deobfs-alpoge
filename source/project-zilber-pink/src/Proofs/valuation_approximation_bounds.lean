module
public import Proofs.depth_function_bounds
import Proofs.busemann_quotient_bilinear
import Proofs.log_base_weight_ratio
import Proofs.asymptotic_big_o_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space busemann_bundle_construction
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)

section canonical_submodule_pair
variable (u : ℕ → ℕ)

private abbrev seq_elem (i : ℕ) : partial_rref_form S.A := iterate_next S.A (u i)

variable {S u}

private def separating_tuple (q : ∀ i, weighted_l2_product_space S.A (u i)) (n : S.family_of_points) : Prop := ∀ i ℓ, (q i).submodule_finite_support_basis ℓ = n i ℓ.1

private theorem distance_formula_squared {q q' : ∀ i, weighted_l2_product_space S.A (u i)} {n n' : S.family_of_points} (h : separating_tuple q n) (h' : separating_tuple q' n')
    (i : ℕ) : S.weighted_distance_sum_witness_weighted_valuation u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [weighted_distance_sum_witness_weighted_valuation, mul_pow, sq_abs, weighted_l2_product_space.integral_distance_squared_formula, ← Finset.sum_coe_sort, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [h i ℓ, h' i ℓ, log_base_ratio]; ring

private theorem log_sum_equals_bilinear_form {q : ∀ i, weighted_l2_product_space S.A (u i)} {n : S.family_of_points} (h : separating_tuple q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ support_function_set (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      weighted_l2_product_space.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [weighted_l2_product_space.b, ← Finset.sum_coe_sort, div_mul_eq_div_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [h i ℓ, log_base_ratio]; ring

private theorem trivial_represents : separating_tuple (S := S) (u := u) (fun _ => .lift_to_extended_index) fun _ _ => chain_of_boxes.o := fun _ _ => rfl

private theorem exists_vanishing_index (q : ∀ i, weighted_l2_product_space S.A (u i)) :
    ∃ n : S.family_of_points, separating_tuple q n ∧ ∀ i ℓ, (S.A.pl ℓ).atom_2 (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ support_function_set (u i) then (q i).submodule_finite_support_basis ⟨ℓ, h⟩ else chain_of_boxes.o,
    fun i ℓ => by simp [ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [weighted_l2_product_space.polynomial_evaluation_vanishes (q i) ⟨ℓ, h⟩, (S.A.pl ℓ).rank_zero_eq_zero]

private theorem boundedness_from_vanishing {q : main_hypothesis_bundle_derivation_property_equivalence S (S.seq_elem u)} {n : S.family_of_points} (h : separating_tuple q.val n)
    (atom_2 : ∀ i ℓ, (S.A.pl ℓ).atom_2 (n i ℓ) = 0) : S.is_bounded_nondegenerate u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨atom_2, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [distance_formula_squared h trivial_represents]
  exact pow_le_pow_left₀ (by positivity) hi 2

private def is_bounded_nondegenerate.pre {n : S.family_of_points} (h : S.is_bounded_nondegenerate u n) : main_hypothesis_bundle_derivation_property_equivalence S (S.seq_elem u) where
  val i := weighted_l2_product_space.mk (fun ℓ => n i ℓ.1) fun ℓ => h.1 i ℓ.1
  bdd := by
    obtain ⟨C, hC⟩ := h.2
    refine ⟨√C, hC.mono fun i hi => ?_⟩
    rw [distance_formula_squared (q := fun i => weighted_l2_product_space.mk (fun ℓ => n i ℓ.1) fun ℓ => h.1 i ℓ.1) (fun _ _ => rfl)
      trivial_represents] at hi
    exact (le_abs_self _).trans (Real.abs_le_sqrt hi)

open Classical in
private def conditional_adelic_element (n : S.family_of_points) : structure_good_function S (S.seq_elem u) :=
  if h : S.is_bounded_nondegenerate u n then ultraproduct_metric_quotient.mk h.pre else ultraproduct_metric_quotient.mk main_hypothesis_bundle_derivation_property_equivalence.lift_to_extended_index

private theorem conditional_construction_coherence {q : main_hypothesis_bundle_derivation_property_equivalence S (S.seq_elem u)} {n : S.family_of_points} (h : separating_tuple q.val n) (hn : S.is_bounded_nondegenerate u n) :
    conditional_adelic_element n = ultraproduct_metric_quotient.mk q := by
  simp only [conditional_adelic_element, hn, ↓reduceDIte]
  exact ultraproduct_metric_quotient.mk_eq_of_eventually_eq (.of_forall fun i => weighted_l2_product_space.ext fun ℓ => (h i ℓ).symm)

private theorem surj_from_eventually (H : ∀ᶠ i in (R.U : Filter ℕ), (S.seq_elem u i).entropy_admissibility) :
    embedding_data_witness_weighted_valuation_3 u (metric_space_construction H) conditional_adelic_element where
  surj p := by
    obtain ⟨q, rfl⟩ := ultraproduct_metric_quotient.ultraproduct_mk_surjective p
    obtain ⟨n, hq, atom_2⟩ := exists_vanishing_index q.val
    exact ⟨n, boundedness_from_vanishing hq atom_2, conditional_construction_coherence hq (boundedness_from_vanishing hq atom_2)⟩
  map_dist_formula n n' hn hn' := by
    rw [conditional_construction_coherence (q := hn.pre) (fun _ _ => rfl) hn, conditional_construction_coherence (q := hn'.pre) (fun _ _ => rfl) hn']
    exact ((ultraproduct_metric_quotient.lift_distance_convergence hn.pre hn'.pre).pow 2).congr fun i =>
      (distance_formula_squared (q := hn.pre.val) (q' := hn'.pre.val) (fun _ _ => rfl) (fun _ _ => rfl) i).symm
  m_smul_in_image g n hn := by
    have hc : separating_tuple (hn.pre.map_submodule_by_linear g).val fun i ℓ => g i • n i ℓ := fun _ _ => rfl
    have hg := boundedness_from_vanishing hc fun i ℓ => (S.A.degree_scalar_mul_add_log ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hg, ?_⟩
    change g • conditional_adelic_element n = conditional_adelic_element _
    rw [conditional_construction_coherence (q := hn.pre) (fun _ _ => rfl) hn, conditional_construction_coherence hc hg]
    exact smul_mk_commutes g _
  homogeneous_eval_relation x y hy := by
    obtain ⟨-, hb, hx⟩ := hy
    have hc : separating_tuple (pointwise_nu_selection H ⟨y, hb⟩).val
        fun i ℓ => (S.A.pl ℓ).nonunit_iff_valuation_lt_one (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := boundedness_from_vanishing hc fun i ℓ => ((S.A.pl ℓ).g_lipschitz_and_bilinear_bound _ 0).2.1
    refine ⟨hn, ?_⟩
    change lipschitz_selection_map H x.1 = _
    rw [hx, conditional_construction_coherence hc hn]
    exact lipschitz_map_on_mk H _
  tendsto_condition x y n hy hn := by
    obtain ⟨-, hb, hx⟩ := hy
    change Tendsto _ _ (𝓝 (quotient_bilinear_form x.1 (conditional_adelic_element n)))
    rw [hx, conditional_construction_coherence (q := hn.pre) (fun _ _ => rfl) hn]
    exact (bilinear_form_tendsto H ⟨y, hb⟩ hn.pre).congr fun i =>
      (log_sum_equals_bilinear_form (q := hn.pre.val) (fun _ _ => rfl) (y i) i).symm

end canonical_submodule_pair

theorem exists_structure_with_surjection (u : ℕ → ℕ) :
    ∃ v : S.embedding_data_witness_weighted_valuation_2, ∃ pt : S.family_of_points → v.B, (transcendental_witness.fin u).base_change_data R → v.entropy_admissibility ∧ embedding_data_witness_weighted_valuation_3 u v pt := by
  by_cases ok : (transcendental_witness.fin u).base_change_data R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.seq_elem u i).entropy_admissibility :=
      ok.1.mono fun i hi => ambient_structure_property_for_dim_ge_2 S.A hi
    exact ⟨metric_space_construction H, conditional_adelic_element, fun _ => ⟨structure_instance_construction_busemann_bundle_construction H, surj_from_eventually H⟩⟩
  · exact ⟨metric_space_construction (T := fun _ => iterate_next S.A 2) (.of_forall fun _ => ambient_structure_property_for_dim_ge_2 S.A le_rfl),
      fun _ => ultraproduct_metric_quotient.mk main_hypothesis_bundle_derivation_property_equivalence.lift_to_extended_index, fun h => absurd h ok⟩
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
