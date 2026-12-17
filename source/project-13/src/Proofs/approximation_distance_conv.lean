import Proofs.witt_vector_frobenius_7
import Proofs.witt_vector_word_properties
import Proofs.teichmuller_product_witt
import Proofs.periodic_norm_bound
import Mathlib.RingTheory.WittVector.TeichmullerSeries

section

open Filter Topology
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller

namespace p_adic_separation_and_convergence
variable {L : Type} [valued_complete_lattice L]

theorem lp_dist_bound_off_set {x y : step_function_structure_entropy_decomposition_determinant L} {δ : ℝ} (hδ : 0 ≤ δ) (h : witt_congruence_pair x y δ) : dist x y ≤
    δ * √(top_val L) :=
  step_function_structure_entropy_decomposition_determinant.dist_bound_via_shift hδ (fun a => h.1 a) fun a => h.2 a

theorem sublevel_set_is_closed (x : step_function_structure_entropy_decomposition_determinant L) (δ : ℝ) : IsClosed {z : step_function_structure_entropy_decomposition_determinant L | witt_congruence_pair x z δ} := by
  have eq : {z : step_function_structure_entropy_decomposition_determinant L | witt_congruence_pair x z δ} = {z | x.is_unit_translation (-δ) ≤ z} ∩ {z | z ≤ x.is_unit_translation δ} := by
    ext z
    refine ⟨fun h => ⟨fun a => ?_, fun a => h.2 a⟩, fun h => ⟨fun a => ?_, fun a => h.2 a⟩⟩
    · simpa only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_neg_eq_add, add_sub_cancel_right] using h.1 (a + δ)
    · simpa only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_neg_eq_add, sub_add_cancel] using h.1 (a - δ)
  rw [eq]
  exact (step_function_structure_entropy_decomposition_determinant.closed_le_relation.preimage (continuous_const.prodMk continuous_id)).inter
    (step_function_structure_entropy_decomposition_determinant.closed_le_relation.preimage (continuous_id.prodMk continuous_const))

theorem tendsto_c_div_p_pow (p : ℕ) [Fact p.Prime] (C : ℝ) :
    Tendsto (fun D : ℕ => C / (p : ℝ) ^ D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem limit_separation (p : ℕ) [Fact p.Prime] {y y' : step_function_structure_entropy_decomposition_determinant L} {c : ℝ}
    (h : ∀ᶠ D in atTop, witt_congruence_pair y y' (c / (p : ℝ) ^ D)) : y = y' := by
  have lim := (tendsto_c_div_p_pow p |c|).mul_const √(top_val L)
  rw [zero_mul] at lim
  refine dist_le_zero.1 (ge_of_tendsto lim ?_)
  filter_upwards [h] with D hD
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
  exact lp_dist_bound_off_set (div_nonneg (abs_nonneg c) pos.le)
    (hD.mono (div_le_div_of_nonneg_right (le_abs_self c) pos.le))

end p_adic_separation_and_convergence

open p_adic_separation_and_convergence in
theorem instance_algebraic_number_theory_minkowski_3 : p_adic_separation_and_convergence := by
  intro p _ M x
  refine ⟨fun ⟨c, hc⟩ => ?_, fun y y' ⟨c, hy⟩ ⟨c', hy'⟩ => ?_, fun y y' c hm hc h => ?_⟩
  · have pos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D :=
        fun D => pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have cauchy_schwarz_pos_def : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨D, hD, small⟩ := (hc.and ((tendsto_c_div_p_pow p |c|).mul_const √(top_val (M.Sub Unit))
        |>.eventually (gt_mem_nhds (by rwa [zero_mul])))).exists
      refine ⟨D, fun D' hD' => ?_⟩
      rw [dist_comm]
      exact (lp_dist_bound_off_set (div_nonneg (abs_nonneg c) (pos D).le)
        ((hD D' hD').mono (div_le_div_of_nonneg_right (le_abs_self c) (pos D).le))).trans_lt small
    have := step_function_structure_entropy_decomposition_determinant.is_adic_complete_span_p (L := M.Sub Unit)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete cauchy_schwarz_pos_def
    refine ⟨y, c, ?_⟩
    filter_upwards [hc] with D hD
    exact (sublevel_set_is_closed (x D) _).mem_of_tendsto hy ((eventually_ge_atTop D).mono hD)
  · refine limit_separation p (c := c + c') ?_
    filter_upwards [hy, hy'] with D hD hD'
    simpa only [add_div] using hD.symm.trans hD'
  · have bound := lp_dist_bound_off_set hc h
    rwa [show top_val (M.Sub Unit) = 1 from hm, Real.sqrt_one, mul_one] at bound

end bounded_height_framework.algebraic_number_theory_minkowski

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
namespace matrix_linear_independence_determinant

open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

variable {p : ℕ} [Fact p.Prime]

theorem linear_independent_extraction_from_matrix {A σ : Type} [Fintype A] (w : Matrix σ A (witt_vector_over_Zp p)) (hw : matrix_submodule_retraction w) :
    ∃ (i : σ ↪ A) (v : A → A → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), LinearIndependent (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) v ∧ ∀ α l, v (i α) l =
        (w α l).coeff 0 := by
  let r : σ → A → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r := hw
  have hs : LinearIndepOn (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) id (Set.range r) :=
      (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h =>
        hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

theorem unit_determinant_from_linear_independence {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (witt_vector_over_Zp p))
    (v : A → A → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (boolean_component_weight : LinearIndependent (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have is_unit_preserved_under_ring_map : (WittVector.constantCoeff : witt_vector_over_Zp p →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have det_bound_divisibility : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← is_unit_preserved_under_ring_map, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [det_bound_divisibility]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp boolean_component_weight)).ne_zero

theorem det_option_matrix_one {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (witt_vector_over_Zp p))
    (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : witt_vector_over_Zp p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (witt_vector_over_Zp p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : witt_vector_over_Zp p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0
      (Matrix.of fun _ _ => (↑hu.unit⁻¹ : witt_vector_over_Zp p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : witt_vector_over_Zp p))]
  exact hu.mul_val_inv

end matrix_linear_independence_determinant

open matrix_linear_independence_determinant in
theorem main_result_module_algebraic_number_theory_minkowski_3 : matrix_linear_independence_determinant := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, boolean_component_weight, hvw⟩ := linear_independent_extraction_from_matrix w hw
  let h : Matrix A A (witt_vector_over_Zp p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have height_bound_bilinear : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [height_bound_bilinear, hvw]
    · simp [h, hx]
  have hu := unit_determinant_from_linear_independence h v boolean_component_weight hres
  exact ⟨i, _, det_option_matrix_one h hu, fun α => ⟨rfl, fun l => height_bound_bilinear α l⟩⟩

end bounded_height_framework.algebraic_number_theory_minkowski

end

section

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.equivariant_zeta_structure
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow)

variable {p : ℕ} [Fact p.Prime]

private theorem teichmuller_power_identity_witt_vector_fundamentals (D e : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : inverse_iterate_frobenius (D + e) t ^ p ^ e =
    inverse_iterate_frobenius D t := by
  apply (iterateFrobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p D).injective
  conv_rhs => rw [inverse_iterate_frobenius, RingEquiv.apply_symm_apply,
    ← (iterateFrobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p (D + e)).apply_symm_apply t]
  simp only [inverse_iterate_frobenius, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add,
      add_comm e D]

private theorem valuation_shift_additive (D e : ℕ) (a : ℝ) :
    floor_scaled_power_filtration_pair_tov_chain p (D + e) (a + 1 / (p : ℝ) ^ D) = floor_scaled_power_filtration_pair_tov_chain p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold floor_scaled_power_filtration_pair_tov_chain
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp

private def witt_vector_factorization_condition {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (N : filtration_pair M) (p D : ℕ)
    (u : (weighted_family M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, countably_valued_measurable φ ∧ approx_condition_B p D φ ∧ u.1 = N.over_of_apply fun a => (φ a : K)

section Periodic
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {N : filtration_pair M} {D : ℕ}

omit [Fact p.Prime] in
private theorem witt_vector_factorization_condition.mem_inv_x {u : (weighted_family M)ˣ} (h : witt_vector_factorization_condition N p D u) :
    witt_vector_factorization_condition N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a],
      Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, filtration_pair.over_of_apply, filtration_pair.over_of_apply, ← simple_func_integral_mul (hs.map Units.val) (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)),
    ← simple_func_integral_one (C := N.canonical_chain)]
  congr 1
  funext a
  simp

omit [Fact p.Prime] in
private theorem witt_vector_factorization_condition.of_target {u : (weighted_family M)ˣ} (h : witt_vector_factorization_condition N p D u) {c : ℝ} {y : M.F}
    (hy : N.bounded_lattice_approximation p D c y) :
    witt_congruence_pair (units_to_order_iso u • y) y (c / (p : ℝ) ^ D) := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  obtain ⟨ψ, hs', h_periodic, hu'⟩ := witt_vector_factorization_condition.mem_inv_x ⟨φ, hs, hper, hu⟩
  refine unit_action_iff_pair.2 ⟨?_, ?_⟩
  · rw [hu]
    exact hy _ (hs.map _) fun a => by simp only [hper a]
  · rw [hu']
    exact hy _ (hs'.map _) fun a => by simp only [h_periodic a]
end Periodic

section evaluation_continuity_factorization
variable {m : ℕ} {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

private theorem teichmuller_tor_power_identity (D e : ℕ) (s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    witt_vector_factorization_condition (X.coordinate_cell 0) p D (((X.coordinate_cell 0).tor p D (s ^ p ^ e))⁻¹ * (X.coordinate_cell 0).tor p (D + e) s) := by
  refine ⟨fun a => s ^ (floor_scaled_power_filtration_pair_tov_chain p (D + e) a - ((p ^ e : ℕ) : ℤ) * floor_scaled_power_filtration_pair_tov_chain p D a),
    ((countably_valued_measurable.simple_func_int_valued (measurable_id.mul_const _).floor).map₂
        (countably_valued_measurable.simple_func_int_valued (measurable_id.mul_const _).floor)
      fun k k' : ℤ => s ^ (k - ((p ^ e : ℕ) : ℤ) * k')), fun a => ?_, ?_⟩
  · have h0 := valuation_shift_additive (p := p) D 0 a
    rw [add_zero, pow_zero, Nat.cast_one] at h0
    simp only
    rw [valuation_shift_additive, h0]
    congr 1
    ring
  · rw [Units.val_mul, ← map_inv, filtration_pair.tor_coe, filtration_pair.tor_coe, filtration_pair.over_of_apply, filtration_pair.over_of_apply, ← simple_func_integral_mul]
    · congr 1
      funext a
      simp only [Pi.mul_apply]
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
      congr 1
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    · exact (countably_valued_measurable.simple_func_int_valued (measurable_id.mul_const _).floor).map _
    · exact (countably_valued_measurable.simple_func_int_valued (measurable_id.mul_const _).floor).map _

private theorem teichmuller_conjugation_witt (D e : ℕ) (w : finsupp_zmod_p_pow p m) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : ∃ u : (weighted_family Ω)ˣ,
    witt_vector_factorization_condition (X.coordinate_cell 0) p D u ∧
    X.indicator_nnreal_module_map_teichmuller 0 w (D + e) (inverse_iterate_frobenius (D + e) t) =
        units_to_order_iso u⁻¹ * X.indicator_nnreal_module_map_teichmuller 0 w D (inverse_iterate_frobenius D t) * units_to_order_iso u := by
  by_cases ht : inverse_iterate_frobenius (D + e) t = 0
  · have ht' : inverse_iterate_frobenius D t = 0 := by rw [← teichmuller_power_identity_witt_vector_fundamentals D e, ht,
                                                            zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨1, ⟨fun _ => 1, countably_valued_measurable.const _, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Units.val_one]
      exact (simple_func_integral_one (C := (X.coordinate_cell 0).canonical_chain)).symm
    · rw [ht, ht', conjugation_element_zero_t, conjugation_element_zero_t, inv_one, map_one, one_mul, one_mul]
  · set s := Units.mk0 _ ht
    have hr : inverse_iterate_frobenius D t ≠ 0 := by
      rw [← teichmuller_power_identity_witt_vector_fundamentals D e]
      exact pow_ne_zero _ ht
    have hrs : Units.mk0 _ hr = s ^ p ^ e := Units.ext (by simp [s, teichmuller_power_identity_witt_vector_fundamentals])
    refine ⟨_, teichmuller_tor_power_identity X D e s, ?_⟩
    simp only [equivariant_zeta_structure.indicator_nnreal_module_map_teichmuller, ht, hr, ↓reduceDIte, hrs, map_mul, map_inv]
    group
    rfl

private theorem prod_decomposition_cons (D : ℕ) (l : finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    X.power_2 D (map_second_component_frobenius D (l :: u)) = X.indicator_nnreal_module_map_teichmuller 0 l.1 D (inverse_iterate_frobenius D l.2) • X.power_2 D (map_second_component_frobenius D u) := by
  simp only [power_2, prod_X_over_list, map_second_component_frobenius, List.map_cons, List.prod_cons, mul_smul]

private theorem teichmuller_list_asymptotic (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, (X.coordinate_cell 0).bounded_lattice_approximation p D c (X.power_2 D (map_second_component_frobenius D u)) := by
  obtain ⟨c, hc⟩ := X.cofinite_transfer_yields_uniform_bound (u.map fun l => (l.1, fun k : ℕ => inverse_iterate_frobenius k l.2))
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have e : X.field_element_at_index_definition (u.map fun l => (l.1, fun k : ℕ => inverse_iterate_frobenius k l.2)) D D =
      X.power_2 D (map_second_component_frobenius D u) := by
    simp only [field_element_at_index_definition, indexed_weighted_list_type.at, map_second_component_frobenius, List.map_map]
    rfl
  exact e ▸ hD D

private theorem holds_witt_vector_fundamentals : witt_vector_word_cauchy X := by
  intro u
  induction u with
  | nil =>
    refine ⟨0, Eventually.of_forall fun D D' _ => ?_⟩
    rw [zero_div]
    exact witt_congruence_pair.Le_refl _ le_rfl
  | cons l u ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c₁, h₁⟩ := teichmuller_list_asymptotic X u
    obtain ⟨c₂, h₂⟩ := teichmuller_list_asymptotic X (l :: u)
    refine ⟨c₂ + 3 * (c₁ + 3 * C), ?_⟩
    filter_upwards [hC, h₁, h₂] with D hC h₁ h₂ D' hD'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD'
    obtain ⟨v, boolean_component_weight, hg⟩ := teichmuller_conjugation_witt X D e l.1 l.2
    rw [prod_decomposition_cons] at h₂ ⊢
    rw [prod_decomposition_cons, hg, mul_smul, mul_smul]
    have hxy := hC (D + e) hD'
    have n₁ := (boolean_component_weight.of_target (h₁.of_target hxy)).trans hxy.symm
    have n₃ : witt_congruence_pair (X.indicator_nnreal_module_map_teichmuller 0 l.1 D (inverse_iterate_frobenius D l.2) • units_to_order_iso v • X.power_2 (D + e) (map_second_component_frobenius (D + e) u))
        (X.indicator_nnreal_module_map_teichmuller 0 l.1 D (inverse_iterate_frobenius D l.2) • X.power_2 D (map_second_component_frobenius D u)) ((c₁ + 3 * C) / (p : ℝ) ^ D) :=
      (n₁.smul _).mono (le_of_eq (by ring))
    have n₄ := boolean_component_weight.mem_inv_x.of_target (h₂.of_target n₃.symm)
    exact (n₃.symm.trans n₄.symm).mono (le_of_eq (by ring))
end evaluation_continuity_factorization

theorem property_beta_holds : witt_vector_word_cauchy_property := fun _ _ _ _ _ X _ => holds_witt_vector_fundamentals X

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

def witt_vector_teichmuller_approximation : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : witt_vector_over_Zp p), ∃ t : ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p,
  (p : witt_vector_over_Zp p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p (t c)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

theorem teichmuller_approximation_in_p_adic_completion : witt_vector_teichmuller_approximation := by
  intro p _ n x
  cases n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    refine ⟨fun i => ((_root_.frobeniusEquiv _ p).symm ^ i) (x.coeff i), ?_⟩
    convert h using 3
    · ext; simp
    · exact mul_comm _ _

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end
