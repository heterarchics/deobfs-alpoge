import Proofs.support_weight_truncation
import Proofs.valuation_degree_bounds
import Proofs.alg_hom_submodule_implication

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial hilbert_nullstellensatz_core hilbert_nullstellensatz_core.submodule_weight_bounds

namespace witt_vector_ideal_membership
variable {ι κ φ : Type} {m s k : ℕ} {τ : ι → ℝ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem p_adic_val_times_p_pow_m {L : Type} (v : tree_node_tree_pullback_submodule fun _ : L => m + 1) : monomial_weight p v * (p : ℝ) ^ m = (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [monomial_weight]
  field_simp
  ring

theorem scaled_val_eq_witt_coeff (a : grid_index_type fun _ : index_type_v1 ι φ s => m + 1) :
    dual_vector_sum_formula p (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) a * (p : ℝ) ^ m = indicator_nonneg_real p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [dual_vector_sum_formula, indicator_nonneg_real]
  | add a b ha hb => rw [support_sum_bound_add, add_mul, ha, hb, indicator_nonneg_real, indicator_nonneg_real, indicator_nonneg_real, map_add, Nat.cast_add]
  | single v c =>
    have e : real_weight_function_witt_vector_weight_filtration (m + 1) k τ v.1.1 = nat_weight_function (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [real_weight_function_witt_vector_weight_filtration, nat_weight_function]
    rw [witt_filtration_valuation_bound.witt_vector_single_valuation, indicator_nonneg_real, Finsupp.weight_single, mul_assoc, mul_assoc, p_adic_val_times_p_pow_m, e, smul_eq_mul]
    push_cast
    rfl

theorem membership_equiv_scaled_bound {N : ℕ} {F : computable_with_exp_bound K fun _ : index_type_v1 ι φ s => m + 1} :
    F ∈ support_bounded_submodule p K (m + 1) k τ N ↔ F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  show indicator_nonneg_real p (m + 1) k τ a ≤ N ↔ dual_vector_sum_formula p _ a ≤ _
  rw [le_div_iff₀ hp, scaled_val_eq_witt_coeff, Nat.cast_le]

theorem Frobenius_preserves_ideal_membership {N : ℕ} {T : computable_with_exp_bound K fun _ : index_type_v1 ι φ s => m + 1} (h : T ∈ support_exact_submodule p K (m + 1) k τ N) :
    specialized_aeval K (m + 1) m.succ_pos T ∈ support_bounded_submodule p K (m + 1) k τ N := by
  classical
  have key := (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => m + 1) =>
      ((nat_weight_function (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).aeval_in_filtered_ring_exact_weight (valuation_weight_filtration.constant_in_weight_filtration_zero _)
    (fun v => ((nat_weight_function (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => specialized_aeval K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [specialized_aeval, aeval_X]
      split_ifs
      · exact valuation_weight_filtration.weight_filtration_monotone _ (Int.natCast_nonneg _) (valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.one _)
      · exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration _ v)
    fun a ha => by rw [valuation_weight_filtration.weight_nat_to_int_cast]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => specialized_aeval K (m + 1) m.succ_pos (X v)) T = specialized_aeval K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := valuation_weight_filtration.weight_filtration_mem_iff.1 (e ▸ key) a ha
  rw [valuation_weight_filtration.weight_nat_to_int_cast] at this
  exact Int.ofNat_le.1 this

variable [Fintype κ] [DecidableEq κ]

def finset_inr_embedding (κ : Type) [Fintype κ] : Finset (κ ⊕ κ) := Finset.univ.map Function.Embedding.inr

theorem eval_inl_inr_ideal_membership {x : ℝ} {B : computable_with_exp_bound K fun _ : κ => m + 1} (h : B ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 x) :
    ev K _ (fun i => teichm_ller_lift p (fun _ : κ ⊕ κ => m + 1) K (.inl i) * teichm_ller_lift p (fun _ : κ ⊕ κ => m + 1) K (.inr i)) B ∈
      weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K (indicator_function_graded_ideal_witt_constructions (finset_inr_embedding κ)) 1 ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((2 : ℕ) * x) := by
  refine ⟨submodule_weight_bounds.alg_hom_maps_into_submodule _ fun a ha => ?_, witt_filtration_valuation_bound.eval_maps_valuation_set (fun _ => le_rfl) (fun i => ?_) h.2⟩
  · have hi : ∀ y : κ ⊕ κ, valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector (fun _ : κ ⊕ κ => m + 1) K (m + 1) (finset_inr_embedding κ) (0 : main_hypothesis_structure_valuation_geometric_conditions_2 p _ K))
        (if y ∈ finset_inr_embedding κ then -1 else 0) m (teichm_ller_lift p (fun _ : κ ⊕ κ => m + 1) K y) := fun y => by
      have := coeff_neg_pow_eval (dep := fun _ : κ ⊕ κ => m + 1) (K := K) (n := m + 1) (finset_inr_embedding κ) (0 : main_hypothesis_structure_valuation_geometric_conditions_2 p _ K) y
        (Nat.lt_succ_self m)
      simpa [main_hypothesis_structure_valuation_geometric_conditions_2.map] using this
    have h1 := witt_filtration_valuation_bound.evaluation_monomial_membership_witt_filtration_valuation_bound (dep := fun _ : κ ⊕ κ => m + 1) (fun _ => le_rfl)
      (fun i => ((hi (.inl i)).mul (hi (.inr i))).approx_eq_gamma (by simp [finset_inr_embedding])) a
    rw [teichmuller_zero_is_identity_graded_ideal_witt_constructions, AlgHom.id_apply] at h1
    exact mem_closed_superlevel_iff.2 fun b hb => (mem_closed_superlevel_iff.1 h.1 a ha).trans (mem_closed_superlevel_iff.1 h1 b hb)
  · exact ((graded_ideal_coefficient_property (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inl i) m).mul
      (graded_ideal_coefficient_property (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inr i) m)).approx_eq_gamma (by simp)

theorem evaluation_of_sl2_at_point {b : main_hypothesis_structure_valuation_geometric_conditions_2 p κ (computable_with_exp_bound K fun _ : index_type_v1 ι φ s => m + 1)}
    {r : main_hypothesis_structure_valuation_geometric_conditions_2 p (index_type_v2 κ φ s) (computable_with_exp_bound K fun _ : index_type_v1 ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ} (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ support_bounded_submodule p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : grid_index_type (fun _ : index_type_v1 ι φ s => m + 1) | ∀ v, a v ≠ 0 → v.1.1 = zero_label ∧ 0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ support_exact_submodule p K (m + 1) k τ (e i * p ^ j))
    (a : grid_index_type fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : computable_with_exp_bound K fun _ : index_type_v1 ι φ s => m + 1) (a' : grid_index_type fun _ : index_type_v2 κ φ s => m + 1),
      ev K _ (Sum.elim b fun i => WittVector.map (specialized_aeval K (m + 1) m.succ_pos).toRingHom (r (.inl i))) (monomial a 1) =
        specialized_aeval K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ support_exact_submodule p K (m + 1) k τ N ∧ dual_vector_sum_formula p 1 a' = dual_vector_sum_formula p (indicator_function_graded_ideal_witt_constructions (finset_inr_embedding κ)) a ∧
      (N : ℝ) ≤ c * dual_vector_sum_formula p 1 a * (p : ℝ) ^ m ∧
      β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) (m * dual_vector_sum_formula p 1 a) ∧ β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (m * dual_vector_sum_formula p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : index_type_v1 ι φ s → ℝ) {x : ℝ}, 0 ≤ x → (1 : computable_with_exp_bound K fun _ : index_type_v1 ι φ s => m + 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω x :=
    fun ω x hx => monotone_submodule_weight_bounds hx (by simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0)
  have one' : ev K (fun _ : index_type_v2 κ φ s => m + 1) r (monomial 0 1) ∈ support_exact_submodule p K (m + 1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure (Set.range fun v => (Finsupp.single v 1 : grid_index_type fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [dual_vector_sum_formula], by simp [dual_vector_sum_formula], one _ (by simp [dual_vector_sum_formula]), one _ (by simp [dual_vector_sum_formula])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, ratio_bilinear_derivation_difference, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2⟩ := hx
    obtain ⟨N', β', a'', f1, f2, parametric_hypotheses_imply_cardinality_bound, pair_four_eq_and, pair_five_eq_ex, G_property_6⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ), (monomial (u + v) 1 : MvPolynomial σ K) = monomial u 1 * monomial v 1 :=
      fun u v => by rw [MvPolynomial.monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := support_mul_decomposition hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 boolean_component_weight))
    · rw [support_sum_bound_add, support_sum_bound_add, ratio_bilinear_derivation_difference, parametric_hypotheses_imply_cardinality_bound]
    · rw [support_sum_bound_add, Nat.cast_add]
      linarith
    · rw [support_sum_bound_add, mul_add]
      exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 bounded_height_and_index_main_implication pair_five_eq_ex
    · rw [support_sum_bound_add, mul_add]
      exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 nonzero_weight_existence_main_implication_chains_2 G_property_6
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := p_adic_val_times_p_pow_m (p := p) v
    have h0 := (weight_positive_graded_ideal_witt_constructions (p := p) v).le
    simp only [witt_filtration_valuation_bound.witt_vector_single_valuation v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : computable_with_exp_bound K fun _ : κ ⊕ κ => m + 1) = X v from rfl, ev_X_eq_coeff]
    generalize boolean_component_weight : monomial_weight p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := membership_equiv_scaled_bound.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [dual_vector_sum_formula, indicator_function_graded_ideal_witt_constructions, finset_inr_embedding],
        by rw [Nat.cast_zero]; positivity, h1,
        mem_closed_sublevel_iff.2 fun z hz => le_trans (le_of_eq ?_) (mem_closed_sublevel_iff.1 h1 z hz)⟩
      simp only [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : tree_node_tree_pullback_submodule fun _ : index_type_v2 κ φ s => m + 1, w.1 = (.inl i, j) := ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have embed_torsion : ev K (fun _ : index_type_v2 κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) = (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : computable_with_exp_bound K fun _ : index_type_v2 κ φ s => m + 1) = X w from rfl, ev_X_eq_coeff, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [embed_torsion, mul_one]; rfl, embed_torsion ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [witt_filtration_valuation_bound.witt_vector_single_valuation, ← boolean_component_weight]
        simp [indicator_function_graded_ideal_witt_constructions, finset_inr_embedding, monomial_weight, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end witt_vector_ideal_membership
open witt_vector_ideal_membership

theorem main_result_assembly_witt_vector_weight_filtration (hH : main_truncation_properties) (hΦ : ghost_map_properties_witt_vector_weight_filtration_2) (hB : coeff_support_intersection) (hP : wit_poly_coefficient_identity) (hR : wit_poly_support_bound_witt_vector_weight_filtration_2) : ghost_map_degree_estimate := by
  classical
  intro ι κ φ _ _ _ n s k hn four_element_fin_vector τ ρ u p _ hτ hρ
  rintro _ ⟨B, b_le_approximation, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι φ (m + 1) s k hn τ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
  have h_tau_coeff_bound := fun l => valuation_degree_coefficient_bounds.tau_coefficient_quadratic_bound (m + 1) k τ l (hτ l).2
  obtain ⟨dA, da_exists⟩ := (hΦ ι φ (m + 1) s k hn τ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) A).2.2.1 k (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (mem_closed_sublevel_iff.2 fun a ha => (weighted_sum_monotone_in_weights (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (h_tau_coeff_bound l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hA a ha) (Nat.cast_nonneg _))
        simp only [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := evaluation_of_sl2_at_point (r := combined_aeval_witt (s := s) p (m + 1) k τ ρ u) (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (valuation_degree_coefficient_bounds.weighted_degree_bound_valuation_degree_coefficient_bounds _ (ρ i) _ h_tau_coeff_bound).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i => hB ι φ (m + 1) s k τ p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (max_poly_weight (node_ceil_bound (m + 1) k τ) (ρ i))) (hR ι κ φ (m + 1) s k τ ρ u p)
  have phi := hP ι κ φ (m + 1) s k hn τ ρ u p
  have lemma_nat_inequality : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤ degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k := by
    have power_2 : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := power_2 4 (by norm_num)
    have h3 := power_2 3 (by norm_num)
    have h4 := power_2 1 (by norm_num)
    rw [degree_bound_coefficient_witt_vector_weight_filtration, count_bound_formula]
    nlinarith
  have sigma_tendsto_at_top : 2 * k ≤ scaled_k_pow8 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [scaled_k_pow8]
    omega
  generalize witt_algebra_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) k τ = Φ at dA da_exists phi ⊢
  generalize hz : (Sum.elim (fun i => witt_frobenius_correction_poly (ι := ι) (φ := φ) (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1)
    (max_poly_weight (node_ceil_bound (m + 1) k τ) (ρ i))) fun i => WittVector.map (specialized_aeval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) m.succ_pos).toRingHom
      (combined_aeval_witt (s := s) p (m + 1) k τ ρ u (.inl i))) = z at fac
  have e : Φ (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (aeval_witt_hom p (m + 1) ρ) B) = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun i => teichm_ller_lift p (fun _ : κ ⊕ κ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inl i) *
        teichm_ller_lift p (fun _ : κ ⊕ κ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (.inr i)) B) := by
    rw [ev_map_commute, ev_map_commute]
    refine DFunLike.congr_fun (ev_truncate_congruence fun i => ?_) B
    have t := fun y => truncate_map_ev_teichmuller (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := valuation_weight_filtration.witt_truncate_eq_iff.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (aeval (modified_weight_function_witt_vector_weight_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1)) (hom (s := s) (node_ceil_bound (m + 1) k τ) (max_poly_weight (node_ceil_bound (m + 1) k τ) (ρ i)) (ρ i))) :=
      valuation_weight_filtration.witt_truncate_eq_iff.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [main_hypothesis_structure_valuation_geometric_conditions_2.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_v1 ι φ s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k) ∧ specialized_shifted_monomial_map p _ (m + 1) k hn τ (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k) (X * Φ A) ∈
        evaluation_submodule_bounded_height_framework p _ (m + 1) (scaled_k_pow8 k) (combined_aeval_witt (s := s) p (m + 1) k τ ρ u) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k : ℝ)) :=
    ⟨(weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k) ⊓ (evaluation_submodule_bounded_height_framework p _ (m + 1) (scaled_k_pow8 k) (combined_aeval_witt (s := s) p (m + 1) k τ ρ u) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k : ℝ))).comap ({
        toFun := specialized_shifted_monomial_map p _ (m + 1) k hn τ (degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k)
        map_add' := fun F G => (law _ 0 F G).2.2.1
        map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← morphism_evaluation_at_points, e]
  refine submodule_weight_bounds.alg_hom_maps_into_submodule _ fun a ha => ?_
  have lo := mem_closed_superlevel_iff.1 (eval_inl_inr_ideal_membership b_le_approximation).1 a ha
  have hi := mem_closed_sublevel_iff.1 (eval_inl_inr_ideal_membership b_le_approximation).2 a ha
  obtain ⟨N, β, a', e1, e2, ratio_bilinear_derivation_difference, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have drop_first_var_aeval : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 bounded_rational_projection_from_linear_map).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have norm_of_two_eq_half := mul_le_mul_of_nonneg_left hi m0
  have param_constraints := (Nat.cast_le (α := ℝ)).2 lemma_nat_inequality
  have q_bracket_bound : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have pm_identity : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 norm_of_two_eq_half param_constraints dA da_exists hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have degree_triple : (N' : ℝ) / (p : ℝ) ^ m = degree_bound_coefficient_witt_vector_weight_filtration (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have period_matrix_col0 := Frobenius_preserves_ideal_membership e2
  have between_points_inequality : β * Φ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) (N' / (p : ℝ) ^ m) := monotone_submodule_weight_bounds (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 bounded_height_and_index_main_implication dA)
  rw [morphism_evaluation_at_points, e1, mul_assoc]
  refine ⟨monotone_submodule_weight_bounds (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (membership_equiv_scaled_bound.1 period_matrix_col0) between_points_inequality), ?_⟩
  rw [specialized_shifted_monomial_map, Nat.add_sub_cancel, hN', (law N N' _ _).1 period_matrix_col0 (membership_equiv_scaled_bound.2 between_points_inequality), (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨mem_closed_superlevel_iff.2 fun x hx => ?_, mem_closed_sublevel_iff.2 fun x hx => ?_⟩, rfl⟩
    (monotone_submodule_weight_bounds ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 nonzero_weight_existence_main_implication_chains_2 da_exists)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), ratio_bilinear_derivation_difference]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), ratio_bilinear_derivation_difference]
    refine ((weighted_sum_monotone_in_weights (fun l => ?_) a).trans hi).trans (by exact_mod_cast sigma_tendsto_at_top)
    unfold indicator_function_graded_ideal_witt_constructions
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

theorem final_conclusion_from_main_hypotheses : main_theorem_hypotheses_witt_vector_weight_filtration := fun hH hΦ hB _ hP hR => main_result_assembly_witt_vector_weight_filtration hH hΦ hB hP hR

end bounded_height_framework.E.diophantine_approximation_main_5
