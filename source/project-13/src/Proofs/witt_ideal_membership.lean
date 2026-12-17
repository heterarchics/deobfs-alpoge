import Proofs.witt_vector_frobenius_4
import Proofs.basis_index_decay_formula
import Proofs.alg_hom_submodule_membership

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial hilbert_nullstellensatz_core hilbert_nullstellensatz_core.submodule_weight_bounds

namespace witt_vector_ideal_membership
variable {ι κ φ : Type} {m s k : ℕ} {τ : ι → ℝ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem power_identity_witt_vector_ideal_membership {L : Type} (v : tree_node_tree_pullback_submodule fun _ : L => m + 1) : monomial_weight p v * (p : ℝ) ^ m =
    (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [monomial_weight]
  field_simp
  ring

theorem weighted_power_identity (a : grid_index_type fun _ : index_type_v1 ι φ s => m + 1) :
    degree_2 p (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) a * (p : ℝ) ^ m = indicator_at_offset p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [degree_2, indicator_at_offset]
  | add a b ha hb => rw [weighted_sum_additive_in_finsupp, add_mul, ha, hb, indicator_at_offset, indicator_at_offset, indicator_at_offset, map_add, Nat.cast_add]
  | single v c =>
    have e : real_weight_function_witt_vector_weight_filtration (m + 1) k τ v.1.1 = nat_weight_function (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [real_weight_function_witt_vector_weight_filtration, nat_weight_function]
    rw [witt_filtration_valuation_bound.witt_vector_single_valuation, indicator_at_offset, Finsupp.weight_single, mul_assoc, mul_assoc, power_identity_witt_vector_ideal_membership, e,
        smul_eq_mul]
    push_cast
    rfl

theorem membership_equiv_scaled_bound {N : ℕ} {F : computable_with_exp_bound K fun _ : index_type_v1 ι φ s => m + 1} :
    F ∈ support_bounded_submodule p K (m + 1) k τ N ↔ F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  show indicator_at_offset p (m + 1) k τ a ≤ N ↔ degree_2 p _ a ≤ _
  rw [le_div_iff₀ hp, weighted_power_identity, Nat.cast_le]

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

theorem ev_mul_coeff_bound {x : ℝ} {B : computable_with_exp_bound K fun _ : κ => m + 1} (h : B ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 x) :
    ev K _ (fun i => teichm_ller_lift p (fun _ : κ ⊕ κ => m + 1) K (.inl i) * teichm_ller_lift p (fun _ : κ ⊕ κ => m + 1) K
        (.inr i)) B ∈
      weight_ge_submodule_graded_ideal_witt_constructions_2 p _ K (indicator_function_graded_ideal_witt_constructions (finset_inr_embedding κ)) 1 ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((2 : ℕ) * x) := by
  refine ⟨submodule_weight_bounds.alg_hom_preserves_submodule_membership _ fun a ha => ?_, witt_filtration_valuation_bound.ev_general_bound (fun _ => le_rfl) (fun i => ?_) h.2⟩
  · have hi : ∀ y : κ ⊕ κ, valuation_weight_filtration.coeff_in_filter_scaled (twisted_ideal_by_witt_vector (fun _ : κ ⊕ κ => m + 1) K (m + 1) (finset_inr_embedding κ)
        (0 : tree_lift_data p _ K))
        (if y ∈ finset_inr_embedding κ then -1 else 0) m (teichm_ller_lift p (fun _ : κ ⊕ κ => m + 1) K y) := fun y => by
      have := coeff_neg_pow_eval (dep := fun _ : κ ⊕ κ => m + 1) (K := K) (n := m + 1) (finset_inr_embedding κ)
          (0 : tree_lift_data p _ K) y
        (Nat.lt_succ_self m)
      simpa [tree_lift_data.map] using this
    have h1 := witt_filtration_valuation_bound.evaluation_monomial_membership_witt_filtration_valuation_bound (dep := fun _ : κ ⊕ κ => m + 1) (fun _ => le_rfl)
      (fun i => ((hi (.inl i)).mul (hi (.inr i))).approx_eq_gamma (by simp [finset_inr_embedding])) a
    rw [teichmuller_zero_is_identity_graded_ideal_witt_constructions, AlgHom.id_apply] at h1
    exact mem_closed_superlevel_iff.2 fun b hb => (mem_closed_superlevel_iff.1 h.1 a ha).trans (mem_closed_superlevel_iff.1 h1 b hb)
  · exact ((graded_ideal_coefficient_property (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inl i) m).mul
      (graded_ideal_coefficient_property (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inr i) m)).approx_eq_gamma
          (by simp)

theorem evaluation_of_sl2_at_point {b : tree_lift_data p κ (computable_with_exp_bound K fun _ : index_type_v1 ι φ s => m + 1)}
    {r : tree_lift_data p (index_type_v2 κ φ s) (computable_with_exp_bound K fun _ : index_type_v1 ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ} (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ support_bounded_submodule p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : grid_index_type (fun _ : index_type_v1 ι φ s => m + 1) | ∀ v, a v ≠ 0 → v.1.1 = zero_label ∧
          0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ support_exact_submodule p K (m + 1) k τ (e i * p ^ j))
    (a : grid_index_type fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : computable_with_exp_bound K fun _ : index_type_v1 ι φ s => m + 1) (a' : grid_index_type fun _ : index_type_v2 κ φ s => m + 1),
      ev K _ (Sum.elim b fun i => WittVector.map (specialized_aeval K (m + 1) m.succ_pos).toRingHom
          (r (.inl i))) (monomial a 1) =
        specialized_aeval K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ support_exact_submodule p K (m + 1) k τ N ∧ degree_2 p 1 a' = degree_2 p (indicator_function_graded_ideal_witt_constructions (finset_inr_embedding κ)) a ∧
      (N : ℝ) ≤ c * degree_2 p 1 a * (p : ℝ) ^ m ∧
      β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (real_weight_function_witt_vector_weight_filtration (m + 1) k τ) (m * degree_2 p 1 a) ∧ β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (m * degree_2 p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : index_type_v1 ι φ s → ℝ) {x : ℝ}, 0 ≤ x →
      (1 : computable_with_exp_bound K fun _ : index_type_v1 ι φ s => m + 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω x :=
    fun ω x hx => monotone_submodule_weight_bounds hx (by simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Q := 0) (γ := x) (p := p) (ω := ω)
                                                             (Submodule.zero_mem _) 0)
  have one' : ev K (fun _ : index_type_v2 κ φ s => m + 1) r (monomial 0 1) ∈ support_exact_submodule p K (m + 1) k τ 0 :=
      fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure (Set.range fun v =>
      (Finsupp.single v 1 : grid_index_type fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [degree_2], by simp [degree_2], one _ (by simp [degree_2]),
              one _ (by simp [degree_2])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2⟩ := hx
    obtain ⟨N', β', a'', f1, f2, parametric_hypotheses_imply_cardinality_bound, pair_four_eq_and, pair_five_eq_ex, G_property_6⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ), (monomial (u + v) 1 : MvPolynomial σ K) =
        monomial u 1 * monomial v 1 :=
      fun u v => by rw [MvPolynomial.monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := support_mul_decomposition hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 boolean_component_weight))
    · rw [weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, eval_rename_sum_inr_eq_aeval_map, parametric_hypotheses_imply_cardinality_bound]
    · rw [weighted_sum_additive_in_finsupp, Nat.cast_add]
      linarith
    · rw [weighted_sum_additive_in_finsupp, mul_add]
      exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 bounded_height_and_index_main_implication pair_five_eq_ex
    · rw [weighted_sum_additive_in_finsupp, mul_add]
      exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 nonzero_weight_existence_main_implication_chains_2 G_property_6
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := power_identity_witt_vector_ideal_membership (p := p) v
    have h0 := (weight_positive_graded_ideal_witt_constructions (p := p) v).le
    simp only [witt_filtration_valuation_bound.witt_vector_single_valuation v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : computable_with_exp_bound K fun _ : κ ⊕ κ => m + 1) = X v from rfl, ev_coeff_at_X]
    generalize boolean_component_weight : monomial_weight p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := membership_equiv_scaled_bound.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [degree_2, indicator_function_graded_ideal_witt_constructions, finset_inr_embedding],
        by rw [Nat.cast_zero]; positivity, h1,
        mem_closed_sublevel_iff.2 fun z hz => le_trans (le_of_eq ?_) (mem_closed_sublevel_iff.1 h1 z hz)⟩
      simp only [degree_2, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : tree_node_tree_pullback_submodule fun _ : index_type_v2 κ φ s => m + 1, w.1 = (.inl i, j) :=
          ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have embed_torsion : ev K (fun _ : index_type_v2 κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) =
          (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : computable_with_exp_bound K fun _ : index_type_v2 κ φ s => m + 1) = X w from rfl,
            ev_coeff_at_X, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [embed_torsion, mul_one]; rfl, embed_torsion ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [witt_filtration_valuation_bound.witt_vector_single_valuation, ← boolean_component_weight]
        simp [indicator_function_graded_ideal_witt_constructions, finset_inr_embedding, monomial_weight, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end witt_vector_ideal_membership
open witt_vector_ideal_membership

end bounded_height_framework.E.diophantine_approximation_main_5

end

end

noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial valuation_weight_filtration

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

def bounded_support_set (N : ℤ) : Set (grid_index_type (fun _ : index_type_v1 ι φ s => n)) :=
  {a | (indicator_at_offset p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = zero_label ∧ 0 < v.1.2}

def weight_filtration_witt_vector_weight_filtration : step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) where
  F N := (restrictSupport K (bounded_support_set (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    classical
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
    intro a ha
    have h0 : a = 0 := by
      by_contra h
      exact (mem_support_iff.1 ha) (by rw [coeff_one, if_neg (Ne.symm h)])
    subst h0
    refine ⟨by simp [indicator_at_offset], fun v boolean_component_weight => absurd rfl boolean_component_weight⟩
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff] at ha hb ⊢
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := support_mul_decomposition hc
    obtain ⟨moller_column_decomposition, modular_difference_expression_derivative⟩ := ha hd
    obtain ⟨he1, e2_intertwining⟩ := hb he
    refine ⟨?_, fun v boolean_component_weight => ?_⟩
    · have : indicator_at_offset p n k τ (d + e) = indicator_at_offset p n k τ d + indicator_at_offset p n k τ e := by
        unfold indicator_at_offset; exact map_add _ d e
      rw [this]; push_cast; exact add_le_add moller_column_decomposition he1
    · rw [Finsupp.add_apply] at boolean_component_weight
      by_cases h : d v = 0
      · exact e2_intertwining v (by rw [h, zero_add] at boolean_component_weight; exact boolean_component_weight)
      · exact modular_difference_expression_derivative v h

variable {p K n k τ}

theorem mem_f_iff_support {N : ℤ} {x : computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)} :
    x ∈ (weight_filtration_witt_vector_weight_filtration p K n k τ).F N ↔ ∀ a ∈ x.support,
        a ∈ bounded_support_set (ι := ι) (φ := φ) (s := s) p n k τ N := by
  show x ∈ (restrictSupport K _).toAddSubgroup ↔ _
  rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h a ha => h ha, fun h a ha => h a ha⟩

theorem witt_vector_field_monotone : Monotone (weight_filtration_witt_vector_weight_filtration (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy z hz
  rw [mem_f_iff_support] at hz ⊢
  intro a ha
  exact ⟨(hz a ha).1.trans hxy, (hz a ha).2⟩

theorem filtration_zero_level (m : ℕ) (c : ℤ) :
    coeff_in_filter_scaled (weight_filtration_witt_vector_weight_filtration (ι := ι) (φ := φ) (s := s) p K n k τ) 0 m
                           (c : WittVector p (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n))) := by
  have e : (c : WittVector p (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n))) = card_le_pow_self p ℤ _ (c : WittVector p ℤ) := by
    rw [valuation_weight_filtration.card_le_pow_self, map_intCast]
  classical
  rw [e]
  refine coeff_in_filter_scaled.card_le_pow_self (fun d => ?_) _
  rw [mem_f_iff_support]
  intro a ha
  have hC : algebraMap ℤ (computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) d = C (d : K) := by
    rw [eq_intCast, ← map_intCast (C : K →+* computable_with_exp_bound K (fun _ : index_type_v1 ι φ s => n)) d]
  rw [hC] at ha
  have h0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [coeff_C, if_neg (Ne.symm h)])
  subst h0
  exact ⟨by simp [indicator_at_offset], fun v boolean_component_weight => absurd rfl boolean_component_weight⟩

theorem filtration_one_level (m : ℕ) : coeff_in_filter_scaled (weight_filtration_witt_vector_weight_filtration (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m
    (witt_vector_indeterminate p K n) := by
  classical
  intro j _
  rw [witt_vector_indeterminate, WittVector.coeff_mk]
  split_ifs with h
  · rw [mem_f_iff_support]
    intro a ha
    have ha' : Finsupp.single (⟨(zero_label, j), h.2⟩ : tree_node_tree_pullback_submodule (fun _ : index_type_v1 ι φ s => n)) 1 = a := by
      by_contra kernel_nonzero
      exact (mem_support_iff.1 ha) (by erw [coeff_X', if_neg kernel_nonzero])
    subst ha'
    refine ⟨?_, fun v boolean_component_weight => ?_⟩
    · unfold indicator_at_offset
      erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [nat_weight_function, zero_label]
    · erw [Finsupp.single_apply] at boolean_component_weight
      split_ifs at boolean_component_weight with hv'
      · subst hv'; exact ⟨rfl, h.1⟩
      · exact absurd rfl boolean_component_weight
  · exact zero_mem _

theorem filtration_n_minus_one_level (m ceil_t_pow : ℕ) :
    coeff_in_filter_scaled (weight_filtration_witt_vector_weight_filtration (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) m (def_witt_binomial_series p K n ceil_t_pow) := by
  unfold def_witt_binomial_series
  refine coeff_in_filter_scaled.finsum_x fun i hi => ?_
  have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
    have := Finset.mem_range.1 hi; omega
  have house_pow_le_pow_house := ((filtration_one_level (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k)
      (τ := τ) m).pow i).mono
    witt_vector_field_monotone (δ := ((n - 1 : ℕ) : ℤ)) (by simpa using hi')
  exact ((filtration_zero_level m _).mul house_pow_le_pow_house).approx_eq_gamma (zero_add _)

end

theorem witt_frobenius_binomial_coefficient_bound : prop_witt_binomial_coeff_bound := by
  intro ι φ _ _ n s k τ p _ K _ ceil_t_pow j hj
  have h := filtration_n_minus_one_level (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k)
      (τ := τ) j ceil_t_pow j le_rfl
  rw [mem_f_iff_support] at h
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · unfold support_bounded_submodule
    rw [mem_restrictSupport_iff]
    intro a ha
    have h1 := (h a ha).1
    show indicator_at_offset p n k τ a ≤ (n - 1) * p ^ j
    exact_mod_cast h1
  · rw [mem_restrictSupport_iff]
    intro a ha
    exact (h a ha).2

end bounded_height_framework.E.diophantine_approximation_main_5

end

noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

def witt_weight_fn (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0

theorem weighted_homog_C_mul_pow {σ : Type} (w : σ → ℕ) (f : MvPolynomial σ ℤ) (e i n : ℕ)
    (hi : i ≤ n)
    (hf : IsWeightedHomogeneous w f (e * p ^ i)) :
    IsWeightedHomogeneous w (C ((p : ℤ) ^ i) * f ^ p ^ (n - i)) (e * p ^ n) := by
  have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul (hf.pow (p ^ (n - i)))
  convert h using 1
  rw [smul_eq_mul, zero_add, ← mul_assoc, mul_comm (p ^ (n - i)) e, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hi]

theorem weighted_homog_sum_range {σ : Type} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ) (e n : ℕ)
    (hf : ∀ i ≤ n, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * f i ^ p ^ (n - i))
        (e * p ^ n) := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact weighted_homog_C_mul_pow p w (f i) e i n hi' (hf i hi')

theorem wittPol_rename_weighted_homog (b c : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (witt_weight_fn p b) (rename (Prod.mk c) (wittPolynomial p ℤ n))
      ((if c = b then 1 else 0) * p ^ n) := by
  have h := weighted_homog_sum_range p (witt_weight_fn p b) (fun i => X (c, i))
      (if c = b then 1 else 0) n
    (fun i _ => by
      convert isWeightedHomogeneous_X ℤ (witt_weight_fn p b) (c, i) using 1
      simp only [witt_weight_fn]
      split_ifs <;> simp)
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow]

theorem wittMul_weighted_homog_witt_vector_weight_filtration_3 (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (witt_weight_fn p b) (WittVector.wittMul p n) (p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have log_height_div : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n))
          (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) :=
    wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) n
  have hL : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ _), bind₁_X_right]
  have hR : bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n))
      (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
      rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) := by
    rw [map_mul, bind₁_X_right, bind₁_X_right]
  rw [hL, hR, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at log_height_div
  have hA := wittPol_rename_weighted_homog p b 0 n
  have hB := wittPol_rename_weighted_homog p b 1 n
  have hAB : IsWeightedHomogeneous (witt_weight_fn p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
          (p ^ n) := by
    convert hA.mul hB using 1
    fin_cases b <;> simp
  have hS : IsWeightedHomogeneous (witt_weight_fn p b)
      (∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i)) (p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := weighted_homog_C_mul_pow p (witt_weight_fn p b) (WittVector.wittMul p i) 1 i n hi'.le
      (by rw [one_mul]; exact ih i hi')
    rwa [one_mul] at this
  have hT : IsWeightedHomogeneous (witt_weight_fn p b) (C ((p : ℤ) ^ n) * WittVector.wittMul p n)
      (p ^ n) := by
    have heq : C ((p : ℤ) ^ n) * WittVector.wittMul p n =
        rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) -
          ∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
      rw [← log_height_div]
      abel
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hAB hS
  intro m hm
  apply hT
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

end

theorem witt_multiplication_support_property_witt_vector_weight_filtration_3 : prop_witt_mul_support := by
  intro p _ j a ha b
  have hsupp : ∀ x, a x ≠ 0 → x.2 < j + 1 := by
    intro x hx
    have boolean_component_weight : x ∈ (WittVector.wittMul p j).vars :=
      (mem_vars x).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hx⟩
    have := wittStructureInt_vars p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) j boolean_component_weight
    exact Finset.mem_range.mp (Finset.mem_product.mp this).2
  refine ⟨?_, fun i hi => ?_⟩
  · have hw := wittMul_weighted_homog_witt_vector_weight_filtration_3 p b j (mem_support_iff.mp ha)
    have hsub : a.support ⊆ Finset.univ ×ˢ Finset.range (j + 1) := fun x hx =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_range.mpr (hsupp x (Finsupp.mem_support_iff.mp hx))⟩
    rw [← hw, Finsupp.weight_apply,
      Finsupp.sum_of_support_subset a hsub (fun x c => c • witt_weight_fn p b x)
          (fun _ _ => zero_smul _ _),
      Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases b <;> simp [witt_weight_fn, Fin.sum_univ_two]
  · by_contra h
    have := hsupp (b, i) h
    omega

end bounded_height_framework.E.diophantine_approximation_main_5

end
