module
public import Proofs.graded_ideal_eval_shift

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}

theorem norm_set_monotone_membership (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω' γ) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => by linarith [valuation_ring_monotone_in_bound (p := p) hω a, mem_closed_sublevel_iff.1 h a ha]

theorem weight_lt_submodule_monotone_params (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω' γ) : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  mem_open_sublevel_iff.2 fun a ha => ((valuation_ring_monotone_in_bound hω a).trans_lt (mem_open_sublevel_iff.1 h a ha)).trans_le hγ

theorem weight_lt_subset_weight_le (h : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_open_sublevel_iff.1 h a ha).le

theorem subset_inclusion (h : Q ∈ weight_eq_submodule p dep K ω γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_sublevel_iff.2 fun a ha => le_of_eq (mem_gr_bner_basis_criterion.1 h a ha)

theorem mem_filter_of_mem_larger (h : Q ∈ weight_eq_submodule p dep K ω γ) : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ :=
  mem_closed_superlevel_iff.2 fun a ha => ge_of_eq (mem_gr_bner_basis_criterion.1 h a ha)

theorem mem_of_lt_implies_mem (hγ : γ' < γ) (h : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) : Q ∈ weight_gt_submodule p dep K ω γ' :=
  mem_open_superlevel_iff.2 fun a ha => lt_of_lt_of_le hγ (mem_closed_superlevel_iff.1 h a ha)

theorem nonneg_weight_zero_membership (hω : ∀ l, 0 ≤ ω l) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 :=
  mem_closed_superlevel_iff.2 fun a _ => weighted_sum_nonneg_graded_ideal_witt_constructions hω a

theorem X_v_mem (ω : ι → ℝ) (v : tree_node_tree_pullback_submodule dep) :
    (X v : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_eq_submodule p dep K ω (ω v.1.1 * dvd_map p v) := mem_gr_bner_basis_criterion.2 fun a ha => by
  classical
  obtain rfl := Finset.mem_singleton.1
    (support_monomial_subset (s := Finsupp.single v 1) (a := (1 : K)) ha)
  rw [degree_2, Finsupp.weight_single, one_smul]

omit [Fact p.Prime] in
theorem const_mul_weight_submodule_polynomial_decomposition (τ : ℝ) (a : spanning_communicator_condition dep) : degree_2 p (fun _ => τ) a = τ * degree_2 p 1 a := by
  induction a using Finsupp.induction_linear with
  | zero => simp only [degree_2, map_zero, mul_zero]
  | add a b ha hb => simp only [degree_2, map_add] at ha hb ⊢; rw [ha, hb, mul_add]
  | single v k => simp only [degree_2, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

variable [DecidableEq ι]

theorem weight_nonneg_graded_ideal_witt_constructions (T : Finset ι) (l : ι) : 0 ≤ coefficients_small_mod_p T l := by
  by_cases hl : l ∈ T <;> simp [coefficients_small_mod_p, hl]

theorem indicator_le_one_weight_submodule_polynomial_decomposition (T : Finset ι) (l : ι) : coefficients_small_mod_p T l ≤ (1 : ι → ℝ) l := by
  unfold coefficients_small_mod_p; split_ifs <;> norm_num

theorem univ_eq_one [Fintype ι] : coefficients_small_mod_p (Finset.univ : Finset ι) = 1 :=
  funext fun l => ite_eq_left (Finset.mem_univ l)

omit [Fact p.Prime] [DecidableEq ι] in
private theorem finsupp_weight_nat_cast_and_neg (u : tree_node_tree_pullback_submodule dep → ℕ) (a : spanning_communicator_condition dep) :
    Finsupp.weight (fun v => (u v : ℤ)) a = (Finsupp.weight u a : ℤ) ∧
      Finsupp.weight (fun v => -(u v : ℤ)) a = -(Finsupp.weight u a : ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Nat.cast_add, ha.1, ha.2, hb.1, hb.2, neg_add, and_self]
  | single v k => simp [Finsupp.weight_single]

theorem mem_F_k_implies_mem {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {k : ℤ}
    (h : Q ∈ (graded_ideal_generator p dep K n T).F k) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (coefficients_small_mod_p T) (k * p / (p : ℝ) ^ n) := mem_closed_sublevel_iff.2 fun a ha => by
  have h1 := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
  rw [(finsupp_weight_nat_cast_and_neg _ a).1] at h1
  rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n), ← weight_function_finsupp_weight hn]
  gcongr; exact_mod_cast h1

theorem evaluation_in_filtration_bound {n : ℕ} (hn : ∀ l, dep l ≤ n) {T : Finset ι} {y : triplet_structure p ι K} {k : ℤ}
    (h : Q ∈ (weighted_ideal_valuation dep K n T y).F (-k)) :
    transpose_2 dep K y Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K (coefficients_small_mod_p T) (k * p / (p : ℝ) ^ n) := mem_closed_superlevel_iff.2 fun a ha => by
  have h1 := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
  rw [(finsupp_weight_nat_cast_and_neg _ a).2, neg_le_neg_iff] at h1
  rw [div_le_iff₀ (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n), ← weight_function_finsupp_weight hn]
  gcongr; exact_mod_cast h1

section point
variable {d m : ℕ}

theorem ev_monomial_mem_filter {S : Type} [CommRing S] [Algebra K S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : triplet_structure p (Fin d) S} {g : ℤ}
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled Φ g m (z l)) (I : spanning_communicator_condition (const_fin_fun d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (iterated_power_tower_bounded_height_finiteness p I l : ℤ)) := by
  refine evaluation_in_valuation_filtration Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.le_of_lt_succ hj)) ?_
  intro a ha; obtain rfl := Finset.mem_singleton.1 (by classical exact support_monomial_subset ha)
  exact (Finset.mul_sum _ _ _).ge

private theorem scaled_sum_eq (g : ℤ) (I : spanning_communicator_condition (const_fin_fun d (m + 1))) :
    ((g * ∑ l, (iterated_power_tower_bounded_height_finiteness p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * degree_2 p 1 I := by
  rw [weight_one_eval_formula, Finset.mul_sum]; push_cast
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by simp only [Pi.one_apply, const_fin_fun]; ring

theorem ev_monomial_mem (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : triplet_structure p (Fin d) (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)}
    {g : ℤ} (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep K (m + 1) T) g m (z l)) (I : spanning_communicator_condition (const_fin_fun d (m + 1)))
    (c : K) : ev K _ z (monomial I c) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (coefficients_small_mod_p T) (g * degree_2 p 1 I) :=
  scaled_sum_eq (p := p) g I ▸ mem_F_k_implies_mem hn (ev_monomial_mem_filter (Φ := graded_ideal_generator p dep K (m + 1) T)
    (valuation_weight_filtration.weighted_flag_monotone _) (fun c => valuation_weight_filtration.constant_in_flag_zero _ c) hz I c)

theorem ev_poly_mem (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : triplet_structure p (Fin d) (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)} {g : ℤ}
    (hg : 0 ≤ g) (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p dep K (m + 1) T) g m (z l))
    {A : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun d (m + 1))} (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ) :
    ev K _ z A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K (coefficients_small_mod_p T) (g * γ) := by
  rw [A.as_sum, map_sum]
  exact Submodule.sum_mem _ fun a ha => norm_set_monotone_membership (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hA a ha) (by exact_mod_cast hg))
    (ev_monomial_mem hn hz a _)

theorem eval_monomial_in_valuation_ball (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : triplet_structure p ι K} {z : triplet_structure p (Fin d) (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)}
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (weighted_ideal_valuation dep K (m + 1) T y) (-1) m (z l)) {I : spanning_communicator_condition (const_fin_fun d (m + 1))} (hI : γ < degree_2 p 1 I) :
    ev K _ z (monomial I 1) ∈ comap_submodule_graded_ideal_witt_constructions dep K y (coefficients_small_mod_p T) γ := by
  have h := ev_monomial_mem_filter (K := K) (Φ := weighted_ideal_valuation dep K (m + 1) T y)
    (fun _ _ hxy _ hP => valuation_weight_filtration.weighted_flag_monotone _ hxy hP)
    (fun c => by
      show transpose_2 dep K y (algebraMap K _ c) ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K _).F 0
      rw [AlgHom.commutes]
      exact valuation_weight_filtration.constant_in_flag_zero _ c) hz I 1
  rw [neg_mul] at h
  have h' := evaluation_in_filtration_bound hn h
  rw [scaled_sum_eq, Int.cast_one, one_mul] at h'
  exact mem_of_lt_implies_mem hI h'
end point

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weight_submodule_polynomial_decomposition
