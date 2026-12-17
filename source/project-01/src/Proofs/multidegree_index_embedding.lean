import Proofs.witt_vector_filtration_13
import Proofs.frobenius_map_truncation

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
open Fintype (card)

namespace multidegree_valuation

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def lift_to_multivariate {ι : Type} (l : ι) (v : tree_node_tree_pullback_submodule fun _ : Fin 1 => m + 1) : tree_node_tree_pullback_submodule fun _ : ι => m + 1 :=
  ⟨(l, v.1.2), v.2⟩

lemma l_injective_map {ι : Type} (l : ι) : Function.Injective (lift_to_multivariate (m := m) l) := by
  intro v w h
  have h' := congrArg (fun z => z.1.2) h
  apply Subtype.ext
  exact Prod.ext (Subsingleton.elim _ _) h'

def analytic_subset {ι : Type} (l : ι) (b : spanning_communicator_condition fun _ : ι => m + 1) : spanning_communicator_condition fun _ : Fin 1 => m + 1 :=
  Finsupp.comapDomain (lift_to_multivariate l) b (l_injective_map l).injOn

def filter_out_index {ι : Type} [DecidableEq ι] (l : ι) (b : spanning_communicator_condition fun _ : ι => m + 1) :
    spanning_communicator_condition fun _ : ι => m + 1 :=
  b.filter fun v => v.1.1 ≠ l

def sum_nat_abs_except {ι : Type} [DecidableEq ι] (l : ι) (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) : ℕ :=
  if v.1.1 = l then 0 else p ^ v.1.2

def partial_eval_monomial {K ι : Type} [Field K] [DecidableEq ι] (l : ι) (α : spanning_communicator_condition fun _ : ι => m + 1)
    (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin 1) :=
  ∑ b ∈ Q.support.filter (fun b => filter_out_index l b = α), monomial (analytic_subset l b) (Q.coeff b)

lemma multidegree_decomposition {ι : Type} [DecidableEq ι] (l : ι)
    (b : spanning_communicator_condition fun _ : ι => m + 1) : Finsupp.mapDomain (lift_to_multivariate l) (analytic_subset l b) + filter_out_index l b = b := by
  ext v
  rw [Finsupp.add_apply]
  by_cases ratio_le_sum_cross : v.1.1 = l
  · rw [filter_out_index, Finsupp.filter_apply]
    simp only [ne_eq, ratio_le_sum_cross, not_true_eq_false, ↓reduceIte, add_zero]
    let w : tree_node_tree_pullback_submodule fun _ : Fin 1 => m + 1 := ⟨((0 : Fin 1), v.1.2), v.2⟩
    have hw : lift_to_multivariate l w = v := Subtype.ext (Prod.ext ratio_le_sum_cross.symm rfl)
    rw [← hw, Finsupp.mapDomain_apply_of_injective (l_injective_map l), analytic_subset, Finsupp.comapDomain_apply]
  · rw [filter_out_index, Finsupp.filter_apply]
    simp only [ne_eq, ratio_le_sum_cross, not_false_eq_true, ↓reduceIte]
    rw [Finsupp.mapDomain_of_notMem_range, zero_add]
    rintro ⟨w, rfl⟩
    exact ratio_le_sum_cross rfl

omit [Fact p.Prime] in
lemma map_additive_on_ideal {ι : Type} [DecidableEq ι] (a b : spanning_communicator_condition fun _ : ι => m + 1) (i : ι) :
    iterated_power_tower_bounded_height_finiteness p (a + b) i = iterated_power_tower_bounded_height_finiteness p a i + iterated_power_tower_bounded_height_finiteness p b i := by
  unfold iterated_power_tower_bounded_height_finiteness
  exact map_add _ a b

omit [Fact p.Prime] in
lemma valuation_mapped_single {ι : Type} [DecidableEq ι] (l : ι)
    (I : spanning_communicator_condition fun _ : Fin 1 => m + 1) (i : ι) :
    iterated_power_tower_bounded_height_finiteness p (Finsupp.mapDomain (lift_to_multivariate l) I) i = if i = l then iterated_power_tower_bounded_height_finiteness p I 0 else 0 := by
  unfold iterated_power_tower_bounded_height_finiteness
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
    split_ifs <;> simp
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
    · by_cases h : i = l
      · subst h
        simp [lift_to_multivariate, Subsingleton.elim v.1.1 0]
      · simp [lift_to_multivariate, h, Ne.symm h]
    · simp
    · simp

omit [Fact p.Prime] in
lemma valuation_filtered_at_l_is_zero {ι : Type} [DecidableEq ι] (l : ι) (b : spanning_communicator_condition fun _ : ι => m + 1) :
    iterated_power_tower_bounded_height_finiteness p (filter_out_index l b) l = 0 := by
  unfold iterated_power_tower_bounded_height_finiteness
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v ratio_le_sum_cross => ?_
  rw [filter_out_index, Finsupp.support_filter, Finset.mem_filter] at ratio_le_sum_cross
  simp [ratio_le_sum_cross.2]

omit [Fact p.Prime] in
lemma valuation_filtered_at_other {ι : Type} [DecidableEq ι] (l : ι) (b : spanning_communicator_condition fun _ : ι => m + 1)
    {i : ι} (hi : i ≠ l) : iterated_power_tower_bounded_height_finiteness p (filter_out_index l b) i = iterated_power_tower_bounded_height_finiteness p b i := by
  have h := congrArg (fun a => iterated_power_tower_bounded_height_finiteness p a i) (multidegree_decomposition l b)
  simp only [map_additive_on_ideal, valuation_mapped_single, hi, ↓reduceIte, zero_add] at h
  exact h

lemma weight_zero_when_vanishes {σ : Type} (w : σ → ℕ) (f : σ →₀ ℕ)
    (h : ∀ v ∈ f.support, w v = 0) : Finsupp.weight w f = 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v ratio_le_sum_cross => by rw [h v ratio_le_sum_cross, smul_zero]

omit [Fact p.Prime] in
lemma valuation_zero_when_index_absent {ι : Type} [DecidableEq ι] (a : spanning_communicator_condition fun _ : ι => m + 1) (i : ι)
    (h : ∀ v ∈ a.support, v.1.1 ≠ i) : iterated_power_tower_bounded_height_finiteness p a i = 0 := by
  unfold iterated_power_tower_bounded_height_finiteness
  exact weight_zero_when_vanishes _ _ fun v ratio_le_sum_cross => if_neg (h v ratio_le_sum_cross)

lemma degree_zero_implies_zero {ι : Type} [DecidableEq ι] (a : spanning_communicator_condition fun _ : ι => m + 1)
    (h : ∀ i, iterated_power_tower_bounded_height_finiteness p a i = 0) : a = 0 := by
  ext v
  have h1 := teichmuller_lift_norm_bounds.iterate_ge_self_approximation_growth_bounds (p := p) a v
  rw [h] at h1
  have hp : 0 < p ^ v.1.2 := pow_pos (Nat.Prime.pos Fact.out) _
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h1)).resolve_right hp.ne'

lemma support_degree_additivity {K ι : Type} [Field K] [DecidableEq ι]
    {q r a : spanning_communicator_condition fun _ : ι => m + 1} {c : K} (ha : a ∈ (D p K q (monomial r c)).support) :
    iterated_power_tower_bounded_height_finiteness p r = iterated_power_tower_bounded_height_finiteness p a + iterated_power_tower_bounded_height_finiteness p q := by
  obtain ⟨b, hb, h⟩ := hasse_derivative_support_weight_bound ha
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)] at h
  exact h

lemma divided_power_coefficient_vanishing {K ι : Type} [Field K] [DecidableEq ι]
    {q r : spanning_communicator_condition fun _ : ι => m + 1} {c : K} (hD : D p K q (monomial r c) ≠ 0) {i : ι}
    (hr : iterated_power_tower_bounded_height_finiteness p r i = 0) (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) (ratio_le_sum_cross : v.1.1 = i) : q v = 0 := by
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  have h := congrFun (support_degree_additivity ha) i
  simp only [Pi.add_apply] at h
  have hq : iterated_power_tower_bounded_height_finiteness p q v.1.1 = 0 := by rw [ratio_le_sum_cross]; omega
  have h1 := teichmuller_lift_norm_bounds.iterate_ge_self_approximation_growth_bounds (p := p) q v
  rw [hq] at h1
  have hp : 0 < p ^ v.1.2 := pow_pos (Nat.Prime.pos Fact.out) _
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h1)).resolve_right hp.ne'

lemma mapDomain_degree_off_diagonal {ι : Type} [DecidableEq ι] (l : ι)
    (r : spanning_communicator_condition fun _ : Fin 1 => m + 1) {i : ι} (hi : i ≠ l) :
    iterated_power_tower_bounded_height_finiteness p (Finsupp.mapDomain (lift_to_multivariate l) r) i = 0 := by
  refine valuation_zero_when_index_absent _ _ fun v ratio_le_sum_cross => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ratio_le_sum_cross)
  exact fun h => hi (h ▸ rfl)

lemma shift_degree_at_l {ι : Type} [DecidableEq ι] (l : ι) (b : spanning_communicator_condition fun _ : ι => m + 1) :
    iterated_power_tower_bounded_height_finiteness p (filter_out_index l b) l = 0 := by
  refine valuation_zero_when_index_absent _ _ fun v ratio_le_sum_cross => ?_
  unfold filter_out_index at ratio_le_sum_cross
  rw [Finsupp.support_filter, Finset.mem_filter] at ratio_le_sum_cross
  exact ratio_le_sum_cross.2

lemma shift_degree_off_diagonal {ι : Type} [DecidableEq ι] (l : ι) (b : spanning_communicator_condition fun _ : ι => m + 1) {i : ι}
    (hi : i ≠ l) : iterated_power_tower_bounded_height_finiteness p (filter_out_index l b) i = iterated_power_tower_bounded_height_finiteness p b i := by
  have e := Finsupp.filter_add_filter_not b fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => v.1.1 ≠ l
  have h0 : iterated_power_tower_bounded_height_finiteness p (b.filter fun v => ¬ v.1.1 ≠ l) i = 0 := by
    refine valuation_zero_when_index_absent _ _ fun v ratio_le_sum_cross => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at ratio_le_sum_cross
    intro h
    exact ratio_le_sum_cross.2 (h ▸ hi)
  conv_rhs => rw [← e]
  unfold iterated_power_tower_bounded_height_finiteness at h0 ⊢
  rw [map_add, h0, add_zero]
  rfl

omit [Fact p.Prime] in
lemma weight_formula_erase {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι)
    (f : spanning_communicator_condition fun _ : ι => m + 1) :
    Finsupp.weight (sum_nat_abs_except (p := p) l) f = ∑ i ∈ Finset.univ.erase l, iterated_power_tower_bounded_height_finiteness p f i := by
  rw [teichmuller_lift_norm_bounds.sum_eq_weight]
  refine congrArg (fun w => Finsupp.weight w f) (funext fun v => ?_)
  by_cases h : v.1.1 = l <;> simp [sum_nat_abs_except, h]

lemma divided_power_monomial_evaluation {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (l : ι)
    (α b : spanning_communicator_condition fun _ : ι => m + 1)
    (hα : Finsupp.weight (sum_nat_abs_except (p := p) l) b ≤ Finsupp.weight (sum_nat_abs_except (p := p) l) α)
    (h_alpha_eq : ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1), v.1.1 = l → α v = 0) :
    D p K α (monomial (filter_out_index l b) (1 : K)) = C (if filter_out_index l b = α then 1 else 0) := by
  have h_component_zero : iterated_power_tower_bounded_height_finiteness p α l = 0 := valuation_zero_when_index_absent _ _ fun v ratio_le_sum_cross h => (Finsupp.mem_support_iff.mp ratio_le_sum_cross) (h_alpha_eq v h)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ a ∈ (D p K α (monomial (filter_out_index l b) (1 : K))).support, a = 0 := by
    intro a ha
    have h := support_degree_additivity ha
    have hl : iterated_power_tower_bounded_height_finiteness p a l = 0 := by
      have := congrFun h l
      simp only [Pi.add_apply, shift_degree_at_l] at this
      omega
    have hsum : ∑ i ∈ Finset.univ.erase l, iterated_power_tower_bounded_height_finiteness p (filter_out_index l b) i =
        ∑ i ∈ Finset.univ.erase l, iterated_power_tower_bounded_height_finiteness p a i + ∑ i ∈ Finset.univ.erase l, iterated_power_tower_bounded_height_finiteness p α i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => congrFun h i
    have hb : ∑ i ∈ Finset.univ.erase l, iterated_power_tower_bounded_height_finiteness p (filter_out_index l b) i = ∑ i ∈ Finset.univ.erase l, iterated_power_tower_bounded_height_finiteness p b i :=
      Finset.sum_congr rfl fun i hi => shift_degree_off_diagonal l b (Finset.ne_of_mem_erase hi)
    rw [weight_formula_erase, weight_formula_erase] at hα
    have h0 : ∑ i ∈ Finset.univ.erase l, iterated_power_tower_bounded_height_finiteness p a i = 0 := by omega
    refine degree_zero_implies_zero (p := p) a fun i => ?_
    by_cases hi : i = l
    · rw [hi]; exact hl
    · exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  ext n
  rw [coeff_C]
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, ← constantCoeff_eq, constant_coeff_hasse_derivative, coeff_monomial]
  · rw [if_neg (Ne.symm hn)]
    by_contra kernel_nonzero
    exact hn (house_zero_eq_zero_house_function_and_theta_polynomials n (mem_support_iff.mpr kernel_nonzero))

lemma shift_rename_commute_multidegree_valuation_2 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (l : ι)
    (x : valuation_ring_structure p ι S) (g : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin 1)) :
    shift p m x (rename (lift_to_multivariate l) g) = rename (lift_to_multivariate l) (shift p m (fun _ => x l) g) := by
  unfold shift ev
  rw [aeval_rename]
  have h := MvPolynomial.comp_aeval (R := K)
    (fun v : tree_node_tree_pullback_submodule (fun _ : Fin 1 => m + 1) =>
      (((valuation_ring_structure.map (C : S →+* computable_with_exp_bound S fun _ : Fin 1 => m + 1) (fun _ : Fin 1 => x l) +
        teichm_ller_lift p (fun _ : Fin 1 => m + 1) S : valuation_ring_structure p (Fin 1) (computable_with_exp_bound S fun _ : Fin 1 => m + 1)) v.1.1).coeff
          v.1.2))
    ((rename (lift_to_multivariate (m := m) l) : computable_with_exp_bound S (fun _ : Fin 1 => m + 1) →ₐ[S] computable_with_exp_bound S fun _ : ι => m + 1).restrictScalars K)
  have h2 := congrArg (fun φ => φ g) h
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h2
  rw [h2]
  refine congrArg (fun f => aeval f g) (funext fun v => ?_)
  change (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : ι => m + 1) (x l) +
      teichm_ller_lift p (fun _ : ι => m + 1) S l).coeff v.1.2 =
    rename (lift_to_multivariate l) ((WittVector.map (C : S →+* computable_with_exp_bound S fun _ : Fin 1 => m + 1) (x l) +
      teichm_ller_lift p (fun _ : Fin 1 => m + 1) S v.1.1).coeff v.1.2)
  have hw := WittVector.map_coeff (p := p)
    ((rename (lift_to_multivariate (m := m) l) : computable_with_exp_bound S (fun _ : Fin 1 => m + 1) →ₐ[S] computable_with_exp_bound S fun _ : ι => m + 1) :
      computable_with_exp_bound S (fun _ : Fin 1 => m + 1) →+* computable_with_exp_bound S fun _ : ι => m + 1)
    (WittVector.map (C : S →+* computable_with_exp_bound S fun _ : Fin 1 => m + 1) (x l) +
      teichm_ller_lift p (fun _ : Fin 1 => m + 1) S v.1.1) v.1.2
  simp only [RingHom.coe_coe] at hw
  rw [← hw, map_add]
  congr 2
  · refine WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  · refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk]
    split_ifs with hn
    · simp only [RingHom.coe_coe]
      erw [rename_X]
      rfl
    · simp

lemma ev_divided_power_mapDomain_rename {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (l : ι)
    (x : valuation_ring_structure p ι S) (g : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin 1)) (I : spanning_communicator_condition fun _ : Fin 1 => m + 1) :
    ev K _ x (D p K (Finsupp.mapDomain (lift_to_multivariate l) I) (rename (lift_to_multivariate l) g)) =
      ev K _ (fun _ => x l) (D p K I g) := by
  rw [← teichmuller_lift_norm_bounds.shift_coeff_derivative, ← teichmuller_lift_norm_bounds.shift_coeff_derivative, shift_rename_commute_multidegree_valuation_2,
    coeff_rename_mapDomain _ (l_injective_map l)]

lemma ev_divided_power_monomial_split {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
    [DecidableEq ι] (l : ι) (x : valuation_ring_structure p ι S) (α b : spanning_communicator_condition fun _ : ι => m + 1)
    (hα : Finsupp.weight (sum_nat_abs_except (p := p) l) b ≤ Finsupp.weight (sum_nat_abs_except (p := p) l) α)
    (h_alpha_eq : ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1), v.1.1 = l → α v = 0)
    (I : spanning_communicator_condition fun _ : Fin 1 => m + 1) (c : K) :
    ev K _ x (D p K (Finsupp.mapDomain (lift_to_multivariate l) I + α) (monomial b c)) =
      if filter_out_index l b = α then ev K _ (fun _ => x l) (D p K I (monomial (analytic_subset l b) c)) else 0 := by
  have hb : monomial b c =
      monomial (Finsupp.mapDomain (lift_to_multivariate l) (analytic_subset l b)) c * monomial (filter_out_index l b) (1 : K) := by
    rw [monomial_mul_monomial, mul_one, multidegree_decomposition]
  have hq : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.mapDomain (lift_to_multivariate l) I + α),
      q ≠ (Finsupp.mapDomain (lift_to_multivariate l) I, α) →
        D p K q.1 (monomial (Finsupp.mapDomain (lift_to_multivariate l) (analytic_subset l b)) c) *
          D p K q.2 (monomial (filter_out_index l b) (1 : K)) = 0 := by
    intro q hq kernel_nonzero
    by_contra h0
    have h1 := left_ne_zero_of_mul h0
    have h2 := right_ne_zero_of_mul h0
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    apply kernel_nonzero
    refine Prod.ext (Finsupp.ext fun v => ?_) (Finsupp.ext fun v => ?_) <;>
    · have e := DFunLike.congr_fun hsum v
      simp only [Finsupp.coe_add, Pi.add_apply] at e
      by_cases ratio_le_sum_cross : v.1.1 = l
      · have h3 := divided_power_coefficient_vanishing h2 (shift_degree_at_l l b) v ratio_le_sum_cross
        have h4 := h_alpha_eq v ratio_le_sum_cross
        simp only
        omega
      · have h3 := divided_power_coefficient_vanishing h1 (mapDomain_degree_off_diagonal l (analytic_subset l b) (Ne.symm
          (Ne.symm ratio_le_sum_cross))) v rfl
        have h4 : Finsupp.mapDomain (lift_to_multivariate l) I v = 0 := by
          refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨w, hw⟩ => ratio_le_sum_cross ?_
          rw [← hw]; rfl
        simp only
        omega
  have hmem : (Finsupp.mapDomain (lift_to_multivariate l) I, α) ∈
      Finset.HasAntidiagonal.antidiagonal (Finsupp.mapDomain (lift_to_multivariate l) I + α) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hr : monomial (Finsupp.mapDomain (lift_to_multivariate l) (analytic_subset l b)) c =
      rename (lift_to_multivariate l) (monomial (analytic_subset l b) c) := (rename_monomial _ _ _).symm
  rw [hb, hasse_derivative_mul, Finset.sum_eq_single (Finsupp.mapDomain (lift_to_multivariate l) I, α) hq (fun h => absurd hmem h)]
  rw [divided_power_monomial_evaluation l α b hα h_alpha_eq, map_mul, hr, ev_divided_power_mapDomain_rename]
  split_ifs <;> simp only [C_1, C_0, map_one, map_zero, mul_one, mul_zero]

lemma ev_divided_power_substitution {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
    [DecidableEq ι] (l : ι) (x : valuation_ring_structure p ι S) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (α : spanning_communicator_condition fun _ : ι => m + 1)
    (hα : ∀ b ∈ Q.support, Finsupp.weight (sum_nat_abs_except (p := p) l) b ≤
      Finsupp.weight (sum_nat_abs_except (p := p) l) α) (h_alpha_eq : ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1), v.1.1 = l → α v = 0)
    (I : spanning_communicator_condition fun _ : Fin 1 => m + 1) :
    ev K _ (fun _ => x l) (D p K I (partial_eval_monomial l α Q)) =
      ev K _ x (D p K (Finsupp.mapDomain (lift_to_multivariate l) I + α) Q) := by
  conv_rhs => rw [Q.as_sum]
  rw [partial_eval_monomial, map_sum, map_sum, map_sum, map_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun b hb => (ev_divided_power_monomial_split l x α b (hα b hb) h_alpha_eq I _).symm

lemma substitution_nonzero_multidegree_valuation {K ι : Type} [Field K] [DecidableEq ι] (l : ι)
    (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) {b : spanning_communicator_condition fun _ : ι => m + 1} (hb : b ∈ Q.support) :
    partial_eval_monomial l (filter_out_index l b) Q ≠ 0 := by
  intro h
  have hc := congrArg (fun P : local_chart_data_theta_series_lie_algebra K (m + 1) (Fin 1) => P.coeff (analytic_subset l b)) h
  simp only [partial_eval_monomial, coeff_sum, AddMonoidAlgebra.coeff_zero] at hc
  rw [Finset.sum_eq_single b] at hc
  · simp only [coeff_monomial, ↓reduceIte] at hc
    exact (mem_support_iff.mp hb) hc
  · intro b' hb' kernel_nonzero
    rw [coeff_monomial, ite_eq_right_iff]
    intro hr
    refine absurd ?_ kernel_nonzero
    rw [Finset.mem_filter] at hb'
    rw [← multidegree_decomposition l b', ← multidegree_decomposition l b, hr, hb'.2]
  · intro number_field_height_bound_main
    exact absurd (Finset.mem_filter.mpr ⟨hb, rfl⟩ :
      b ∈ Q.support.filter (fun b' => filter_out_index l b' = filter_out_index l b)) number_field_height_bound_main

omit [Fact p.Prime] in
lemma substitution_degree_bound_multidegree_valuation {K ι : Type} [Field K] [DecidableEq ι] (l : ι) (α : spanning_communicator_condition fun _ : ι => m + 1)
    (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) {d : ℕ} (hd : ∀ a ∈ Q.support, ∀ i, iterated_power_tower_bounded_height_finiteness p a i ≤ d * p ^ m) :
    ∀ a ∈ (partial_eval_monomial l α Q).support, iterated_power_tower_bounded_height_finiteness p a 0 ≤ d * p ^ m := by
  classical
  intro a ha
  rw [partial_eval_monomial] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  have hab' := support_monomial_subset hab
  rw [Finset.mem_singleton] at hab'
  subst hab'
  have h_b_ne_zero_2 := (Finset.mem_filter.mp hb).1
  have h := congrArg (fun a => iterated_power_tower_bounded_height_finiteness p a l) (multidegree_decomposition l b)
  simp only [map_additive_on_ideal, valuation_mapped_single, ↓reduceIte] at h
  have := hd b h_b_ne_zero_2 l
  omega

lemma valuation_bound_mapDomain_shift {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι)
    (I : spanning_communicator_condition fun _ : Fin 1 => m + 1) (b : spanning_communicator_condition fun _ : ι => m + 1) {d : ℕ}
    (hb : ∀ i, iterated_power_tower_bounded_height_finiteness p b i ≤ d * p ^ m) :
    degree_2 p (1 : ι → ℝ) (Finsupp.mapDomain (lift_to_multivariate l) I + filter_out_index l b) ≤
      degree_2 p (1 : Fin 1 → ℝ) I + ((card ι - 1) * d : ℕ) := by
  classical
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)) m
  rw [bounded_height_framework_2.V.four_distinct_indices.teichmuller_lift_norm_bounds.weight_one_eval_formula, bounded_height_framework_2.V.four_distinct_indices.teichmuller_lift_norm_bounds.weight_one_eval_formula, Fin.sum_univ_one]
  have hl : l ∈ Finset.univ := Finset.mem_univ l
  have hsum : ∑ i, iterated_power_tower_bounded_height_finiteness p (Finsupp.mapDomain (lift_to_multivariate l) I + filter_out_index l b) i =
      iterated_power_tower_bounded_height_finiteness p I 0 + ∑ i ∈ Finset.univ.erase l, iterated_power_tower_bounded_height_finiteness p b i := by
    rw [← Finset.add_sum_erase _ _ hl, map_additive_on_ideal, valuation_mapped_single, valuation_filtered_at_l_is_zero]
    simp only [↓reduceIte, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.ne_of_mem_erase hi
    rw [map_additive_on_ideal, valuation_mapped_single, valuation_filtered_at_other l b hi']
    simp only [hi', ↓reduceIte, zero_add]
  have hle : ∑ i ∈ Finset.univ.erase l, iterated_power_tower_bounded_height_finiteness p b i ≤ (card ι - 1) * d * p ^ m := by
    calc ∑ i ∈ Finset.univ.erase l, iterated_power_tower_bounded_height_finiteness p b i ≤ ∑ _i ∈ Finset.univ.erase l, d * p ^ m :=
          Finset.sum_le_sum fun i _ => hb i
      _ = (card ι - 1) * d * p ^ m := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hl, Finset.card_univ, smul_eq_mul,
            mul_assoc]
  rw [hsum, Nat.cast_add, add_div]
  have h2 : ((∑ i ∈ Finset.univ.erase l, iterated_power_tower_bounded_height_finiteness p b i : ℕ) : ℝ) / (p : ℝ) ^ m ≤
      (((card ι - 1) * d : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hle
  linarith

end multidegree_valuation

end bounded_height_framework_2.witt_vector_valuation_filtration
