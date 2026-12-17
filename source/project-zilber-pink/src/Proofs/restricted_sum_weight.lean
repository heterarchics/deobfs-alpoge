module
public import Proofs.witt_filtration_graded
public import Auxiliary.outer_measure_decomposition

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_pole_structure
open scoped ENNReal

theorem finsupp_weight_eq_scaled (p : ℕ) {s m : ℕ} (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (degree_weight_witt_verschiebung_filtration p) (Finsupp.equivFunOnFinite.symm a) = p * valuation_weight_filtration.spanning_communicator_condition.wt (valuation_weight_filtration.weight_times_exponent p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • degree_weight_witt_verschiebung_filtration p v) (fun _ => zero_smul ℕ _), valuation_weight_filtration.spanning_communicator_condition.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, degree_weight_witt_verschiebung_filtration, valuation_weight_filtration.weight_times_exponent, pow_succ]
  ring

theorem finsupp_weight_single_index_eq_scaled (p : ℕ) {s m : ℕ} (i : Fin s) (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (weight_exponent p i) (Finsupp.equivFunOnFinite.symm a) = p * valuation_weight_filtration.spanning_communicator_condition.wt (valuation_weight_filtration.weight_value_at p i) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • weight_exponent p i v) (fun _ => zero_smul ℕ _), valuation_weight_filtration.spanning_communicator_condition.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, weight_exponent, valuation_weight_filtration.weight_value_at]
  split_ifs <;> ring

theorem restricted_sum_reduction (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin (m + 1) →₀ ℕ) → Prop) :
    weighted_ennreal_sum p (m := m + 1) x A =
      valuation_weight_filtration.lift_sum_formula (n := s) (m := m) (x ^ p) (valuation_weight_filtration.weight_times_exponent p) (fun a => A (Finsupp.equivFunOnFinite.symm a)) := by
  unfold weighted_ennreal_sum valuation_weight_filtration.lift_sum_formula
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin (m + 1)) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  by_cases h : A (Finsupp.equivFunOnFinite.symm a)
  · simp only [h, ↓reduceIte, finsupp_weight_eq_scaled, pow_mul]
  · simp only [h, ↓reduceIte]

theorem restricted_sum_single_index_bound (p : ℕ) [Fact p.Prime] {s m h u K : ℕ} (hh : m + 1 ≤ 4 ^ h)
    {z : ℝ≥0∞} (hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹) (i : Fin s) (hK : 2 * u * p ^ (m + 1) ≤ K) :
    2 ^ u * weighted_ennreal_sum p (m := m + 1) (z ^ 2) (fun b => K < Finsupp.weight (weight_exponent p i) b) ≤
      2 * 2 ^ h * weighted_ennreal_sum p (s := s) (m := m + 1) (z ^ 2) (fun _ => True) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz' : (z ^ p) ^ (2 * p ^ m) = 2⁻¹ := by
    rw [← pow_mul, ← hz]; congr 1; ring
  rw [restricted_sum_reduction, restricted_sum_reduction, ← pow_mul, mul_comm 2 p, pow_mul]
  calc 2 ^ u * valuation_weight_filtration.lift_sum_formula ((z ^ p) ^ 2) (valuation_weight_filtration.weight_times_exponent p)
        (fun a => K < Finsupp.weight (weight_exponent p i) (Finsupp.equivFunOnFinite.symm a))
      ≤ 2 ^ u * valuation_weight_filtration.lift_sum_formula ((z ^ p) ^ 2) (valuation_weight_filtration.weight_times_exponent p) (fun a => 2 * u * p ^ m < a.wt (valuation_weight_filtration.weight_value_at p i)) := by
        gcongr
        refine valuation_weight_filtration.noetherian_fiberwise_analysis.outer_measure_monotone_in_set _ _ fun a ha => ?_
        rw [finsupp_weight_single_index_eq_scaled] at ha
        refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
        calc p * (2 * u * p ^ m) = 2 * u * p ^ (m + 1) := by ring
          _ ≤ K := hK
          _ < _ := ha
    _ ≤ _ := valuation_weight_filtration.evaluation_invariance_under_reduction hp hz' hh i

theorem restricted_sum_weight_bound (p : ℕ) [Fact p.Prime] {s m l y : ℕ} (hm : m ≠ 0)
    (hh : m ≤ 4 ^ ((l + 1) / 2)) {x : ℝ≥0∞} (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ (y / 2) * weighted_ennreal_sum p (m := m) x (fun b => (l + y) * p ^ m < Finsupp.weight (weight_exponent p i) b) ≤
      4 * weighted_ennreal_sum p (s := s) (m := m) x (fun _ => True) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set z : ℝ≥0∞ := x ^ ((2 : ℝ)⁻¹) with z_def
  have hz2 : z ^ 2 = x := by
    rw [z_def, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹ := by rw [pow_mul, hz2, hx]
  have key := restricted_sum_single_index_bound p (s := s) (u := (l + y) / 2) (K := (l + y) * p ^ (m + 1))
    hh hz i (Nat.mul_le_mul_right _ (by omega))
  rw [hz2] at key
  set A := weighted_ennreal_sum p (m := m + 1) x (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (weight_exponent p i) b)
  set Z := weighted_ennreal_sum p (s := s) (m := m + 1) x (fun _ => True)
  have h2 : ((2 : ℝ≥0∞) ^ ((l + 1) / 2)) * 2 ^ (y / 2) ≤ 2 * 2 ^ ((l + y) / 2) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have kernel_nonzero : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnt : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine (ENNReal.mul_le_mul_iff_right kernel_nonzero hnt).1 ?_
  calc 2 ^ ((l + 1) / 2) * (2 ^ (y / 2) * A) = (2 ^ ((l + 1) / 2) * 2 ^ (y / 2)) * A := by ring
    _ ≤ (2 * 2 ^ ((l + y) / 2)) * A := by gcongr
    _ = 2 * (2 ^ ((l + y) / 2) * A) := by ring
    _ ≤ 2 * (2 * 2 ^ ((l + 1) / 2) * Z) := by gcongr
    _ = 2 ^ ((l + 1) / 2) * (4 * Z) := by ring

end bounded_height_framework.height_bound_implications.bounded_pole_structure

theorem bounded_height_framework.height_bound_implications.bounded_pole_structure.main_result_wrapper_2 : ∀ (p : ℕ) [Fact p.Prime], bounded_height_framework.height_bound_implications.bounded_pole_structure.tail_weight_bound p := by
  intro p _ s l x _ _ _ hx i y
  refine bounded_height_framework.height_bound_implications.bounded_pole_structure.restricted_sum_weight_bound p (pow_ne_zero _ two_ne_zero) ?_ hx i
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
