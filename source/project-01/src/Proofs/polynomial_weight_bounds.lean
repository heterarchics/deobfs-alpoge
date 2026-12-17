module
public import Proofs.recurrence_cost_monotonicity

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open Matrix Height bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.adelic_transcendence_setup MvPolynomial
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (choice_admissibility mv_polynomial_coefficient_sum_abs)
open bounded_height_framework_2.V.height_bound_roth_theorem.recurrence_cost_and_monotonicity
open Fintype (card)

namespace weight_valuation_wronskian

section Norm
variable {σ : Type}

theorem mv_polynomial_l1_norm_add_le (P Q : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (P + Q) ≤ mv_polynomial_coefficient_sum_abs P + mv_polynomial_coefficient_sum_abs Q := by
  classical
  unfold mv_polynomial_coefficient_sum_abs
  calc ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs
      ≤ ∑ m ∈ P.support ∪ Q.support, ((P + Q).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg support_add (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ m ∈ P.support ∪ Q.support, ((P.coeff m).natAbs + (Q.coeff m).natAbs) :=
        Finset.sum_le_sum fun m _ => by
          rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]; exact Int.natAbs_add_le _ _
    _ = ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact (Finset.sum_subset (s₁ := P.support) Finset.subset_union_left
            (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm])).symm
        · exact (Finset.sum_subset (s₁ := Q.support) Finset.subset_union_right
            (fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm])).symm

theorem mv_polynomial_l1_norm_neg (P : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (-P) = mv_polynomial_coefficient_sum_abs P := by
  simp [mv_polynomial_coefficient_sum_abs, support_neg]

theorem variable_is_weight_one (i : σ) : mv_polynomial_coefficient_sum_abs (X i : MvPolynomial σ ℤ) = 1 := by
  classical
  simp [mv_polynomial_coefficient_sum_abs, support_X, coeff_X]

theorem weight_X_mul_X_eq_one (i j : σ) : mv_polynomial_coefficient_sum_abs (X i * X j : MvPolynomial σ ℤ) = 1 := by
  classical
  rw [MvPolynomial.X, MvPolynomial.X, monomial_mul_monomial, mul_one]
  simp [mv_polynomial_coefficient_sum_abs, support_monomial, coeff_monomial]

theorem weight_sum_X_le_card {κ : Type} [Fintype κ] :
    mv_polynomial_coefficient_sum_abs (∑ i : κ, X i : MvPolynomial κ ℤ) ≤ card κ := by
  classical
  rw [Finset.card_univ.symm]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp [mv_polynomial_coefficient_sum_abs]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    exact (mv_polynomial_l1_norm_add_le _ _).trans (by rw [variable_is_weight_one]; omega)

theorem main_theorem_dim_one {X M a : ℕ} (hX : 2 ≤ X) (haM : a ≤ M) (P : MvPolynomial σ ℤ)
    (hd : P.totalDegree ≤ 2)
    (hn : mv_polynomial_coefficient_sum_abs P ≤ a + 2) : choice_admissibility X (size M) P := by
  refine ⟨hd.trans (floor_exp_lower_bound M), hn.trans ?_⟩
  have h1 : M < 2 ^ M := Nat.lt_two_pow_self
  have h2 : 2 ^ M < 2 ^ 2 ^ M := Nat.lt_two_pow_self
  have h3 : size M < X ^ size M := Nat.lt_pow_self (by omega)
  unfold size at h3 ⊢
  omega
end Norm

section is_regular_at_valuation_homogeneous_polynomials_3
variable {𝒢 : Germ ℚ} {a X M : ℕ}

theorem germ_monotone {M' k k' : ℕ} (h : 𝒢.valuation_compatibility_state_machine_expansion a X M k) (ha : a ≤ M')
    (hle : M' + threshold_power a k' ≤ M + threshold_power a k) :
    𝒢.valuation_compatibility_state_machine_expansion a X M' k' := by
  obtain ⟨h1, -, h3, h4⟩ := h
  exact ⟨h1, ha, h3, fun H hH hS => h4 H hH ⟨hS.1.trans (size_monotone_inductive_step_arithmetic hle),
    hS.2.trans (Nat.pow_le_pow_right (by omega) (size_monotone_inductive_step_arithmetic hle))⟩⟩

variable (hR : germ_closure_properties_height_bound_roth_theorem_2)
include hR

theorem size_bound_mul (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) {f g : 𝒢.K}
    (hf : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M f) (hg : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M g) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (M + threshold_power a 1) (f * g) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 (Fin 2) ![f, g] (MvPolynomial.X 0 * MvPolynomial.X 1) hs haM hX
    (by simp only [Fintype.card_fin]
        exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num))
    (fun l => by fin_cases l <;> simpa) (main_theorem_dim_one hX haM _ ((totalDegree_mul _ _).trans (by simp))
      (by rw [weight_X_mul_X_eq_one]; omega))
  simpa using h

theorem size_bound_sub (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) {f g : 𝒢.K}
    (hf : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M f) (hg : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M g) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (M + threshold_power a 1) (f - g) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 (Fin 2) ![f, g] (MvPolynomial.X 0 - MvPolynomial.X 1) hs haM hX
    (by simp only [Fintype.card_fin]
        exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num))
    (fun l => by fin_cases l <;> simpa) (main_theorem_dim_one hX haM _ ((totalDegree_sub _ _).trans (by simp))
      (by rw [sub_eq_add_neg]
          refine (mv_polynomial_l1_norm_add_le _ _).trans ?_
          rw [mv_polynomial_l1_norm_neg, variable_is_weight_one, variable_is_weight_one]
          omega))
  simpa using h

theorem germ_sum_extension (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) {κ : Type} [Fintype κ] (hκ : card κ ≤ a)
    {t : κ → 𝒢.K} (ht : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M (t i)) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (M + threshold_power a 1) (∑ i, t i) := by
  have h := (hR ℚ 𝒢 a X M).2.2.2.1 κ t (∑ i, MvPolynomial.X i) hs haM hX
    (hκ.trans Nat.lt_two_pow_self.le) ht
    (main_theorem_dim_one hX haM _ ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => by simp))
      (weight_sum_X_le_card.trans (by omega)))
  simpa using h

theorem size_bound_derivation {f : 𝒢.K} {d : Derivation ℚ 𝒢.K 𝒢.K} (hr : 𝒢.valuation_compatibility_state_machine_expansion a X M 2) (hf : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M f)
    (hd : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M (d (𝒢.T i))) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (M + threshold_power a 2) (d f) :=
  (hR ℚ 𝒢 a X M).2.2.2.2.2.1 f d hr hf hd

theorem size_bound_inv {f : 𝒢.K} (hr : 𝒢.valuation_compatibility_state_machine_expansion a X M 0) (hf : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M f) : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (M + 1) f⁻¹ :=
  ((hR ℚ 𝒢 a X M).2.2.2.2.1 f hr hf).2

theorem nonzero_val_eventually {f : 𝒢.K} (hr : 𝒢.valuation_compatibility_state_machine_expansion a X M 0) (hf : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M f) (h : f ≠ 0) :
    𝒢.z.val f ≠ 0 :=
  ((hR ℚ 𝒢 a X M).2.2.2.2.1 f hr hf).1 h

end is_regular_at_valuation_homogeneous_polynomials_3


section Values
variable {𝒢 : Germ ℚ}

theorem val_agrees_with_phi_height_bound_roth_theorem_2 {y : 𝒢.K} (h : y ∈ 𝒢.z.A) : 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := by
  simp [pointed_stalk_hom.val, h]

theorem valuation_additive_height_bound_algebraic_independence {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y + y') = 𝒢.z.val y + 𝒢.z.val y' := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 h, val_agrees_with_phi_height_bound_roth_theorem_2 h', val_agrees_with_phi_height_bound_roth_theorem_2 (add_mem h h'), ← map_add]; rfl

theorem valuation_val_mul {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y * y') = 𝒢.z.val y * 𝒢.z.val y' := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 h, val_agrees_with_phi_height_bound_roth_theorem_2 h', val_agrees_with_phi_height_bound_roth_theorem_2 (mul_mem h h'), ← map_mul]; rfl

theorem val_map_sub {y y' : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y' ∈ 𝒢.z.A) :
    𝒢.z.val (y - y') = 𝒢.z.val y - 𝒢.z.val y' := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 h, val_agrees_with_phi_height_bound_roth_theorem_2 h', val_agrees_with_phi_height_bound_roth_theorem_2 (sub_mem h h'), ← map_sub]; rfl

theorem val_zero_eq_zero_cost_monotonicity_and_valuation_properties : 𝒢.z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 (zero_mem _), ← map_zero 𝒢.z.φ]; rfl

theorem val_phi_one : 𝒢.z.val 1 = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 (one_mem _), ← map_one 𝒢.z.φ]; rfl

theorem val_phi_finset_sum {β : Type} (s : Finset β) {t : β → 𝒢.K} (h : ∀ j, t j ∈ 𝒢.z.A) :
    (∑ j ∈ s, t j) ∈ 𝒢.z.A ∧ 𝒢.z.val (∑ j ∈ s, t j) = ∑ j ∈ s, 𝒢.z.val (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [val_zero_eq_zero_cost_monotonicity_and_valuation_properties]⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem (h i) ih.1, by rw [valuation_additive_height_bound_algebraic_independence (h i) ih.1, ih.2]⟩

theorem val_inverse {y : 𝒢.K} (h : y ∈ 𝒢.z.A) (h' : y⁻¹ ∈ 𝒢.z.A) : 𝒢.z.val y⁻¹ = (𝒢.z.val y)⁻¹ := by
  by_cases hy : y = 0
  · simp [hy, val_zero_eq_zero_cost_monotonicity_and_valuation_properties]
  · refine (eq_inv_of_mul_eq_one_right ?_)
    rw [← valuation_val_mul h h', mul_inv_cancel₀ hy, val_phi_one]

theorem inv_mem_val_ring {y : 𝒢.K} (h : y ∈ 𝒢.z.A) (ratio_le_sum_cross : 𝒢.z.val y ≠ 0) : y⁻¹ ∈ 𝒢.z.A :=
  𝒢.isLocal y h ratio_le_sum_cross

theorem int_mem_val_ring (n : ℤ) : (n : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (n : 𝒢.K) = n := by
  refine ⟨intCast_mem _ n, ?_⟩
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 (intCast_mem _ n), show (⟨(n : 𝒢.K), intCast_mem _ n⟩ : 𝒢.z.A) = (n : 𝒢.z.A) from
    Subtype.ext (by simp), map_intCast]

theorem val_rational (q : ℚ) : (q : 𝒢.K) ∈ 𝒢.z.A ∧ 𝒢.z.val (q : 𝒢.K) = q := by
  obtain ⟨hn, norm_sq_le_bound⟩ := int_mem_val_ring (𝒢 := 𝒢) q.num
  obtain ⟨hd, h_forall_k_j⟩ := int_mem_val_ring (𝒢 := 𝒢) q.den
  have moller_character_formula : 𝒢.z.val ((q.den : ℤ) : 𝒢.K) ≠ 0 := by rw [h_forall_k_j]; exact_mod_cast q.den_ne_zero
  have hi := inv_mem_val_ring hd moller_character_formula
  have hq : (q : 𝒢.K) = (q.num : 𝒢.K) * ((q.den : ℤ) : 𝒢.K)⁻¹ := by
    rw [Rat.cast_def, div_eq_mul_inv]; norm_cast
  rw [hq]
  refine ⟨mul_mem hn hi, ?_⟩
  rw [valuation_val_mul hn hi, val_inverse hd hi, norm_sq_le_bound, h_forall_k_j]
  push_cast
  rw [← div_eq_mul_inv, Rat.num_div_den]

theorem rat_mul_mem_val_ring (q : ℚ) {y : 𝒢.K} (h : y ∈ 𝒢.z.A) :
    (q : 𝒢.K) * y ∈ 𝒢.z.A ∧ 𝒢.z.val ((q : 𝒢.K) * y) = q * 𝒢.z.val y := by
  obtain ⟨hq, hqv⟩ := val_rational (𝒢 := 𝒢) q
  exact ⟨mul_mem hq h, by rw [valuation_val_mul hq h, hqv]⟩

theorem derivation_linear_combination_apply_weight_valuation_wronskian {β : Type} [Fintype β] (e : β → ℚ) (v : β → Derivation ℚ 𝒢.K 𝒢.K) (y : 𝒢.K) :
    (∑ j, e j • v j) y = ∑ j, (e j : 𝒢.K) * v j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, Rat.smul_def]

theorem derivation_linear_combination_val {β : Type} [Fintype β] (e : β → ℚ) (v : β → Derivation ℚ 𝒢.K 𝒢.K) {y : 𝒢.K}
    (h : ∀ j, v j y ∈ 𝒢.z.A) :
    (∑ j, e j • v j) y ∈ 𝒢.z.A ∧ 𝒢.z.val ((∑ j, e j • v j) y) = ∑ j, e j * 𝒢.z.val (v j y) := by
  rw [derivation_linear_combination_apply_weight_valuation_wronskian]
  obtain ⟨h1, h2⟩ := val_phi_finset_sum (𝒢 := 𝒢) Finset.univ fun j => (rat_mul_mem_val_ring (e j) (h j)).1
  exact ⟨h1, by rw [h2]; exact Finset.sum_congr rfl fun j _ => (rat_mul_mem_val_ring (e j) (h j)).2⟩

theorem val_determinant {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n 𝒢.K)
    (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    𝒢.z.val M.det = (M.map 𝒢.z.val).det := by
  let canonical_measure_existence_and_properties : Matrix n n 𝒢.z.A := Matrix.of fun i j => ⟨M i j, h i j⟩
  have hM : M = 𝒢.z.A.subtype.mapMatrix canonical_measure_existence_and_properties := by ext i j; rfl
  have det_bound_divisibility : M.det = 𝒢.z.A.subtype canonical_measure_existence_and_properties.det := by rw [hM, RingHom.map_det]
  have hmem : 𝒢.z.A.subtype canonical_measure_existence_and_properties.det ∈ 𝒢.z.A := canonical_measure_existence_and_properties.det.2
  rw [det_bound_divisibility, val_agrees_with_phi_height_bound_roth_theorem_2 hmem, show (⟨𝒢.z.A.subtype canonical_measure_existence_and_properties.det, hmem⟩ : 𝒢.z.A) = canonical_measure_existence_and_properties.det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [canonical_measure_existence_and_properties, val_agrees_with_phi_height_bound_roth_theorem_2 (h i j)]

end Values

section subalgebra_extension_existence
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι]

def derivation_pair_to_linear_map (f g : ι → K) : Derivation ℚ K K →ₗ[K] K where
  toFun := log_deriv_pairing f g
  map_add' d e := by
    simp only [log_deriv_pairing, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]
  map_smul' k d := by
    simp only [log_deriv_pairing, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem rat_smul_derivation_eq_K_smul (q : ℚ) (d : Derivation ℚ K K) : q • d = (q : K) • d := by
  ext y; simp [Derivation.smul_apply, Rat.smul_def]

theorem derivation_pair_rat_smul (f g : ι → K) (q : ℚ) (d : Derivation ℚ K K) :
    log_deriv_pairing f g (q • d) = (q : K) * log_deriv_pairing f g d := by
  rw [rat_smul_derivation_eq_K_smul]; exact (derivation_pair_to_linear_map f g).map_smul _ _

theorem derivation_pair_finset_sum (f g : ι → K) {β : Type} (s : Finset β) (d : β → Derivation ℚ K K) :
    log_deriv_pairing f g (∑ j ∈ s, d j) = ∑ j ∈ s, log_deriv_pairing f g (d j) := map_sum (derivation_pair_to_linear_map f g) d s

theorem wronskian_neg_derivation (f g : ι → K) (d : Derivation ℚ K K) : log_deriv_pairing f g (-d) = -log_deriv_pairing f g d :=
  map_neg (derivation_pair_to_linear_map f g) d

theorem wronskian_divide_scalar (f g : ι → K) (c : K) (d : Derivation ℚ K K) :
    log_deriv_pairing f (fun i => g i / c) d = c⁻¹ * log_deriv_pairing f g d := by
  simp only [log_deriv_pairing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem wronskian_span_extension {κ' : Type} [Fintype κ'] (f g : ι → K) (f' g' : κ' → K) {β : Type}
    (b : β → Derivation ℚ K K) (h : ∀ x, log_deriv_pairing f g (b x) = log_deriv_pairing f' g' (b x))
    {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K (Set.range b)) :
    log_deriv_pairing f g d = log_deriv_pairing f' g' d :=
  LinearMap.eqOn_span (f := derivation_pair_to_linear_map f g) (g := derivation_pair_to_linear_map f' g')
    (by rintro _ ⟨x, rfl⟩; exact h x) hd

end subalgebra_extension_existence

section section_ctx_3
variable {𝒢 : Germ ℚ} {κ : Type} [Fintype κ]

theorem wronskian_val_formula (F G : κ → 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K) (hG : ∀ i, G i ∈ 𝒢.z.A)
    (hd : ∀ i, d (F i) ∈ 𝒢.z.A) (hF : ∀ i, F i ∈ 𝒢.z.A) (hF' : ∀ i, (F i)⁻¹ ∈ 𝒢.z.A) :
    𝒢.z.val (log_deriv_pairing F G d) = ∑ i, 𝒢.z.val (G i) * (𝒢.z.val (d (F i)) / 𝒢.z.val (F i)) := by
  have he : log_deriv_pairing F G d = ∑ i, G i * (d (F i) * (F i)⁻¹) := by simp [log_deriv_pairing, div_eq_mul_inv]
  have hm : ∀ i, d (F i) * (F i)⁻¹ ∈ 𝒢.z.A := fun i => mul_mem (hd i) (hF' i)
  rw [he, (val_phi_finset_sum Finset.univ fun i => mul_mem (hG i) (hm i)).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [valuation_val_mul (hG i) (hm i), valuation_val_mul (hd i) (hF' i), val_inverse (hF i) (hF' i), div_eq_mul_inv]

theorem commutator_wronskian_val_formula (F G : κ → 𝒢.K) (v h : Derivation ℚ 𝒢.K 𝒢.K) (h_v_maps_to_a : ∀ i, v (G i) ∈ 𝒢.z.A)
    (h_maps_to_set : ∀ i, h (G i) ∈ 𝒢.z.A) (h_boolean_weight : ∀ i, v (F i) ∈ 𝒢.z.A) (h_inductive_result_2 : ∀ i, h (F i) ∈ 𝒢.z.A)
    (hF : ∀ i, F i ∈ 𝒢.z.A) (hF' : ∀ i, (F i)⁻¹ ∈ 𝒢.z.A) :
    commutator_pairing F G v h ∈ 𝒢.z.A ∧ 𝒢.z.val (commutator_pairing F G v h) =
      ∑ i, (𝒢.z.val (h (G i)) * (𝒢.z.val (v (F i)) / 𝒢.z.val (F i)) -
        𝒢.z.val (v (G i)) * (𝒢.z.val (h (F i)) / 𝒢.z.val (F i))) := by
  have he : commutator_pairing F G v h =
      ∑ i, (h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹)) := by
    simp [commutator_pairing, div_eq_mul_inv]
  have hm : ∀ i, h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹) ∈ 𝒢.z.A := fun i =>
    sub_mem (mul_mem (h_maps_to_set i) (mul_mem (h_boolean_weight i) (hF' i))) (mul_mem (h_v_maps_to_a i) (mul_mem (h_inductive_result_2 i) (hF' i)))
  obtain ⟨h1, h2⟩ := val_phi_finset_sum Finset.univ hm
  rw [he]
  refine ⟨h1, h2.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [val_map_sub (mul_mem (h_maps_to_set i) (mul_mem (h_boolean_weight i) (hF' i)))
      (mul_mem (h_v_maps_to_a i) (mul_mem (h_inductive_result_2 i) (hF' i))),
    valuation_val_mul (h_maps_to_set i) (mul_mem (h_boolean_weight i) (hF' i)), valuation_val_mul (h_v_maps_to_a i) (mul_mem (h_inductive_result_2 i) (hF' i)),
    valuation_val_mul (h_boolean_weight i) (hF' i), valuation_val_mul (h_inductive_result_2 i) (hF' i), val_inverse (hF i) (hF' i), div_eq_mul_inv,
    div_eq_mul_inv]

variable {a X M : ℕ} (hR : germ_closure_properties_height_bound_roth_theorem_2)
include hR

theorem wronskian_height_bound_single (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) (hκ : card κ ≤ a)
    (hr : 𝒢.valuation_compatibility_state_machine_expansion a X M 2) {F G : κ → 𝒢.K} (hF : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M (F i)) (hG : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M (G i))
    {v : Derivation ℚ 𝒢.K 𝒢.K} (ratio_le_sum_cross : ∀ j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M (v (𝒢.T j))) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (M + threshold_power a 2 + 4 * threshold_power a 1) (log_deriv_pairing F G v) := by
  have hr0 : 𝒢.valuation_compatibility_state_machine_expansion a X M 0 :=
    germ_monotone hr haM (by have := function_monotone_in_k a (show 0 ≤ 2 by omega); omega)
  have h1 : 1 ≤ threshold_power a 2 := opaque_fn_positive a 2
  have h_boolean_weight : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (M + threshold_power a 2) (v (F i)) := fun i => size_bound_derivation hR hr (hF i) ratio_le_sum_cross
  have hFi : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (M + threshold_power a 2) (F i)⁻¹ := fun i =>
    germ_monotone_in_L (by omega) le_rfl (by omega) (size_bound_inv hR hr0 (hF i))
  have ht : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (M + threshold_power a 2 + threshold_power a 1 + threshold_power a 1) (G i * (v (F i) * (F i)⁻¹)) :=
    fun i =>
    size_bound_mul hR hs (by omega) hX ha (germ_monotone_in_L (by omega) le_rfl (by omega) (hG i))
      (size_bound_mul hR hs (by omega) hX ha (h_boolean_weight i) (hFi i))
  have hsum := germ_sum_extension hR hs (by omega) hX hκ ht
  have he : log_deriv_pairing F G v = ∑ i, G i * (v (F i) * (F i)⁻¹) := by simp [log_deriv_pairing, div_eq_mul_inv]
  rw [he]
  exact germ_monotone_in_L (by omega) le_rfl (by omega) hsum

theorem commutator_wronskian_height_bound (hs : 𝒢.s ≤ a) (haM : a ≤ M) (hX : 2 ≤ X) (ha : 1 ≤ a) (hκ : card κ ≤ a)
    (hr : 𝒢.valuation_compatibility_state_machine_expansion a X M 2) {F G : κ → 𝒢.K} (hF : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M (F i)) (hG : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M (G i))
    {v h : Derivation ℚ 𝒢.K 𝒢.K} (ratio_le_sum_cross : ∀ j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M (v (𝒢.T j)))
    (hh : ∀ j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M (h (𝒢.T j))) :
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (M + threshold_power a 2 + 4 * threshold_power a 1) (commutator_pairing F G v h) := by
  have hr0 : 𝒢.valuation_compatibility_state_machine_expansion a X M 0 :=
    germ_monotone hr haM (by have := function_monotone_in_k a (show 0 ≤ 2 by omega); omega)
  have h1 : 1 ≤ threshold_power a 2 := opaque_fn_positive a 2
  have hFi : ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (M + threshold_power a 2) (F i)⁻¹ := fun i =>
    germ_monotone_in_L (by omega) le_rfl (by omega) (size_bound_inv hR hr0 (hF i))
  have hq : ∀ (d e : Derivation ℚ 𝒢.K 𝒢.K), (∀ j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M (d (𝒢.T j))) →
      (∀ j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X M (e (𝒢.T j))) →
      ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (M + threshold_power a 2 + threshold_power a 1 + threshold_power a 1) (d (G i) * (e (F i) * (F i)⁻¹)) :=
    fun d e hd he i => size_bound_mul hR hs (by omega) hX ha
      (germ_monotone_in_L (by omega) le_rfl (by omega) (size_bound_derivation hR hr (hG i) hd))
      (size_bound_mul hR hs (by omega) hX ha (size_bound_derivation hR hr (hF i) he) (hFi i))
  have ht := fun i => size_bound_sub hR hs (by omega) hX ha (hq h v hh ratio_le_sum_cross i) (hq v h ratio_le_sum_cross hh i)
  have hsum := germ_sum_extension hR hs (by omega) hX hκ ht
  have he : commutator_pairing F G v h =
      ∑ i, (h (G i) * (v (F i) * (F i)⁻¹) - v (G i) * (h (F i) * (F i)⁻¹)) := by
    simp [commutator_pairing, div_eq_mul_inv]
  rw [he]
  exact germ_monotone_in_L (by omega) le_rfl (by omega) hsum

end section_ctx_3

theorem lie_bracket_smul_left_weight_valuation_wronskian {K : Type} [Field K] [CharZero K] (q : ℚ) (d e : Derivation ℚ K K) :
    ⁅q • d, e⁆ = q • ⁅d, e⁆ := by
  ext t
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_sub,
    Derivation.map_smul_of_tower]

theorem lie_bracket_smul_right_weight_valuation_wronskian {K : Type} [Field K] [CharZero K] (q : ℚ) (d e : Derivation ℚ K K) :
    ⁅d, q • e⁆ = q • ⁅d, e⁆ := by
  ext t
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_sub,
    Derivation.map_smul_of_tower]

theorem lie_bracket_wronskian_expansion {K κ : Type} [Field K] [CharZero K] [Fintype κ] {r c : ℕ} (f g : κ → K)
    (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K)
    (delta_bound_hypothesis : ∀ a x, log_deriv_pairing f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0)
    (curry_pair h_indexed_function : Fin r → ℚ) (y y' : Fin c → ℚ) :
    log_deriv_pairing f g ⁅∑ x, Sum.elim curry_pair y x • b (.inl x), ∑ x, Sum.elim h_indexed_function y' x • b (.inl x)⁆ =
      ∑ i, ∑ j, (y i : K) * ((y' j : K) * log_deriv_pairing f g ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆) := by
  have h_deriv_pairing_zero : ∀ i a, log_deriv_pairing f g ⁅b (.inl (.inr i)), b (.inl (.inl a))⁆ = 0 := fun i a => by
    rw [← lie_skew, wronskian_neg_derivation, delta_bound_hypothesis, neg_zero]
  have opaque_X_property_from_group_data : ∀ d : Derivation ℚ K K, log_deriv_pairing f g ⁅d, ∑ x, Sum.elim h_indexed_function y' x • b (.inl x)⁆ =
      ∑ x, ((Sum.elim h_indexed_function y' x : ℚ) : K) * log_deriv_pairing f g ⁅d, b (.inl x)⁆ := fun d => by
    rw [lie_sum, derivation_pair_finset_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [lie_bracket_smul_right_weight_valuation_wronskian, derivation_pair_rat_smul]
  rw [sum_lie, derivation_pair_finset_sum, Fintype.sum_sum_type]
  have h1 : ∀ a, log_deriv_pairing f g
      ⁅Sum.elim curry_pair y (.inl a) • b (.inl (.inl a)), ∑ x, Sum.elim h_indexed_function y' x • b (.inl x)⁆ = 0 := by
    intro a
    rw [lie_bracket_smul_left_weight_valuation_wronskian, derivation_pair_rat_smul, opaque_X_property_from_group_data, Finset.sum_eq_zero fun x _ => by rw [delta_bound_hypothesis, mul_zero],
      mul_zero]
  rw [Finset.sum_eq_zero fun a _ => h1 a, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lie_bracket_smul_left_weight_valuation_wronskian, derivation_pair_rat_smul, opaque_X_property_from_group_data, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun a _ => by rw [h_deriv_pairing_zero, mul_zero], zero_add, Finset.mul_sum]
  rfl

theorem germ_bound_monotone_decreasing {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (h : witt_vector_bound x V U G) (hle : G' ≤ G) :
    witt_vector_bound x V U G' := by
  obtain ⟨o, h1, h2, h3⟩ := h
  exact ⟨o, h1, hle.trans h2, h3⟩

theorem derivation_int_smul {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (n : ℤ) (t : K) :
    D (n * t) = n * D t := by
  rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

theorem int_mul_valuation_ring {𝒢 : Germ ℚ} (n : ℤ) {y : 𝒢.K} (h : y ∈ 𝒢.z.A) :
    (n : 𝒢.K) * y ∈ 𝒢.z.A ∧ 𝒢.z.val ((n : 𝒢.K) * y) = n * 𝒢.z.val y := by
  have := rat_mul_mem_val_ring (𝒢 := 𝒢) (n : ℚ) h
  push_cast at this
  exact this


end weight_valuation_wronskian
end bounded_height_framework_2.V.height_bound_roth_theorem
