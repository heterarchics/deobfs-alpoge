module
public import Proofs.number_field_p_adic
public import Proofs.cubic_degree_bound
public import Proofs.minkowski_house_bound
public import Proofs.aeval_minpoly_properties
public import Proofs.determinant_norm_bounds
public import Proofs.minimal_poly_coeff_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer.height_bounds_and_polynomial_evaluation
open NumberField Module
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

theorem integral_basis_existence_height_bounds_and_polynomial_evaluation : integral_basis_existence_bounded_height_framework :=
  chain_of_propositions_holds exists_integral_element_small_house_bounded_height_framework_3 minimal_polynomial_coefficient_bound_main exists_common_denominator_finset coordinate_valuation_bound_restated

theorem valuation_nonneg_witt_vector_weight_filtration (n : ℤ) : 0 ≤ negation_vector n := Real.log_nonneg (le_max_left _ _)

theorem abs_int_le_exp_log (n : ℤ) : |(n : ℝ)| ≤ Real.exp (negation_vector n) := by
  unfold negation_vector
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

theorem log_bound_monotone {m n : ℤ} (h : |(m : ℝ)| ≤ |(n : ℝ)|) : negation_vector m ≤ negation_vector n := by
  unfold negation_vector
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le_max le_rfl h)

theorem log_bound_le_log_height_bounds_and_polynomial_evaluation {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) : negation_vector n ≤ Real.log B := by
  unfold negation_vector
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem p_adic_mul_le_add (m n : ℤ) : negation_vector (m * n) ≤ negation_vector m + negation_vector n := by
  unfold negation_vector
  rw [← Real.log_mul (lt_max_of_lt_left one_pos).ne' (lt_max_of_lt_left one_pos).ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (zero_le_one.trans (le_max_left _ _)))

theorem log_bound_eq_log_nat {w : ℕ} (hw : 1 ≤ w) : negation_vector (w : ℤ) = Real.log w := by
  unfold negation_vector
  have : (1 : ℝ) ≤ w := by exact_mod_cast hw
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right this]

section Laws
variable (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) {F : Type} [Field F] [NumberField F]
include f_is_additive

theorem unit_lower_bound : 1 ≤ discr_log_bound_height_bound_monomial_system F := (f_is_additive F).1

theorem height_mul_le_add_height_bounds_and_polynomial_evaluation (x y : 𝓞 F) : log_house (x * y) ≤ log_house x + log_house y := ((f_is_additive F).2 x y).1

theorem height_add_le_max_add_one_height_bounds_and_polynomial_evaluation (x y : 𝓞 F) : log_house (x + y) ≤ max (log_house x) (log_house y) + 1 := ((f_is_additive F).2 x y).2.1

theorem height_neg_eq_height_bounds_and_polynomial_evaluation (x : 𝓞 F) : log_house (-x) = log_house x := ((f_is_additive F).2 x x).2.2.1

theorem height_nonneg_height_bounds_and_polynomial_evaluation (x : 𝓞 F) : 0 ≤ log_house x := ((f_is_additive F).2 x x).2.2.2.1

theorem height_mul_lower_bound_height_bounds_and_polynomial_evaluation (x : 𝓞 F) {y : 𝓞 F} (hy : y ≠ 0) :
    log_house x ≤ log_house (x * y) + ((finrank ℚ F : ℝ) - 1) * log_house y :=
  ((f_is_additive F).2 x y).2.2.2.2.1 hy

theorem height_le_iff_all_places_exp (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) :
    log_house x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((f_is_additive F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem height_int_eq_abs (n : ℤ) : log_house (n : 𝓞 F) = negation_vector n := ((f_is_additive F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem height_zero_eq_zero_number_field_p_adic_transfer : log_house (0 : 𝓞 F) = 0 := by
  have h := height_int_eq_abs f_is_additive (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  simp [negation_vector]

theorem height_one_height_bounds_and_polynomial_evaluation : log_house (1 : 𝓞 F) = 0 := by
  have h := height_int_eq_abs f_is_additive (F := F) 1
  rw [Int.cast_one] at h
  rw [h]
  simp [negation_vector]

theorem height_pow_le_mul_height_bounds_and_polynomial_evaluation (x : 𝓞 F) (n : ℕ) : log_house (x ^ n) ≤ n * log_house x := by
  induction n with
  | zero => simp [height_one_height_bounds_and_polynomial_evaluation f_is_additive]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [height_mul_le_add_height_bounds_and_polynomial_evaluation f_is_additive (x ^ n) x]

theorem height_zsmul_le_add (n : ℤ) (x : 𝓞 F) : log_house (n • x) ≤ negation_vector n + log_house x := by
  rw [zsmul_eq_mul, ← height_int_eq_abs f_is_additive (F := F)]
  exact height_mul_le_add_height_bounds_and_polynomial_evaluation f_is_additive _ _

theorem height_sum_bound_p_adic_valuation_height_identities_2 {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, log_house (g i) ≤ B) : log_house (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height_zero_eq_zero_number_field_p_adic_transfer f_is_additive (F := F), hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := height_add_le_max_add_one_height_bounds_and_polynomial_evaluation f_is_additive (g a) (∑ i ∈ s, g i)
    have h4 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h5 : max (log_house (g a)) (log_house (∑ i ∈ s, g i)) ≤ B + s.card := max_le (by linarith) h2
    push_cast
    linarith

end Laws

theorem height_axioms_imply_bounded_remainder (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) : bounded_remainder_mod_integer := by
  intro d
  refine ⟨2 * (d : ℝ) * (cubic_degree_bound_bounded_height_framework d : ℝ) + d, ?_⟩
  intro F _ _ hd x m hm
  obtain ⟨θ, f, Δ, co, hT⟩ := integral_basis_existence_height_bounds_and_polynomial_evaluation F d hd
  have hD : 1 ≤ discr_log_bound_height_bound_monomial_system F := unit_lower_bound f_is_additive
  have hK : log_house θ ≤ (cubic_degree_bound_bounded_height_framework d : ℝ) * discr_log_bound_height_bound_monomial_system F := hT.hθ
  have hΔ : negation_vector Δ ≤ (cubic_degree_bound_bounded_height_framework d : ℝ) * discr_log_bound_height_bound_monomial_system F := hT.negation_vector_bound_3
  have h_delta_m_ne_zero : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) - ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have h_ne_zero_right : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := height_mul_lower_bound_height_bounds_and_polynomial_evaluation f_is_additive y h_ne_zero_right
  rw [hd, height_int_eq_abs f_is_additive] at h1
  have log_height_bound : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      log_house ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ negation_vector Δ + negation_vector m + d * log_house θ := by
    intro a _
    have r1 := height_zsmul_le_add f_is_additive (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : negation_vector (co x a % (Δ * m)) ≤ negation_vector (Δ * m) := by
      apply log_bound_monotone
      have hn := Int.emod_nonneg (co x a) h_delta_m_ne_zero
      have hl := Int.emod_lt (co x a) h_delta_m_ne_zero
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have real_inequality_convexity := p_adic_mul_le_add Δ m
    have zmod4_eval_ring_hom := height_pow_le_mul_height_bounds_and_polynomial_evaluation f_is_additive θ a
    have etale_lifting_2 : (a : ℝ) * log_house θ ≤ d * log_house θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive θ)
    linarith
  have hB : 0 ≤ negation_vector Δ + negation_vector m + d * log_house θ := by
    have := valuation_nonneg_witt_vector_weight_filtration Δ; have := valuation_nonneg_witt_vector_weight_filtration m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive θ)
    linarith
  have h2 := height_sum_bound_p_adic_valuation_height_identities_2 f_is_additive Finset.univ _ hB log_height_bound
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have moller_column_decomposition : ((d : ℝ) - 1) * negation_vector Δ ≤ d * negation_vector Δ := by nlinarith [valuation_nonneg_witt_vector_weight_filtration Δ]
  have h_log_le_linear : (d : ℝ) * negation_vector Δ ≤ d * ((cubic_degree_bound_bounded_height_framework d : ℝ) * discr_log_bound_height_bound_monomial_system F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have h_log_bound_12 : (d : ℝ) * log_house θ ≤ d * ((cubic_degree_bound_bounded_height_framework d : ℝ) * discr_log_bound_height_bound_monomial_system F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have h_finrank_pos : (d : ℝ) ≤ d * discr_log_bound_height_bound_monomial_system F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

end bounded_height_framework.V.number_field_p_adic_transfer.height_bounds_and_polynomial_evaluation
