module
public import Proofs.place_height_construction

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.polynomial_norm_bounds
open NumberField bounded_height_framework MvPolynomial

variable {F : Type} [Field F] [NumberField F]

theorem house_nonneg_root_height_bounds_3_3 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

theorem house_zero_root_height_bounds_3_3 : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

theorem house_one_le_one_root_height_bounds_3 : house ((1 : 𝓞 F) : F) ≤ 1 := by
  rw [show ((1 : 𝓞 F) : F) = 1 from map_one (algebraMap (𝓞 F) F)]
  unfold house
  rw [map_one]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  simp

theorem house_add_le_root_height_bounds_3_3 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

theorem house_mul_le_root_height_bounds_3_3 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem house_neg_eq_root_height_bounds_3_3 (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

theorem house_bound_by_abs (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ |(M : ℝ)| := by
  rw [show (((M : 𝓞 F)) : F) = (M : F) from map_intCast (algebraMap (𝓞 F) F) M]
  unfold house
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun φ => ?_
  simp [NumberField.canonicalEmbedding.apply_at]

theorem house_coe_le_nat (n : ℕ) : house (((n : 𝓞 F) : F)) ≤ n := by
  have h := house_bound_by_abs (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  simpa using h

section Poly
variable {σ : Type}

def poly_house_sum_house_and_log_height_properties (p : MvPolynomial σ (𝓞 F)) : ℝ :=
  ∑ m ∈ p.support, house ((p.coeff m : 𝓞 F) : F)

theorem poly_house_sum_nonneg_house_and_log_height_properties (p : MvPolynomial σ (𝓞 F)) : 0 ≤ poly_house_sum_house_and_log_height_properties p :=
  Finset.sum_nonneg fun _ _ => house_nonneg_root_height_bounds_3_3 _

theorem poly_house_sum_of_support_subset (p : MvPolynomial σ (𝓞 F)) {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆ s) :
    poly_house_sum_house_and_log_height_properties p = ∑ m ∈ s, house ((p.coeff m : 𝓞 F) : F) := by
  unfold poly_house_sum_house_and_log_height_properties
  refine Finset.sum_subset hs (fun m _ hm => ?_)
  rw [MvPolynomial.mem_support_iff, not_not] at hm
  rw [hm, house_zero_root_height_bounds_3_3]

theorem house_coeff_le_poly_house_sum_house_and_log_height_properties (p : MvPolynomial σ (𝓞 F)) (m : σ →₀ ℕ) :
    house ((p.coeff m : 𝓞 F) : F) ≤ poly_house_sum_house_and_log_height_properties p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => house ((p.coeff m : 𝓞 F) : F))
      (fun _ _ => house_nonneg_root_height_bounds_3_3 _) hm
  · rw [MvPolynomial.mem_support_iff, not_not] at hm
    rw [hm, house_zero_root_height_bounds_3_3]
    exact poly_house_sum_nonneg_house_and_log_height_properties p

theorem poly_house_sum_zero_house_and_log_height_properties : poly_house_sum_house_and_log_height_properties (0 : MvPolynomial σ (𝓞 F)) = 0 := by
  simp [poly_house_sum_house_and_log_height_properties]

theorem poly_house_sum_monomial_house_and_log_height_properties (m : σ →₀ ℕ) (c : 𝓞 F) : poly_house_sum_house_and_log_height_properties (MvPolynomial.monomial m c) = house (c : F) := by
  classical
  rw [poly_house_sum_of_support_subset _ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem poly_house_sum_C (c : 𝓞 F) : poly_house_sum_house_and_log_height_properties (C c : MvPolynomial σ (𝓞 F)) = house (c : F) := by
  rw [MvPolynomial.C_apply, poly_house_sum_monomial_house_and_log_height_properties]

theorem poly_house_sum_one_le : poly_house_sum_house_and_log_height_properties (1 : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [← MvPolynomial.C_1, poly_house_sum_C]
  exact house_one_le_one_root_height_bounds_3

theorem poly_house_sum_X_le (v : σ) : poly_house_sum_house_and_log_height_properties (X v : MvPolynomial σ (𝓞 F)) ≤ 1 := by
  rw [MvPolynomial.X, poly_house_sum_monomial_house_and_log_height_properties]
  exact house_one_le_one_root_height_bounds_3

theorem poly_house_sum_add_le_house_and_log_height_properties (p q : MvPolynomial σ (𝓞 F)) : poly_house_sum_house_and_log_height_properties (p + q) ≤ poly_house_sum_house_and_log_height_properties p + poly_house_sum_house_and_log_height_properties q := by
  classical
  rw [poly_house_sum_of_support_subset (p + q) MvPolynomial.support_add,
    poly_house_sum_of_support_subset p Finset.subset_union_left, poly_house_sum_of_support_subset q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact house_add_le_root_height_bounds_3_3 _ _

theorem poly_house_sum_neg (p : MvPolynomial σ (𝓞 F)) : poly_house_sum_house_and_log_height_properties (-p) = poly_house_sum_house_and_log_height_properties p := by
  unfold poly_house_sum_house_and_log_height_properties
  rw [MvPolynomial.support_neg]
  exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_neg, house_neg_eq_root_height_bounds_3_3]

theorem poly_house_sum_sub_le (p q : MvPolynomial σ (𝓞 F)) : poly_house_sum_house_and_log_height_properties (p - q) ≤ poly_house_sum_house_and_log_height_properties p + poly_house_sum_house_and_log_height_properties q := by
  rw [sub_eq_add_neg, ← poly_house_sum_neg q]
  exact poly_house_sum_add_le_house_and_log_height_properties _ _

theorem poly_house_sum_finset_sum_le_house_and_log_height_properties {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    poly_house_sum_house_and_log_height_properties (∑ i ∈ s, f i) ≤ ∑ i ∈ s, poly_house_sum_house_and_log_height_properties (f i) :=
  Finset.le_sum_of_subadditive poly_house_sum_house_and_log_height_properties poly_house_sum_zero_house_and_log_height_properties.le poly_house_sum_add_le_house_and_log_height_properties s f

theorem poly_house_sum_mul_le_house_and_log_height_properties (p q : MvPolynomial σ (𝓞 F)) : poly_house_sum_house_and_log_height_properties (p * q) ≤ poly_house_sum_house_and_log_height_properties p * poly_house_sum_house_and_log_height_properties q := by
  have e : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul]
  rw [e]
  calc poly_house_sum_house_and_log_height_properties (∑ a ∈ p.support, ∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b))
      ≤ ∑ a ∈ p.support, poly_house_sum_house_and_log_height_properties (∑ b ∈ q.support, MvPolynomial.monomial (a + b) (p.coeff a * q.coeff b)) :=
        poly_house_sum_finset_sum_le_house_and_log_height_properties _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, house ((p.coeff a : 𝓞 F) : F) * house ((q.coeff b : 𝓞 F) : F) := by
        refine Finset.sum_le_sum fun a _ => (poly_house_sum_finset_sum_le_house_and_log_height_properties _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [poly_house_sum_monomial_house_and_log_height_properties]
        exact house_mul_le_root_height_bounds_3_3 _ _
    _ = poly_house_sum_house_and_log_height_properties p * poly_house_sum_house_and_log_height_properties q := by
        unfold poly_house_sum_house_and_log_height_properties
        rw [Finset.sum_mul_sum]

theorem poly_house_sum_finset_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (𝓞 F)) :
    poly_house_sum_house_and_log_height_properties (∏ i ∈ s, f i) ≤ ∏ i ∈ s, poly_house_sum_house_and_log_height_properties (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using poly_house_sum_one_le
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (poly_house_sum_mul_le_house_and_log_height_properties _ _).trans (mul_le_mul_of_nonneg_left ih (poly_house_sum_nonneg_house_and_log_height_properties _))

theorem gauss_norm_pow_le_house_and_log_height_properties (p : MvPolynomial σ (𝓞 F)) (n : ℕ) : poly_house_sum_house_and_log_height_properties (p ^ n) ≤ poly_house_sum_house_and_log_height_properties p ^ n := by
  induction n with
  | zero => simpa using poly_house_sum_one_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (poly_house_sum_mul_le_house_and_log_height_properties _ _).trans (mul_le_mul_of_nonneg_right ih (poly_house_sum_nonneg_house_and_log_height_properties _))

theorem gauss_norm_smul_unit_le (u : ℤˣ) (p : MvPolynomial σ (𝓞 F)) : poly_house_sum_house_and_log_height_properties (u • p) ≤ poly_house_sum_house_and_log_height_properties p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact le_of_eq (by rw [one_smul])
  · exact le_of_eq (by rw [Units.neg_smul, one_smul, poly_house_sum_neg])

theorem gauss_norm_det_bound {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ (𝓞 F))) {B : ℝ} (hB : ∀ i j, poly_house_sum_house_and_log_height_properties (M i j) ≤ B) :
    poly_house_sum_house_and_log_height_properties M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc poly_house_sum_house_and_log_height_properties (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm n, poly_house_sum_house_and_log_height_properties (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := poly_house_sum_finset_sum_le_house_and_log_height_properties _ _
    _ ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n := by
        refine Finset.sum_le_sum fun σ _ => (gauss_norm_smul_unit_le _ _).trans ?_
        refine (poly_house_sum_finset_prod_le _ _).trans ?_
        rw [← Finset.card_univ, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun i _ => poly_house_sum_nonneg_house_and_log_height_properties _) (fun i _ => hB _ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

end Poly

theorem house_determinant_bound_root_height_bounds_3 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (𝓞 F)) {B : ℝ}
    (hB : ∀ i j, house ((A i j : 𝓞 F) : F) ≤ B) :
    house ((A.det : 𝓞 F) : F) ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  have h := gauss_norm_det_bound (σ := Empty) ((MvPolynomial.C : 𝓞 F →+* MvPolynomial Empty (𝓞 F)).mapMatrix A)
    (B := B) (fun i j => by rw [RingHom.mapMatrix_apply, Matrix.map_apply, poly_house_sum_C]; exact hB i j)
  rwa [← RingHom.map_det, poly_house_sum_C] at h

theorem height_nonneg_height_bounds_and_polynomial_evaluation (x : 𝓞 F) : 0 ≤ height_bound_monomial_system.log_house x := Real.log_nonneg (le_max_left _ _)

theorem max_one_house_eq_exp_log_house (x : 𝓞 F) : max 1 (house (x : F)) = Real.exp (height_bound_monomial_system.log_house x) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem house_le_exp_log (x : 𝓞 F) : house (x : F) ≤ Real.exp (height_bound_monomial_system.log_house x) :=
  (max_one_house_eq_exp_log_house x) ▸ le_max_right _ _

theorem house_bound_lift_growth (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) (h : house (x : F) ≤ Real.exp L) : height_bound_monomial_system.log_house x ≤ L := by
  unfold height_bound_monomial_system.log_house
  rw [← Real.log_exp L]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le (Real.one_le_exp hL) h)

theorem log_house_zero : height_bound_monomial_system.log_house (0 : 𝓞 F) = 0 := by
  unfold height_bound_monomial_system.log_house
  rw [house_zero_root_height_bounds_3_3, max_eq_left zero_le_one, Real.log_one]

theorem height_mul_le_add_height_bounds_and_polynomial_evaluation (x y : 𝓞 F) : height_bound_monomial_system.log_house (x * y) ≤ height_bound_monomial_system.log_house x + height_bound_monomial_system.log_house y := by
  refine house_bound_lift_growth _ (add_nonneg (height_nonneg_height_bounds_and_polynomial_evaluation x) (height_nonneg_height_bounds_and_polynomial_evaluation y)) ?_
  rw [Real.exp_add]
  exact (house_mul_le_root_height_bounds_3_3 x y).trans (mul_le_mul (house_le_exp_log x) (house_le_exp_log y)
    (house_nonneg_root_height_bounds_3_3 y) (Real.exp_pos _).le)

theorem log_house_pow_le (x : 𝓞 F) (n : ℕ) : height_bound_monomial_system.log_house (x ^ n) ≤ n * height_bound_monomial_system.log_house x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact house_bound_lift_growth _ le_rfl (by rw [Real.exp_zero]; exact house_one_le_one_root_height_bounds_3)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (height_mul_le_add_height_bounds_and_polynomial_evaluation _ _).trans (by linarith)

theorem log_house_finset_prod_le {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : height_bound_monomial_system.log_house (∏ i ∈ s, f i) ≤ ∑ i ∈ s, height_bound_monomial_system.log_house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact house_bound_lift_growth _ le_rfl (by rw [Real.exp_zero]; exact house_one_le_one_root_height_bounds_3)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (height_mul_le_add_height_bounds_and_polynomial_evaluation _ _).trans (by linarith)

theorem valuation_nonneg_witt_vector_weight_filtration (M : ℤ) : 0 ≤ negation_vector M := Real.log_nonneg (le_max_left _ _)

theorem max_one_int_abs_eq_exp_log_abs (M : ℤ) : max 1 |(M : ℝ)| = Real.exp (negation_vector M) :=
  (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm

theorem log_abs_le (M : ℤ) : Real.log |(M : ℝ)| ≤ negation_vector M := by
  rcases eq_or_ne M 0 with rfl | hM
  · simpa using valuation_nonneg_witt_vector_weight_filtration 0
  · exact Real.log_le_log (abs_pos.2 (by exact_mod_cast hM)) (le_max_right _ _)

theorem log_height_mul_le_add_gaussian_theta_transformations_3 (M M' : ℤ) : negation_vector (M * M') ≤ negation_vector M + negation_vector M' := by
  unfold negation_vector
  rw [← Real.log_mul (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  refine Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _)
      (le_trans zero_le_one (le_max_left _ _))

theorem valuation_of_product_le_sum_instance {ι : Type} (s : Finset ι) (f : ι → ℤ) : negation_vector (∏ i ∈ s, f i) ≤ ∑ i ∈ s, negation_vector (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [negation_vector]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (log_height_mul_le_add_gaussian_theta_transformations_3 _ _).trans (by linarith)

theorem house_bounded_by_exp_valuation (M : ℤ) : house (((M : 𝓞 F) : F)) ≤ Real.exp (negation_vector M) :=
  (house_bound_by_abs M).trans ((le_max_right _ _).trans (max_one_int_abs_eq_exp_log_abs M).le)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.polynomial_norm_bounds
