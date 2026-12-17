import Mathlib
import Proofs.ten_var_poly_valuation
import Proofs.iterated_derivative_eval
import Proofs.coeff_nat_abs_sum_bounds
import Proofs.polynomial_degree_bounds_3
import Proofs.polynomial_valuation_bounds
import Proofs.homogeneous_substitution_inverse

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.polynomial_height_bounds

open MvPolynomial NumberField IsDedekindDomain elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E

noncomputable section

section Num

theorem sum_of_powers_bound {δ a b e : ℕ} (hδ : 2 ≤ δ) (ha : a < e) (hb : b < e) : δ ^ a + δ ^ b ≤ δ ^ e := by
  have h1 : δ ^ a ≤ δ ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : δ ^ b ≤ δ ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have : δ ^ e = δ * δ ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
  calc δ ^ a + δ ^ b ≤ δ ^ (e - 1) + δ ^ (e - 1) := Nat.add_le_add h1 h2
    _ = 2 * δ ^ (e - 1) := by ring
    _ ≤ δ * δ ^ (e - 1) := Nat.mul_le_mul_right _ hδ
    _ = δ ^ e := this.symm

theorem product_of_exponentials_bound {δ x y a b e : ℕ} (hδ : 2 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (hy : y ≤ 2 ^ δ ^ b) (ha : a < e)
    (hb : b < e) : x * y ≤ 2 ^ δ ^ e :=
  calc x * y ≤ 2 ^ δ ^ a * 2 ^ δ ^ b := Nat.mul_le_mul hx hy
    _ = 2 ^ (δ ^ a + δ ^ b) := (pow_add _ _ _).symm
    _ ≤ 2 ^ δ ^ e := Nat.pow_le_pow_right (by norm_num) (sum_of_powers_bound hδ ha hb)

theorem monotone_doubly_exponential_bound {δ x a e : ℕ} (hδ : 1 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (h : a ≤ e) : x ≤ 2 ^ δ ^ e :=
  hx.trans (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hδ h))

theorem sum_of_doubly_exponentials_bound {δ x y a b e : ℕ} (hδ : 2 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (hy : y ≤ 2 ^ δ ^ b) (ha : a < e)
    (hb : b < e) : x + y ≤ 2 ^ δ ^ e := by
  have h1 := monotone_doubly_exponential_bound (by omega) hx (show a ≤ e - 1 by omega)
  have h2 := monotone_doubly_exponential_bound (by omega) hy (show b ≤ e - 1 by omega)
  calc x + y ≤ 2 ^ δ ^ (e - 1) * 2 ^ δ ^ 0 := by simp; omega
    _ ≤ _ := product_of_exponentials_bound hδ le_rfl le_rfl (by omega) (by omega)

theorem power_of_doubly_exponential_bound {δ x k a b e : ℕ} (hδ : 1 ≤ δ) (hx : x ≤ 2 ^ δ ^ a) (hk : k ≤ δ ^ b) (h : a + b ≤ e) :
    x ^ k ≤ 2 ^ δ ^ e :=
  calc x ^ k ≤ (2 ^ δ ^ a) ^ k := Nat.pow_le_pow_left hx k
    _ = 2 ^ (δ ^ a * k) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (δ ^ a * δ ^ b) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul le_rfl hk)
    _ = 2 ^ δ ^ (a + b) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hδ h)

theorem power_le_doubly_exponential {δ x a : ℕ} (hx : x ≤ δ ^ a) : x ≤ 2 ^ δ ^ a :=
  hx.trans Nat.lt_two_pow_self.le

theorem factorial_doubly_exponential_bound {δ n a : ℕ} (hδ : 1 ≤ δ) (hn : n ≤ δ ^ a) : n.factorial ≤ 2 ^ δ ^ (2 * a) :=
  (Nat.factorial_le_pow n).trans (power_of_doubly_exponential_bound hδ (power_le_doubly_exponential hn) hn (by omega))

theorem sequence_selector_def (δ K : ℕ) (hδ : 1024 ≤ δ) (hK1 : 1 ≤ K) (hK : K ≤ δ) :
    K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1)) ≤ δ ^ 673 ∧
    10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) + δ ^ 63 * (K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1))) + 1 ≤
      (20 * δ ^ 63 * K) * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) ∧
    10 * K * δ ^ 86 * (20 * δ ^ 63 * K) ^ 8 < δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 ∧
    δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1 ≤ δ ^ 673 := by
  set A := 20 * δ ^ 63 * K with hA
  have moller_column_decomposition : 1 ≤ δ ^ 63 := Nat.one_le_pow _ _ (by omega)
  have hA1 : 20 * K ≤ A := by rw [hA]; nlinarith
  have normalized_cross_term : A ≤ 20 * δ ^ 64 := by rw [hA, pow_succ]; nlinarith
  have h_pow_le_pow_8 : 20 ^ 10 ≤ δ ^ 5 := (show 20 ^ 10 ≤ 1024 ^ 5 by norm_num).trans (Nat.pow_le_pow_left hδ 5)
  have formal_implicit_fn_hyp : A ^ 9 ≤ 20 ^ 9 * δ ^ 576 := by
    calc A ^ 9 ≤ (20 * δ ^ 64) ^ 9 := Nat.pow_le_pow_left normalized_cross_term 9
      _ = _ := by ring
  have hpos : 1 ≤ δ ^ 86 * A ^ 9 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hD1 : δ ^ 86 * A ^ 9 + 1 ≤ 2 * 20 ^ 9 * δ ^ 662 := by
    calc _ ≤ 2 * (δ ^ 86 * A ^ 9) := by omega
      _ ≤ 2 * (δ ^ 86 * (20 ^ 9 * δ ^ 576)) := by gcongr
      _ = _ := by ring
  have pow_add_split : δ ^ 662 * δ ^ 6 = δ ^ 668 := by rw [← pow_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc K * (10 * (δ ^ 86 * A ^ 9 + 1)) ≤ δ * (10 * (2 * 20 ^ 9 * δ ^ 662)) := by gcongr
      _ = 20 ^ 10 * δ ^ 663 := by ring
      _ ≤ δ ^ 5 * δ ^ 663 := by gcongr
      _ = δ ^ 668 := by rw [← pow_add]
      _ ≤ δ ^ 673 := Nat.pow_le_pow_right (by omega) (by omega)
  · have hX : 2 ≤ δ ^ 63 * K := by
      have : δ ≤ δ ^ 63 := Nat.le_self_pow (by norm_num) δ
      nlinarith
    set D := δ ^ 86 * A ^ 9 + 1 with hd_def
    have hD : 1 ≤ D := by omega
    have e2 : δ ^ 63 * (K * (10 * D)) = 10 * (δ ^ 63 * K * D) := by ring
    have eval_rename_sum_inr_eq_aeval_map : A * D = 20 * (δ ^ 63 * K * D) := by rw [hA]; ring
    have h4 : 2 * D ≤ δ ^ 63 * K * D := Nat.mul_le_mul_right D hX
    rw [e2, eval_rename_sum_inr_eq_aeval_map]; omega
  · calc 10 * K * δ ^ 86 * A ^ 8 < A * δ ^ 86 * A ^ 8 + 1 := by
          have : 0 < δ ^ 86 * A ^ 8 := by positivity
          nlinarith
      _ = _ := by ring
  · calc _ ≤ 2 * 20 ^ 9 * δ ^ 662 := hD1
      _ ≤ 20 ^ 10 * δ ^ 662 := by gcongr; norm_num
      _ ≤ δ ^ 5 * δ ^ 662 := by gcongr
      _ = δ ^ 667 := by rw [← pow_add]
      _ ≤ δ ^ 673 := Nat.pow_le_pow_right (by omega) (by omega)

theorem polynomial_inequality_with_exponent (δ K z ρ : ℕ) (hδ : 1024 ≤ δ) (hK1 : 1 ≤ K) (hK : K ≤ δ) (hz2 : 2 ≤ z) (hz : z ≤ 10)
    (hρ : ρ ≤ δ ^ 86) :
    K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1)) * ρ *
      (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) + δ ^ 63 * (K * (10 * (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1))) + 1) ^ (z - 2) <
      (δ ^ 86 * (20 * δ ^ 63 * K) ^ 9 + 1) ^ z := by
  obtain ⟨-, h2, h3, -⟩ := sequence_selector_def δ K hδ hK1 hK
  set A := 20 * δ ^ 63 * K
  set D1 := δ ^ 86 * A ^ 9 + 1
  have hA : 1 ≤ A := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hD : 0 < D1 := by positivity
  calc _ ≤ (10 * K * D1) * δ ^ 86 * (A * D1) ^ (z - 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (le_of_eq (by ring)) hρ) (Nat.pow_le_pow_left h2 _)
    _ = (10 * K * δ ^ 86 * A ^ (z - 2)) * D1 ^ (z - 1) := by
        rw [mul_pow, show z - 1 = (z - 2) + 1 by omega, pow_succ]; ring
    _ ≤ (10 * K * δ ^ 86 * A ^ 8) * D1 ^ (z - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA (by omega)))
    _ < D1 * D1 ^ (z - 1) := Nat.mul_lt_mul_of_pos_right h3 (by positivity)
    _ = D1 ^ z := by rw [← pow_succ']; congr 1; omega

end Num

section valuation_pullback_relations

theorem support_of_scalar_mult_polynomial (n : ℤ) (hn : n ≠ 0) (p : ten_var_poly) : (C n * p).support = p.support := by
  ext m
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, coeff_C_mul]
  exact not_congr ⟨fun h => (mul_eq_zero.1 h).resolve_left hn, fun h => by rw [h, mul_zero]⟩

theorem total_degree_of_scalar_mult_polynomial (n : ℤ) (hn : n ≠ 0) (p : ten_var_poly) : (C n * p).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_of_scalar_mult_polynomial n hn]

theorem variable_substitution_preserves_property (j : Fin 10) (n : ℤ) (hn : n ≠ 0) (p : ten_var_poly) (h : is_leading_term_filtered_submodule_leading_term_transcendence j p) : is_leading_term_filtered_submodule_leading_term_transcendence j (C n * p) := by
  refine ⟨⟨by rw [vars_C_mul n hn]; exact h.1.1, ?_⟩, by rw [total_degree_of_scalar_mult_polynomial n hn]; exact h.2⟩
  rw [total_degree_of_scalar_mult_polynomial n hn, coeff_C_mul]; exact mul_ne_zero hn h.1.2

theorem homogeneous_degree_one_bound (p : ten_var_poly) (h : p.IsHomogeneous 1) : p.totalDegree ≤ 1 := by
  by_cases hp : p = 0
  · simp [hp]
  · exact (h.totalDegree hp).le

variable (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b)
include hc

theorem cone_membership_sum_and_preservation (H : ten_var_poly) : (bind₁ (upper_unipotent_3x3 j c) H).totalDegree = H.totalDegree :=
  (main_result_field_extension_existence_3_2 10 j c b hc H).1

theorem bind1_preserves_total_degree_polynomial_height_bounds_7_3 (H : ten_var_poly) : (bind₁ (minus_endomorphism j c) H).totalDegree = H.totalDegree :=
  (main_result_field_extension_existence_3_2 10 j c b hc H).2.1

theorem scalar_mul_norm_bound (H : ten_var_poly) : mv_polynomial_l1_norm_height_bounds_and_derivations (bind₁ (upper_unipotent_3x3 j c) H) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations H * (b + 1) ^ H.totalDegree :=
  (main_result_field_extension_existence_3_2 10 j c b hc H).2.2.1

theorem bind1_coefficient_bound_polynomial_height_bounds_7_3 (H : ten_var_poly) : mv_polynomial_l1_norm_height_bounds_and_derivations (bind₁ (minus_endomorphism j c) H) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations H * (b + 1) ^ H.totalDegree :=
  (main_result_field_extension_existence_3_2 10 j c b hc H).2.2.2.1

theorem bind1_inverse_right_polynomial_height_bounds_7 (H : ten_var_poly) : bind₁ (upper_unipotent_3x3 j c) (bind₁ (minus_endomorphism j c) H) = H :=
  (main_result_field_extension_existence_3_2 10 j c b hc H).2.2.2.2.1

theorem bind1_inverse_left_polynomial_height_bounds_7 (H : ten_var_poly) : bind₁ (minus_endomorphism j c) (bind₁ (upper_unipotent_3x3 j c) H) = H :=
  (main_result_field_extension_existence_3_2 10 j c b hc H).2.2.2.2.2.1

theorem bind1_preserves_property_higher_index (j' : Fin 10) (hj : j < j') (H : ten_var_poly) (h : is_leading_term_filtered_submodule_leading_term_transcendence j' H) : is_leading_term_filtered_submodule_leading_term_transcendence j' (bind₁ (upper_unipotent_3x3 j c) H) :=
  ⟨((main_result_field_extension_existence_3_2 10 j c b hc H).2.2.2.2.2.2 j' hj).1 h.1, by rw [cone_membership_sum_and_preservation j c b hc]; exact h.2⟩

theorem map_bind1_preserves (P : Polynomial ten_var_poly) {a b' : ℕ} (h : boolean_formula P a b') :
    boolean_formula (P.map (bind₁ (upper_unipotent_3x3 j c) : ten_var_poly →ₐ[ℤ] ten_var_poly).toRingHom) a b' :=
  pred_map_ring_hom _ (fun p => (cone_membership_sum_and_preservation j c b hc p).le) h

theorem map_bind1_degree_bound (P : Polynomial ten_var_poly) (D : ℕ) (h : boolean_formula P D 0) :
    tower_bound_product (P.map (bind₁ (upper_unipotent_3x3 j c) : ten_var_poly →ₐ[ℤ] ten_var_poly).toRingHom) ≤ tower_bound_product P * (b + 1) ^ D :=
  poly_valuation_map_le _ P D _ (fun a ha => (scalar_mul_norm_bound j c b hc a).trans
    (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (by omega) ha))) (fun n => by simpa using h n)

theorem aeval_identity {F : Type*} [Field F] (ξ : Fin 10 → F) (i : Fin 10) :
    aeval (fun i => aeval ξ (minus_endomorphism j c i)) (upper_unipotent_3x3 j c i) = ξ i := by
  rw [← aeval_bind₁ ξ (minus_endomorphism j c), show upper_unipotent_3x3 j c i = bind₁ (upper_unipotent_3x3 j c) (X i) by simp,
    bind1_inverse_left_polynomial_height_bounds_7 j c b hc]
  simp

end valuation_pullback_relations

theorem constant_coefficient_formula (lam : Fin 10 → ten_var_poly) (μ T' c : ℕ) (N partial_derivative_product : Polynomial ten_var_poly) (α β' : ten_var_poly) :
    (auxiliary_polynomial_construction_valuation_height_main lam μ T' c N partial_derivative_product α β').coeff 0 =
      C (((T' + μ).factorial ^ partial_derivative_product.natDegree : ℕ) : ℤ) * (α * N.coeff 0 + β' * partial_derivative_product.leadingCoeff) := by
  unfold auxiliary_polynomial_construction_valuation_height_main
  rw [Finset.sum_range_succ']
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, mul_pow,
    pow_zero, mul_one, Nat.sub_zero, Polynomial.coeff_C_zero, Polynomial.leadingCoeff]
  have h0 : ∀ (i : ℕ) (p : Polynomial ten_var_poly), (Polynomial.X ^ (i + 1) * p).coeff 0 = 0 := fun i p => by
    rw [Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  simp only [h0, mul_zero, Finset.sum_const_zero, zero_add]
  ring

end
end elliptic_torsion_conjecture.X.polynomial_height_bounds
