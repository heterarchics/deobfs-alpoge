import Proofs.diophantine_elimination

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.implies_main_dichotomy
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy MvPolynomial Height
open Fintype (card)

theorem bounded_poly_degree_monotone_in_bound {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (hb : b ≤ b')
    (h : number_field_height_closure.size_constraints X b P) :
    number_field_height_closure.size_constraints X b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩

theorem support_size_decreases (A L : ℕ) (h : A ≤ L) : 2 * (2 ^ 2 ^ L + 2 ^ A) + 2 ≤ 2 ^ 2 ^ (L + 2) := by
  have h1 : 2 ^ A ≤ 2 ^ 2 ^ L :=
    Nat.pow_le_pow_right (by norm_num) (h.trans (Nat.lt_two_pow_self (n := L)).le)
  have h2 : 2 ^ 2 ^ (L + 2) = (2 ^ 2 ^ L) ^ 4 := by
    rw [pow_add, pow_mul]
    norm_num
  have hu : 2 ≤ 2 ^ 2 ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  rw [h2]
  generalize 2 ^ 2 ^ L = u at h1 hu ⊢
  have h3 : 8 ≤ u ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ u ^ 3 := Nat.pow_le_pow_left hu 3
  have h4 : u ^ 4 = u ^ 3 * u := by ring
  rw [h4]
  nlinarith

theorem linear_bounded_by_exponential (A : ℕ) : A + 1 ≤ 2 ^ (4 * A + 4) :=
  calc A + 1 ≤ 2 ^ A := Nat.lt_two_pow_self (n := A)
    _ ≤ 2 ^ (4 * A + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem linear_bound_by_auxiliary_function (A L : ℕ) : 2 * A + 1 ≤ auxiliary_degree_parameter_def A L := by
  unfold auxiliary_degree_parameter_def witt_vector_height_assembly.hensel_lift_transcendence.threshold_parameter
  have hK := linear_bounded_by_exponential A
  generalize 2 ^ (4 * A + 4) = K at hK ⊢
  have h3 : K + 1 ≤ (K + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  calc 2 * A + 1 ≤ 10 ^ 12 * (K + 1) := by omega
    _ ≤ 10 ^ 12 * (K + 1) ^ 3 := Nat.mul_le_mul_left _ h3
    _ = 10 ^ 12 * (K + 1) ^ 3 * 1 * 1 := by ring
    _ ≤ 10 ^ 12 * (K + 1) ^ 3 * 1 * (L + 2 + 1) := Nat.mul_le_mul_left _ (by omega)

theorem quadratic_bound_by_tower_exponential (A L m : ℕ) : 2 * A ^ 2 ≤ (m + 2) ^ 2 ^ 2 ^ auxiliary_degree_parameter_def A L := by
  have h1 := linear_bound_by_auxiliary_function A L
  have h2 : auxiliary_degree_parameter_def A L ≤ 2 ^ 2 ^ auxiliary_degree_parameter_def A L := by
    generalize auxiliary_degree_parameter_def A L = n
    exact (Nat.lt_two_pow_self (n := n)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self (n := n)).le)
  generalize 2 ^ 2 ^ auxiliary_degree_parameter_def A L = N at h2
  have hA : A ≤ 2 ^ A := (Nat.lt_two_pow_self (n := A)).le
  calc 2 * A ^ 2 ≤ 2 * (2 ^ A) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA 2)
    _ = 2 ^ (2 * A + 1) := by ring
    _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (h1.trans h2)
    _ ≤ (m + 2) ^ N := Nat.pow_le_pow_left (by omega) N

theorem quadratic_bounded_via_log {A L m X : ℕ} {J : ℝ} (hX : 2 ≤ X)
    (left_kernel_of_one_minus_eps : ((m + 2) ^ 2 ^ 2 ^ auxiliary_degree_parameter_def A L : ℕ) * Real.log X ≤ J) : (A : ℝ) ^ 2 ≤ J := by
  have h1 : 2 * A ^ 2 ≤ (m + 2) ^ 2 ^ 2 ^ auxiliary_degree_parameter_def A L := quadratic_bound_by_tower_exponential A L m
  have hl : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h2 := Real.log_two_gt_d9
  generalize (m + 2) ^ 2 ^ 2 ^ auxiliary_degree_parameter_def A L = T at h1 left_kernel_of_one_minus_eps
  have h_coeff_eq_3 : 2 * (A : ℝ) ^ 2 ≤ T := by exact_mod_cast h1
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h_last_bound : (0 : ℝ) ≤ Real.log 2 := by linarith
  nlinarith [mul_le_mul h_coeff_eq_3 hl h_last_bound hT, sq_nonneg (A : ℝ)]

theorem polynomial_exponential_inequality_exponential_polynomial_growth_bounds_2 {A n : ℕ} {J : ℝ} (hA : 1 ≤ A) (left_kernel_of_one_minus_eps : 1 ≤ J) (hn : n ≤ A + 1) :
    (n : ℝ) * (((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1)) ≤
        ((2 ^ (4 * A + 4) : ℕ) : ℝ) * J := by
  have h1 : ((A + 1 : ℕ) : ℝ) ≤ ((2 ^ A : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := A)
  have h2 : ((2 : ℕ) : ℝ) ≤ ((2 ^ A : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ 2 ^ A from (Nat.pow_le_pow_right (by norm_num) hA : 2 ^ 1 ≤ 2 ^ A))
  have hn' : (n : ℝ) ≤ (A : ℝ) + 1 := by exact_mod_cast hn
  push_cast at h1 h2 ⊢
  have e : (2 : ℝ) ^ (4 * A + 4) = ((2 : ℝ) ^ A) ^ 4 * 16 := by ring
  rw [e]
  generalize (2 : ℝ) ^ A = a at h1 h2 ⊢
  have hA' : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : (a + 2) * (A * (a * J) + 1) ≤ 2 * a * (2 * a ^ 2 * J) := by
    have : A * (a * J) + 1 ≤ 2 * a ^ 2 * J := by
      have haJ : 0 ≤ a * J := mul_nonneg (by linarith) (by linarith)
      have t1 : (A : ℝ) * (a * J) ≤ a * (a * J) := mul_le_mul_of_nonneg_right (by linarith) haJ
      have t2 : J ≤ a * J := le_mul_of_one_le_left (by linarith) (by linarith)
      have bound_on_bind_one_pow_lie_lattice_entry_bounds : a * J ≤ a * (a * J) := le_mul_of_one_le_left haJ (by linarith)
      have symplectic_action_implies_matrix_en : a * (a * J) = a ^ 2 * J := by ring
      linarith
    have : a + 2 ≤ 2 * a := by linarith
    apply mul_le_mul <;> nlinarith
  calc (n : ℝ) * ((a + 2) * (A * (a * J) + 1)) ≤ a * (2 * a * (2 * a ^ 2 * J)) := by
        apply mul_le_mul (by linarith) h3 (by positivity) (by linarith)
    _ ≤ a ^ 4 * 16 * J := by nlinarith [sq_nonneg a, pow_pos (show (0:ℝ) < a by linarith) 4]

theorem zero_entry_implies_opaque_predicate {s κ m : ℕ} {J : ℝ} (t : Fin s → ℚ) (a : Fin s) (hκ : 1 ≤ κ) (left_kernel_of_one_minus_eps : 0 ≤ J)
    (ha : t a = 0) :
    number_field_height_closure.small_height_root_exists κ m J t := by
  classical
  refine ⟨X a, X_ne_zero a, ⟨?_, fun d => ?_⟩, by simpa using ha⟩
  · rw [totalDegree_X]; exact hκ
  · rw [MvPolynomial.X, coeff_monomial]
    split_ifs <;> simp [bounded_height_framework.negation_vector, left_kernel_of_one_minus_eps]

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.implies_main_dichotomy

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy MvPolynomial Height
open Fintype (card)

theorem main_result_17 : implies_main_dichotomy := by
  intro constraint_poly_hensel_lift_transcendence power_param mono height normalized_weyl_element
  intro A L m X s ι Φ _ _ e ρ y ξ J hA a_jl_decomposition hs hX hρ het hξ hy left_kernel_of_one_minus_eps
  classical
  have nonvanishing_log_representation : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) nonvanishing_log_representation) left_kernel_of_one_minus_eps
  by_cases hz : ∃ a, y (e a) = 0
  · obtain ⟨a, ha⟩ := hz
    exact Or.inr (implies_main_dichotomy.zero_entry_implies_opaque_predicate (y ∘ e) a Nat.one_le_two_pow j_squared_eq_neg_one ha)
  push_neg at hz
  obtain ⟨v, r, ρ', x, V, f, boolean_component_weight, hr, hsr, h_one_le_rho, det_ratio_eq, hx0, htan, hxe, hf, hP⟩ :=
    constraint_poly_hensel_lift_transcendence X (2 ^ 2 ^ L) (2 ^ A) s ι Φ e ρ y ξ hX hρ het hξ hz
  by_cases hF : nonvanishing_condition_variable_elimination_step_group ξ y v (2 * J)
  · exact Or.inl ⟨v, boolean_component_weight, hF⟩
  right
  have h_card_le_2 : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hA1 : 1 ≤ A := by omega
  have hsq := implies_main_dichotomy.quadratic_bounded_via_log (A := A) (L := L) (m := m) hX left_kernel_of_one_minus_eps
  have hJ1 : 1 ≤ J := le_trans (one_le_pow₀ (by exact_mod_cast hA1)) hsq
  have pfaffian_as_determinant_of_submatrix : (s : ℝ) ^ 2 ≤ J :=
    le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : s ≤ A)) 2) hsq
  have hg := power_param s {i // aeval y (ξ i) ≠ 0} (fun i => aeval y (ξ i.1))
    (Matrix.of fun a i => edge_point y (v a) (ξ i.1)) (2 * J) (fun i => i.2) hF
  have hxf : x ∘ f = fun i => aeval y (ξ i.1) := funext fun i => (hf i).1
  have trans_basis_struct : V.submatrix id f = Matrix.of fun a i => edge_point y (v a) (ξ i.1) := by
    ext a i
    simp [(hf i).2 a]
  have hg' : witt_vector_height_assembly.hensel_lift_transcendence.auxiliary_bound_property_hensel_lift_transcendence (x ∘ f) (V.submatrix id f) (2 * J - (s : ℝ) ^ 2) :=
      by
    rw [hxf, trans_basis_struct]
    exact hg
  have h_det_bound : witt_vector_height_assembly.hensel_lift_transcendence.auxiliary_bound_property_hensel_lift_transcendence x V (J / ((1 : ℕ) : ℝ)) :=
    mono (Fin s) _ _ f x V _ _ (by rw [Nat.cast_one, div_one]; linarith) hg'
  have hb : ∀ l, logHeight₁ (x l) ≤ ((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1) := by
    intro l
    obtain ⟨P, hPb, hPx⟩ := hP l
    rw [hPx]
    refine (height _ ι y P _ hPb hy).trans ?_
    have h_bound_43 : (card ι : ℝ) ≤ A := by exact_mod_cast (by omega : card ι ≤ A)
    have h0 : (0 : ℝ) ≤ 2 ^ A * J := by positivity
    gcongr
  have hsum : ∑ l, logHeight₁ (x l) ≤ ((2 ^ (4 * A + 4) : ℕ) : ℝ) * J :=
    calc ∑ l, logHeight₁ (x l) ≤ ∑ _l : Fin s ⊕ Fin r,
          ((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1) :=
          Finset.sum_le_sum fun l _ => hb l
      _ = ((s + r : ℕ) : ℝ) * (((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1)) := by simp
      _ ≤ _ := implies_main_dichotomy.polynomial_exponential_inequality_exponential_polynomial_growth_bounds_2 hA1 hJ1 (by omega)
  have hrel := normalized_weyl_element (2 ^ (4 * A + 4)) 1 (L + 2) m one_pos Nat.one_le_two_pow s r X ρ' x V J hs hr
    ((hsr.trans (by omega)).trans (implies_main_dichotomy.linear_bounded_by_exponential A)) hX
    (fun i => ⟨implies_main_dichotomy.bounded_poly_degree_monotone_in_bound (by omega) (implies_main_dichotomy.support_size_decreases A L a_jl_decomposition) (h_one_le_rho i).1,
        (h_one_le_rho i).2⟩)
    det_ratio_eq hx0 htan left_kernel_of_one_minus_eps hsum h_det_bound
  have hxy : (fun i => x (.inl i)) = y ∘ e := funext hxe
  rw [hxy] at hrel
  exact hrel

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
