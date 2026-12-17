import Proofs.specialize_rename_compat
import Proofs.absolute_logarithm_bounds
import Proofs.fast_growing_dominance
import Proofs.stage_threshold_bounds

namespace multivariate_polynomial_homogeneous.height_bound_main.growth_degree_bounds

open bounded_height_framework bounded_height_framework.V
open MvPolynomial bounded_height_framework.V.number_field_p_adic_transfer bounded_height_framework.V.number_field_p_adic_transfer.polynomial_specialize_rename_compat

section section_context_2

variable {G : ℕ → ℕ}

theorem growing_function_exceeds_input_growing_function_exceeds_input_group (hG : algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  (Nat.lt_add_of_pos_right two_pos).trans_le ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem iterate_monotone_in_index (hG : algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (growing_function_exceeds_input_growing_function_exceeds_input_group hG b).le) h b

theorem iterate_nonnegative (hG : algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (growing_function_exceeds_input_growing_function_exceeds_input_group hG _))

theorem le_iterate_G_mono_right (hG : algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (iterate_monotone_in_index hG h b)

theorem sum_product_power_bound_same_iterate (hG : algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set z := G^[i] b
  have hz : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have h2 : (z + 2) ^ 2 ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hxy : x * y ≤ z * z := Nat.mul_le_mul hx hy
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  calc x ^ y ≤ (z + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G z := hz

theorem sum_two_bound (hG : algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  (sum_product_power_bound_same_iterate hG (le_iterate_G_mono_right hG hx (le_max_left i j))
    (le_iterate_G_mono_right hG hy (le_max_right i j))).1

theorem entropy_subadditive (hG : algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  (sum_product_power_bound_same_iterate hG (le_iterate_G_mono_right hG hx (le_max_left i j))
    (le_iterate_G_mono_right hG hy (le_max_right i j))).2.1

theorem two_pow_q_le_C (hG : algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  (sum_product_power_bound_same_iterate hG (le_iterate_G_mono_right hG hx (le_max_left i j))
    (le_iterate_G_mono_right hG hy (le_max_right i j))).2.2

theorem factorial_bound_iterated_growth (hG : algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  (Nat.factorial_le_pow x).trans (sum_product_power_bound_same_iterate hG hx hx).2.2

theorem lift_one_step (hG : algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem iterate_ninety_nine_le_diag_fast_growing_iterate_bounds (hG : algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[i] b ≤ algebraic_independence_bounding.diag_is_fast_growing G b :=
  iterate_monotone_in_index hG (hi.trans (iterate_nonnegative hG 99 b)) b

end section_context_2

section Norms

variable {σ τ : Type*}

def sum_abs_coeffs_bounded_complexity_framework (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_sum_over_superset {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : sum_abs_coeffs_bounded_complexity_framework P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem poly_coeff_sum_add_leq (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [coeff_sum_over_superset support_add,
    coeff_sum_over_superset (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_over_superset (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [h]
  exact Int.natAbs_add_le _ _

theorem coeff_sum_neg_eq (P : MvPolynomial σ ℤ) : sum_abs_coeffs_bounded_complexity_framework (-P) = sum_abs_coeffs_bounded_complexity_framework P := by
  simp [sum_abs_coeffs_bounded_complexity_framework, support_neg]

theorem coeff_sum_sub_le (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P - Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  rw [sub_eq_add_neg, ← coeff_sum_neg_eq Q]
  exact poly_coeff_sum_add_leq P (-Q)

theorem coeff_norm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_abs_coeffs_bounded_complexity_framework (f i) :=
  Finset.le_sum_of_subadditive sum_abs_coeffs_bounded_complexity_framework (by simp [sum_abs_coeffs_bounded_complexity_framework]) poly_coeff_sum_add_leq s f

theorem coeff_sum_monomial_le_iterate_growth_coefficient (a : σ →₀ ℕ) (c : ℤ) : sum_abs_coeffs_bounded_complexity_framework (monomial a c) ≤ c.natAbs := by
  classical
  rw [coeff_sum_over_superset support_monomial_subset]
  simp [coeff_monomial]

theorem coeff_sum_monomial_mul_le (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (monomial a c * Q) ≤ c.natAbs * sum_abs_coeffs_bounded_complexity_framework Q := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.mul_sum]
  refine (coeff_norm_finset_sum_le _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans_eq
    (Finset.mul_sum _ _ _).symm)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact coeff_sum_monomial_le_iterate_growth_coefficient _ _

theorem poly_coeff_sum_mul_leq (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (P * Q) ≤ sum_abs_coeffs_bounded_complexity_framework P * sum_abs_coeffs_bounded_complexity_framework Q := by
  conv_lhs => rw [P.as_sum]
  rw [Finset.sum_mul]
  exact (coeff_norm_finset_sum_le _ _).trans ((Finset.sum_le_sum fun a _ =>
    coeff_sum_monomial_mul_le _ _ _).trans_eq (Finset.sum_mul _ _ _).symm)

theorem coeff_sum_rename_le (f : σ → τ) (P : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (rename f P) ≤ sum_abs_coeffs_bounded_complexity_framework P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_norm_finset_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial]
  exact coeff_sum_monomial_le_iterate_growth_coefficient _ _

theorem coeff_sum_X_pow_le_one (i : σ) (m : ℕ) : sum_abs_coeffs_bounded_complexity_framework (X i ^ m : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]
  exact coeff_sum_monomial_le_iterate_growth_coefficient _ _

theorem coeff_sum_X_le_one (i : σ) : sum_abs_coeffs_bounded_complexity_framework (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using coeff_sum_X_pow_le_one i 1

section approximation_condition_weighted_triple_approximation

variable {ν : Type*}

private theorem mv_poly_mul_degree_coeff_bound {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ sum_abs_coeffs_bounded_complexity_framework P ≤ m) (hQ : Q.totalDegree ≤ e ∧ sum_abs_coeffs_bounded_complexity_framework Q ≤ n) :
    (P * Q).totalDegree ≤ d + e ∧ sum_abs_coeffs_bounded_complexity_framework (P * Q) ≤ m * n :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (poly_coeff_sum_mul_leq P Q).trans (Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem mv_poly_add_degree_coeff_bound {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ sum_abs_coeffs_bounded_complexity_framework P ≤ m) (hQ : Q.totalDegree ≤ e ∧ sum_abs_coeffs_bounded_complexity_framework Q ≤ n) :
    (P + Q).totalDegree ≤ max d e ∧ sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ m + n :=
  ⟨(totalDegree_add P Q).trans (max_le_max hP.1 hQ.1),
    (poly_coeff_sum_add_leq P Q).trans (add_le_add hP.2 hQ.2)⟩

private theorem mv_poly_sub_degree_coeff_bound {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ sum_abs_coeffs_bounded_complexity_framework P ≤ m) (hQ : Q.totalDegree ≤ e ∧ sum_abs_coeffs_bounded_complexity_framework Q ≤ n) :
    (P - Q).totalDegree ≤ max d e ∧ sum_abs_coeffs_bounded_complexity_framework (P - Q) ≤ m + n :=
  ⟨(totalDegree_sub P Q).trans (max_le_max hP.1 hQ.1),
    (coeff_sum_sub_le P Q).trans (add_le_add hP.2 hQ.2)⟩

private theorem mv_poly_var_pow_degree_coeff_bound (i : ν) (m : ℕ) :
    (X i ^ m : MvPolynomial ν ℤ).totalDegree ≤ m ∧ sum_abs_coeffs_bounded_complexity_framework (X i ^ m : MvPolynomial ν ℤ) ≤ 1 :=
  ⟨(totalDegree_X_pow i m).le, coeff_sum_X_pow_le_one i m⟩

private theorem mv_poly_var_degree_coeff_bound (i : ν) :
    (X i : MvPolynomial ν ℤ).totalDegree ≤ 1 ∧ sum_abs_coeffs_bounded_complexity_framework (X i : MvPolynomial ν ℤ) ≤ 1 := by
  simpa using mv_poly_var_pow_degree_coeff_bound i 1

private theorem mv_poly_rename_degree_coeff_bound {P : MvPolynomial σ ℤ} {d m : ℕ} (f : σ → ν)
    (hP : P.totalDegree ≤ d ∧ sum_abs_coeffs_bounded_complexity_framework P ≤ m) :
    (rename f P).totalDegree ≤ d ∧ sum_abs_coeffs_bounded_complexity_framework (rename f P) ≤ m :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (coeff_sum_rename_le f P).trans hP.2⟩

end approximation_condition_weighted_triple_approximation

end Norms

section Relations

variable {γ α β σ μ : Type}

private theorem mv_poly_encode_with_degree_coeff {ν : Type} {P : MvPolynomial ν ℤ} {d m g : ℕ}
    (hP : P.totalDegree ≤ d ∧ sum_abs_coeffs_bounded_complexity_framework P ≤ m) (hd : d ≤ g) (hm : m ≤ 2 ^ g) : algebraic_independence_bounding.main_estimates_and_descent g P :=
  ⟨hP.1.trans hd, hP.2.trans hm⟩

theorem rational_function_construction_preserves_encoding (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {a E κ g : ℕ} (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (h_root_set : a + E ≤ g)
    (hκ : κ ≤ g) (h_nat_degree_bound : ∀ i, (mon i).degree = κ) (hden : algebraic_independence_bounding.main_estimates_and_descent g den)
    (hnum : ∀ l, algebraic_independence_bounding.main_estimates_and_descent g (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    algebraic_independence_bounding.main_estimates_and_descent (g + 1) (system_polynomial_construction den num e u a E mon q) := by
  have h2 : 2 ≤ 2 ^ g := Nat.le_self_pow (by omega) 2
  have house_pow_le_pow_house : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have hmo (i : μ) : (monomial (mon i) (1 : ℤ)).totalDegree ≤ κ ∧
      sum_abs_coeffs_bounded_complexity_framework (monomial (mon i) (1 : ℤ)) ≤ 1 :=
    ⟨by rw [totalDegree_monomial _ one_ne_zero]; exact (h_nat_degree_bound i).le, coeff_sum_monomial_le_iterate_growth_coefficient _ _⟩
  rcases q with l | b | ⟨b, i⟩
  · exact mv_poly_encode_with_degree_coeff (mv_poly_sub_degree_coeff_bound (mv_poly_mul_degree_coeff_bound (mv_poly_rename_degree_coeff_bound _ hden) (mv_poly_var_degree_coeff_bound _))
      (mv_poly_rename_degree_coeff_bound _ (hnum l))) (by omega) (by omega)
  · cases b
    · exact mv_poly_encode_with_degree_coeff (mv_poly_sub_degree_coeff_bound (mv_poly_var_degree_coeff_bound _) (mv_poly_mul_degree_coeff_bound (mv_poly_var_degree_coeff_bound _)
        (mv_poly_rename_degree_coeff_bound _ hden))) (by omega) (by omega)
    · exact mv_poly_encode_with_degree_coeff (mv_poly_sub_degree_coeff_bound (mv_poly_var_degree_coeff_bound _) (mv_poly_mul_degree_coeff_bound (mv_poly_var_pow_degree_coeff_bound _ a)
        (mv_poly_var_pow_degree_coeff_bound _ E))) (by omega) (by omega)
  · exact mv_poly_encode_with_degree_coeff (mv_poly_sub_degree_coeff_bound (mv_poly_var_degree_coeff_bound _) (mv_poly_add_degree_coeff_bound
      (mv_poly_mul_degree_coeff_bound (mv_poly_var_degree_coeff_bound _) (mv_poly_rename_degree_coeff_bound _ (hmo i))) (mv_poly_mul_degree_coeff_bound (mv_poly_var_degree_coeff_bound _) (mv_poly_var_degree_coeff_bound _))))
      (by omega) (by omega)

end Relations

abbrev bounded_degree_exponent_type_iterate_growth_coefficient (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

theorem card_bounded_degree_exponents (σ : Type*) [Fintype σ] (κ : ℕ) [Fintype {b : σ →₀ ℕ // b.degree = κ}] :
    Fintype.card {b : σ →₀ ℕ // b.degree = κ} ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  let f : {b : σ →₀ ℕ // b.degree = κ} → σ → Fin (κ + 1) :=
    fun b s => ⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩
  have hf : Function.Injective f := fun b b' h =>
    Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s))
  simpa using Fintype.card_le_of_injective f hf

theorem geometric_series_bound_iterate_growth_coefficient (A W d g : ℕ) {r : ℝ} (hr : 1 ≤ g * r) (j : ℕ) :
    (A : ℝ) + W * d * ∑ i ∈ Finset.range j, ((4 * A * g * (4 * W * d * g + 1) ^ i : ℕ) : ℝ) ≤
      r / 4 * ((4 * A * g * (4 * W * d * g + 1) ^ j : ℕ) : ℝ) := by
  push_cast
  set Q : ℝ := 4 * W * d * g + 1 with hQ
  have hA : (A : ℝ) ≤ r / 4 * (4 * A * g) := by
    have := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) A)
    nlinarith
  have zero_le_w_mul_d : (W : ℝ) * d ≤ r / 4 * (Q - 1) := by
    have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ W * d)
    rw [hQ]
    nlinarith
  have h_geom_sum : (∑ i ∈ Finset.range j, Q ^ i) * (Q - 1) = Q ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, Q ^ i := Finset.sum_nonneg fun i _ => by positivity
  have hB : (0 : ℝ) ≤ 4 * A * g := by positivity
  rw [← Finset.mul_sum]
  calc (A : ℝ) + W * d * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i)
      ≤ r / 4 * (4 * A * g) + r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) := by
        gcongr
    _ = r / 4 * (4 * A * g * Q ^ j) := by
        rw [show r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) =
          r / 4 * (4 * A * g) * ((∑ i ∈ Finset.range j, Q ^ i) * (Q - 1)) by ring, h_geom_sum]
        ring

section Balancing

open _root_.NumberField Module

theorem number_field_element_norm_bound (theorem_b_approximate_element_in_ideal : approximation_teichmuller.number_field_p_adic_transfer.minkowski_lattice_point_existence_height_function_properties_2) {F : Type} [Field F]
    [NumberField F] (D : 𝓞 F) (hD : D ≠ 0) :
    ∃ ζ : 𝓞 F, ζ ≠ 0 ∧
      height_bound_monomial_system.log_house (ζ * D) ≤ height_bound_monomial_system.log_house D + 2 * finrank ℚ F * height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ∧
      finrank ℚ F * (height_bound_monomial_system.log_house D - 2 * finrank ℚ F * height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) ≤
        bounded_height_framework.negation_vector (Algebra.norm ℤ (ζ * D)) := by
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with d_finrank
  have h_nonzero_conductor : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [d_finrank, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  let t : InfinitePlace F → ℝ := fun w => height_bound_monomial_system.log_house D - Real.log (w (D : F))
  have hsum : Real.log (Ideal.absNorm (⊤ : Ideal (𝓞 F))) ≤
      ∑ w : InfinitePlace F, w.mult * t w := by
    rw [Ideal.absNorm_top]
    simp only [Nat.cast_one, Real.log_one, t, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h_nonzero_conductor,
      ← approximation_teichmuller.number_field_p_adic_transfer.abs_log_norm_eq_sum_places D hD]
    have := approximation_teichmuller.number_field_p_adic_transfer.height_norm_bound D
    linarith
  obtain ⟨ζ, -, zeta_nonneg, hζ⟩ := theorem_b_approximate_element_in_ideal F ⊤ top_ne_bot t hsum
  have h_log_d_le_e : 1 ≤ height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous F
  have hd : 0 ≤ d := by positivity
  have hD' : (D : F) ≠ 0 := by exact_mod_cast hD
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast zeta_nonneg
  have nonvanishing_log_representation : ∀ w : InfinitePlace F, Real.log (w ((ζ * D : 𝓞 F) : F)) =
      Real.log (w (ζ : F)) + Real.log (w (D : F)) := by
    intro w
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * (D : F) by push_cast; rfl, map_mul,
      Real.log_mul (InfinitePlace.pos_iff.mpr hζ').ne' (InfinitePlace.pos_iff.mpr hD').ne']
  have hbounds : ∀ w : InfinitePlace F,
      height_bound_monomial_system.log_house D - 2 * d * height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ height_bound_monomial_system.log_house D + 2 * d * height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
    intro w
    have h := abs_le.mp (hζ w)
    rw [nonvanishing_log_representation]
    simp only [t] at h
    constructor <;> linarith [h.1, h.2]
  have h_zeta_d_ne_zero_2 : ζ * D ≠ 0 := mul_ne_zero zeta_nonneg hD
  refine ⟨ζ, zeta_nonneg, ?_, ?_⟩
  · have hL : 0 ≤ height_bound_monomial_system.log_house D + 2 * d * height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
      have := house_nonneg_multivariate_polynomial_homogeneous_2 D
      positivity
    refine (approximation_teichmuller.number_field_p_adic_transfer.max_abs_log_le_iff _ hL).mpr fun w => ?_
    have h_zeta_d_ne_zero : ((ζ * D : 𝓞 F) : F) ≠ 0 := by exact_mod_cast h_zeta_d_ne_zero_2
    rw [← Real.exp_log (InfinitePlace.pos_iff.mpr h_zeta_d_ne_zero)]
    exact Real.exp_le_exp.mpr (hbounds w).2
  · rw [approximation_teichmuller.number_field_p_adic_transfer.abs_log_norm_eq_sum_places _ h_zeta_d_ne_zero_2]
    calc d * (height_bound_monomial_system.log_house D - 2 * d * height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) =
          ∑ w : InfinitePlace F,
            (w.mult : ℝ) * (height_bound_monomial_system.log_house D - 2 * d * height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) := by
          rw [← Finset.sum_mul, h_nonzero_conductor]
      _ ≤ _ := Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hbounds w).1 (by positivity)

theorem exists_nat_log_bound (X : ℝ) (hX : 0 ≤ X) :
    ∃ w : ℕ, 1 ≤ w ∧ X ≤ Real.log w ∧ Real.log w ≤ X + 1 := by
  refine ⟨⌈Real.exp X⌉₊, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp hX
    exact_mod_cast (this.trans (Nat.le_ceil _))
  · rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _))]
    exact Nat.le_ceil _
  · have hpos : (0 : ℝ) < ⌈Real.exp X⌉₊ := lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _)
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add]
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos X).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : 1 ≤ Real.exp X := Real.one_le_exp hX
    nlinarith

end Balancing

end multivariate_polynomial_homogeneous.height_bound_main.growth_degree_bounds
