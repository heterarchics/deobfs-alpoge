module
public import Proofs.subspace_theorem_height
public import Proofs.exterior_power_kahler_uniqueness
public import Proofs.iterate_approximation_order
public import Proofs.iterated_degree_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.distance_completeness.relation_1_preserves_property proper_integral_group_object_etale_derivations_galois_spectrum

section Bounds
variable {G : ℕ → ℕ}

private theorem grow_gt_id (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b := by
  have := (Nat.le_self_pow (by omega : b + 2 ≠ 0) (b + 2)).trans (hG.2 b)
  omega

private theorem iterate_lower_bound_valuation_wronskian_derivation_main (hG : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := grow_gt_id hG (G^[i] b)
    omega

private theorem iterate_monotone_derivation_valuation_main (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans ((Nat.le_add_right _ _).trans (iterate_lower_bound_valuation_wronskian_derivation_main hG m b')))

end Bounds

private theorem divisibility_monotone_in_degree_divisibility_degree_wronskian_bound {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R}
    (hx : bounded_dependence_with_constant g y x) (h : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem relation_level_one_preserves_property : relation_1_preserves_property := by
  intro hDF k_div_r_nonneg hFE G G' left_kernel_of_one_minus_eps hL g k _ _ V q s 𝒜 shift_deriv K D φ κ h i hsize homogeneous_poly_deriv_at_zero hU hK hκ hD hh O hO
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  obtain ⟨I, d, u, hd, ⟨c, c_choice_2, hc⟩, hu, frame_derivative_formula⟩ :=
    hDF k V (𝒜.U i) s (𝒜.t i) K D (φ • max_minors_matrix 𝒜.τ) κ h O hU (𝒜.psi_eval_dense_set_cover_map i) hK hκ hD hh.1 hO
  let y : Fin V.dim → V.K := 𝒜.t i ∘ I
  let d' : Fin V.dim → Derivation ℚ V.K V.K := fun l => (d l).restrictScalars ℚ
  have hd' : ∀ a l, d' l (y a) = if a = l then 1 else 0 := hd
  have group_convolution_form : κ⁻¹ * φ = c * derivative_product (fun j => shift_deriv j) y :=
    exterior_power_kahler_differential_uniqueness hFE (k_div_r_nonneg k V) shift_deriv homogeneous_poly_deriv_at_zero hc
  have h_nonneg_expression : κ ≠ 0 := by
    obtain ⟨x, hx⟩ := hU
    exact (div_ne_zero_iff.1 (hκ x hx).1).1
  have phi_bound : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_extra_19 : c * derivative_product (fun j => shift_deriv j) y ≠ 0 := group_convolution_form ▸ mul_ne_zero (inv_ne_zero h_nonneg_expression) phi_bound
  have hc0 : c ≠ 0 := left_ne_zero_of_mul h_extra_19
  have j_squared_eq_neg_one : derivative_product (fun j => shift_deriv j) y ≠ 0 := right_ne_zero_of_mul h_extra_19
  have h_inverse_ratio : κ / φ * derivative_product (fun j => shift_deriv j) y = c⁻¹ := by
    have hφ : φ = κ * (c * derivative_product (fun j => shift_deriv j) y) := by
      rw [← group_convolution_form, ← mul_assoc, mul_inv_cancel₀ h_nonneg_expression, one_mul]
    rw [hφ]
    field_simp
  have hvc : 1 ≤ O.valuation c⁻¹ := by
    have h1 : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 c_choice_2
    calc (1 : _) = O.valuation c⁻¹ * O.valuation c := by
          rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_right' h1
  have h_j_def : derivative_product d' u = derivative_product (fun j => shift_deriv j) u * (Matrix.of fun j l => d' l (𝒜.τ j)).det :=
    vandermonde_derivations_determinant_identity homogeneous_poly_deriv_at_zero d' u
  have hjm : derivative_product (fun j => shift_deriv j) y * (Matrix.of fun j l => d' l (𝒜.τ j)).det = 1 :=
    basis_determinant_inverse homogeneous_poly_deriv_at_zero d' hd'
  have det_ratio_eq : derivative_product d' u = derivative_product d u := rfl
  rw [det_ratio_eq] at h_j_def
  have key : κ / φ * h * (Matrix.of fun a j => shift_deriv j (u a) / u a).det =
      (h * derivative_product d u / ∏ a, u a) * c⁻¹ := by
    rw [jacobian_determinant_quotient_formula, ← h_inverse_ratio]
    linear_combination (-(κ / φ * h * derivative_product (fun j => shift_deriv j) u / ∏ a, u a)) * hjm +
      (-(h / (∏ a, u a) * (κ / φ * derivative_product (fun j => shift_deriv j) y))) * h_j_def
  have hdim : V.dim ≤ g := by
    have hinj : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    have := hsize.1
    omega
  have h_level_relation : G^[G^[99] g] g ≤ G' g := by simpa only [Function.iterate_one, iterated_99_composition] using left_kernel_of_one_minus_eps.2 g
  have h_iterate_bound_42 : g + 6 ≤ G^[99] g := (by omega : g + 6 ≤ g + 99).trans (iterate_lower_bound_valuation_wronskian_derivation_main hG 99 g)
  have hle : ∀ m, m ≤ g + 6 → G^[m] g ≤ G' g := fun m hm =>
    (iterate_monotone_derivation_valuation_main hG (hm.trans h_iterate_bound_42) le_rfl).trans h_level_relation
  refine ⟨u, fun a => ?_, ?_⟩
  · rcases hu a with ⟨l, hl⟩ | ⟨L, hlen, hl⟩
    · rw [hl]
      exact divisibility_monotone_in_degree_divisibility_degree_wronskian_bound (hsize.2 i l) ((iterate_lower_bound_valuation_wronskian_derivation_main hG 0 g).trans (hle 0 (by omega)))
    · rw [hl]
      have h_matrix_identity_2 : ∀ l j, bounded_dependence_with_constant (G^[6] g) 𝒜.τ (d' l (𝒜.τ j)) :=
        approximation_of_dual_basis_derivations hG hL 𝒜.independent hdim homogeneous_poly_deriv_at_zero (fun a => hsize.2 i (I a)) d' hd'
      have log_height_upper_bound_height_bounds_and_monotonicity := iterated_derivation_degree_bound_derivation_determinant_approximation hG hL 𝒜.independent
        (hdim.trans ((Nat.le_add_right _ _).trans (iterate_lower_bound_valuation_wronskian_derivation_main hG 6 g))) d' h_matrix_identity_2
        (divisibility_monotone_in_degree_divisibility_degree_wronskian_bound hh.2 ((Nat.le_add_right _ _).trans (iterate_lower_bound_valuation_wronskian_derivation_main hG 6 g))) L
      rw [← Function.iterate_add_apply] at log_height_upper_bound_height_bounds_and_monotonicity
      exact divisibility_monotone_in_degree_divisibility_degree_wronskian_bound log_height_upper_bound_height_bounds_and_monotonicity (hle _ (by omega))
  · rw [key, map_mul]
    exact one_le_mul frame_derivative_formula hvc

end bounded_height_framework.distance_completeness
