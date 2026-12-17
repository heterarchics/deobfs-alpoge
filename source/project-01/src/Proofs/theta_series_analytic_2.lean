import Proofs.theta_series_analytic
import Proofs.gaussian_sum_period_domain

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.P
open matrix_quadratic_form_bounds Matrix Complex matrix_quadratic_form_bounds.torus_fourier_theta_series
open matrix_quadratic_form_bounds.matrix_bound_from_data (fin2_to_int_embedding hb sum_linear_combination odd_exponent_sum_vanishes)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym transcendence_flatness_framework)
variable {g : ℕ}

theorem pushforward_weight_existence {ι κ : Type} [Fintype ι] [Fintype κ] (D : ι → κ) (w : ι → ℂ) : ∃ z : κ → ℂ,
    (∀ d, z d ≠ 0 → ∃ p, D p = d) ∧ ∀ T : κ → ℂ, ∑ d, z d * T d = ∑ p, w p * T (D p) := by
  classical
  refine ⟨fun d => ∑ p with D p = d, w p, fun d h => ?_, fun T => ?_⟩
  · obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨p, (Finset.mem_filter.1 hp).2⟩
  · rw [← Finset.sum_fiberwise Finset.univ D]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]

def theta_function_term_theta_series_analytic_framework (τ : valuation_ring_structure g) (A B m : analytic_group_data g) : ℂ := ex ((m - A) ⬝ᵥ τ *ᵥ (m - A) / 2 + (m - A) ⬝ᵥ B)
def theta_series_theta_series_analytic_framework (τ : valuation_ring_structure g) (A B : analytic_group_data g) : ℂ := ∑' k, theta_function_term_theta_series_analytic_framework τ A B (mv_poly_zero_coeff k)

theorem theta_series_summable_theta_series_analytic_framework {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) (A B : analytic_group_data g) : Summable fun k => ‖theta_function_term_theta_series_analytic_framework τ A B (mv_poly_zero_coeff k)‖ := by
  have e : ∀ k, theta_function_term_theta_series_analytic_framework τ A B (mv_poly_zero_coeff k) = ex (-(A ⬝ᵥ B / 2)) * term τ (Sum.elim B A) k := fun k => by
    simp only [theta_function_term_theta_series_analytic_framework, term, ← ex_additive_law, Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1; ring
  simpa only [e, norm_mul] using (term_series_abs_summable h _).mul_left _
theorem theta_shift_identity_theta_series_analytic_framework (τ : valuation_ring_structure g) (A B a b m : analytic_group_data g) :
    theta_function_term_theta_series_analytic_framework τ (A + a) (B + b) m = ex (b ⬝ᵥ m - b ⬝ᵥ (a + A)) * theta_function_term_theta_series_analytic_framework τ A B (m - a) := by
  simp only [theta_function_term_theta_series_analytic_framework, ← ex_additive_law, add_comm A a, ← sub_sub]
  congr 1
  generalize _ ⬝ᵥ τ *ᵥ _ = s
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm b]
  ring
theorem theta_four_term_identity (τ : valuation_ring_structure g) (x y z w x' y' z' w' a b c d : analytic_group_data g) :
    theta_function_term_theta_series_analytic_framework τ ((1 / 2 : ℂ) • (x + y + z + w)) ((1 / 2 : ℂ) • (x' + y' + z' + w')) ((1 / 2 : ℂ) • (a + b + c + d)) *
      theta_function_term_theta_series_analytic_framework τ ((1 / 2 : ℂ) • (x + y - z - w)) ((1 / 2 : ℂ) • (x' + y' - z' - w')) ((1 / 2 : ℂ) • (a + b - c - d)) *
      (theta_function_term_theta_series_analytic_framework τ ((1 / 2 : ℂ) • (x - y + z - w)) ((1 / 2 : ℂ) • (x' - y' + z' - w')) ((1 / 2 : ℂ) • (a - b + c - d)) *
      theta_function_term_theta_series_analytic_framework τ ((1 / 2 : ℂ) • (x - y - z + w)) ((1 / 2 : ℂ) • (x' - y' - z' + w')) ((1 / 2 : ℂ) • (a - b - c + d))) =
    theta_function_term_theta_series_analytic_framework τ x x' a * theta_function_term_theta_series_analytic_framework τ y y' b * (theta_function_term_theta_series_analytic_framework τ z z' c * theta_function_term_theta_series_analytic_framework τ w w' d) := by
  simp only [theta_function_term_theta_series_analytic_framework, ← ex_additive_law]
  congr 1
  simp only [dotProduct, mulVec_sub, mulVec_add, mulVec_smul, Finset.sum_div,
    ← Finset.sum_add_distrib, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem theta_product_expansion_theta_series_analytic_framework (x y z w : analytic_group_data g) : ∃ κ : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ, ∀ τ ∈ symm_implies g, ∀ x' y' z' w' : analytic_group_data g,
    2 ^ g * (theta_series_theta_series_analytic_framework τ x x' * theta_series_theta_series_analytic_framework τ y y' * theta_series_theta_series_analytic_framework τ z z' * theta_series_theta_series_analytic_framework τ w w') = ∑ α, ∑ β, κ α β *
      (theta_series_theta_series_analytic_framework τ ((1 / 2 : ℂ) • (x + y + z + w) + hb α) ((1 / 2 : ℂ) • (x' + y' + z' + w') + hb β) *
      theta_series_theta_series_analytic_framework τ ((1 / 2 : ℂ) • (x + y - z - w) + hb α) ((1 / 2 : ℂ) • (x' + y' - z' - w') + hb β) *
      theta_series_theta_series_analytic_framework τ ((1 / 2 : ℂ) • (x - y + z - w) + hb α) ((1 / 2 : ℂ) • (x' - y' + z' - w') + hb β) *
      theta_series_theta_series_analytic_framework τ ((1 / 2 : ℂ) • (x - y - z + w) + hb α) ((1 / 2 : ℂ) • (x' - y' - z' + w') + hb β)) := by
  refine ⟨fun α β => ex (hb β ⬝ᵥ (hb α + (1 / 2 : ℂ) • (x + y + z + w)) + hb β ⬝ᵥ (hb α + (1 / 2 : ℂ) • (x + y - z - w)) +
    hb β ⬝ᵥ (hb α + (1 / 2 : ℂ) • (x - y + z - w)) + hb β ⬝ᵥ (hb α + (1 / 2 : ℂ) • (x - y - z + w))),
    fun τ h x' y' z' w' => ?_⟩
  let φ : (Fin g → Fin 2) × ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.2.1.1 - fin2_to_int_embedding p.1, p.2.1.1 - p.2.2.1 - p.2.2.2), p.2.1.1 - p.2.1.2 - p.2.2.2, p.2.1.1 - p.2.1.2 - p.2.2.1)
  have hφ : φ.Bijective := by
    constructor
    · rintro ⟨α, ⟨a, b⟩, c, d⟩ ⟨α', ⟨a', b'⟩, c', d'⟩ h
      simp only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, fin2_to_int_embedding, ← forall_and, Fin.ext_iff] at h ⊢
      intro i
      have := h i
      have := (α i).2
      have := (α' i).2
      omega
    · rintro ⟨⟨a, b⟩, c, d⟩
      have : ∀ i, ∃ (α : Fin 2) (p q r s : ℤ), (p - (α : ℕ) = a i ∧ p - r - s = b i) ∧ p - q - s = c i ∧ p - q - r = d i := by
        intro i
        obtain ⟨k, h | h⟩ := Int.even_or_odd' (a i + b i + c i + d i)
        · exact ⟨0, a i, k - c i - d i, k - b i - d i, k - b i - c i, by simp; omega⟩
        · exact ⟨1, a i + 1, k + 1 - c i - d i, k + 1 - b i - d i, k + 1 - b i - c i, by simp; omega⟩
      choose α p q r s h using this
      refine ⟨⟨α, ⟨p, q⟩, r, s⟩, ?_⟩
      simpa only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, fin2_to_int_embedding, ← forall_and] using h
  have S := theta_series_summable_theta_series_analytic_framework h
  have L := (Equiv.ofBijective φ hφ).hasSum_iff.2 ((sum_linear_combination (S x x') (S y y') (S z z') (S w w')).mul_left (2 ^ g))
  refine (L.prod_fiberwise fun α => ?_).unique (hasSum_fintype _)
  clear L
  have S' : ∀ β A B, Summable fun k => ‖ex (hb β ⬝ᵥ mv_poly_zero_coeff k - hb β ⬝ᵥ (hb α + A)) * theta_function_term_theta_series_analytic_framework τ A B (mv_poly_zero_coeff k - hb α)‖ := fun β A B => by
    simp only [← theta_shift_identity_theta_series_analytic_framework]
    exact S _ _
  have four_element_fin_vector : ∀ β (a b c d : Fin g → ℤ) (p q r s A B C D : ℂ), ex (p + q + r + s) *
      (ex (hb β ⬝ᵥ mv_poly_zero_coeff a - p) * A * (ex (hb β ⬝ᵥ mv_poly_zero_coeff b - q) * B) * (ex (hb β ⬝ᵥ mv_poly_zero_coeff c - r) * C * (ex (hb β ⬝ᵥ mv_poly_zero_coeff d - s) * D))) =
      ex (hb β ⬝ᵥ mv_poly_zero_coeff (a + b + c + d)) * (A * B * (C * D)) := by
    intro β a b c d p q r s A B C D
    rw [mul_mul_mul_comm _ A, mul_mul_mul_comm _ C, mul_mul_mul_comm _ (A * B), ← mul_assoc]
    simp only [← ex_additive_law, map_add, dotProduct_add]
    congr 2
    ring
  simp only [theta_series_theta_series_analytic_framework, theta_shift_identity_theta_series_analytic_framework τ _ _ (hb α)]
  let ψ : ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.1.1 + p.1.1 - p.1.2 - p.2.1 - p.2.2, p.1.2), p.2)
  have hψ : ψ.Injective := by
    rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ h
    simp only [ψ, Prod.mk.injEq, funext_iff, Pi.sub_apply, Pi.add_apply, ← forall_and] at h ⊢
    exact fun i => by have := h i; omega
  refine HasSum.congr_fun ((hψ.hasSum_iff fun ⟨⟨a, b⟩, c, d⟩ hk => ?_).2 (hasSum_sum fun β _ =>
    (sum_linear_combination (S' β _ _) (S' β _ _) (S' β _ _) (S' β _ _)).mul_left _)) fun ⟨⟨a, b⟩, c, d⟩ => ?_
  · obtain ⟨j, hj⟩ : ∃ j, Odd ((a + b + c + d) j) := by
      by_contra! H
      choose m hm using fun j => Int.not_odd_iff_even.1 (H j)
      exact hk ⟨((m, b), c, d), by simp [ψ, show m + m = a + b + c + d from (funext hm).symm]; abel⟩
    refine (Finset.sum_congr rfl fun β _ => four_element_fin_vector β _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    rw [← Finset.sum_mul, odd_exponent_sum_vanishes _ hj, zero_mul]
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun β _ => four_element_fin_vector β _ _ _ _ _ _ _ _ _ _ _ _).symm
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun β _ => (ex_periodic_mod_two (b := 0) (fin2_to_int_embedding β ⬝ᵥ a) (by
      simp only [ψ, ← dot_product_preserves_integers, map_add, map_sub, dotProduct_add, dotProduct_sub, smul_dotProduct, smul_eq_mul]
      ring)).trans ex_zero]
    refine congrArg₂ _ (by simp) ((theta_four_term_identity τ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans ?_)
    congr 3 <;> simp only [Equiv.ofBijective_apply, φ, ψ, hb, map_add, map_sub] <;> module

theorem exists_scalar_factorization_of_lattice_sum (M : ℕ) (c : extended_index_type_sieve_bilinear_intersection_axioms g M) : ∃ p, ∀ (v : upper_triangle_function g) (s : analytic_group_data g), theta_shifted_by_characteristic M c (int_mv_polynomial_eval s) v = ex p *
    theta_series_theta_series_analytic_framework (sym v) (fun j => ((c (.inr j) : ℕ) : ℂ) / M) fun j => ((c (.inl j) : ℕ) : ℂ) / M + s j / (2 * Real.pi * I) := by
  refine ⟨_, fun v s => congrArg _ (tsum_congr fun n => ?_)⟩
  have e : (fun j => ((-((c (.inr j) : ℕ) : ℝ) / M : ℝ) : ℂ) + (1 : ℕ) * n j) = mv_poly_zero_coeff n - fun j => ((c (.inr j) : ℕ) : ℂ) / M := by
    funext j; simp only [int_vec_to_complex_entry, Pi.sub_apply]; push_cast; ring
  simp only [e, theta_function_term_theta_series_analytic_framework, int_mv_polynomial_eval, ex, ← exp_add]
  congr 1
  generalize _ ⬝ᵥ sym v *ᵥ _ = q
  generalize mv_poly_zero_coeff n - _ = u
  have := two_pi_I_ne_zero
  simp only [dotProduct, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  push_cast
  rw [add_comm, add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm, mul_div_cancel₀ _ this]
theorem lattice_sum_proportional_to_scaled_sum {M : ℕ} (hM : 0 < M) (e : fin_g_coproduct g → ℤ) : ∃ (d : extended_index_type_sieve_bilinear_intersection_axioms g M) (z : ℂ), ∀ (v : upper_triangle_function g) (s A B : analytic_group_data g),
    (∀ j, A j = e (.inr j) / M) → (∀ j, B j = e (.inl j) / M + s j / (2 * Real.pi * I)) →
    theta_series_theta_series_analytic_framework (sym v) A B = z * theta_shifted_by_characteristic M d (int_mv_polynomial_eval s) v := by
  have M0 : (0 : ℤ) < M := by exact_mod_cast hM
  let d : extended_index_type_sieve_bilinear_intersection_axioms g M := fun i => ⟨(e i % M).toNat, by have := Int.emod_lt_of_pos (e i) M0; omega⟩
  have hd : ∀ i, (e i : ℂ) / M = ((d i : ℕ) : ℂ) / M + (e i / M : ℤ) := fun i => by
    have h : e i = (d i : ℕ) + M * (e i / M) := by
      rw [show ((d i : ℕ) : ℤ) = e i % M from Int.toNat_of_nonneg (Int.emod_nonneg _ M0.ne'), Int.emod_add_mul_ediv]
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    conv_lhs => rw [h]
    push_cast; field_simp
  obtain ⟨p, hp⟩ := exists_scalar_factorization_of_lattice_sum M d
  refine ⟨d, ex (-(mv_poly_zero_coeff (fun j => e (.inl j) / M) ⬝ᵥ fun j => ((d (.inr j) : ℕ) : ℂ) / M) - p), fun v s A B hA hB => ?_⟩
  rw [hp, ← mul_assoc, ← ex_additive_law, sub_add_cancel,
    show A = (fun j => ((d (.inr j) : ℕ) : ℂ) / M) + mv_poly_zero_coeff fun j => e (.inr j) / M from funext fun j => (hA j).trans (hd _),
    show B = (fun j => ((d (.inl j) : ℕ) : ℂ) / M + s j / (2 * Real.pi * I)) + mv_poly_zero_coeff fun j => e (.inl j) / M from
      funext fun j => (hB j).trans (by rw [hd, add_right_comm]; rfl), theta_series_theta_series_analytic_framework, theta_series_theta_series_analytic_framework, ← tsum_mul_left,
    ← (Equiv.addRight fun j => e (.inr j) / M).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [theta_shift_identity_theta_series_analytic_framework, Equiv.coe_addRight, map_add, add_sub_cancel_right]
  congr 1
  refine ex_periodic_mod_two ((fun j => e (.inl j) / M) ⬝ᵥ k) ?_
  rw [← dot_product_preserves_integers, dotProduct_add, dotProduct_add]; ring

theorem bilinear_decomposition_holds : bilinear_decomposition_property := by
  rintro g _ c hM ⟨Λ, rfl⟩ hc
  choose h hh using hc
  have h_zero_smul : (Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e0 : ∀ i, ((c 0 i : ℕ) : ℂ) = 2 * h i - (c 1 i : ℕ) - (c 2 i : ℕ) - (c 3 i : ℕ) := fun i => by
    have := hh i
    rw [Fin.sum_univ_four] at this
    have : ((c 0 i : ℕ) : ℂ) + (c 1 i : ℕ) + (c 2 i : ℕ) + (c 3 i : ℕ) = 2 * h i := by exact_mod_cast this
    linear_combination this
  choose p hp using exists_scalar_factorization_of_lattice_sum (g := g) (2 * Λ)
  choose d z hd using lattice_sum_proportional_to_scaled_sum (g := g) hM
  obtain ⟨κ, hκ⟩ := theta_product_expansion_theta_series_analytic_framework (fun j => ((c 0 (.inr j) : ℕ) : ℂ) / (2 * Λ : ℕ)) (fun j => ((c 1 (.inr j) : ℕ) : ℂ) / (2 * Λ : ℕ))
    (fun j => ((c 2 (.inr j) : ℕ) : ℂ) / (2 * Λ : ℕ)) fun j => ((c 3 (.inr j) : ℕ) : ℂ) / (2 * Λ : ℕ)
  let e : (Fin g → Fin 2) × (Fin g → Fin 2) → Fin 4 → fin_g_coproduct g → ℤ := fun q r i => h i + Λ * Sum.elim (fin2_to_int_embedding q.2) (fin2_to_int_embedding q.1) i -
    ![0, (c 2 i : ℕ) + (c 3 i : ℕ), (c 1 i : ℕ) + (c 3 i : ℕ), (c 1 i : ℕ) + (c 2 i : ℕ)] r
  obtain ⟨Z, -, morphism_evaluation_at_points⟩ := pushforward_weight_existence (fun q r => d (e q r)) fun q => ex (p (c 0)) * ex (p (c 1)) * ex (p (c 2)) * ex (p (c 3)) /
    2 ^ g * (κ q.1 q.2 * (z (e q 0) * z (e q 1) * z (e q 2) * z (e q 3)))
  refine ⟨Z, fun v ratio_le_sum_cross s t => ?_⟩
  rw [morphism_evaluation_at_points, show (1 : analytic_group_data g → ℂ) = int_mv_polynomial_eval 0 from funext fun u => by simp [int_mv_polynomial_eval], hp (c 0), hp (c 1), hp (c 2), hp (c 3),
    mul_mul_mul_comm (ex _), mul_mul_mul_comm (ex _ * ex _), mul_mul_mul_comm (ex _ * ex _ * ex _),
    ← div_mul_cancel₀ (ex _ * ex _ * ex _ * ex _) (pow_ne_zero g two_ne_zero), mul_assoc _ (2 ^ g), hκ _ ratio_le_sum_cross,
    ← Fintype.sum_prod_type', Finset.mul_sum, div_mul_cancel₀ _ (pow_ne_zero g two_ne_zero)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hd (e q 0) v ((1 / 2 : ℂ) • (s + t)), hd (e q 1) v ((1 / 2 : ℂ) • (s + t)), hd (e q 2) v ((1 / 2 : ℂ) • (s - t)),
    hd (e q 3) v ((1 / 2 : ℂ) • (s - t))]
  · ring
  all_goals
    intro j
    simp only [e, hb, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, int_vec_to_complex_entry, e0, Sum.elim_inl,
      Sum.elim_inr, cons_val_zero, cons_val_one, cons_val]
    generalize 2 * (Real.pi : ℂ) * I = ω
    push_cast
    try simp only [div_eq_mul_inv _ ω]
    generalize ω⁻¹ = ω'
    field_simp
    ring

end approximation_growth_bounds.P
