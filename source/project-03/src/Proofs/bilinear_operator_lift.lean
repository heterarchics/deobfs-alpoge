module
public import Proofs.cone_lift_height
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding NumberField Height Module Fintype Matrix

namespace inner_product_norm

variable {𝒞 : Cone} {g : ℕ} (𝓗 : cone_polynomial_data 𝒞 g)

theorem d_operator_squared_expansion (hL : 𝓗.entropy_admissibility) {F : Type} [Field F] [CharZero F] {x : 𝒞.θ ⊕ 𝒞.η → F} (hx : 𝓗.is_open_point x)
    {v : 𝒞.θ ⊕ 𝒞.η → F} (boolean_component_weight : cone_polynomial_data.busemann_retraction_structure 𝒞 x v) (a : 𝒞.θ) (E₀ : Fin g → 𝓗.E) (e e' : 𝓗.E) :
    aeval x (𝓗.D E₀) ^ 2 * 𝓗.swap_properties x a v e e' =
      ∑ i, ∑ j, 𝓗.embed_option_sigma x E₀ e i * 𝓗.embed_option_sigma x E₀ e' j * 𝓗.swap_properties x a v (E₀ i) (E₀ j) := by
  obtain ⟨-, -, -, h⟩ := hL F x hx
  have hc (e e' : 𝓗.E) := (h v boolean_component_weight a e e').2.2 E₀
  have hs (e e' : 𝓗.E) := (h v boolean_component_weight a e e').1
  calc aeval x (𝓗.D E₀) ^ 2 * 𝓗.swap_properties x a v e e'
        = aeval x (𝓗.D E₀) * (aeval x (𝓗.D E₀) * 𝓗.swap_properties x a v e e') := by ring
    _ = ∑ i, 𝓗.embed_option_sigma x E₀ e i * (aeval x (𝓗.D E₀) * 𝓗.swap_properties x a v e' (E₀ i)) := by
        rw [hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hs (E₀ i) e']
        ring
    _ = ∑ i, ∑ j, 𝓗.embed_option_sigma x E₀ e i * 𝓗.embed_option_sigma x E₀ e' j * 𝓗.swap_properties x a v (E₀ i) (E₀ j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hs (E₀ j) (E₀ i)]
        ring

theorem linear_in_second_arg {F τ : Type} [Fintype τ] [Field F] (x : 𝒞.θ ⊕ 𝒞.η → F) (a : 𝒞.θ) (c : τ → F)
    (v : τ → 𝒞.θ ⊕ 𝒞.η → F) (e e' : 𝓗.E) :
    𝓗.swap_properties x a (∑ t, c t • v t) e e' = ∑ t, c t * 𝓗.swap_properties x a (v t) e e' := by
  simp only [cone_polynomial_data.swap_properties, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c' _ => ?_
  ring

theorem linear_combination_preserves_property_bilinear_operator_bounds {F τ : Type} [Fintype τ] [Field F] {x : 𝒞.θ ⊕ 𝒞.η → F} (c : τ → F)
    {v : τ → 𝒞.θ ⊕ 𝒞.η → F} (boolean_component_weight : ∀ t, cone_polynomial_data.busemann_retraction_structure 𝒞 x (v t)) :
    cone_polynomial_data.busemann_retraction_structure 𝒞 x (∑ t, c t • v t) := by
  intro G hG
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, boolean_component_weight t G hG, mul_zero]

theorem iterated_bound_estimation {G G' : ℕ → ℕ} (hG : Lift G G') {s k t : ℕ} (hk : k ≤ s) (ht : t ≤ s * s) :
    G s + s + k * G (s + s * s) + k * t * s ≤ G' s := by
  have hg := hG.1
  have h1 : s ≤ G^[1] s := hg.le_iterate_self 1 s
  have wronskian_valuation_bounds_2 : G s ≤ G^[1] s := by simp
  have h2 : s * s ≤ G^[2] s := hg.dual_scalar_mul_le h1 h1
  have h3 : s + s * s ≤ G^[3] s := hg.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hg.up h1 (by norm_num)) h2
  have h4 : G (s + s * s) ≤ G^[4] s := hg.apply_G_le_next_iterate h3
  have tk_plus_one_le : k ≤ G^[4] s := hg.up (hk.trans h1) (by norm_num)
  have h5 : k * G (s + s * s) ≤ G^[5] s := hg.dual_scalar_mul_le tk_plus_one_le h4
  have galois_descent_main_group_action_analytic_chart_data : t ≤ G^[4] s := hg.up (ht.trans h2) (by norm_num)
  have h_rank_bound_2 : k * t ≤ G^[5] s := hg.dual_scalar_mul_le tk_plus_one_le galois_descent_main_group_action_analytic_chart_data
  have reduction_coordinate_height_dichotomy : k * t * s ≤ G^[6] s := hg.dual_scalar_mul_le h_rank_bound_2 (hg.up h1 (by norm_num))
  have h2' : G s + s ≤ G^[2] s := hg.norm_add_le_of_le_padic_norm_bounds_and_embeddings wronskian_valuation_bounds_2 h1
  have a6_ne_zero : G s + s + k * G (s + s * s) ≤ G^[6] s := hg.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hg.up h2' (by norm_num)) (hg.up h5 (by norm_num))
  exact hG.le (hg.norm_add_le_of_le_padic_norm_bounds_and_embeddings a6_ne_zero reduction_coordinate_height_dichotomy) (by norm_num)

end inner_product_norm

open inner_product_norm in
public theorem main_conjunction_holds_admissible_structure_main_existence : inner_product_norm := by
  intro G G' hG h_v_le_sub h_charpoly_eval s g N k 𝒞 𝓗 τ L L' _ _ _ _ _ _ _ _ y x a₀ E₀ T v col hsize hL cone_satisfaction_2 boolean_component_weight A hrank
  obtain ⟨-, hL2, pade_approx_main, analytic_coord_subalg⟩ := hL L' x cone_satisfaction_2.isOpen
  have h_eventually_2 : aeval x (𝓗.D E₀) ≠ 0 := cone_satisfaction_2.ne_zero.1
  have hx1 : x (.inl a₀) = 1 := by rw [cone_satisfaction_2.base, cone_satisfaction_2.one, map_one]
  set H := 𝓗.embed_option_sigma x E₀ with hH
  set B : τ → Matrix (Fin g) (Fin g) L' :=
    fun t => Matrix.of fun i j => 𝓗.swap_properties x a₀ (v t) (E₀ i) (E₀ j) / aeval x (𝓗.D E₀) ^ 2 with hB
  have h_norm_convergence (e : 𝓗.E) (t : τ) (e' : 𝓗.E) : H e ⬝ᵥ B t *ᵥ H e' = 𝓗.swap_properties x a₀ (v t) e e' := by
    have h2 := d_operator_squared_expansion 𝓗 hL cone_satisfaction_2.isOpen (boolean_component_weight t).1 a₀ E₀ e e'
    rw [← mul_right_inj' (pow_ne_zero 2 h_eventually_2), h2]
    simp only [hH, dotProduct, mulVec, hB, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have local_cont_diff_congruence_2 : aeval x (𝓗.D E₀) ^ 2 ≠ 0 := pow_ne_zero 2 h_eventually_2
    first | (field_simp; ring) | field_simp
  have heq : (fun e (q : τ × 𝓗.E) => H e ⬝ᵥ B q.1 *ᵥ H q.2) = A := funext fun e => funext fun q => h_norm_convergence e q.1 q.2
  have h_nonvanishing_col_2 : maximal_nonvanishing_column (fun e (q : τ × 𝓗.E) => H e ⬝ᵥ B q.1 *ᵥ H q.2) col := by rw [heq]; exact hrank
  have h_k_le_g : k ≤ g := by
    obtain ⟨row, height_bound_bilinear⟩ := Function.ne_iff.1 hrank.1
    have hfac : (Matrix.of fun i j => A (row i) (col j)) =
        (Matrix.of fun i l => H (row i) l) * (Matrix.of fun l j => (B (col j).1 *ᵥ H (col j).2) l) := by
      ext i j
      rw [Matrix.mul_apply, ← heq]
      rfl
    have det_bound_divisibility : (Matrix.of fun i j => A (row i) (col j)).det ≠ 0 := height_bound_bilinear
    rw [hfac] at det_bound_divisibility
    have hrk := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 det_bound_divisibility))
    have h2 := Matrix.rank_mul_le_left (Matrix.of fun i l => H (row i) l)
      (Matrix.of fun l j => (B (col j).1 *ᵥ H (col j).2) l)
    have h3 := Matrix.rank_le_width (Matrix.of fun i l => H (row i) l)
    simp only [Fintype.card_fin] at hrk h3
    omega
  have hsym (t : τ) : (B t).IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [hB, Matrix.of_apply, (analytic_coord_subalg (v t) (boolean_component_weight t).1 a₀ (E₀ i) (E₀ j)).1]
  have busemann_retraction {v' : 𝒞.θ ⊕ 𝒞.η → L'} (ht : cone_polynomial_data.busemann_retraction_structure 𝒞 x v')
      (h0 : ∀ i j, 𝓗.swap_properties x a₀ v' (E₀ i) (E₀ j) = 0) (e e' : 𝓗.E) : 𝓗.swap_properties x a₀ v' e e' = 0 := by
    have h2 := d_operator_squared_expansion 𝓗 hL cone_satisfaction_2.isOpen ht a₀ E₀ e e'
    simp only [h0, mul_zero, Finset.sum_const_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 h_eventually_2)
  have hind : LinearIndependent L' B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t₀
    have htan := linear_combination_preserves_property_bilinear_operator_bounds c fun t => (boolean_component_weight t).1
    have ha₀ : (∑ t, c t • v t) (.inl a₀) = 0 := by
      simp [Finset.sum_apply, (boolean_component_weight _).2.1]
    have h0 (i j : Fin g) : 𝓗.swap_properties x a₀ (∑ t, c t • v t) (E₀ i) (E₀ j) = 0 := by
      have hij := congrFun (congrFun hc i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, hB, Matrix.of_apply, smul_eq_mul, Matrix.zero_apply] at hij
      rw [linear_in_second_arg]
      calc ∑ t, c t * 𝓗.swap_properties x a₀ (v t) (E₀ i) (E₀ j)
          = (∑ t, c t * (𝓗.swap_properties x a₀ (v t) (E₀ i) (E₀ j) / aeval x (𝓗.D E₀) ^ 2)) * aeval x (𝓗.D E₀) ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => ?_
            field_simp
        _ = 0 := by rw [hij, zero_mul]
    have cubic_diophantine_bound_for_helper_fn := cone_satisfaction_2.injective _ htan ha₀ (busemann_retraction htan h0) (T t₀)
    simpa [Finset.sum_apply, (boolean_component_weight _).2.2] using cubic_diophantine_bound_for_helper_fn
  have h_deformation : Submodule.span L' (Set.range H) = ⊤ := by
    refine eq_top_iff.2 fun w _ => ?_
    rw [pi_eq_sum_univ w]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have hj : (fun i => if j = i then (1 : L') else 0) = (aeval x (𝓗.D E₀))⁻¹ • H (E₀ j) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, hH]
      by_cases hji : j = i
      · subst hji
        simp [cone_polynomial_data.embed_option_sigma, h_eventually_2]
      · rw [if_neg hji, hL2 E₀ j i hji, mul_zero]
    rw [hj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have h_card_bound_53 : card τ ≤ g * g := by
    have := hind.fintype_card_le_finrank
    simpa [Module.finrank_matrix] using this
  have hnum := hsize.lattice_bounds_conjunction
  rw [Fintype.card_sum] at hnum
  have hgs : g ≤ s := by omega
  have homomorphism_lift_via_surjection : k ≤ s := h_k_le_g.trans hgs
  have h_tendsto_6 : card τ ≤ s * s := h_card_bound_53.trans (Nat.mul_le_mul hgs hgs)
  have hτ1 : 1 ≤ card τ := Fintype.card_pos
  have h_obtain_mid : (2 * card τ - 2) * k ≤ 2 * g ^ 3 := by
    calc (2 * card τ - 2) * k ≤ (2 * (g * g)) * g := Nat.mul_le_mul (by omega) h_k_le_g
      _ = 2 * g ^ 3 := by ring
  obtain ⟨hvol, obtain_volume⟩ := h_charpoly_eval s g k 𝓗.E τ L' H B col _ (by omega) hsym hind h_deformation h_nonvanishing_col_2
    (cone_satisfaction_2.positive _ h_obtain_mid)
  rw [heq] at obtain_volume
  have shifted_poly_eq := cone_satisfaction_2.elliptic_curve_set
  set r : 𝒞.θ × 𝓗.E × 𝓗.E × 𝒞.θ → L' := fun q => aeval x (𝓗.R q.1 q.2.1 q.2.2.1 q.2.2.2)
  have h_main_result_10 := h_v_le_sub (s + s * s) g 𝒞.θ 𝓗.E τ L' (x ∘ Sum.inl) (fun t => v t ∘ Sum.inl) H B r (by omega) hvol
    (fun a e e' => pade_approx_main a e e') (fun a e e' t => by
      show x (.inl a) ^ 2 * _ = 𝓗.swap_properties x a (v t) e e'
      rw [h_norm_convergence, (analytic_coord_subalg (v t) (boolean_component_weight t).1 a₀ e e').2.1 a, hx1, one_pow, one_mul])
    (Function.ne_iff.2 ⟨a₀, by simp [hx1]⟩)
  have hC := iterated_bound_estimation hG homomorphism_lift_via_surjection h_tendsto_6
  have cramer_rule_det : ((G s + s + k * G (s + s * s) + k * card τ * s : ℕ) : ℝ) * finrank ℚ L' ≤ (G' s : ℝ) * finrank ℚ L' :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (Nat.cast_nonneg _)
  push_cast at cramer_rule_det
  have h_cast_eq_3 : (((2 * card τ - 2) * k : ℕ) : ℝ) = (2 * card τ - 2) * k := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h_cast_eq_3] at obtain_volume
  have h1 := mul_le_mul_of_nonneg_left h_main_result_10 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have h2 := mul_le_mul_of_nonneg_left shifted_poly_eq (by positivity : (0 : ℝ) ≤ k * card τ)
  refine ⟨h_k_le_g, ?_⟩
  linarith
