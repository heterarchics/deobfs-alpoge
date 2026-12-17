module

public import Proofs.box_sum_permutation_bounds
public import Proofs.indexed_sum_construction

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction

def bound (h s L p : ℝ) (n : ℕ) (R G bs modular_j_invariant_p_integrality_derivatives : ℝ) : ℝ :=
  (theta_function_properties_trace_identities_and_valuation_bounds.exp_pi_r_log2_over_g R G ^ 2) ^ (n + 1) * (Real.exp (h * Real.log (n + 1) / G) *
    (bs ^ (s / G) + Real.exp (h * Real.log p / G) * Real.exp ((s - h) * L / G)) +
      2 * (modular_j_invariant_p_integrality_derivatives ^ (h / G) * Real.exp ((s - h) * L / G)))

theorem flat_exp_log_bound (F : Flat) {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    [Nonempty A] [Nonempty ρ] (a : ι → weighted_family A) (v : Matrix ρ ι ℚ) {h s R G p c c' : ℝ} (hh : 0 < h)
    (hs : h ≤ s) (hR : 0 ≤ R) (ha : ∀ i, (a i).max_distance ≤ R) (hG : s + Real.pi * R ≤ G) (hp : 0 < p)
    (hc : c = 0) (hc' : c' = 0) {a' : ι ⊕ ρ → weighted_family A} (ha' : ∀ j, (extended_index_map ρ a j).structure_dominance_transitive_closure (a' j))
    (hY : (onepoint_action h (index_to_s_subset ρ A c) a' (Matrix.fromCols v 1)).ex F h ≤
      (onepoint_action h (index_to_s_subset ρ A c) a v).ex F h + p)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card ρ) / G) ≤
      bound h s (Real.log (Fintype.card ρ)) p n R G ((onepoint_action s (index_to_s_subset ρ A c') a v).ex F s)
        ((onepoint_action h (index_to_s_subset ρ A c) a v).ex F h) := by
  subst hc hc'
  have hs0 : 0 < s := hh.trans_le hs
  have h_min_spec : 0 < G := by nlinarith [Real.pi_pos]
  have boolean_component_weight : ∀ t, 0 < t → (invariant_submodule_trivial a v).ex F h t G = Real.exp (t * Real.log (Fintype.card A) / G) *
      (onepoint_action t (index_to_s_subset ρ A 0) a v).ex F t ^ (t / G) := fun t ht => by
    rw [exponential_sum_formula t a v F rfl ht, le_antisymm (theta_function_properties_trace_identities_and_valuation_bounds.exponential_monotone_in_height F _ h t t h_min_spec)
      (theta_function_properties_trace_identities_and_valuation_bounds.exponential_monotone_in_height F _ t h t h_min_spec)]
    simp only [theta_function_properties_trace_identities_and_valuation_bounds.ex]
    rw [flat_instance_indexed_norm_entropy_fiber.ex_power_law F ht h_min_spec, Real.mul_rpow (Real.exp_pos _).le (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 _ _ _),
      ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
    have : t * Real.log (Fintype.card A) / G + -(t * Real.log (Fintype.card A)) / t * (t / G) = 0 :=
      by field_simp; ring
    rw [this, Real.exp_zero, one_mul]
  have hg : (coproduct_structure_def a v).ex F h h h ≤ ((coproduct_structure_def a v).sub_2 .inl).ex F h h h +
      Real.exp (h * (Real.log p + Real.log (Fintype.card A)) / h) := by
    have inv_gamma_mul_eq_one := (matrix_form_congr (s := h) (b := index_to_s_subset ρ A 0) (fun k => weighted_family.structure_dominance_transitive_closure.identity_2 _) ha'
      (Matrix.fromCols v 1)).ex_plus_one_le_2n_plus_51 F hh
    rw [exponential_sum_formula h _ _ F rfl hh, exponential_sum_formula h _ _ F rfl hh] at inv_gamma_mul_eq_one hY
    have e1 : Real.exp (-(h * Real.log (Fintype.card A)) / h) *
        Real.exp (h * (Real.log p + Real.log (Fintype.card A)) / h) = p := by
      rw [← Real.exp_add, neg_div, mul_div_cancel_left₀ _ hh.ne', mul_div_cancel_left₀ _ hh.ne',
        add_comm (Real.log p), neg_add_cancel_left, Real.exp_log hp]
    refine ((matrix_column_operation_preservation_flat_instance_coproduct_construction h a v h).ex_plus_one_le_2n_plus_51 F hh).trans (le_of_mul_le_mul_left ?_
      (Real.exp_pos (-(h * Real.log (Fintype.card A)) / h)))
    rw [mul_add, e1]
    exact inv_gamma_mul_eq_one.trans hY
  have st := theta_function_properties_trace_identities_and_valuation_bounds.iterate_next (product_type_property a v) hg hh hs hR
    (fun l => ((a l.1).norm_bounded_by_max_distance l.2).trans (ha l.1)) hG n
  rw [coproduct_inl_restriction, Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    boolean_component_weight s hs0, boolean_component_weight h hh] at st
  unfold bound
  generalize Real.log (Fintype.card ρ : ℝ) = L at st ⊢
  generalize Real.log (Fintype.card A : ℝ) = Λ at st
  have e : ∀ x y, Real.exp ((x + y) / G) = Real.exp (x / G) * Real.exp (y / G) := fun x y => by
    rw [add_div, Real.exp_add]
  have h4 : Real.exp (s * Λ / G) = Real.exp (h * Λ / G) * Real.exp ((s - h) * Λ / G) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_add s, mul_add h, mul_add (s - h), e, e, e, h4] at st
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < Real.exp (h * Λ / G) *
    Real.exp ((s - h) * Λ / G))
  convert st using 1 <;> ring

theorem bound_tendsto_limit {S : Type} {𝒰 : Filter S} {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (L p : ℝ)
    (n : ℕ) {R G bs modular_j_invariant_p_integrality_derivatives : S → ℝ} {galois_height_and_weighted_combinations h_rho_inequality : ℝ} (hR : Tendsto R 𝒰 (𝓝 0)) (hG : Tendsto G 𝒰 (𝓝 s))
    (hbs : Tendsto bs 𝒰 (𝓝 galois_height_and_weighted_combinations)) (b_is_homogeneous : Tendsto modular_j_invariant_p_integrality_derivatives 𝒰 (𝓝 h_rho_inequality)) :
    Tendsto (fun σ => bound h s L p n (R σ) (G σ) (bs σ) (modular_j_invariant_p_integrality_derivatives σ)) 𝒰
      (𝓝 (bound h s L p n 0 s galois_height_and_weighted_combinations h_rho_inequality)) := by
  have e : ∀ x : ℝ, Tendsto (fun σ => x / G σ) 𝒰 (𝓝 (x / s)) := fun x =>
    tendsto_const_nhds.div hG hs.ne'
  exact ((((hR.const_mul Real.pi).mul_const (Real.log 2)).div hG hs.ne').rexp.pow 2 |>.pow _).mul
    (((e _).rexp.mul ((hbs.rpow (e s) (.inr (div_pos hs hs))).add ((e _).rexp.mul (e _).rexp))).add
      (((b_is_homogeneous.rpow (e h) (.inr (div_pos hh hs))).mul (e _).rexp).const_mul 2))

theorem bound_inequality_exponent_bound {h s ϱ p galois_height_and_weighted_combinations h_rho_inequality : ℝ} (hh : 0 < h) (hs : 0 < s) (h_kernel_cond : 0 < ϱ) (hp : 0 < p)
    (H : ∀ n : ℕ, Real.exp (h * Real.log (n + 1) / s) * Real.exp (s * Real.log ϱ / s) ≤
      bound h s (Real.log ϱ) p n 0 s galois_height_and_weighted_combinations h_rho_inequality) : ϱ ≤ galois_height_and_weighted_combinations + ϱ ^ (1 - h / s) * p ^ (h / s) := by
  have k : ∀ {y : ℝ}, 0 < y → ∀ x, Real.exp (x * Real.log y / s) = y ^ (x / s) := fun hy x => by
    rw [Real.rpow_def_of_pos hy]; congr 1; ring
  have q : (s - h) / s = 1 - h / s := by field_simp
  by_contra hlt
  have X : Tendsto (fun n : ℕ => Real.exp (h * Real.log (n + 1) / s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp <| ((Real.tendsto_log_atTop.comp <|
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop hh
      |>.atTop_div_const hs)
  obtain ⟨n, hn⟩ := ((X.atTop_mul_const (sub_pos.2 (not_le.1 hlt))).eventually_gt_atTop
    (2 * (h_rho_inequality ^ (h / s) * ϱ ^ (1 - h / s)))).exists
  have := H n
  simp only [bound, theta_function_properties_trace_identities_and_valuation_bounds.exp_pi_r_log2_over_g, mul_zero, zero_mul, zero_div, Real.exp_zero, one_pow, one_mul, k h_kernel_cond,
    k hp, div_self hs.ne', Real.rpow_one, q] at this
  linarith

theorem power_bound_at_threshold {x y c D e : ℝ} (he : 0 < e) (H : ∀ p, D < p → x ≤ y + c * p ^ e) :
    x ≤ y + c * D ^ e :=
  ge_of_tendsto ((((Real.continuousAt_rpow_const D e (.inr he.le)).tendsto.const_mul c).const_add
    y).mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] D) _)
    (eventually_nhdsWithin_of_forall fun p hp => H p hp)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
