module

public import Proofs.box_sum_height_bound
public import Proofs.indexed_sum_selector

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction

def bound (h s L p : ℝ) (n : ℕ) (R G bs modular_j_invariant_p_integrality_derivatives : ℝ) : ℝ :=
  (cost_structure.exp_pi_r_log2_over_g R G ^ 2) ^ (n + 1) * (Real.exp (h * Real.log (n + 1) / G) *
    (bs ^ (s / G) + Real.exp (h * Real.log p / G) * Real.exp ((s - h) * L / G)) +
      2 * (modular_j_invariant_p_integrality_derivatives ^ (h / G) * Real.exp ((s - h) * L / G)))

theorem exponential_bound_inequality_flat_instance_coproduct_construction (F : Flat) {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Nonempty A]
    [Nonempty ρ] (a : ι → weighted_family A) (v : Matrix ρ ι ℚ) {h s R G p c c' : ℝ} (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R)
    (ha : ∀ i, (a i).max_distance ≤ R) (hG : s + Real.pi * R ≤ G) (hp : 0 < p) (hc : c = 0) (hc' : c' = 0)
    {a' : ι ⊕ ρ → weighted_family A} (ha' : ∀ j, (extended_index_map ρ a j).structure_dominance_transitive_closure (a' j))
    (hY : (onepoint_action h (constant_family_from_real_constant ρ A c) a' (Matrix.fromCols v 1)).ex F h ≤ (onepoint_action h (constant_family_from_real_constant ρ A c) a v).ex F h + p)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card ρ) / G) ≤
      bound h s (Real.log (Fintype.card ρ)) p n R G ((onepoint_action s (constant_family_from_real_constant ρ A c') a v).ex F s)
        ((onepoint_action h (constant_family_from_real_constant ρ A c) a v).ex F h) := by
  have h_min_spec : 0 < G := by nlinarith [Real.pi_pos]
  set Λ := Real.log (Fintype.card A) with hΛ
  set L := Real.log (Fintype.card ρ) with hL
  have hK : Real.log (Fintype.card (ρ × A)) = L + Λ := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul] <;> exact_mod_cast Fintype.card_ne_zero
  have hg : (coproduct_structure_def a v).ex F h h h ≤ (weighted_family_from_matrix_and_coefficients a v).ex F h h h + Real.exp (h * (Real.log p + Λ) / h) := by
    have h1 := ((entailment_congruence_indexed_norm_entropy_fiber_3 (fun _ => weighted_family.structure_dominance_transitive_closure.Le_refl _) ha' _).ex_upper_bound_probabilistic_independence_bounds_2 F hh).trans hY
    rw [ex_function_factorization _ _ _ F hc hh, ex_function_factorization _ _ _ F hc hh, ← hΛ, neg_div, mul_div_cancel_left₀ _ hh.ne'] at h1
    rw [mul_div_cancel_left₀ _ hh.ne', Real.exp_add, Real.exp_log hp]
    refine ((property_flat_instance_coproduct_construction h a v h).ex_upper_bound_probabilistic_independence_bounds_2 F hh).trans (le_of_mul_le_mul_left (h1.trans_eq ?_) (Real.exp_pos (-Λ)))
    rw [mul_add, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have key := cost_structure.tower_step_to_data (Y := coproduct_structure_def a v) (J := Sum.inl) (coproduct_satisfies_property a v) hg hh hs hR
    (fun l => ((a l.1).component_norm_le_norm l.2).trans (ha l.1)) hG n
  rw [coproduct_inl_restriction, hK] at key
  have e1 := ex_function_factorization s a v F hc' h_min_spec
  have e2 := ex_function_factorization h a v F hc h_min_spec
  rw [flat_instance_indexed_norm_entropy_fiber.ex_scale_G F (hh.trans_le hs) h_min_spec, ← hΛ] at e1
  rw [flat_instance_indexed_norm_entropy_fiber.ex_scale_G F hh h_min_spec, ← hΛ] at e2
  have eval_rename_sum_inr_eq_aeval_map := cost_structure.ex_monotone_in_h F (weighted_family_from_matrix_and_coefficients a v) h s s h_min_spec
  rw [bound, e1, e2]
  have f1 : Real.exp (s * (L + Λ) / G) * Real.exp (-(s * Λ) / G) = Real.exp (s * L / G) := by
    rw [← Real.exp_add]; congr 1; ring
  have f2 : Real.exp ((s - h) * (L + Λ) / G) * Real.exp (-(s * Λ) / G) =
      Real.exp (-(h * Λ) / G) * Real.exp ((s - h) * L / G) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have parametric_hypotheses_imply_cardinality_bound : Real.exp (h * (Real.log p + Λ) / G) * Real.exp (-(h * Λ) / G) = Real.exp (h * Real.log p / G) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← f1, ← parametric_hypotheses_imply_cardinality_bound, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right key (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  have bounded_rational_projection_with_lifting_main_implication_chains := mul_le_mul_of_nonneg_left eval_rename_sum_inr_eq_aeval_map
    (mul_pos (Real.exp_pos (h * Real.log (n + 1) / G)) (Real.exp_pos (-(s * Λ) / G))).le
  linear_combination bounded_rational_projection_with_lifting_main_implication_chains + (Real.exp (h * Real.log (n + 1) / G) * Real.exp (h * (Real.log p + Λ) / G) +
    2 * (weighted_family_from_matrix_and_coefficients a v).ex F h h G) * f2

theorem bound_tendsto_continuity {S : Type} {𝒰 : Filter S} {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (L p : ℝ) (n : ℕ)
    {R G bs modular_j_invariant_p_integrality_derivatives : S → ℝ} {galois_height_and_weighted_combinations h_rho_inequality : ℝ} (hR : Tendsto R 𝒰 (𝓝 0)) (hG : Tendsto G 𝒰 (𝓝 s)) (hbs : Tendsto bs 𝒰 (𝓝 galois_height_and_weighted_combinations))
    (b_is_homogeneous : Tendsto modular_j_invariant_p_integrality_derivatives 𝒰 (𝓝 h_rho_inequality)) :
    Tendsto (fun σ => bound h s L p n (R σ) (G σ) (bs σ) (modular_j_invariant_p_integrality_derivatives σ)) 𝒰 (𝓝 (bound h s L p n 0 s galois_height_and_weighted_combinations h_rho_inequality)) := by
  have exp_nilpotent_intertiner : ∀ c : ℝ, Tendsto (fun σ => Real.exp (c / G σ)) 𝒰 (𝓝 (Real.exp (c / s))) := fun c =>
    (tendsto_const_nhds.div hG hs.ne').rexp
  have finite_place_avg_bound : Tendsto (fun σ => cost_structure.exp_pi_r_log2_over_g (R σ) (G σ)) 𝒰 (𝓝 (cost_structure.exp_pi_r_log2_over_g 0 s)) :=
    (((hR.const_mul _).mul_const _).div hG hs.ne').rexp
  have h1 := hbs.rpow (tendsto_const_nhds.div hG hs.ne') (.inr (div_pos hs hs))
  have h2 := b_is_homogeneous.rpow (tendsto_const_nhds.div hG hs.ne') (.inr (div_pos hh hs))
  exact ((finite_place_avg_bound.pow 2).pow _).mul
    (((exp_nilpotent_intertiner _).mul (h1.add ((exp_nilpotent_intertiner _).mul (exp_nilpotent_intertiner _)))).add ((h2.mul (exp_nilpotent_intertiner _)).const_mul 2))

theorem rho_inequality_from_bound {h s ϱ p galois_height_and_weighted_combinations h_rho_inequality : ℝ} (hh : 0 < h) (hs : 0 < s) (h_kernel_cond : 0 < ϱ) (hp : 0 < p)
    (H : ∀ n : ℕ, Real.exp (h * Real.log (n + 1) / s) * Real.exp (s * Real.log ϱ / s) ≤
      bound h s (Real.log ϱ) p n 0 s galois_height_and_weighted_combinations h_rho_inequality) : ϱ ≤ galois_height_and_weighted_combinations + ϱ ^ (1 - h / s) * p ^ (h / s) := by
  have e1 : Real.exp (s * Real.log ϱ / s) = ϱ := by rw [mul_div_cancel_left₀ _ hs.ne', Real.exp_log h_kernel_cond]
  have e2 : Real.exp (h * Real.log p / s) = p ^ (h / s) := by rw [Real.rpow_def_of_pos hp]; congr 1; ring
  have eval_rename_sum_inr_eq_aeval_map : Real.exp ((s - h) * Real.log ϱ / s) = ϱ ^ (1 - h / s) := by
    rw [Real.rpow_def_of_pos h_kernel_cond]; congr 1; field_simp
  have bounded_rational_projection_with_lifting_main_implication_chains : cost_structure.exp_pi_r_log2_over_g 0 s = 1 := by simp [cost_structure.exp_pi_r_log2_over_g]
  simp only [bound, e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_with_lifting_main_implication_chains, one_pow, one_mul, div_self hs.ne', Real.rpow_one] at H
  have hx : Tendsto (fun n : ℕ => Real.exp (h * Real.log (n + 1) / s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (((Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_atTop hh).atTop_div_const hs)
  by_contra! hlt
  obtain ⟨n, hn⟩ := ((hx.atTop_mul_const (sub_pos.2 hlt)).eventually_gt_atTop
    (2 * (h_rho_inequality ^ (h / s) * ϱ ^ (1 - h / s)))).exists
  nlinarith [H n]

theorem limit_bound_from_above {x y c D e : ℝ} (he : 0 < e) (H : ∀ p, D < p → x ≤ y + c * p ^ e) : x ≤ y + c * D ^ e := by
  have h1 : Tendsto (fun p : ℝ => y + c * p ^ e) (𝓝[>] D) (𝓝 (y + c * D ^ e)) :=
    (((Real.continuousAt_rpow_const D e (.inr he.le)).tendsto.const_mul c).const_add y).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall H)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
