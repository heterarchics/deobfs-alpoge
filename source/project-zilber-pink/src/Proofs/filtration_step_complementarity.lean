module
public import Proofs.pigeonhole_matrix_construction
public import Proofs.filtration_support_bounds
public import Proofs.binomial_mod_p_identities
public import Proofs.step_complementarity
public import Proofs.sl2_filtered_module

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
open matrix_step_filtration_foundations finite_strict_complete_distance normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section Integer
variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem binomial_coefficient_identity_filtration_bounds_and_binomial_weights {q J k n i : ℕ} (hn : n < p ^ J) {H : ℤ}
    (h₁ : (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1) ≤ (i : ℤ)) (h₂ : (i : ℤ) < (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) :
    ((i.choose (p ^ q * n) : ℕ) : K) = binomial_coefficient_seq K (-1) (-1) n H := by
  have hQ : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos q
  have eval_homogeneous_division_equivalence : (i : ℤ) / (p ^ q : ℕ) = -H - 1 + (p ^ J * k : ℕ) :=
    le_antisymm (Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul hQ).2 (by linarith)))
      ((Int.le_ediv_iff_mul_le hQ).2 (by linarith))
  rw [← Int.cast_natCast, ← Ring.choose_natCast, choose_pj_mul_div_int K p, eval_homogeneous_division_equivalence, ring_choose_periodic_mod_pJ K p _ hn]
  simp only [binomial_coefficient_seq]
  ring_nf

variable (T : triple_complementary_flag M) (G : orthogonal_decomposition_probabilistic_independence_bounds M) {covering_condition_weight_decomposition_proximity : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}

theorem valuation_bound_with_step_constraints (h₁ : ∀ i, G.lower_tail_sup i ≤ covering_condition_weight_decomposition_proximity i) (h₂ : ∀ i, covering_condition_weight_decomposition_proximity i ≤ G.lower_tail_sup (i + 1)) (hn : n < p ^ J)
    (hR : T.R = p ^ q * (p ^ J * k))
    (independent_on_Z : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ G.upper_tail_sup (H + 1))
    (h_covering_condition : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ covering_condition_weight_decomposition_proximity H) {d : ℕ} (hd : d ≤ W)
    (l : ℤ) : (Val T.A T.A' T.P (2 * T.R + d) l).sub_map_by_endomorphism (G.of_Over_pair (binomial_coefficient_seq K (-1) (-1) n)) ≤
      T.P (l - (p ^ q * n : ℕ)) ⊔ diophantine_triple_conditions G covering_condition_weight_decomposition_proximity N := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_le_iff]
  intro x hx
  rw [submodule_unit_apply] at hx ⊢
  obtain ⟨f, hf, hs⟩ := mem_val_iff_exists_sum.1 hx
  rw [mem_characterization_filtration_bounds_and_binomial_weights] at hf
  have hR' : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by simp [hR]
  have key := telescoped_product_containment G h₁ h₂ (f := f) (c := binomial_coefficient_seq K (-1) (-1) n) (T := N)
    (b := fun j : Fin (2 * T.R + d) => (((j : ℕ).choose (p ^ q * n) : ℕ) : K)) fun H hH j => by
      rcases lt_or_ge ((j : ℕ) : ℤ) ((p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1)) with h | h
      · refine .inl (sub_le_implies_sub_le ((T.x₀.anti ?_).trans (independent_on_Z H hH)) (hf.1 j).1)
        exact_mod_cast (by linarith : ((p ^ q : ℕ) * (H + 1) : ℤ) ≤ T.R - ((j : ℕ) : ℤ))
      rcases lt_or_ge ((j : ℕ) : ℤ) ((p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) with h' | h'
      · exact .inr (.inr (binomial_coefficient_identity_filtration_bounds_and_binomial_weights p hn h h'))
      refine .inr (.inl (sub_le_implies_sub_le ((T.x'.anti ?_).trans (h_covering_condition H hH)) (hf.1 j).2))
      have : (1 - ((p ^ q : ℕ) * H + W) : ℤ) ≤ T.R - ((2 * T.R + d - 1 - (j : ℕ) : ℕ) : ℤ) := by
        have e : ((2 * T.R + d - 1 - (j : ℕ) : ℕ) : ℤ) = 2 * T.R + d - 1 - (j : ℕ) := by have := j.isLt; omega
        linarith
      exact_mod_cast this
  rw [← hs, ← add_sub_cancel (co (p ^ q * n) f) ((G.of_Over_pair _).1 _)]
  exact add_mem (sub_le_implies_sub_le le_sup_left (hf.2 _)) (sub_le_implies_sub_le le_sup_right key)
end Integer

theorem pairing_bound_by_card_norm (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) {Y P P' B : M.Sub Unit} (hY : Y ≤ P) (h : Y.sub_map_by_endomorphism f ≤ P' ⊔ B) :
    valued_lattice.rel (P.sub_map_by_endomorphism f : M.Sub Unit) P' ≤ theta_log_map P - theta_log_map Y + theta_log_map B := by
  have evals_vanish : Y.sub_map_by_endomorphism f ≤ P.sub_map_by_endomorphism f := (matroid_structure_entropy_decomposition_determinant_4.Sub.gc_map_comap_algEndo f).monotone_l hY
  have h₁ : valued_lattice.rel (P.sub_map_by_endomorphism f : M.Sub Unit) (Y.sub_map_by_endomorphism f) = theta_log_map (P.sub_map_by_endomorphism f) - theta_log_map (Y.sub_map_by_endomorphism f) := by
    rw [valued_lattice.rel, inf_eq_right.2 evals_vanish]; rfl
  have h₂ : valued_lattice.rel (Y.sub_map_by_endomorphism f : M.Sub Unit) P' ≤ theta_log_map B := by
    refine (valued_lattice.rel_mono_left_modular_lattice_metric_3 h P').trans ?_
    rw [valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_3, sup_right_comm, sup_idem, val_unfold, val_unfold]
    linarith [rank_sup_le_sum P' B]
  linarith [valued_lattice.rel_triangle_ineq (P.sub_map_by_endomorphism f : M.Sub Unit) (Y.sub_map_by_endomorphism f) P', rank_preimage_sub_le_rank_sub f hY]

theorem trunc_step_eq_ceil (R : ℕ) (z : M.F) (m : ℤ) :
    (trunc_id_of_bounded R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  simp [trunc_id_of_bounded, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  norm_cast

theorem step_lower_bound_below_R {R : ℕ} (z : M.F) {m : ℤ} (h : -R < m) : (trunc_id_of_bounded R z).step m ≤ z.step m := by
  rw [trunc_step_eq_ceil]
  split_ifs <;> simp_all; omega

theorem step_upper_bound_above_R {R : ℕ} (z : M.F) {m : ℤ} (h : m ≤ R) : z.step m ≤ (trunc_id_of_bounded R z).step m := by
  rw [trunc_step_eq_ceil]
  split_ifs <;> simp

structure full_setup_structure (M : finite_strict_complete_distance.{0} K) where
  L₀ : M.F
  L' : M.F
  L₁ : M.F
  G : orthogonal_decomposition_probabilistic_independence_bounds M
  h : ℝ
  compl : ∀ a, IsCompl (L₀.step a) (L'.step (-a))
  ge : ∀ i : ℤ, G.upper_tail_sup i = L₀.step (i * h)
  lt : ∀ i : ℤ, G.lower_tail_sup i = L'.step (-(i * h))

namespace full_setup_structure
variable (S : full_setup_structure M)

theorem step_complementarity {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) (m : ℤ) :
    IsCompl ((trunc_id_of_bounded R (Λ • S.L₀)).step m) ((trunc_id_of_bounded R ((Λ • S.L').translate_step 1)).step (1 - m)) := by
  try rw [show (1 : ℝ) - m = ((1 - m : ℤ) : ℝ) by push_cast; ring]
  rw [trunc_step_eq_ceil, trunc_step_eq_ceil]
  split_ifs <;> first | exact isCompl_top_bot | exact isCompl_bot_top | omega | skip
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hΛ, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hΛ]
  convert S.compl ((m : ℝ) / Λ) using 3
  push_cast; ring

def scaled_ker_projection {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) : triple_complementary_flag M :=
  ⟨trunc_id_of_bounded R (Λ • S.L₀), trunc_id_of_bounded R ((Λ • S.L').translate_step 1), trunc_id_of_bounded R (Λ • S.L₁), R, trunc_satisfies_bound _ _,
    trunc_satisfies_bound _ _, trunc_satisfies_bound _ _, S.step_complementarity hΛ R⟩

def covering_condition_weight_decomposition_proximity (θ : ℝ) (H : ℤ) : M.Sub Unit := S.L'.step (-(H * S.h + θ))

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K]

theorem rel_le_E4 {Λ : ℝ≥0} (hΛ : Λ ≠ 0) {θ β : ℝ} {q J k n W R : ℕ} {N : ℤ} (hQ : ((p ^ q : ℕ) : ℝ) = Λ * S.h)
    (hW : (W : ℝ) = Λ * θ) (h_min_model : 0 < W) (subgroup_le : W ≤ p ^ q) (hn : n < p ^ J) (hR : R = p ^ q * (p ^ J * k))
    (hN : (p ^ q : ℕ) * N ≤ R) (hβ : |⌊Λ * β⌋| + 2 * W + (p ^ q * n : ℕ) ≤ R) {v : K × K} (boolean_component_weight : v ≠ 0) :
    valued_lattice.rel ((S.L₁.step β).sub_map_by_endomorphism (S.G.of_Over_pair (binomial_coefficient_seq K (-1) (-1) n)) : M.Sub Unit) (S.L₁.step (β - n * S.h - θ)) ≤
      (p_adic_norm_formula (S.scaled_ker_projection hΛ R).x₁ ^ 2 - p_adic_norm_formula ((S.scaled_ker_projection hΛ R).choose_bounded_ideal_data.prime_power_vanishing.box_sum_over_finite_set v) ^ 2) / 2 / W ^ 2 + theta_log_map (diophantine_triple_conditions S.G (S.covering_condition_weight_decomposition_proximity θ) N) := by
  set T := S.scaled_ker_projection hΛ R
  have le_max_left_2 : (0 : ℝ) < Λ := by positivity
  have hθ : 0 < θ := pos_of_mul_pos_right (by rw [← hW]; exact_mod_cast h_min_model) le_max_left_2.le
  have integral_generator : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast subgroup_le) le_max_left_2
  have w_le_pow : (W : ℤ) ≤ (p ^ q : ℕ) := by exact_mod_cast subgroup_le
  have h₁ : ∀ i, S.G.lower_tail_sup i ≤ S.covering_condition_weight_decomposition_proximity θ i := fun i => (S.lt i).le.trans (S.L'.anti (by linarith))
  have h₂ : ∀ i, S.covering_condition_weight_decomposition_proximity θ i ≤ S.G.lower_tail_sup (i + 1) := fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i + 1)).ge
  have independent_on_Z : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ S.G.upper_tail_sup (H + 1) := fun H hH => by
    have := mul_le_mul_of_nonneg_left (Finset.mem_Ico.1 hH).1 (Int.natCast_nonneg (p ^ q))
    refine (step_lower_bound_below_R (R := R) (Λ • S.L₀) (by linarith)).trans_eq ?_
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  have h_covering_condition : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ S.covering_condition_weight_decomposition_proximity θ H := fun H hH => by
    have := mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt (Finset.mem_Ico.1 hH).2) (Int.natCast_nonneg (p ^ q))
    refine (step_lower_bound_below_R (R := R) ((Λ • S.L').translate_step 1) (by linarith)).trans_eq ?_
    rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hΛ, full_setup_structure.covering_condition_weight_decomposition_proximity]
    congr 1
    push_cast
    rw [← Nat.cast_pow, hQ, hW]
    field_simp
    ring
  set F := ⌊(Λ : ℝ) * β⌋
  have h_eval_factor : (F : ℝ) ≤ Λ * β := Int.floor_le _
  have h_im_pos_2 : (Λ : ℝ) * β < F + 1 := Int.lt_floor_add_one _
  have := abs_le.1 (le_refl |F|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - F := ⟨_, Int.toNat_of_nonneg (by linarith)⟩
  obtain ⟨a, ha, u, hu, hc⟩ := T.rho_eval_valuation_match boolean_component_weight (s₀ := s₀) h_min_model (show s₀ + 2 * W ≤ 4 * R by omega)
  have hl : (T.R : ℤ) - ((s₀ + a : ℕ) : ℤ) = F - a := by show (R : ℤ) - _ = _; push_cast; omega
  rw [triple_complementary_flag.vec_single_of_vanishing, hl] at hc
  have h_prime_factor : S.L₁.step β ≤ T.P (F - a) := by
    refine (S.L₁.anti ?_).trans ((step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hΛ S.L₁ _).symm.le.trans (step_upper_bound_above_R _ (by omega)))
    rw [div_le_iff₀ le_max_left_2]
    push_cast
    linarith [a.cast_nonneg (α := ℝ)]
  have h_closed_ball_prop : T.P (F - a - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
    refine (step_lower_bound_below_R (R := R) (Λ • S.L₁) (by omega)).trans ?_
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hΛ]
    refine S.L₁.anti ?_
    rw [le_div_iff₀ le_max_left_2, show (β - n * S.h - θ) * Λ = Λ * β - n * (Λ * S.h) - Λ * θ by ring, ← hQ, ← hW]
    have : (a : ℝ) + 1 ≤ W := by exact_mod_cast ha
    push_cast
    linarith
  have hY := valuation_bound_with_step_constraints p T S.G h₁ h₂ hn hR independent_on_Z h_covering_condition (d := u + 1) (by omega) (F - a)
  have key := pairing_bound_by_card_norm _ (val_le_P _ _) (hY.trans (sup_le_sup_right h_closed_ball_prop _))
  have mono := valued_lattice.rel_mono_left_modular_lattice_metric_3 ((matroid_structure_entropy_decomposition_determinant_4.Sub.gc_map_comap_algEndo (S.G.of_Over_pair (binomial_coefficient_seq K (-1) (-1) n))).monotone_l h_prime_factor)
    (S.L₁.step (β - n * S.h - θ))
  have hcol := (le_div_iff₀' (by positivity)).2 hc
  linarith

end full_setup_structure
end entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_bounds_and_binomial_weights
