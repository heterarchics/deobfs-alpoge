module

public import Proofs.binomial_cone_transform
public import Proofs.cone_eval_mod_p
public import Proofs.convex_finsum_properties
public import Proofs.equidistribution_relabeling
public import Proofs.good_regime_eventual_bounds
public import Proofs.independent_family_isomorphism
public import Proofs.independent_family_props

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.moment_inequality_stabilizer

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem sum_of_squares_inequality (S : zeta_measure_structure D) (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : product_finite_type → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (b β)) (hc : ∀ β, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ open_interval_one_to_p p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K modular_forms_units_bounds : 𝔅 → mono_data r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (remainder_containment : ∀ β i j μ, modular_forms_units_bounds β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * density_x r i).toNNReal * b β j μ) (s : ℤ) :
    norm_from_origin (span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift S n ((3 * a) • modular_forms_units_bounds β) (fun ω => Z ω β) s) ^ 2 ≤ ∑ β, norm_from_origin (cone_with_integer_shift S n ((3 * a) • modular_forms_units_bounds β) (fun ω => Z ω β) s) ^ 2 := by
  have hT : ∀ β, all_satisfy_predicate n ((3 * a) • modular_forms_units_bounds β) := by
    intro β i
    have h_deg : ∀ j μ, b β j μ ≠ 0 →
        ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * density_x r i).toNNReal ≤ (r : ℝ≥0) := by
      intro j μ hbj
      obtain ⟨-, h1, h2⟩ := hbs β j μ hbj
      have ha' : (0 : ℝ) < a := ha
      have height_of_finite_family_nonneg : 0 ≤ 1 - 2 * μ / (3 * a) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have height_eq_one_when_in_ring : 1 - 2 * μ / (3 * a) ≤ 1 := by
        have : 0 ≤ 2 * μ / (3 * a) := div_nonneg (by linarith) (by positivity)
        linarith
      have hρ : density_x r i ≤ (r : ℝ) / 2 := by
        unfold spectral_character_approximation.cone_evaluation_bounds.density_x
        have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hr : (0 : ℝ) ≤ (r : ℝ) / 2 := by positivity
      rw [Real.toNNReal_le_iff_le_coe]
      push_cast
      nlinarith
    refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
    · have preservation := (hc β).1 j
      have main_result_assembled_ultrametric_germ_davenport := (hb β).1 j
      have co_intertwining : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * density_x r i).toNNReal := by
        fun_prop
      have : (fun μ => ((3 * a) • modular_forms_units_bounds β) i j μ) =
          fun μ => (3 * a) * (c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * density_x r i).toNNReal * b β j μ) := by
        funext μ
        simp only [Pi.smul_apply, smul_eq_mul, remainder_containment]
      show Measurable fun μ => ((3 * a) • modular_forms_units_bounds β) i j μ
      rw [this]
      exact measurable_const.mul (preservation.add (co_intertwining.mul main_result_assembled_ultrametric_germ_davenport))
    · obtain ⟨centralizer_extension, hBc⟩ := (hc β).2.1
      refine ⟨(3 * a) * (centralizer_extension + (r : ℝ≥0)), fun j μ => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, remainder_containment]
      gcongr
      · exact hBc j μ
      · rcases hb01 β j μ with h0 | h1
        · simp [h0]
        · rw [h1, mul_one]
          exact h_deg j μ (by rw [h1]; exact one_ne_zero)
    · simp only [Pi.smul_apply, smul_eq_mul, remainder_containment]
      gcongr
      · exact (hc β).2.2.1 j μ
      · exact (hb β).2.2.1 j μ
    · funext μ
      simp only [Pi.smul_apply, smul_eq_mul, remainder_containment, (hc β).2.2.2 j hj, (hb β).2.2.2 j hj, Pi.zero_apply, mul_zero,
        add_zero]
  have h_analytic_action_5 : ∀ β, uniform_random_variable fun ω => Z ω β := fun β =>
    one_point_weighted_sum_probabilistic_independence_bounds.comp (surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ : 𝔅 => Fin (r + 1) → ZMod (p ^ n)) β)
      (Function.surjective_eval β))
  set t : 𝔅 → W.M.F := fun β => cone_with_integer_shift S n ((3 * a) • modular_forms_units_bounds β) (fun ω => Z ω β) s with ht
  have hfix : ∀ β, stabilizer_of_coloring (fun ω => Z ω β) (t β) := fun β => cone_eval_is_nonneg S (hT β) (h_analytic_action_5 β) (some s)
  have h_nonpos_special : ∀ β, is_nonpositive_on_special_set (t β) := fun β => cone_eval_is_integral S (hT β) (h_analytic_action_5 β) (some s)
  have key : ∀ l : List 𝔅, l.Nodup →
      norm_from_origin ((l.map t).foldr (· ⊞₂ ·) 0) ^ 2 = (l.map fun β => norm_from_origin (t β) ^ 2).sum ∧
        ∀ a₀, a₀ ∉ l → stabilizer_of_coloring (fun ω (γ : {γ : 𝔅 // γ ≠ a₀}) => Z ω γ) ((l.map t).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨by simp, fun a₀ _ => ?_⟩
      exact entropy_decomposition_determinant.probabilistic_independence_bounds.filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds _
    | cons β l ih =>
      intro hnd
      obtain ⟨h_beta_ne_l, hl⟩ := List.nodup_cons.mp hnd
      obtain ⟨ihn, h_add_mem⟩ := ih hl
      have hind : Indep (fun ω => Z ω β) fun ω (γ : {γ : 𝔅 // γ ≠ β}) => Z ω γ :=
        uniform_random_variable.indep_element_vs_rest (E := fun β ω => Z ω β) one_point_weighted_sum_probabilistic_independence_bounds (i := Subtype.val) fun γ => γ.2
      have hy := h_add_mem β h_beta_ne_l
      refine ⟨?_, fun a₀ ha₀ => ?_⟩
      · have h := (convex_finset_sum_and_digit_independence.inner_bary_indep_pair hind (h_nonpos_special β) (hfix β) hy hy 1 1).1
        simp only [one_smul, NNReal.coe_one, one_mul] at h
        rw [norm_sq_eq_sq_norm, norm_sq_eq_sq_norm] at h
        simp only [List.map_cons, List.foldr_cons, List.sum_cons]
        rw [h, ihn]
      · have kernel_nonzero_2 : β ≠ a₀ := fun h => ha₀ (h ▸ List.mem_cons_self)
        simp only [List.map_cons, List.foldr_cons]
        refine iterated_step.indep_add_mem ((hfix β).mono fun ω ω' h => ?_) (h_add_mem a₀ fun h => ha₀ (List.mem_cons_of_mem _ h))
        exact congrFun h ⟨β, kernel_nonzero_2⟩
  refine le_of_eq ?_
  have := (key Finset.univ.toList (Finset.nodup_toList _)).1
  rw [Finset.sum_map_toList] at this
  exact this

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.moment_inequality_stabilizer
