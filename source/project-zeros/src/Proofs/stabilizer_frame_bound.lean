module

public import Proofs.crt_triple_reconstruction
public import Proofs.cell_distance_bound
public import Proofs.conditional_projection_equiv
public import Proofs.weighted_integral_cone
public import Proofs.sieve_bound_inequality
public import Proofs.sieve_spectral_inequality
public import Proofs.height_increment_crt
public import Proofs.rational_approx_bounds
import Proofs.crt_decomposition_independence
import Proofs.uniform_independence_norm
import Proofs.coboundary_entropy
import Proofs.fiber_cardinality_sieve
import Proofs.product_metric_decomp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.crt_frame_approximation.frame_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

namespace stabilizer_preservation

theorem neighborhood_transfer {A : matroid_structure_entropy_decomposition_determinant_3} {Γ Δ : Type} {Y : product_finite_type → Γ} {Z : product_finite_type → Δ} (h : measurable_wrt Y Z) {y : A.M.F}
    (hy : stabilizer_of_coloring Y y) : stabilizer_of_coloring Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

end stabilizer_preservation

open stabilizer_preservation in
theorem frame_bound_estimate (hH : uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.field_sieve_data sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → structure_with_cell_distance_bound w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : product_finite_type → ZMod (q' α)), uniform_random_variable X →
        |norm_from_origin ((ζ' α h).Y X) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
    ∀ (ceiling_of_N : σ → ℕ) [∀ α, NeZero (ceiling_of_N α)], (∀ α ∈ ch, ceiling_of_N α = product_primes_containing Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (ceiling_of_N α) P) →
      (∀ α ∈ ch, (ceiling_of_N α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : product_finite_type → jacobian_chart_compatibility_lifting N ch q ceiling_of_N) (Z : product_finite_type → weight_function_bounds N ch q q'), uniform_random_variable (shifted_pair C Z) →
      inner_product_form (w.build_mf_from_j_x N J fun k ω => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C) ≤
        100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T := by
  classical
  obtain ⟨c₁, h₁⟩ := spectral_character_approximation.rational_approximation_bounds_2.main_approximation_bound_rational_approximation_bounds_4 hH
  refine ⟨c₁, ?_⟩
  intro c hc w hw sc g S z h_card_bound_14 σ _ _ N a q Ω _ hF J M hM h_m_le_z m_q_transpose_inv ch q' _ h_radius hypothesis_6 ζ' hζ' m Q A _ _ _ _ _ ceiling_of_N _
    _ hcop h_bound_126 C Z h_param_14
  obtain ⟨X₁, E, X', hU, h_homogeneous, hcell, -, -⟩ := list_decoding_error_bound_2 N ch q q' ceiling_of_N w C Z h_param_14
  have boolean_component_weight : (fun k ω => lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k) = combine_zmod_values ch X₁ E X' :=
    funext fun k => funext fun ω => h_homogeneous k ω
  rw [boolean_component_weight, hcell]
  set V : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1) × ZMod (ceiling_of_N k.1) × ZMod (q' k.1) :=
    fun k ω => (X₁ k ω, E k ω, X' k ω) with h_eval_2
  have hUV : uniform_random_variable fun ω k => V k ω := hU
  have h_ae_linear : mutually_independent V := (indep_pi_iff.1 hUV).2
  have h_k_upper_2 : ∀ k, uniform_random_variable (V k) := (indep_pi_iff.1 hUV).1
  have h_intro_var_30 : ∀ k, uniform_random_variable (combine_zmod_values ch X₁ E X' k) := by
    intro k
    let hk : ZMod (ceiling_of_N k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun b =>
      if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((ceiling_of_N k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
    let e : ZMod (q k.1) × ZMod (ceiling_of_N k.1) × ZMod (q' k.1) ≃ ZMod (q k.1) × ZMod (ceiling_of_N k.1) × ZMod (q' k.1) :=
      { toFun := fun p => (p.1 + hk p.2, p.2)
        invFun := fun p => (p.1 - hk p.2, p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h1 := independent_family_measure.indep_equiv_map (h_k_upper_2 k) e
    have h2 : (fun ω => e (V k ω)) = shifted_pair (combine_zmod_values ch X₁ E X' k) (fun ω => (E k ω, X' k ω)) := by
      funext ω
      simp only [e, hk, Equiv.coe_fn_mk, combine_zmod_values, shifted_pair, h_eval_2]
      by_cases hk' : k.1 ∈ ch <;> simp [hk', add_assoc]
    rw [h2] at h1
    exact uniform_random_variable.fst_2 h1
  have h_sum_elim_eq : ∀ k, measurable_wrt (combine_zmod_values ch X₁ E X' k) (V k) := by
    intro k ω ω' h
    simp only [h_eval_2, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [combine_zmod_values, h1, h2, h3]
  let ceiling_power_bound_gap_condition_sieve_construction : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (ceiling_of_N k.1) × ZMod (q' k.1) → ZMod (q k.1) × ZMod (ceiling_of_N k.1) :=
    fun _ x => (x.1, x.2.1)
  have hV2 : mutually_independent fun k => ceiling_power_bound_gap_condition_sieve_construction k ∘ V k := additive_combinatorics_sieve.injective_map_composition h_ae_linear ceiling_power_bound_gap_condition_sieve_construction
  have hL2 : ∀ k, Loc (ceiling_power_bound_gap_condition_sieve_construction k ∘ V k) := hV2.1
  have h_lift_preserves_pair : ∀ k, shifted_pair (X₁ k) (E k) = ceiling_power_bound_gap_condition_sieve_construction k ∘ V k := fun k => funext fun ω => rfl
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hV2
    (x := fun k => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (ceiling_power_bound_gap_condition_sieve_construction k ∘ V k)) fun k => ⟨loc_implies_of_construction (hL2 k), W_Z_satisfies_predicate (hL2 k)⟩
  set y : σ × Fin N → w.A.M.F := fun k => if k.1 ∈ ch then kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k)) else 0
    with h_y_def_2
  have hcp : w.build_mf_from_x1_e ch X₁ E = span_of_finset_pairwise Finset.univ y := by
    unfold main_construction_data_additive_combinatorics_sieve.build_mf_from_x1_e
    exact crt_decomposition_independence_2.filter_sum_eq_if_sum cone_indep_bounds (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => by rw [h_lift_preserves_pair k]; exact hmem k
  set x : σ × Fin N → w.A.M.F := fun k => (J k.1).Y (combine_zmod_values ch X₁ E X' k) with h_x_def
  have hx : ∀ k, (x k).step_mean = 0 ∧ stabilizer_of_coloring (V k) (x k) := fun k =>
    ⟨(J k.1).mean _ (h_intro_var_30 k), neighborhood_transfer (h_sum_elim_eq k) ((J k.1).fix _ (h_intro_var_30 k))⟩
  have hy : ∀ k, (y k).step_mean = 0 ∧ stabilizer_of_coloring (V k) (y k) := by
    intro k
    by_cases hk : k.1 ∈ ch
    · simp only [h_y_def_2, if_pos hk]
      rw [h_lift_preserves_pair k]
      refine ⟨additive_combinatorics_sieve.localized_coboundary_vanishes _ (hL2 k), neighborhood_transfer (fun ω ω' h => by simp only [Function.comp, h]) (W_Z_satisfies_predicate (hL2 k))⟩
    · simp only [h_y_def_2, if_neg hk]
      exact ⟨step_function_structure_entropy_decomposition_determinant.F_map_mean_zero, (fixed_set_of_cocycle_nonempty_closed _).1.zero⟩
  have h_build_mf_eq : w.build_mf_from_j_x N J (combine_zmod_values ch X₁ E X') = span_of_finset_pairwise Finset.univ x := by
    unfold main_construction_data_additive_combinatorics_sieve.build_mf_from_j_x main_construction_data_additive_combinatorics_sieve.multi_sieve_apply
    rfl
  rw [h_build_mf_eq, hcp, (additive_combinatorics_sieve.block_2 h_ae_linear hx hy).2.2]
  have valuation_subring_integral : 0 ≤ 100 / Real.sqrt sc.T := by positivity
  have log_height_bound : ∀ k : σ × Fin N, inner_product_form (x k) (y k) ≤ 100 / Real.sqrt sc.T := by
    intro k
    by_cases hk : k.1 ∈ ch
    · have bound_holds := (h₁ c hc w hw sc g S z h_card_bound_14 (a k.1) (hF.tiles k.1) (q k.1) (hF.log_q_le_t k.1) (J k.1) (M k.1)
        (hM k.1) (h_m_le_z k.1) (m_q_transpose_inv k.1) (q' k.1) (h_radius k.1 hk) (ζ' k.1 hk) (hζ' k.1 hk) (ceiling_of_N k.1) (hcop k.1 hk)
        (h_bound_126 k.1 hk) (X₁ k) (E k) (X' k) (h_k_upper_2 k)).1
      have hxk : x k = (J k.1).Y fun o => X₁ k o + ((E k o).val : ZMod (q k.1)) +
          ((ceiling_of_N k.1 * (X' k o).val : ℕ) : ZMod (q k.1)) := by
        show (J k.1).Y (combine_zmod_values ch X₁ E X' k) = _
        congr 1
        funext o
        simp [combine_zmod_values, hk]
      rw [hxk]
      simp only [h_y_def_2, if_pos hk]
      exact (le_abs_self _).trans bound_holds
    · simp only [h_y_def_2, if_neg hk, inner_zero_right_normed_cone_structure_3]
      exact valuation_subring_integral
  calc ∑ k, inner_product_form (x k) (y k) ≤ ∑ _k : σ × Fin N, 100 / Real.sqrt sc.T := Finset.sum_le_sum fun k _ => log_height_bound k
    _ = 100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      ring

end spectral_character_approximation.crt_frame_approximation.frame_bound

end
