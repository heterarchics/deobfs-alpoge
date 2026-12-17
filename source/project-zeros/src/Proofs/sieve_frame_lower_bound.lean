module
public import Proofs.crt_triple_reconstruction
public import Proofs.cell_distance_bound
public import Proofs.conditional_projection_equiv
public import Proofs.weighted_integral_cone
public import Proofs.equidistribution_relabeling

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.crt_frame_approximation.main_frame_result

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

theorem main_frame_theorem : ∀ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω → Fintype.card σ = 0 →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.field_sieve_data sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → structure_with_cell_distance_bound w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : product_finite_type → ZMod (q' α)), uniform_random_variable X →
        |norm_from_origin ((ζ' α h).Y X) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (y : approximation_data_field_sieve_construction w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : product_finite_type → ∀ k : σ × Fin N, ZMod (q k.1), uniform_random_variable X → w.approximation_sequence (y.Y X) R D o ∧
        dist (y.Y X) (w.build_mf_from_j_x N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1), uniform_random_variable (fun ω k => X k ω) →
        N * ∑ α ∈ A j, sum_of_integrals sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.apply_pl_b_to_v (Q j) (w.build_mf_from_j_x N J X) (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω (Q j) (A j) X)) →
    ∀ (ceiling_of_N : σ → ℕ) [∀ α, NeZero (ceiling_of_N α)], (∀ α ∈ ch, ceiling_of_N α = product_primes_containing Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (ceiling_of_N α) P) →
      (∀ α ∈ ch, (ceiling_of_N α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : product_finite_type → jacobian_chart_compatibility_lifting N ch q ceiling_of_N) (Z : product_finite_type → weight_function_bounds N ch q q'), uniform_random_variable (shifted_pair C Z) →
      w.approximation_sequence (preserves_truncation Z (pre N ch q q' ceiling_of_N y (S ^ 10).toNNReal C Z))
        (2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T)
        (D - N * ∑ j, Real.log (Q j) * ∑ α ∈ A j, sum_of_integrals sc.n (a α) +
          ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z))
        (o + 2 / sc.T) := by
  intro c w hw sc g S z hmid σ _ _ N a q Ω _ hfr hσ J M hM1 hM2 hM3 ch q' _ h_radius hypothesis_6 ζ' hζ' y R D o ε hy hR1
    valuation_compat hD1 local_cont_diff_congruence_2 h_eq_image surj_witness_3 epsilon_minus_one_mem hε2 m Q A hm hQ pair_second_component hL hA' hprim ceiling_of_N _ h_n_inl hcop h_bound_126 C Z h_param_14
  haveI : IsEmpty σ := Fintype.card_eq_zero_iff.mp hσ
  haveI : IsEmpty {k : σ × Fin N // k.1 ∈ ch} := ⟨fun k => isEmptyElim k.1.1⟩
  haveI : IsEmpty {k : σ × Fin N // k.1 ∉ ch} := ⟨fun k => isEmptyElim k.1.1⟩
  have hX : uniform_random_variable (fun o => lifted_one_point_eval N ch q q' ceiling_of_N (C o, Z o)) := by
    let e : (jacobian_chart_compatibility_lifting N ch q ceiling_of_N × weight_function_bounds N ch q q') ≃ (∀ k : σ × Fin N, ZMod (q k.1)) :=
      { toFun := lifted_one_point_eval N ch q q' ceiling_of_N
        invFun := fun _ => (fun k => isEmptyElim k, fun k => isEmptyElim k, fun k => isEmptyElim k)
        left_inv := fun _ => Prod.ext (funext fun k => isEmptyElim k)
          (Prod.ext (funext fun k => isEmptyElim k) (funext fun k => isEmptyElim k))
        right_inv := fun _ => funext fun k => isEmptyElim k }
    have h1 : (fun o => lifted_one_point_eval N ch q q' ceiling_of_N (C o, Z o)) = e ∘ shifted_pair C Z := funext fun _ => rfl
    rw [h1]
    exact h_param_14.comp (equiv_is_valid e)
  have hfix : stabilizer_of_coloring Z (y.Y fun o => lifted_one_point_eval N ch q q' ceiling_of_N (C o, Z o)) :=
    (y.fix _ hX).mono fun _ _ _ => by
      first
        | exact funext fun k => isEmptyElim k
        | exact Prod.ext (funext fun k => isEmptyElim k) (funext fun k => isEmptyElim k)
  have hF : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C = 0 := by
    have hC : C = fun _ => (fun k => isEmptyElim k : jacobian_chart_compatibility_lifting N ch q ceiling_of_N) := funext fun _ => funext fun k => isEmptyElim k
    rw [hC]
    exact W_const_eq_zero _
  have hpre : preserves_truncation Z (pre N ch q q' ceiling_of_N y (S ^ 10).toNNReal C Z) = y.Y fun o => lifted_one_point_eval N ch q q' ceiling_of_N (C o, Z o) := by
    simp only [pre, hF, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, normed_smul_metric_space.op_zero_right]
    exact iterated_step.fixed_point_implies_projection_identity hfix
  have hap := (hy _ hX).1
  have e1 : ((Fintype.card σ * N : ℕ) : ℝ) = 0 := by simp [hσ]
  have eval_rename_sum_inr_eq_aeval_map : ∀ j, ∑ α ∈ A j, sum_of_integrals sc.n (a α) = 0 := fun j => by simp [Finset.eq_empty_of_isEmpty (A j)]
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have iterated_tower_bounds_2 : 0 < 2 / sc.T := div_pos two_pos (by linarith)
  rw [hpre]
  refine additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ hap ?_ ?_ ?_
  · simp only [e1, Real.sqrt_zero, mul_zero, zero_mul, add_zero]
    linarith
  · simp only [e1, eval_rename_sum_inr_eq_aeval_map, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, add_zero, le_refl]
  · linarith

end spectral_character_approximation.crt_frame_approximation.main_frame_result
