module

public import Proofs.sieve_integrability
public import Proofs.approximation_transfer_bound
public import Proofs.pair_cone_evaluation_properties
public import Proofs.cone_construction_properties
public import Proofs.norm_transfer_embedding
public import Proofs.group_action_independence
public import Proofs.good_regime_eventual_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.snoc_extension_multilinear_bound

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.global_zeta_properties spectral_character_approximation.canonical_submodule_pair additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding

variable {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ]

def threshold_Y_S {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) : Fin (k + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) ν v₀

@[simp] theorem snoc_cast_succ_eq_original {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) (u : Fin k) : threshold_Y_S ν v₀ u.castSucc = ν u := by
  simp [threshold_Y_S]

@[simp] theorem snoc_last_eq_appended_value {k : ℕ} (ν : Fin k → ℤ) (v₀ : ℤ) : threshold_Y_S ν v₀ (Fin.last k) = v₀ := by
  simp [threshold_Y_S]

open Classical in
theorem distance_comparison_under_embedding (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) [Fact (P : ℕ).Prime] {k : ℕ} (ν : Fin k → ℤ) (s : ℤ)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F) (point_y_coordinate : (w.core P).W'.M.F) {b : ℝ}
    (hwit : b ≤ inner_product_form (fibonacci_map_zmod_p (P : ℕ)
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) point_y_coordinate)
    (z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F) (d : Fin k → ℝ) {δ' : ℝ}
    (hz : ∀ v, dist (z (int_to_onepoint_embedding P ν v)) ((w.core P).core_morphism_map (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ d v)
    (y : (w.A.res P).M.F) (hy : dist y ((w.core P).core_morphism_map point_y_coordinate) ≤ δ') :
    b - ((∑ v, d v) * norm_from_origin y + δ' * ∑ v ∈ (Finset.univ.image fun v =>
        (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), norm_from_origin (zc v)) ≤
      inner_product_form (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P ν)) z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) y := by
  set C : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_c_def_3
  set modulus_exponent_shifted : Finset (OnePoint (algebraic_closure_zmod P)) := Finset.univ.image (int_to_onepoint_embedding P ν) with h_cast_left
  set r := entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ) (K := algebraic_closure_zmod P) with hr
  have hinj : Function.Injective r := r.injective
  have hinv : ∀ x, Function.invFun r (r x) = x := fun x => Function.leftInverse_invFun hinj x
  have h_hypothesis_4 : ∀ v, r (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = int_to_onepoint_embedding P ν v := fun v => by
    rw [hr, cast_commutes_with_map]; rfl
  have hC : C.map r = modulus_exponent_shifted := by
    rw [h_c_def_3, h_cast_left, Finset.map_eq_image, Finset.image_image]
    congr 1
  set z' : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun t => (w.core P).core_morphism_map (zc (Function.invFun r t)) with hz'
  have hs : r (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) := by
    rw [hr, cast_commutes_with_map]
  have e1 : inner_product_form (fibonacci_map_zmod_p (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) point_y_coordinate =
      inner_product_form (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ((w.core P).core_morphism_map point_y_coordinate) := by
    rw [spectral_character_approximation.global_zeta_properties.scalar_map_padic_val_property.evaluation_form_invariant_under_reindexing w P C zc _ point_y_coordinate, hC, hs]
  have delta_nonneg : 0 ≤ δ' := dist_nonneg.trans hy
  have extended_node_to_base : ∀ v, dist (z (int_to_onepoint_embedding P ν v)) (z' (int_to_onepoint_embedding P ν v)) ≤ d v := by
    intro v
    have : z' (int_to_onepoint_embedding P ν v) = (w.core P).core_morphism_map (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
      rw [← h_hypothesis_4 v]
      exact congrArg (fun x => (w.core P).core_morphism_map (zc x)) (hinv _)
    rw [this]; exact hz v
  have hlip : dist (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
      (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ≤ ∑ v, d v := by
    refine (sum_dist_le_sum_dist _ _ _ _ _).trans ?_
    rw [h_cast_left]
    refine (Finset.sum_image_le_of_nonneg fun t _ => dist_nonneg).trans ?_
    exact Finset.sum_le_sum fun v _ => extended_node_to_base v
  have hn' : norm_from_origin (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ≤ ∑ v ∈ C, norm_from_origin (zc v) := by
    refine (norm_sum_le_sum_norm_probabilistic_independence_bounds _ _ _ _).trans (le_of_eq ?_)
    rw [← hC, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    show norm_from_origin ((w.core P).core_morphism_map (zc (Function.invFun r (r v)))) = norm_from_origin (zc v)
    rw [hinv]
    exact (Core.embedding_preserves_gram_and_norm (w.core P) (zc v) (zc v)).2
  have m1 := cross_inner_product_approx y (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
    (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
  have double_poly_map := cross_inner_product_approx (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) y ((w.core P).core_morphism_map point_y_coordinate)
  rw [inner_symm_normed_cone_structure y, inner_symm_normed_cone_structure y] at m1
  have a1 := neg_abs_le (inner_product_form (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) y -
    inner_product_form (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) y)
  have a2 := neg_abs_le (inner_product_form (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) y -
    inner_product_form (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ((w.core P).core_morphism_map point_y_coordinate))
  have hny := norm_nonneg_normed_cone_structure_3 y
  have choice_2_aI1_n1_le_k0_2T : norm_from_origin y * dist (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))
      (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ≤ norm_from_origin y * (∑ v, d v) :=
    mul_le_mul_of_nonneg_left hlip hny
  have choice_a_n1_bound : norm_from_origin (limit_of_frobenius_twists (P : ℕ) modulus_exponent_shifted z' ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) * dist y ((w.core P).core_morphism_map point_y_coordinate) ≤
      (∑ v ∈ C, norm_from_origin (zc v)) * δ' :=
    mul_le_mul hn' hy dist_nonneg ((norm_nonneg_normed_cone_structure_3 _).trans hn')
  rw [e1] at hwit
  nlinarith

open Classical in
theorem main_multilinear_sum_bound (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (e : root_continuity_and_factorization Pl h_pl_type σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, decreasing_truncated_sequence_prop n (st α)) (h_swap_eq_sum : st_monotone_gap_condition e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (h_card_bound_8 : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) (hE : uniform_random_variable fun o α => E α o)
    {k : ℕ} (hk : 3 ≤ k) (ν : Fin k → ℤ) (v₀ : ℤ)
    (hinj : Function.Injective fun u : Fin (k + 1) => ((threshold_Y_S ν v₀ u : ℤ) : ZMod (P : ℕ)))
    (s : ℤ) (hs : ∀ u : Fin (k + 1), ((s : ℤ) : ZMod (P : ℕ)) ≠ ((threshold_Y_S ν v₀ u : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (h_lo_bound_2 : (σ' : ℝ) ≤ lo)
    (x : Fin k → (w.A.res P).M.F) (x₀ y : (w.A.res P).M.F) {δ₁ δ₂ δ₃ δ : ℝ}
    (hx : ∀ u, ∃ exists_derivative_operator : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 exists_derivative_operator ∧
      dist (x u) ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ exists_derivative_operator)) ≤ δ₁)
    (hx₀ : ∃ ev : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 ev ∧
      dist x₀ ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (truncate_at_j n fun _ => 1) 0 (E (e.up π)) (E (e.lo π))
          ((((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ⊞₂ ev)) ≤ δ₂)
    (hy : dist y ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ δ₃)
    (z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F)
    (hz : ∀ u : Fin k, dist (z (int_to_onepoint_embedding P (threshold_Y_S ν v₀) u.castSucc)) (σ' • x u) ≤ δ)
    (hz₀ : dist (z (int_to_onepoint_embedding P (threshold_Y_S ν v₀) (Fin.last k))) (lo.toNNReal • x₀) ≤ δ)
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (h_det_norm_lower_bound : 8 * √(n : ℝ) * (σ' * ∑ u, (norm_from_origin (x u) + δ₁) + lo * (norm_from_origin x₀ + δ₂)) ≤ (P : ℕ)) :
    k * σ' * sum_st_diagonal n st - sum_st_difference_up_lo e n st + lo * sum_up e n st - 2 * Fintype.card Pl -
        (((k + 1) * δ + k * σ' * δ₁ + lo * δ₂) * norm_from_origin y + δ₃ * (σ' * ∑ u, (norm_from_origin (x u) + δ₁) + lo * (norm_from_origin x₀ + δ₂))) ≤
      inner_product_form (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P (threshold_Y_S ν v₀))) z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) y := by
  classical
  have h_lo_nonneg_2 : 0 ≤ lo := by linarith
  have h_coe_to_nnreal_2 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_lo_nonneg_2
  have weak_diff_bound : ∀ α, uniform_random_variable (E α) := fun α =>
    hE.comp (surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have kernel_nonzero_2 : ∀ π, e.up π ≠ e.lo π := by
    intro π h
    have := e.injective h
    simp at this
  have h_cover_result : ∀ π, uniform_random_variable (shifted_pair (E (e.up π)) (E (e.lo π))) := by
    intro π
    refine hE.comp (surjective_add_hom_is_measurable ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.lo π))) fun x => ?_)
    refine ⟨fun α => if α = e.up π then x.1 else x.2, ?_⟩
    simp [(kernel_nonzero_2 π).symm]
  have hB1 : decreasing_truncated_sequence_prop n (truncate_at_j n fun _ => (1 : ℝ≥0)) := by
    refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold additive_combinatorics_sieve.Cone.truncate_at_j; split_ifs <;> exact measurable_const
    · unfold additive_combinatorics_sieve.Cone.truncate_at_j; split_ifs <;> simp
    · unfold additive_combinatorics_sieve.Cone.truncate_at_j; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
    · unfold additive_combinatorics_sieve.Cone.truncate_at_j; rw [if_neg (by omega)]
  have h_z_nonneg : decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have height_product_bound_height_invariance_and_dependence : ∀ (t : ℝ≥0) (v : OnePoint (ZMod (P : ℕ))),
      t • span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) = span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (t • st (e.up π)) (t • st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) n (t • st (e (Sum.inr i))) (E (e (Sum.inr i))))) := by
    intro t v
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.scalar_mul_sum_commutes]
    congr 1
    funext j
    rcases j with π | i
    · exact (additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations.cone_map_smul (w.sys P h_card_bound_8) (hst _) (hst _) t (h_cover_result π) _).symm
    · exact (cone_construction_smul (w.sys P h_card_bound_8) (hst _) t (weak_diff_bound _)).symm
  have h_reindex : ∀ v : OnePoint (ZMod (P : ℕ)),
      lo.toNNReal • span_of_finset_pairwise Finset.univ
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (truncate_at_j n fun _ => (1 : ℝ≥0)) 0 (E (e.up π)) (E (e.lo π)) v) = span_of_finset_pairwise Finset.univ
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (truncate_at_j n fun _ => lo.toNNReal) 0 (E (e.up π)) (E (e.lo π)) v) := by
    intro v
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.scalar_mul_sum_commutes]
    congr 1
    funext π
    have h := additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations.cone_map_smul (w.sys P h_card_bound_8) hB1 h_z_nonneg lo.toNNReal (h_cover_result π) v
    have h1 : lo.toNNReal • (truncate_at_j n fun _ => (1 : ℝ≥0)) = truncate_at_j n fun _ => lo.toNNReal := by
      funext j μ
      simp only [additive_combinatorics_sieve.Cone.truncate_at_j, Pi.smul_apply]
      split_ifs <;> simp
    rw [h1, _root_.smul_zero] at h
    exact h.symm
  choose exists_derivative_operator h_u_distinct hxu using hx
  obtain ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2, hxv⟩ := hx₀
  obtain ⟨g, alg_elem_in_bot_over_alg_closed, hgl⟩ : ∃ g : Fin (k + 1) → (w.core P).W'.M.F,
      (∀ u : Fin k, g u.castSucc = σ' • (span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ exists_derivative_operator u)) ∧
      g (Fin.last k) = lo.toNNReal • (span_of_finset_pairwise Finset.univ
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (truncate_at_j n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev) :=
    ⟨Fin.snoc (α := fun _ => (w.core P).W'.M.F) (fun u => σ' • (span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ exists_derivative_operator u))
      (lo.toNNReal • (span_of_finset_pairwise Finset.univ
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (truncate_at_j n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev)), fun u => by simp, by simp⟩
  obtain ⟨zc, coeff_complex_height_bound⟩ : ∃ zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F,
      ∀ u, zc (((threshold_Y_S ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = g u := by
    refine ⟨fun t => if h : ∃ u, t = (((threshold_Y_S ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) then g h.choose else 0, fun u => ?_⟩
    have h : ∃ u', (((threshold_Y_S ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = (((threshold_Y_S ν v₀ u' : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := ⟨u, rfl⟩
    have hu : h.choose = u := (hinj (OnePoint.coe_injective h.choose_spec)).symm
    simp only [dif_pos h, hu]
  have h_neq_filter : Function.Injective fun v : Fin k => ((ν v : ℤ) : ZMod (P : ℕ)) := by
    intro a b h
    have : a.castSucc = b.castSucc := hinj (by simpa using h)
    exact Fin.castSucc_injective _ this
  have hv₀ : ∀ u, ((v₀ : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)) := by
    intro u h
    have := hinj (a₁ := Fin.last k) (a₂ := u.castSucc) (by simpa using h)
    exact (Fin.castSucc_lt_last u).ne' this
  have integrality_under_hasse_derivative_property : ((s : ℤ) : ZMod (P : ℕ)) ≠ ((v₀ : ℤ) : ZMod (P : ℕ)) := by simpa using hs (Fin.last k)
  have h_sum_bound_5 : ∀ u, ((s : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)) := fun u => by simpa using hs u.castSucc
  have hC : (Finset.univ.image fun u : Fin (k + 1) => (((threshold_Y_S ν v₀ u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) =
      insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Fin.exists_fin_succ',
      snoc_cast_succ_eq_original, snoc_last_eq_appended_value, @eq_comm _ t]
    tauto
  have h_exists_coloring : ∀ u : Fin k, ∃ derivative_witness : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 derivative_witness ∧
      zc (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ derivative_witness := by
    intro u
    refine ⟨σ' • exists_derivative_operator u, ?_, ?_⟩
    · obtain ⟨I, hI⟩ := h_u_distinct u
      exact ⟨I, weighted_triple_approximation.scalar_mul_preserves_vanishing hI σ'⟩
    · have h1 := coeff_complex_height_bound u.castSucc
      rw [snoc_cast_succ_eq_original, alg_elem_in_bot_over_alg_closed, normed_smul_metric_space.smul_dist_add, height_product_bound_height_invariance_and_dependence] at h1
      exact h1
  have h_exists_coloring_2 : ∃ e₀ : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 e₀ ∧
      zc (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = span_of_finset_pairwise Finset.univ
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (truncate_at_j n fun _ => lo.toNNReal) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ e₀ := by
    refine ⟨lo.toNNReal • ev, ?_, ?_⟩
    · obtain ⟨I, hI⟩ := homogeneous_form_eval_diophantine_approximation_main_2
      exact ⟨I, weighted_triple_approximation.scalar_mul_preserves_vanishing hI lo.toNNReal⟩
    · have h1 := coeff_complex_height_bound (Fin.last k)
      rw [snoc_last_eq_appended_value, hgl, normed_smul_metric_space.smul_dist_add, h_reindex] at h1
      exact h1
  have hsum : ∑ t ∈ insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), norm_from_origin (zc t) ≤
      σ' * ∑ u, (norm_from_origin (x u) + δ₁) + lo * (norm_from_origin x₀ + δ₂) := by
    rw [← hC]
    refine (Finset.sum_image_le_of_nonneg fun t _ => norm_nonneg_normed_cone_structure_3 _).trans ?_
    simp only [coeff_complex_height_bound]
    rw [Fin.sum_univ_castSucc, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun u _ => ?_) ?_
    · rw [alg_elem_in_bot_over_alg_closed, normed_smul_metric_space.norm_smul_nnreal]
      refine mul_le_mul_of_nonneg_left ?_ σ'.2
      have h1 := filtration_data_field_galois_approximation.norm_triangle_ineq_norm_group_action_properties ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ exists_derivative_operator u)) (x u)
      rw [((w.core P).embedding_preserves_gram_and_norm _ (exists_derivative_operator u)).2, dist_comm] at h1
      linarith [hxu u]
    · rw [hgl, normed_smul_metric_space.norm_smul_nnreal, h_coe_to_nnreal_2]
      refine mul_le_mul_of_nonneg_left ?_ h_lo_nonneg_2
      have h1 := filtration_data_field_galois_approximation.norm_triangle_ineq_norm_group_action_properties ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (truncate_at_j n fun _ => 1) 0 (E (e.up π)) (E (e.lo π)) (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ ev)) x₀
      rw [((w.core P).embedding_preserves_gram_and_norm _ ev).2, dist_comm] at h1
      linarith [hxv]
  have h_total_degree : 8 * √(n : ℝ) * norm_from_origin (fibonacci_map_zmod_p (P : ℕ) (insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
      zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ) := by
    refine le_trans ?_ h_det_norm_lower_bound
    exact mul_le_mul_of_nonneg_left ((norm_subadditivity_norm_transfer_and_onepoint_embedding _ zc _).trans hsum) (by positivity)
  have key := sieve_integrability.sieve_main_inequality_sieve_integrability w e st n hst h_swap_eq_sum hle hsupp hlo hlh hhi hs1 P h_card_bound_8 hLp E hE hk ν
    h_neq_filter σ' h_lo_bound_2 zc h_exists_coloring v₀ hv₀ h_exists_coloring_2 s integrality_under_hasse_derivative_property h_sum_bound_5 hp h_total_degree
  rw [← hC] at key
  obtain ⟨d, hdc, hdl⟩ : ∃ d : Fin (k + 1) → ℝ, (∀ u : Fin k, d u.castSucc = δ + σ' * δ₁) ∧
      d (Fin.last k) = δ + lo * δ₂ :=
    ⟨Fin.snoc (α := fun _ => ℝ) (fun _ => δ + σ' * δ₁) (δ + lo * δ₂), fun u => by simp, by simp⟩
  have hd : ∀ v, dist (z (int_to_onepoint_embedding P (threshold_Y_S ν v₀) v)) ((w.core P).core_morphism_map (zc (((threshold_Y_S ν v₀ v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ d v := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [coeff_complex_height_bound, hgl, Core.nnonneg_smul, hdl]
      refine (dist_triangle _ (lo.toNNReal • x₀) _).trans ?_
      rw [normed_smul_metric_space.dist_smul_nnreal, h_coe_to_nnreal_2]
      exact add_le_add hz₀ (mul_le_mul_of_nonneg_left hxv h_lo_nonneg_2)
    | cast u =>
      rw [coeff_complex_height_bound, alg_elem_in_bot_over_alg_closed, Core.nnonneg_smul, hdc]
      refine (dist_triangle _ (σ' • x u) _).trans ?_
      rw [normed_smul_metric_space.dist_smul_nnreal]
      exact add_le_add (hz u) (mul_le_mul_of_nonneg_left (hxu u) σ'.2)
  have log_bound_8 := distance_comparison_under_embedding w P (threshold_Y_S ν v₀) s zc _ key z d hd y hy
  have h_sum_im_m_sq : ∑ v, d v = (k + 1) * δ + k * σ' * δ₁ + lo * δ₂ := by
    rw [Fin.sum_univ_castSucc, hdl]
    have h1 : ∑ u : Fin k, d u.castSucc = ∑ _u : Fin k, (δ + σ' * δ₁) := Finset.sum_congr rfl fun u _ => hdc u
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h_sum_im_m_sq, hC] at log_bound_8
  have h_exp_nonneg : 0 ≤ δ₃ := dist_nonneg.trans hy
  have hm := mul_le_mul_of_nonneg_left hsum h_exp_nonneg
  linarith

end spectral_character_approximation.global_zeta_properties.snoc_extension_multilinear_bound
