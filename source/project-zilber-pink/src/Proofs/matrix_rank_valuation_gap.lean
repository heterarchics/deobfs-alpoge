module

public import Proofs.weighted_lattice_counting

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.rank_volume_bound
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

section strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_induced_galois_connection (t : Matrix κ ι M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) :
    GaloisConnection (Sub.sub_map_matrix t : M.Sub ι → M.Sub κ) (Sub.sub_comap_matrix t) :=
  fun _ _ => Submodule.map_le_iff_le_comap

theorem rank_subadditivity_with_kernel_rank_volume_bound (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) {A F : M.Sub ι} (h : F ≤ Sub.sub_comap_by_endomorphism f ⊥) :
    theta_log_map (A.sub_map_by_endomorphism f : M.Sub ι) + theta_log_map F ≤ theta_log_map (A ⊔ F) := by
  have h₁ := rank_decompose_via_hom f (A ⊔ F)
  have h₂ := val_strictMono_x.monotone ((Sub.gc_map_comap_algEndo f).monotone_l (le_sup_left : A ≤ A ⊔ F))
  have h₃ := val_strictMono_x.monotone (le_inf le_sup_right h : F ≤ (A ⊔ F) ⊓ Sub.sub_comap_by_endomorphism f ⊥)
  linarith

theorem rank_matrix_preimage_join_formula (t : Matrix κ ι M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (A : M.Sub ι) (B : M.Sub κ) :
    theta_log_map (A.sub_map_matrix t ⊔ B : M.Sub κ) - theta_log_map B = theta_log_map A - theta_log_map (A ⊓ B.sub_comap_matrix t) := by
  have h := congrArg ENNReal.toReal (distance_structure_entropy_decomposition_determinant.rel_join_matrix_adjoint_identity _ t A B)
  rwa [rel_toReal_eq_rel, rel_toReal_eq_rel, valued_lattice.rel, valued_lattice.rel, inf_eq_right.2 le_sup_right] at h

theorem unit_matrix_column_span_inequality (t : Matrix Unit ι M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (U : M.Sub Unit) (i : ι) :
    U.sub_map_by_endomorphism (t () i) ≤ (U.pow ι).sub_map_matrix t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.mem_sub_pow.2 fun j => ?_, funext fun u => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using hx
    · simp only [Pi.single_eq_of_ne hj]
      exact U.1.zero_mem
  · rw [matrix_endomorphism_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
end strict_complete_distance

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : full_setup_structure dep)
  (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ)

theorem scaled_submodule_map_identity (f : S.m.N.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) :
    (S.div_nat_map t).sub_map_by_endomorphism f = Sub.sub_map_by_endomorphism (f * S.m.a.G.probability_x (S.cons_bit t)) ⊤ :=
  (Sub.sub_map_by_endomorphism_mul f _ ⊤).symm

theorem lead_one_eq_one {a : graded_ideal_witt_constructions.spanning_communicator_condition dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.exists_le_A_k_R) :
    theta_log_map (S.div_nat_map t) - theta_log_map (S.div_nat_map t ⊓ S.equiv_extension_pointwise_iff) ≤
      theta_log_map (((S.div_nat_map t).sub_map_by_endomorphism (S.h.ϱ (MvPolynomial.monomial a 1))).sub_map_by_endomorphism
        (S.m.a.G.probability_x (S.cons_bit (t + a)))) := by
  rw [← Sub.sub_map_by_endomorphism_mul, scaled_submodule_map_identity, S.rho_mu_factorization, ← scaled_submodule_map_identity]
  have h₁ := rank_decompose_via_hom (S.h.μ (MvPolynomial.monomial a 1)) (S.div_nat_map t)
  have h₂ := val_strictMono_x.monotone (inf_le_inf_left (S.div_nat_map t) (S.span_mu_monomial_leq_target h))
  linarith

theorem root_integral_coeff_bound (𝒜 : Finset (graded_ideal_witt_constructions.spanning_communicator_condition dep))
    (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.exists_le_A_k_R) :
    𝒜.card * (theta_log_map (S.div_nat_map t) - theta_log_map (S.div_nat_map t ⊓ S.equiv_extension_pointwise_iff)) ≤
      theta_log_map (𝒜.sup fun a => (S.div_nat_map t).sub_map_by_endomorphism (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (graded_ideal_witt_constructions.weighted_sum_sieve_parameters_and_approximation S.p) with
  | empty => simp [rank_bot_zero]
  | x_2 => infer_instance
  | insert a 𝒜 ha exists_orthogonal_nilpotent_element ih =>
    simp only [Finset.sup_insert]
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add_one, add_one_mul]
    refine le_trans ?_ (rank_subadditivity_with_kernel_rank_volume_bound (S.m.a.G.probability_x (S.cons_bit (t + a))) (Finset.sup_le fun a' ha' =>
      (Sub.gc_map_comap_algEndo _ _ _).1 (by rw [← Sub.sub_map_by_endomorphism_mul, scaled_submodule_map_identity,
        S.cross_monomial_vanishing (by rintro rfl; exact ha ha') (exists_orthogonal_nilpotent_element a' ha') t, Sub.sub_map_by_endomorphism_zero])))
    linarith [lead_one_eq_one S t (h a (by simp)), ih fun b hb => h b (by simp [hb])]

theorem monomial_valuation_upper_bound (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : graded_ideal_witt_constructions.spanning_communicator_condition dep}
    (ha : graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p 1 a <
      S.P.N - 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) :
    (S.div_nat_map t).sub_map_by_endomorphism (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.sub_2 {d | ∑ β, S.height_data_distance d β < S.P.N - 2 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)} := by
  refine (S.valuation_rho_bound a t).trans (S.m.a.G.indicator_submodule_mono fun d ⟨s, hs, hd⟩ _ => ?_)
  have hsum : ∑ β, S.height_data_distance d β ≤ ∑ β, (3 * S.P.Δ + (s β : ℝ) / (S.p : ℝ) ^ β.1.2 + 1) :=
    Finset.sum_le_sum fun β _ => by
      have h₁ := ((S.lie_algebra_galois_descent.1 hd) β).2
      have h₂ := (div_le_one (by linarith [q_pow_ge_one S β])).2 (q_pow_ge_one S β)
      rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
      linarith [ht β]
  simp only [Finset.sum_add_distrib, ← series_expansion_formula, hs 1, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hsum
  have hb : (0 : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := Nat.cast_nonneg _
  show _ < _
  nlinarith [mul_nonneg hb (sub_nonneg.2 S.delta_at_least_eight)]

theorem cardinality_weighted_valuation_gap_bound (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (special_mu_set (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) 0 0
      (S.P.N - 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ)).ncard *
        (theta_log_map (S.div_nat_map t) - theta_log_map (S.div_nat_map t ⊓ S.equiv_extension_pointwise_iff)) + theta_log_map (S.m.lift (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P)) ≤
      theta_log_map (((S.div_nat_map t).pow _).sub_map_matrix S.evaluated_function ⊔ S.m.lift (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P) : S.m.N.Sub Unit) := by
  classical
  set N' := S.P.N - 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ
  have hN : N' ≤ S.P.N := by
    nlinarith [S.delta_at_least_eight, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))]
  have fin := weighted_index_set_finite (fun β => q_pow_ge_one S β) 0 0 N'
  have low : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.exists_le_A_k_R := fun a ha β => by
    have h₁ : (a β : ℝ) / (S.p : ℝ) ^ β.1.2 ≤ _ := (bounded_function_set_bounds _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    have h₂ : S.P.N ≤ (S.exists_le_A_k_R : ℝ) := Nat.le_ceil _
    have hp := q_pow_ge_one S β
    rw [div_le_iff₀ (by linarith)] at h₁
    exact_mod_cast (show (a β : ℝ) ≤ (S.p : ℝ) ^ β.1.2 * S.exists_le_A_k_R by nlinarith)
  have deg := fun a (ha : a ∈ fin.toFinset) => x_in_eigenspace.1 (fin.mem_toFinset.1 ha)
  set F := fin.toFinset.sup fun a => (S.div_nat_map t).sub_map_by_endomorphism (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.div_nat_map t).pow _).sub_map_matrix S.evaluated_function := Finset.sup_le fun a ha =>
    unit_matrix_column_span_inequality S.evaluated_function _ ⟨a, (deg a ha).trans_le hN⟩
  have meet := le_bot_iff.1 ((inf_le_inf (Finset.sup_le fun a ha => monomial_valuation_upper_bound S t ht (deg a ha))
    S.measure_upper_bound_small_sum).trans ((S.m.a.G.indicator_submodule_inter _ _).symm.le.trans ((S.m.a.G.indicator_submodule_mono fun d h _ => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h
      exact (h.2.not_gt h.1).elim).trans S.m.a.G.indicator_submodule_empty_bot.le)))
  have h₁ := rank_modular_law_matroid_filtration_valuation F (S.m.lift (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P))
  have h₂ := val_strictMono_x.monotone (sup_le_sup_right inside (S.m.lift (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P)))
  have h₃ := root_integral_coeff_bound S t _ low
  rw [meet, rank_bot_zero] at h₁
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.rank_volume_bound
