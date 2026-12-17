module

public import Proofs.dirichlet_volume_bounds

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.rank_volume_bound
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

section strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_induced_galois_connection (t : Matrix κ ι M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) :
    GaloisConnection (Sub.sub_matrix_map t : M.Sub ι → M.Sub κ) (Sub.sub_matrix_comap t) :=
  fun _ _ => Submodule.map_le_iff_le_comap

theorem rank_subadditivity_with_complement (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) {A F : M.Sub ι} (h : F ≤ Sub.comap_algEndo f ⊥) :
    log_cubed_bound (A.map_algEndo f : M.Sub ι) + log_cubed_bound F ≤ log_cubed_bound (A ⊔ F) := by
  rw [entropy_comap_add f (A ⊔ F)]
  exact add_le_add (val_strictMono_x.monotone ((Sub.gc_map_comap_algEndo f).monotone_l le_sup_left))
    (val_strictMono_x.monotone (le_inf le_sup_right h))

theorem rank_difference_formula_rank_volume_bound (t : Matrix κ ι M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (A : M.Sub ι) (B : M.Sub κ) :
    log_cubed_bound (A.sub_matrix_map t ⊔ B : M.Sub κ) - log_cubed_bound B = log_cubed_bound A - log_cubed_bound (A ⊓ B.sub_matrix_comap t) := by
  have h := congrArg ENNReal.toReal (M.rel_matrix_join_adjoint t A B)
  rw [rel_toReal, rel_toReal, valued_lattice.rel, valued_lattice.rel, inf_eq_right.2 le_sup_right] at h
  exact h

theorem unit_index_submodule_bound (t : Matrix Unit ι M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (U : M.Sub Unit) (i : ι) :
    U.map_algEndo (t () i) ≤ (U.pow ι).sub_matrix_map t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.mem_sub_pow.2 fun k => ?_, funext fun _ => ?_⟩
  · rcases eq_or_ne k i with rfl | hk
    · simpa using hx
    · rw [Pi.single_eq_of_ne hk]
      exact U.1.zero_mem
  · rw [matrix_linear_map_apply_algebraic_endomorphism_submodule, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero]) (by simp),
      Pi.single_eq_same]
    rfl
end strict_complete_distance

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : full_setup_structure dep) (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ)

theorem evaluation_kernel_computation (f : S.m.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) :
    (S.stab_sup_pi t).map_algEndo f = Sub.map_algEndo (f * S.m.a.G.probability_x (S.cons_bit t)) ⊤ := (Sub.map_algEndo_mul _ _ _).symm

theorem rank_bound_via_monomial_evaluation {a : graded_ideal_witt_constructions.grid_index_type dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.ceiling_of_N) :
    log_cubed_bound (S.stab_sup_pi t) - log_cubed_bound (S.stab_sup_pi t ⊓ S.psi_bot_comap) ≤
      log_cubed_bound (((S.stab_sup_pi t).map_algEndo (S.h.ϱ (MvPolynomial.monomial a 1))).map_algEndo (S.m.a.G.probability_x (S.cons_bit (t + a)))) := by
  rw [← Sub.map_algEndo_mul, evaluation_kernel_computation, S.coefficient_product_identity_frobenius_weighted_sandwich, ← evaluation_kernel_computation]
  have h₁ := entropy_comap_add (S.h.μ (MvPolynomial.monomial a 1)) (S.stab_sup_pi t)
  have h₂ := val_strictMono_x.monotone (inf_le_inf_left (S.stab_sup_pi t) (S.submodule_leq h))
  linarith

theorem cardinality_rank_sum_bound (𝒜 : Finset (graded_ideal_witt_constructions.grid_index_type dep)) (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.ceiling_of_N) :
    𝒜.card * (log_cubed_bound (S.stab_sup_pi t) - log_cubed_bound (S.stab_sup_pi t ⊓ S.psi_bot_comap)) ≤
      log_cubed_bound (𝒜.sup fun a => (S.stab_sup_pi t).map_algEndo (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (graded_ideal_witt_constructions.weighted_sum_sieve_parameters_and_approximation (dep := dep) S.p) with
  | empty => simp [val_bot_eq_zero_matroid_filtration_valuation]
  | insert a s map_4 exists_orthogonal_nilpotent_element ih =>
    have kill : (s.sup fun a' => (S.stab_sup_pi t).map_algEndo (S.h.ϱ (MvPolynomial.monomial a' 1))) ≤
        Sub.comap_algEndo (S.m.a.G.probability_x (S.cons_bit (t + a))) ⊥ := Finset.sup_le fun a' ha' => (Sub.gc_map_comap_algEndo _ _ _).1 <| by
      rw [← Sub.map_algEndo_mul, evaluation_kernel_computation, S.cross_monomial_coefficient_vanishes (ne_of_mem_of_not_mem ha' map_4) (exists_orthogonal_nilpotent_element a' ha'), Sub.map_algEndo_zero]
    have h₁ := rank_subadditivity_with_complement (A := (S.stab_sup_pi t).map_algEndo (S.h.ϱ (MvPolynomial.monomial a 1))) _ kill
    have h₂ := rank_bound_via_monomial_evaluation S t (h a (Finset.mem_insert_self a s))
    have h₃ := ih fun a' ha' => h a' (Finset.mem_insert_of_mem ha')
    rw [Finset.sup_insert, Finset.card_insert_of_notMem map_4, Nat.cast_succ]
    linarith

theorem monomial_kernel_rank_bound (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : graded_ideal_witt_constructions.grid_index_type dep}
    (ha : graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p 1 a < S.P.N - 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) :
    (S.stab_sup_pi t).map_algEndo (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.sub_2 {d | ∑ β, S.height_data_distance d β < S.P.N - 2 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)} := by
  refine (S.valuation_bound_by_translated_set a t).trans (S.m.a.G.fixed_points_monotone ?_)
  rintro d ⟨s, hs, hd⟩ -
  have one : ∀ β, S.height_data_distance d β ≤ s β / (S.p : ℝ) ^ β.1.2 + (3 * S.P.Δ + 1) := fun β => by
    have h₁ := (S.membership_digit_char.1 hd β).2
    have h₂ : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_self zero_le_one (q_pow_ge_one S β)
    rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
    linarith [ht β]
  have sum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, ← dirichlet_series_expansion, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
  have hb : (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * 8 ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left S.delta_at_least_eight (Nat.cast_nonneg _)
  have corollary_Q : (0 : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := Nat.cast_nonneg _
  show ∑ β, S.height_data_distance d β < _
  linarith

theorem main_rank_inequality (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (weighted_finsupp_set (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (S.p : ℝ) ^ β.1.2) 0 0 (S.P.N - 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ)).ncard *
        (log_cubed_bound (S.stab_sup_pi t) - log_cubed_bound (S.stab_sup_pi t ⊓ S.psi_bot_comap)) + log_cubed_bound (S.m.lift (S.X.computable_with_exp_bound S.P)) ≤
      log_cubed_bound (((S.stab_sup_pi t).pow _).sub_matrix_map S.evaluated_function ⊔ S.m.lift (S.X.computable_with_exp_bound S.P) : S.m.N.Sub Unit) := by
  have fin := weighted_finsupp_set_finite (q_pow_ge_one S) 0 0 (S.P.N - 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ)
  have approximating_set : 0 ≤ 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ := by have := S.delta_at_least_eight; positivity
  have small : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.ceiling_of_N := fun a ha β => by
    have h₁ := (simplex_coordinates_bounded _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    rw [div_le_iff₀' (zero_lt_one.trans_le (q_pow_ge_one S β))] at h₁
    have h₂ : S.P.N - 4 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ ≤ S.ceiling_of_N := (sub_le_self _ approximating_set).trans (Nat.le_ceil _)
    exact_mod_cast h₁.trans (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (q_pow_ge_one S β)))
  have lead := cardinality_rank_sum_bound S t _ small
  set F := fin.toFinset.sup fun a => (S.stab_sup_pi t).map_algEndo (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.stab_sup_pi t).pow _).sub_matrix_map S.evaluated_function := Finset.sup_le fun a ha =>
    unit_index_submodule_bound S.evaluated_function _ ⟨a, (mem_ball_iff_series_lt.1 (fin.mem_toFinset.1 ha)).trans_le (by linarith)⟩
  have of_target := Finset.sup_le fun a ha => monomial_kernel_rank_bound S t ht (mem_ball_iff_series_lt.1 (fin.mem_toFinset.1 ha))
  have reduced_matrix_construction : F ⊓ S.m.lift (S.X.computable_with_exp_bound S.P) = ⊥ := bot_unique <| by
    refine (inf_le_inf of_target S.lift_le_g_lower_bound).trans ?_
    rw [← orthogonal_idempotent_decomposition_unitary_approximation_setup.fixed_points_inter, ← S.m.a.G.fixed_points_empty]
    exact S.m.a.G.fixed_points_monotone fun d hd _ => lt_irrefl _ (lt_of_lt_of_le (α := ℝ) hd.1 hd.2)
  have add := modular_law F (S.m.lift (S.X.computable_with_exp_bound S.P))
  have mono := val_strictMono_x.monotone (sup_le_sup_right inside (S.m.lift (S.X.computable_with_exp_bound S.P)))
  rw [reduced_matrix_construction, val_bot_eq_zero_matroid_filtration_valuation] at add
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.rank_volume_bound
