module

public import Proofs.expression_tree_distance_bounds
public import Proofs.lattice_sieve_rank_bounds
public import Proofs.chain_term_norm_bounds
public import Proofs.zmod_lattice_rank

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def full_setup_structure.Pair (S : full_setup_structure dep) (Z : S.Ω.Sub Unit) (b : Submodule (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N)) : Prop :=
  (∃ z T θ, (gen_set_at_j dep T).Nonempty ∧ Z = S.sub_from_integer_weights z T θ ∧ b = S.submodule_from_integer_weights_linear z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, 1 / 2 ≤ ω β.1.1) ∧ Z = S.sub_from_real_weights ω γ ∧ b = S.submodule_from_real_weights_linear ω γ
private theorem eval_commutes_with_lattice_hom {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'} (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b)
    (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L) (x : boolean_formula α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [boolean_formula.eval, ih, ih', sup]
  | inf x y ih ih' => simp only [boolean_formula.eval, ih, ih', inf]

namespace full_setup_structure
variable (S : full_setup_structure dep) (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) (b b' : Submodule (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N))
private theorem preserves_sup_frobenius_weighted_sandwich_2 : S.submodule_from_submodule t (b ⊔ b') = S.submodule_from_submodule t b ⊔ S.submodule_from_submodule t b' := by
  rw [submodule_from_submodule, Submodule.map_sup, smul_submodule_sup, submodule_from_submodule, submodule_from_submodule]
private theorem preserves_inf_frobenius_weighted_sandwich_2 : S.submodule_from_submodule t (b ⊓ b') = S.submodule_from_submodule t b ⊓ S.submodule_from_submodule t b' := by
  rw [submodule_from_submodule, Submodule.map_inf _ S.h.bas.equivFun.injective, smul_submodule_inf, submodule_from_submodule, submodule_from_submodule]
private theorem volume_finrank_product : log_cubed_bound (S.submodule_from_submodule t b) = Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) b * log_cubed_bound (S.stab_sup_pi t) := by
  rw [submodule_from_submodule, smul_submodule_rank, LinearEquiv.finrank_map_eq]
private theorem finrank_bounded_alt_eq_ncard :
    Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N) = Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
private theorem flat_index_cardinality : 0 < Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions] using S.ratio_pos_x⟩⟩
private theorem bounded_frobenius_weighted_sandwich : 0 ≤ relative_rank_complement b b' ∧ relative_rank_complement b b' ≤ Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) b' : ℝ) ≤ Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq S.finrank_bounded_alt_eq_ncard)
  rw [relative_rank_complement]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) b')]
private theorem approx_error_transfer {e : ℝ} (total : |Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) * log_cubed_bound (S.stab_sup_pi t) - S.X.relative_measure_of_cell_submodule S.P| ≤ e) :
    |relative_rank_complement b b' * log_cubed_bound (S.stab_sup_pi t) -
      S.X.relative_measure_of_cell_submodule S.P * (relative_rank_complement b b' / Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) := Nat.cast_pos.2 S.flat_index_cardinality
  obtain ⟨low, high⟩ := S.bounded_frobenius_weighted_sandwich b b'
  have factor : relative_rank_complement b b' * log_cubed_bound (S.stab_sup_pi t) - S.X.relative_measure_of_cell_submodule S.P * (relative_rank_complement b b' / Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N)) =
      relative_rank_complement b b' / Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) *
        (Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) * log_cubed_bound (S.stab_sup_pi t) - S.X.relative_measure_of_cell_submodule S.P) := by
    field_simp
  rw [S.finrank_bounded_alt_eq_ncard, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
end full_setup_structure

theorem full_setup_structure.rel_eval_formula (S : full_setup_structure dep) (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) {α : Type}
    (b : α → Submodule (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N)) (x y : boolean_formula α) :
    valued_lattice.rel (x.eval fun a => S.submodule_from_submodule t (b a)) (y.eval fun a => S.submodule_from_submodule t (b a)) =
      relative_rank_complement (x.eval b) (y.eval b) * log_cubed_bound (S.stab_sup_pi t) := by
  rw [eval_commutes_with_lattice_hom (S.preserves_sup_frobenius_weighted_sandwich_2 t) (S.preserves_inf_frobenius_weighted_sandwich_2 t), eval_commutes_with_lattice_hom (S.preserves_sup_frobenius_weighted_sandwich_2 t) (S.preserves_inf_frobenius_weighted_sandwich_2 t), valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_2, ← S.preserves_sup_frobenius_weighted_sandwich_2,
    val_unfold, val_unfold, S.volume_finrank_product, S.volume_finrank_product, relative_rank_complement, sub_mul]

private theorem uniformly_eventually_holds_unitary_approximation_setup.ramsey_and {Q Q' : full_setup_structure dep → ℝ → Prop} (h : uniformly_eventually_holds_unitary_approximation_setup dep Q) (h' : uniformly_eventually_holds_unitary_approximation_setup dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    uniformly_eventually_holds_unitary_approximation_setup dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := h
  obtain ⟨C', c_prime_exists, -, hε', h'⟩ := h'
  exact ⟨max C C', min ε₀ c_prime_exists, le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left ..) (h S (hS.trans (min_le_left ..))),
      mono' S _ _ (le_max_right ..) (h' S (hS.trans (min_le_right ..)))⟩⟩

private theorem full_setup_structure.mul_le_mul_eps_X (S : full_setup_structure dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P ≤ C' * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := by
  gcongr
  exacts [S.x_positive_frobenius_weighted_sandwich.le, S.ok.ε_pos.le]

private theorem good_pair_main (dep : ι → ℕ) (C₀ : ℝ) : uniformly_eventually_holds_unitary_approximation_setup dep fun S C => ∀ t, S.span_relation_weighted_sum_generators t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.computable_with_exp_bound S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧ valued_lattice.join_meet_val_diff (S.sub_with_lift t Z) (S.submodule_from_submodule t b) ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := (sieve_majorant_inductive dep C₀).ramsey_and (sieve_majorant_weighted dep C₀)
    (fun S _ _ le h t ht z T θ hT => (h t ht z T θ hT).trans (S.mul_le_mul_eps_X le))
    (fun S _ _ le h t ht ω γ h₁ h₂ => (h t ht ω γ h₁ h₂).trans (S.mul_le_mul_eps_X le))
  refine ⟨C, ε₀, hC, hε, fun S hS t ht Z b pair => ?_⟩
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.lattice_invariant_sandwiched z T θ, (h S hS).1 t ht z T θ hT⟩
  · exact ⟨S.lattice_invariant_weighted_sandwich ω γ, (h S hS).2 t ht ω γ h₁ h₂⟩

theorem main_approximation_theorem_unitary_approximation_setup (dep : ι → ℕ) : uniformly_eventually_holds_unitary_approximation_setup dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : boolean_formula α),
    (x.holds_free_lattice_evaluation fun a => S.Pair (Z a) (b a)) → (y.holds_free_lattice_evaluation fun a => S.Pair (Z a) (b a)) →
    |valued_lattice.rel (x.eval Z) (y.eval Z) - S.X.relative_measure_of_cell_submodule S.P * (relative_rank_complement (x.eval b) (y.eval b) /
      Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N))| ≤ C * (expression_node_count x + expression_node_count y) * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := gen_from_step_converse dep
  obtain ⟨C, ε₁, hC, hε₁, h⟩ := (((good_pair_main dep C₀).ramsey_and (restricted_lift_measure_approximation dep C₀)
    (fun S _ _ le h t ht Z b pair => ⟨(h t ht Z b pair).1, (h t ht Z b pair).2.trans (S.mul_le_mul_eps_X le)⟩)
    fun S _ _ le h t ht Z h₁ h₂ => (h t ht Z h₁ h₂).trans (S.mul_le_mul_eps_X le)).ramsey_and (card_sum_le_nq_pow_100 dep C₀)
    (fun S _ _ le h => ⟨fun t ht Z b pair => ⟨(h.1 t ht Z b pair).1, (h.1 t ht Z b pair).2.trans (S.mul_le_mul_eps_X le)⟩,
      fun t ht Z h₁ h₂ => (h.2 t ht Z h₁ h₂).trans (S.mul_le_mul_eps_X le)⟩)
    fun S _ _ le h t ht => (h t ht).trans (S.mul_le_mul_eps_X le))
  refine ⟨6 * C, min ε₀ ε₁, by positivity, lt_min hε₀ hε₁, fun S hS α Z b x y hx hy => ?_⟩
  obtain ⟨t, ht⟩ := gen S (hS.trans (min_le_left ..))
  obtain ⟨⟨ratio_map, def_nu_bounds⟩, mass⟩ := h S (hS.trans (min_le_right ..))
  have feasible_set_def := expression_rel_difference_bound (f := S.sub_with_lift t) (b := fun a => S.submodule_from_submodule t (b a)) (fun Z _ => S.meet_distributes_over_map t Z) (def_nu_bounds t ht)
    (hx.mono fun a => ratio_map t ht _ _) (hy.mono fun a => ratio_map t ht _ _)
  have frame_R_finite_rank_and_basis := S.approx_error_transfer t (x.eval b) (y.eval b) (mass t ht)
  have err : 0 ≤ C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P := (abs_nonneg _).trans frame_R_finite_rank_and_basis
  have size : (1 : ℝ) ≤ expression_node_count x + expression_node_count y := by exact_mod_cast (node_count_at_least_one x).trans (Nat.le_add_right ..)
  rw [S.rel_eval_formula] at feasible_set_def
  calc _ ≤ _ := abs_sub_le _ (relative_rank_complement (x.eval b) (y.eval b) * log_cubed_bound (S.stab_sup_pi t)) _
    _ ≤ 5 * (expression_node_count x + expression_node_count y) * (C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P) + (expression_node_count x + expression_node_count y) * (C * S.P.ε * S.X.relative_measure_of_cell_submodule S.P) :=
      add_le_add feasible_set_def (frame_R_finite_rank_and_basis.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
