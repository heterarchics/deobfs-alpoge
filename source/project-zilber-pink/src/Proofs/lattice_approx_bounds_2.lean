module

public import Proofs.lattice_distance_bounds
public import Proofs.lattice_height_weighted_bounds
public import Proofs.unitary_approximation_cardinality
public import Proofs.zmod_lattice_rank
import Proofs.valuation_counting_bounds_3

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def full_setup_structure.Pair (S : full_setup_structure dep) (Z : S.Ω.Sub Unit)
    (b : Submodule (peirce_condition S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (peirce_condition S.p) S.P.N)) : Prop :=
  (∃ z T θ, (gen_set_at_j dep T).Nonempty ∧ Z = S.omega_sub_with_z z T θ ∧ b = S.submodule_from_z_T_theta z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, 1 / 2 ≤ ω β.1.1) ∧
    Z = S.omega_sub_with_weights ω γ ∧ b = S.submodule_from_weights_gamma ω γ
private theorem lattice_hom_commutes_with_eval_unitary_approximation_setup {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'}
    (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b) (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L)
    (x : boolean_formula α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x <;> simp [boolean_formula.eval, *]

namespace full_setup_structure
variable (S : full_setup_structure dep) (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ)
  (b b' : Submodule (peirce_condition S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (peirce_condition S.p) S.P.N))
private theorem preserves_sup_frobenius_weighted_sandwich_3 : S.minimal_sub_object t (b ⊔ b') = S.minimal_sub_object t b ⊔ S.minimal_sub_object t b' := by
  simp only [minimal_sub_object, Submodule.map_sup, smul_submodule_preserves_sup]
private theorem preserves_inf_frobenius_weighted_sandwich_3 : S.minimal_sub_object t (b ⊓ b') = S.minimal_sub_object t b ⊓ S.minimal_sub_object t b' := by
  simp only [minimal_sub_object, Submodule.map_inf _ S.h.bas.equivFun.injective, smul_submodule_preserves_inf]
private theorem card_D_pos : 0 < Fintype.card (separating_model_data S.p dep S.P.N) := by
  have := S.ok.tower_one_lower_bound
  rw [S.ok.equiv_preserves_discriminant] at this
  refine Fintype.card_pos_iff.2 ⟨⟨0, ?_⟩⟩
  simp only [graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions, map_zero]
  nlinarith [mul_pos S.ok.ε_pos S.ok.ε_pos]
private theorem count_nonneg_and_bounded : 0 ≤ relative_rank_complement b b' ∧ relative_rank_complement b b' ≤ Fintype.card (separating_model_data S.p dep S.P.N) := by
  haveI := Module.Finite.of_basis S.h.bas
  have h₁ : (Module.finrank (peirce_condition S.p) b' : ℝ) ≤ Module.finrank (peirce_condition S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have h₂ : (Module.finrank (peirce_condition S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (separating_model_data S.p dep S.P.N) := by
    rw [← Module.finrank_eq_card_basis S.h.bas]; exact Nat.cast_le.2 (Submodule.finrank_le _)
  exact ⟨sub_nonneg.2 h₁, by
    unfold relative_rank_complement; linarith [(Module.finrank (peirce_condition S.p) b').cast_nonneg (α := ℝ)]⟩
private theorem approximation_error_transfer_frobenius_weighted_sandwich {e : ℝ}
    (total : |Fintype.card (separating_model_data S.p dep S.P.N) * theta_log_map (S.div_nat_map t) - S.X.p_adic_prime_nonzero S.P| ≤ e) :
    |relative_rank_complement b b' * theta_log_map (S.div_nat_map t) -
      S.X.p_adic_prime_nonzero S.P * (relative_rank_complement b b' /
        Module.finrank (peirce_condition S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (peirce_condition S.p) S.P.N))| ≤ e := by
  obtain ⟨h₀, h₁⟩ := count_nonneg_and_bounded S b b'
  have hn : (0 : ℝ) < Fintype.card (separating_model_data S.p dep S.P.N) := by exact_mod_cast card_D_pos S
  rw [Module.finrank_eq_card_basis S.h.bas]
  have : relative_rank_complement b b' * theta_log_map (S.div_nat_map t) - S.X.p_adic_prime_nonzero S.P * (relative_rank_complement b b' / Fintype.card (separating_model_data S.p dep S.P.N)) =
      relative_rank_complement b b' / Fintype.card (separating_model_data S.p dep S.P.N) *
        (Fintype.card (separating_model_data S.p dep S.P.N) * theta_log_map (S.div_nat_map t) - S.X.p_adic_prime_nonzero S.P) := by
    field_simp
  rw [this, abs_mul, abs_of_nonneg (div_nonneg h₀ hn.le)]
  exact (mul_le_mul (div_le_one_of_le₀ h₁ hn.le) total (abs_nonneg _) zero_le_one).trans
    (one_mul e).le
end full_setup_structure

theorem full_setup_structure.rel_eval_product_formula (S : full_setup_structure dep) (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) {α : Type}
    (b : α → Submodule (peirce_condition S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (peirce_condition S.p) S.P.N)) (x y : boolean_formula α) :
    valued_lattice.rel (x.eval fun a => S.minimal_sub_object t (b a)) (y.eval fun a => S.minimal_sub_object t (b a)) =
      relative_rank_complement (x.eval b) (y.eval b) * theta_log_map (S.div_nat_map t) := by
  rw [lattice_hom_commutes_with_eval_unitary_approximation_setup (full_setup_structure.preserves_sup_frobenius_weighted_sandwich_3 S t) (full_setup_structure.preserves_inf_frobenius_weighted_sandwich_3 S t), lattice_hom_commutes_with_eval_unitary_approximation_setup (full_setup_structure.preserves_sup_frobenius_weighted_sandwich_3 S t) (full_setup_structure.preserves_inf_frobenius_weighted_sandwich_3 S t),
    valued_lattice.rel_eq_val_join_sub_val_modular_lattice_metric_3, ← full_setup_structure.preserves_sup_frobenius_weighted_sandwich_3]
  show theta_log_map _ - theta_log_map _ = _
  rw [valuation_counting_bounds.valuation_submodule_finrank_multiplicative S t, valuation_counting_bounds.valuation_submodule_finrank_multiplicative S t, relative_rank_complement, sub_mul]

private theorem uniformly_eventually_holds_unitary_approximation_setup.tower_le_prod {Q Q' : full_setup_structure dep → ℝ → Prop} (h : uniformly_eventually_holds_unitary_approximation_setup dep Q) (h' : uniformly_eventually_holds_unitary_approximation_setup dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    uniformly_eventually_holds_unitary_approximation_setup dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε, hC, hε, q⟩ := h
  obtain ⟨C', ε', -, hε', q'⟩ := h'
  exact ⟨max C C', min ε ε', le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left _ _) (q S (hS.trans (min_le_left _ _))),
      mono' S _ _ (le_max_right _ _) (q' S (hS.trans (min_le_right _ _)))⟩⟩

private theorem full_setup_structure.mul_le_mul_eps_X (S : full_setup_structure dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.p_adic_prime_nonzero S.P ≤ C' * S.P.ε * S.X.p_adic_prime_nonzero S.P := by
  gcongr
  exacts [S.x_of_p_strictly_positive.le, S.ok.ε_pos.le]

private theorem submodule_bound_with_epsilon (dep : ι → ℕ) (C₀ : ℝ) :
    uniformly_eventually_holds_unitary_approximation_setup dep fun S C => ∀ t, S.field_data t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      valued_lattice.D1_lt_d (S.sub_with_lift t Z) (S.minimal_sub_object t b) ≤ C * S.P.ε * S.X.p_adic_prime_nonzero S.P := by
  obtain ⟨C, ε, hC, hε, q⟩ := (bound_on_pair_distance_via_condition dep C₀).tower_le_prod (bound_on_pair_distance_with_weights dep C₀)
    (fun S _ _ h q t g z T θ n => (q t g z T θ n).trans (S.mul_le_mul_eps_X h))
    (fun S _ _ h q t g ω γ h₁ h₂ => (q t g ω γ h₁ h₂).trans (S.mul_le_mul_eps_X h))
  refine ⟨C, ε, hC, hε, fun S hS t g Z b hP => ?_⟩
  rcases hP with ⟨z, T, θ, n, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  exacts [⟨⟨le_sup_right, sup_le inf_le_left S.leq_M⟩, (q S hS).1 t g z T θ n⟩,
    ⟨⟨le_sup_right, sup_le inf_le_left S.leq_M⟩, (q S hS).2 t g ω γ h₁ h₂⟩]

theorem main_approximation_bound_unitary_approximation_setup (dep : ι → ℕ) :
    uniformly_eventually_holds_unitary_approximation_setup dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : boolean_formula α),
    (x.holds_free_lattice_evaluation fun a => S.Pair (Z a) (b a)) → (y.holds_free_lattice_evaluation fun a => S.Pair (Z a) (b a)) →
    |valued_lattice.rel (x.eval Z) (y.eval Z) - S.X.p_adic_prime_nonzero S.P * (relative_rank_complement (x.eval b) (y.eval b) /
      Module.finrank (peirce_condition S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (peirce_condition S.p) S.P.N))| ≤
        C * (expression_node_count x + expression_node_count y) * S.P.ε * S.X.p_adic_prime_nonzero S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := bounded_factorization dep
  obtain ⟨C₁, ε₁, hC₁, hε₁, Z_satisfies_relation⟩ := submodule_bound_with_epsilon dep C₀
  obtain ⟨C₂, ε₂, -, hε₂, sub_with_lift⟩ := transform_measure_approximation dep C₀
  obtain ⟨C₃, ε₃, -, h_eps_div_three_pos, tot⟩ := graph_inl_surjective dep C₀
  refine ⟨6 * max C₁ (max C₂ C₃), min ε₀ (min ε₁ (min ε₂ ε₃)), by positivity,
    lt_min hε₀ (lt_min hε₁ (lt_min hε₂ h_eps_div_three_pos)), fun S hS α Z b x y hx hy => ?_⟩
  simp only [le_min_iff] at hS
  obtain ⟨s₀, s₁, s₂, s₃⟩ := hS
  obtain ⟨t, ht⟩ := gen S s₀
  have k₁ := S.mul_le_mul_eps_X (le_max_left C₁ (max C₂ C₃))
  have k₂ := S.mul_le_mul_eps_X ((le_max_left C₂ C₃).trans (le_max_right C₁ _))
  have k₃ := S.mul_le_mul_eps_X ((le_max_right C₂ C₃).trans (le_max_right C₁ _))
  have pair : ∀ a, S.Pair (Z a) (b a) → _ := fun a h =>
    (Z_satisfies_relation S s₁ t ht (Z a) (b a) h).imp_right fun d => d.trans k₁
  have rel := eval_rel_difference_bound (O := S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P) (M := S.X.M S.P) (c := theta_log_map (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P))
    (fun A _ h => S.transform_preserves_meet t A h) (fun A h₁ h₂ => (sub_with_lift S s₂ t ht A h₁ h₂).trans k₂)
    (hx.mono pair) (hy.mono pair)
  rw [full_setup_structure.rel_eval_product_formula] at rel
  have tt := (tot S s₃ t ht).trans k₃
  have gamma_existence_2 := full_setup_structure.approximation_error_transfer_frobenius_weighted_sandwich S t (x.eval b) (y.eval b) tt
  have hw : (1 : ℝ) ≤ expression_node_count x + expression_node_count y := by exact_mod_cast (size_is_at_least_one_unitary_approximation_setup x).trans (Nat.le_add_right _ _)
  have := abs_sub_le (valued_lattice.rel (x.eval Z) (y.eval Z)) (relative_rank_complement (x.eval b) (y.eval b) * theta_log_map (S.div_nat_map t))
    (S.X.p_adic_prime_nonzero S.P * (relative_rank_complement (x.eval b) (y.eval b) /
      Module.finrank (peirce_condition S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (peirce_condition S.p) S.P.N)))
  nlinarith [mul_nonneg (sub_nonneg.2 hw) ((abs_nonneg _).trans tt)]

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
