module

public import Proofs.displacement_bound_eventually

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.iterated_step
open normed_smul_metric_space

section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : product_finite_type → ZMod q} {Z : product_finite_type → Θ}

theorem linear_combination_preserves_independence_equidistribution_approximation (hX : uniform_random_variable X) (hi : Indep X Z) (f : Θ → ℤ) :
    uniform_random_variable (shift_label X fun ω => f (Z ω)) ∧ Indep (shift_label X fun ω => f (Z ω)) Z :=
  hi.rel_update hX fun t => Equiv.addRight (f t : ZMod q)

omit [NeZero q] in
theorem shifted_sequence_satisfies_property (f : Θ → ℤ) : measurable_wrt (shift_label X fun ω => f (Z ω)) (shifted_pair X Z) := fun ω ω' e => by
  simp only [shift_label, show X ω = X ω' from congrArg Prod.fst e, show Z ω = Z ω' from congrArg Prod.snd e]
theorem indep_left {A : product_finite_type → Γ} : measurable_wrt A (shifted_pair A Z) := fun _ _ e => congrArg Prod.fst e
theorem indep_right {A : product_finite_type → Γ} : measurable_wrt Z (shifted_pair A Z) := fun _ _ e => congrArg Prod.snd e
theorem indep_self : measurable_wrt Z Z := fun _ _ e => e
end Vars

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : flat_sequence W n lam η} {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (product_finite_type → ZMod q) → W.M.F} {Θ : Type}
  {X : product_finite_type → ZMod q} {Z : product_finite_type → Θ}

theorem group_action_distance_bound_equidistribution_approximation_3 (h : approx_condition_A T j δ yo) (hX : uniform_random_variable X) (hi : Indep X Z) {X' : product_finite_type → ZMod q}
    (hX' : uniform_random_variable X') (hi' : Indep X' (shifted_pair X Z)) {g : equiv_relabeling_as_monodromy_matrix} (variable_inl : loc_action g X = fun ω => X ω + X' ω)
    (h_x_prime_fixed : loc_action g X' = X') (seq_toM : loc_action g Z = Z) (f : Θ → ℤ) {y : W.M.F} (hy : stabilizer_of_coloring Z y) :
    dist (g • (epsilon_bound_v2 η lam • kernel_quotient_path_construction W X' ⊞₂ (yo (shift_label X fun ω => f (Z ω)) ⊞₂ y)))
      (epsilon_bound_v2 η lam • kernel_quotient_path_construction W X' ⊞₂ (yo (shift_label X fun ω => f (Z ω)) ⊞₂ y)) ≤ δ := by
  have sub_zero_one := (linear_combination_preserves_independence_equidistribution_approximation hX hi f).1
  have lift_to_zmod_p_pow := shifted_sequence_satisfies_property (X := X) (Z := Z) f
  have next_n_formula : loc_action g (shift_label X fun ω => f (Z ω)) = fun ω => shift_label X (fun ω => f (Z ω)) ω + X' ω :=
    funext fun ω => by simp only [loc_action, Function.comp_apply, shift_label, show X (g.1.symm ω) = _ from
      congrFun variable_inl ω, show Z (g.1.symm ω) = _ from congrFun seq_toM ω, add_right_comm]
  have fb : stabilizer_of_coloring (shifted_pair X Z) (yo (shift_label X fun ω => f (Z ω))) := fun g' hg => by
    rw [h.eqv g' _ sub_zero_one, rename_invariant_implies_equal lift_to_zmod_p_pow hg]
  have successor_x : stabilizer_of_coloring (shifted_pair X Z) y := fun g' hg => hy g' (rename_invariant_implies_equal indep_right hg)
  rw [(dist_add_indep_eq hi' ((loc_implies_of_construction hX'.1).smul _) (scalar_mul_preserves_vanishing (W_Z_satisfies_predicate hX'.1) _) fb successor_x).2, smul_add_distributive,
    smul_add_distributive, smul_comm, W_equivariance g hX'.1, h_x_prime_fixed, h.eqv g _ sub_zero_one, next_n_formula, hy g seq_toM]
  refine (op_lipschitz _ _ _ _).trans ?_
  rw [dist_self, add_zero, op_commutativity (epsilon_bound_v2 η lam • kernel_quotient_path_construction W X'), op_commutativity (epsilon_bound_v2 η lam • kernel_quotient_path_construction W X')]
  exact h.up _ _ (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨sub_zero_one, hX', (hi'.mono indep_self lift_to_zmod_p_pow).symm⟩)

theorem main_equidistribution_estimate_equidistribution_approximation (h : approx_condition_A T j δ yo) (hX : uniform_random_variable X) (hi : Indep X Z) {ι : Type} [Fintype ι]
    (f : ι → Θ → ℤ) {y : W.M.F} (hy : stabilizer_of_coloring Z y) {L : term_znkbkc W.M W.mass}
    {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F} (hu : stabilizer_of_coloring (shifted_pair X Z) u)
    (hs : tensor_rank_existence L ν ϑ R τ D (shifted_pair X Z) (fun i => yo (shift_label X fun ω => f i (Z ω)) ⊞₂ y) u)
    {a : ℝ≥0} (ha : (epsilon_bound_v2 η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : product_finite_type → ZMod q, uniform_random_variable X' → epsilon_bound_v2 η lam * dist (kernel_quotient_path_construction W X') ((kernel_quotient_path_construction W X').is_rat_trunc a) ≤ τ) :
    approx_pair_shift_probabilistic_independence_bounds_2 (δ + 2 * τ + D) (transport_y_along_coloring X (preserves_truncation X u)) fun X => epsilon_bound_v2 η lam • kernel_quotient_path_construction W X := by
  obtain ⟨X', h_shift_independence_2, h_indep_30⟩ := exists_independent_rename (ZMod q) (hX.1.shifted_pair hi.2.1)
  have i₂ : Indep X (shifted_pair X' Z) := (h_indep_30.associativity_x hi).2
  obtain ⟨uS, algebra_map_to_quotient⟩ := i₂.rel_update hX fun w => Equiv.addRight w.1
  obtain ⟨g, variable_inl, seq_E2_toM⟩ := equimeasurable_with_independence_relabeling hX uS i₂ algebra_map_to_quotient
  have variable_inl : loc_action g X = fun ω => X ω + X' ω := variable_inl
  have h_x_prime_fixed : loc_action g X' = X' := funext fun ω => congrArg Prod.fst (congrFun seq_E2_toM ω)
  have seq_toM : loc_action g Z = Z := funext fun ω => congrArg Prod.snd (congrFun seq_E2_toM ω)
  have le_add_dup : is_nonpositive_on_special_set (epsilon_bound_v2 η lam • kernel_quotient_path_construction W X') := (loc_implies_of_construction h_shift_independence_2.1).smul _
  have fa : stabilizer_of_coloring X' (epsilon_bound_v2 η lam • kernel_quotient_path_construction W X') := scalar_mul_preserves_vanishing (W_Z_satisfies_predicate h_shift_independence_2.1) _
  have Z_satisfies_relation : dist (epsilon_bound_v2 η lam • (kernel_quotient_path_construction W X').is_rat_trunc a) (epsilon_bound_v2 η lam • kernel_quotient_path_construction W X') ≤ τ := by
    rw [normed_smul_metric_space.dist_smul_nnreal, dist_comm]; exact clip X' h_shift_independence_2
  have rc : step_function_threshold_probabilistic_independence_bounds (epsilon_bound_v2 η lam • (kernel_quotient_path_construction W X').is_rat_trunc a) R := ((trunc_satisfies_truncation_predicate a _).smul _).mono ha
  generalize epsilon_bound_v2 η lam • (kernel_quotient_path_construction W X').is_rat_trunc a = c at Z_satisfies_relation rc
  have mv : ∀ z, dist (g • (epsilon_bound_v2 η lam • kernel_quotient_path_construction W X' ⊞₂ z)) (epsilon_bound_v2 η lam • kernel_quotient_path_construction W X' ⊞₂ z) ≤ δ →
      dist (g • (c ⊞₂ z)) (c ⊞₂ z) ≤ δ + 2 * τ := fun z hz => by
    linarith [isometric_smul_dist_triangle g (c ⊞₂ z) (epsilon_bound_v2 η lam • kernel_quotient_path_construction W X' ⊞₂ z),
      show dist (c ⊞₂ z) (_ ⊞₂ z) ≤ _ by simpa using op_lipschitz c z (epsilon_bound_v2 η lam • kernel_quotient_path_construction W X') z]
  have move := hs X' (fun _ => _) (fun _ => c) _ (L.lift_to_step_function c) g
    (δ + 2 * τ) h_shift_independence_2 h_indep_30 (fun _ => ⟨le_add_dup, fa, rc, Z_satisfies_relation⟩) le_add_dup fa
    ((L.shift_preserves_boundedness_integrated_degree_energy 0).1 (by rwa [L.ev_left_inverse_of])) (by simp [L.norm_of_shifted_is_zero]) (by simp [L.norm_of_shifted_is_zero])
    (fun _ => by rw [L.ev_left_inverse_of]; linarith) (by rw [L.ev_left_inverse_of]; linarith)
    fun i => mv _ (group_action_distance_bound_equidistribution_approximation_3 h hX hi h_shift_independence_2 h_indep_30 variable_inl h_x_prime_fixed seq_toM (f i) hy)
  have reindexed_shifted_pair : loc_action g (shifted_pair X' X) = shifted_pair X' fun ω => X ω + X' ω := by
    show shifted_pair (loc_action g X') (loc_action g X) = _; rw [h_x_prime_fixed, variable_inl]
  have f₁ : measurable_wrt (shifted_pair X' X) (shifted_pair X' fun ω => X ω + X' ω) := fun _ _ e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e; beta_reduce at h₂; rw [h₁] at h₂
    exact Prod.ext h₁ (add_right_cancel h₂)
  have pm := permutation_distance_nonincrease (g := g) (Z := shifted_pair X' X) (by rw [reindexed_shifted_pair]; exact f₁)
    (by rw [reindexed_shifted_pair]; exact fun _ _ e => by simp_all) (epsilon_bound_v2 η lam • kernel_quotient_path_construction W X' ⊞₂ u)
  rw [projection_commutes_with_addition h_indep_30 indep_left le_add_dup fa hu, smul_add_distributive, smul_comm, W_equivariance g h_shift_independence_2.1, h_x_prime_fixed] at pm
  obtain ⟨eq, cyclic_shift_option⟩ := section_action_is_equiv_and_identity hX (holds_for_shifted X u)
  refine equiv_dist_bound_under_addition eq (fun g' E hE => by rw [smul_comm, W_equivariance g' hE.1])
    (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, h_shift_independence_2, i₂.mono indep_self indep_left⟩) ?_
  rw [← variable_inl, section_action_gives_group_action (holds_for_shifted X u), cyclic_shift_option, op_commutativity _ (epsilon_bound_v2 η lam • kernel_quotient_path_construction W X'), op_commutativity (preserves_truncation X u)]
  exact pm.trans move

end entropy_decomposition_determinant.probabilistic_independence_bounds.iterated_step
