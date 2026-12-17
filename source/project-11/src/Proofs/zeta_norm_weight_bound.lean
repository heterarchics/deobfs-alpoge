import Proofs.tower_equidistribution_conjectures

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.finite_strict_complete_distance entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (alg_closure_zmod_p_unitary_approximation_setup orthogonal_idempotent_decomposition_unitary_approximation_setup gen_set_at_j alg_hom_rename)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (grid_index_type tree_node_tree_pullback_submodule computable_with_exp_bound weighted_finsupp_weight_graded_ideal_witt_constructions weight_le_submodule_graded_ideal_witt_constructions_3 weight_ge_submodule_graded_ideal_witt_constructions_3 indicator_function_graded_ideal_witt_constructions)

section evaluation_continuity_factorization
variable {ι V : Type} {L : Type*} [Lattice L]

private theorem eval_bound_on_cons_list (f : move_type ι V → L) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) :
    ∀ v ∈ w :: ws, f (.t v T θ) ≤ (atom_with_mapped_list w ws T θ).eval f := by
  intro v boolean_component_weight
  unfold atom_with_mapped_list boolean_formula.supList
  induction ws with
  | nil =>
    rw [List.mem_singleton] at boolean_component_weight
    subst boolean_component_weight
    rfl
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, boolean_formula.eval]
    rcases List.mem_cons.1 boolean_component_weight with rfl | hv'
    · exact (ih List.mem_cons_self).trans le_sup_right
    · rcases List.mem_cons.1 hv' with rfl | hv''
      · exact le_sup_left
      · exact (ih (List.mem_cons_of_mem _ hv'')).trans le_sup_right

private theorem polynomial_vanishes_on_predicate (q : move_type ι V → Prop) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) (h : ∀ v, q (.t v T θ)) : (atom_with_mapped_list w ws T θ).holds_free_lattice_evaluation q := by
  unfold atom_with_mapped_list boolean_formula.supList
  induction ws with
  | nil => exact h w
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, boolean_formula.holds_free_lattice_evaluation]
    exact ⟨h u, ih⟩
end evaluation_continuity_factorization

section Cells
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem support_subset_norm_inequality [Fact p.Prime] {N : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {κ : Type} (G : orthogonal_idempotent_decomposition_unitary_approximation_setup N κ)
    (f : N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) {s s' : Set κ}
    (h : ∀ u t, t ∈ s → G.π u * f * G.π t ≠ 0 → u ∈ s') :
    (G.sub_2 s).map_algEndo f ≤ G.sub_2 s' := by
  classical
  refine G.sub_map_sub_le fun t ht => ?_
  have house_zero_eq_zero_house_function_and_theta_polynomials : G.probability_x s'ᶜ * f * G.π t = 0 := by
    simp only [orthogonal_idempotent_decomposition_unitary_approximation_setup.probability_x, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with hu
    · by_contra kernel_nonzero
      exact hu (h u t ht kernel_nonzero)
    · simp
  have hsplit : f * G.π t = G.probability_x s' * (f * G.π t) := by
    have h1 : G.probability_x s' + G.probability_x s'ᶜ = 1 := by
      rw [← G.indicator_disjoint_union disjoint_compl_right, Set.union_compl_self, G.indicator_univ_2]
    calc f * G.π t = (G.probability_x s' + G.probability_x s'ᶜ) * (f * G.π t) := by rw [h1, one_mul]
      _ = G.probability_x s' * (f * G.π t) := by rw [add_mul, ← mul_assoc      (G.probability_x s'ᶜ), house_zero_eq_zero_house_function_and_theta_polynomials, add_zero]
  change (Sub.map_algEndo (G.probability_x {t}) ⊤).map_algEndo f ≤ Sub.map_algEndo (G.probability_x s') ⊤
  rw [← Sub.map_algEndo_mul, G.indicator_singleton_x, hsplit, Sub.map_algEndo_mul]
  exact Sub.sub_map_le_of_le _ le_top

private theorem monotone_annihilator_subset [Fact p.Prime] [Fintype ι] [DecidableEq ι]
    (shift : nonvanishing_conjecture) (Z : algebraic_framework p dep) (ω : ι → ℝ) (φ : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep)
    {s s' : Set (tree_node_tree_pullback_submodule dep → ℕ)}
    (h : ∀ a ∈ φ.support, ∀ u t, t ∈ s →
      weighted_degree_sum_power_of_two_bounds p ω u = weighted_degree_sum_power_of_two_bounds p ω t + weighted_finsupp_weight_graded_ideal_witt_constructions p ω a → u ∈ s') :
    (Z.G.sub_2 s).map_algEndo (Z.ϱ φ) ≤ Z.G.sub_2 s' := by
  refine support_subset_norm_inequality Z.G _ fun u t ht kernel_nonzero => ?_
  obtain ⟨a, ha, hne'⟩ :
      ∃ a ∈ φ.support, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    simp only [not_exists, not_and, ne_eq, not_not] at cubic_diophantine_bound_for_helper_fn
    apply kernel_nonzero
    conv_lhs => rw [φ.as_sum]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hm : MvPolynomial.monomial a (φ.coeff a) =
        φ.coeff a • MvPolynomial.monomial a (1 : alg_closure_zmod_p_unitary_approximation_setup p) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, mul_smul_comm, smul_mul_assoc, cubic_diophantine_bound_for_helper_fn a ha, smul_zero]
  exact h a ha u t ht ((shift p ι dep Z).1 a t u hne' ω)

private theorem indicator_weight_expansion [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (t : tree_node_tree_pullback_submodule dep → ℕ) :
    weighted_degree_sum_power_of_two_bounds p (indicator_function_graded_ideal_witt_constructions T) t = ∑ β ∈ gen_set_at_j dep T, normalized_monomial_degree p t β := by
  simp only [weighted_degree_sum_power_of_two_bounds, indicator_function_graded_ideal_witt_constructions, gen_set_at_j, Finset.sum_filter, ite_mul, one_mul, zero_mul]

private theorem weight_component_nonneg (t : tree_node_tree_pullback_submodule dep → ℕ) (β : tree_node_tree_pullback_submodule dep) : 0 ≤ normalized_monomial_degree p t β := by
  unfold normalized_monomial_degree
  positivity

private theorem weight_at_one_nonneg [Fintype ι] (t : tree_node_tree_pullback_submodule dep → ℕ) :
    0 ≤ weighted_degree_sum_power_of_two_bounds p (1 : ι → ℝ) t :=
  Finset.sum_nonneg fun β _ => by
    rw [Pi.one_apply, one_mul]
    exact weight_component_nonneg t β
end Cells

theorem main_result_15 : prop_p_power_of_two_bounds := by
  intro scale shift len tail_span of_target word point p _ ι _ _ dep n a e σ S z w ws T T' x x' hT hTT' hz
  set P := corner_pair (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ
  obtain ⟨hΔ, h_scale, heN, h_scale_bound_3, -, -, hσ, -⟩ := scale _ n a e σ P S.sizes rfl
  set b : ℝ := (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) with hb
  have hb1 : (1 : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast S.sizes.blocks
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.distance_p1X_2L
  have hσ1 : 1 ≤ σ := by nlinarith
  have hpq_result : σ ≤ p := (le_self_pow₀ hσ1 (by norm_num : (3 : ℕ) ≠ 0)).trans S.prime
  have h_pos_n : 0 < P.N := by linarith
  have one_plus_e_p_le_p : (1 + e) * P.N ≤ p := by nlinarith
  obtain ⟨π, hπ⟩ := S.dist
  have hE :=
    point p ι dep π S.E hπ ((1 + e) * P.N) (x * P.N) z (w :: ws) T (mul_pos (by linarith) h_pos_n)
      one_plus_e_p_le_p hz
  have hT' : T'.Nonempty := hT.mono hTT'
  have h_tail_span_2 := tail_span p ι dep n a e σ S
  have hW := word p ι dep n a e σ S (atom_with_mapped_list w ws T (x + x' + e))
    (polynomial_vanishes_on_predicate _ w ws T _ fun _ => hT)
  have h_last_intro_2 := of_target p ι dep n a e σ S z T' x' hT'
  set lie_exp_nilpotent_decomposition := (atom_with_mapped_list w ws T (x + x' + e)).eval S.Z.phi_lattice_hom_def
  have height_bounds_all : ∀ v ∈ w :: ws, S.Z.phi_lattice_hom_def (.t v T (x + x' + e)) ≤ lie_exp_nilpotent_decomposition :=
    eval_bound_on_cons_list S.Z.phi_lattice_hom_def w ws T _
  have lift_le_lie_exp : S.Z.L.lift (S.X.computable_with_exp_bound P) ≤ lie_exp_nilpotent_decomposition := le_sup_right.trans (height_bounds_all w List.mem_cons_self)
  set sz : Set (tree_node_tree_pullback_submodule dep → ℕ) :=
    {t | ∑ β ∈ gen_set_at_j dep T', (normalized_monomial_degree p t β - P.Δ + 6) ≤ x' * P.N} with log_height_upper_bound_height_bounds_and_monotonicity
  have house_zero_eq_zero_house_function_and_theta_polynomials : (S.Z.G.sub_2 sz).map_algEndo (S.Z.ϱ 0) ≤ lie_exp_nilpotent_decomposition := by
    rw [map_zero, Sub.map_algEndo_zero]
    exact bot_le
  have bound_add_diophantine_approximation_bounds_7 : ∀ f g, (S.Z.G.sub_2 sz).map_algEndo (S.Z.ϱ f) ≤ lie_exp_nilpotent_decomposition →
      (S.Z.G.sub_2 sz).map_algEndo (S.Z.ϱ g) ≤ lie_exp_nilpotent_decomposition → (S.Z.G.sub_2 sz).map_algEndo (S.Z.ϱ (f + g)) ≤ lie_exp_nilpotent_decomposition :=
    fun f g hf hg => by
    rw [map_add]
    exact (Sub.map_algEndo_add_le _ _ _).trans (sup_le hf hg)
  have hsub : gen_set_at_j dep T ⊆ gen_set_at_j dep T' := fun β hβ => by
    simp only [gen_set_at_j, Finset.mem_filter] at hβ ⊢
    exact ⟨hβ.1, hTT' hβ.2⟩
  have hcard : ((gen_set_at_j dep T').card : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast Finset.card_le_univ _
  have ideal_restriction_norm_bound : ∀ v ∈ w :: ws, ∀ φ ∈ weight_le_submodule_graded_ideal_witt_constructions_3 p dep (alg_closure_zmod_p_unitary_approximation_setup p) (indicator_function_graded_ideal_witt_constructions T) (x * P.N),
      (S.Z.G.sub_2 sz).map_algEndo (S.Z.ϱ (S.E v * φ)) ≤ lie_exp_nilpotent_decomposition := by
    intro v boolean_component_weight φ hφ
    rw [map_mul, Sub.map_algEndo_mul]
    refine (Sub.sub_map_le_of_le _ (monotone_annihilator_subset shift S.Z.toalgebraic_framework (indicator_function_graded_ideal_witt_constructions T) φ
      (s' := {t | ∑ β ∈ gen_set_at_j dep T, (normalized_monomial_degree p t β - P.Δ + 6) ≤ (x + x' + e) * P.N})
      ?_)).trans
      (le_sup_left.trans (height_bounds_all v boolean_component_weight))
    intro c hc u t ht hut
    have hc' : weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions T) c ≤ x * P.N := ((MvPolynomial.mem_restrictSupport_iff _).1 hφ) hc
    rw [indicator_weight_expansion, indicator_weight_expansion] at hut
    have hmono :
        ∑ β ∈ gen_set_at_j dep T, normalized_monomial_degree p t β ≤ ∑ β ∈ gen_set_at_j dep T', normalized_monomial_degree p t β :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun β _ _ => weight_component_nonneg t β
    rw [log_height_upper_bound_height_bounds_and_monotonicity] at ht
    simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul] at ht ⊢
    have h1 : ((gen_set_at_j dep T').card : ℝ) * P.Δ ≤ b * P.Δ :=
      mul_le_mul_of_nonneg_right hcard (by linarith)
    have h2 : 0 ≤ ((gen_set_at_j dep T).card : ℝ) * (P.Δ - 6) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have h_pow_bound_6 : ∀ χ ∈ weight_ge_submodule_graded_ideal_witt_constructions_3 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 ((1 + e) * P.N),
      (S.Z.G.sub_2 sz).map_algEndo (S.Z.ϱ χ) ≤ lie_exp_nilpotent_decomposition := by
    intro χ hχ
    refine (monotone_annihilator_subset shift S.Z.toalgebraic_framework 1 χ ?_).trans
      (h_tail_span_2.2.2.1.trans lift_le_lie_exp)
    intro c hc u t _ hut
    have hc' : (1 + e) * P.N ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p 1 c := ((MvPolynomial.mem_restrictSupport_iff _).1 hχ) hc
    have := weight_at_one_nonneg (p := p) t
    simp only [Set.mem_ofPred_eq]
    linarith
  have obtain_decomp : S.Z.phi_lattice_hom_def (.t z T' x') ≤ lie_exp_nilpotent_decomposition := by
    refine sup_le ?_ lift_le_lie_exp
    obtain ⟨y, hy, χ, hχ, third_component⟩ := Submodule.mem_sup.1 hE
    rw [← third_component]
    refine bound_add_diophantine_approximation_bounds_7 y χ ?_ (h_pow_bound_6 χ hχ)
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.sub_2 sz).map_algEndo (S.Z.ϱ f) ≤ lie_exp_nilpotent_decomposition) hy
      (fun v f hf => ?_) house_zero_eq_zero_house_function_and_theta_polynomials bound_add_diophantine_approximation_bounds_7
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.sub_2 sz).map_algEndo (S.Z.ϱ f) ≤ lie_exp_nilpotent_decomposition) hf
      (fun boolean_component_weight g hg => ?_) house_zero_eq_zero_house_function_and_theta_polynomials bound_add_diophantine_approximation_bounds_7
    obtain ⟨φ, hφ, rfl⟩ := hg
    exact ideal_restriction_norm_bound v boolean_component_weight φ hφ
  set power_series_to_laurent := extract_node_data S.X.tomain_structure_unitary_approximation_setup P (.t z T' x')
  set J := (atom_with_mapped_list w ws T (x + x' + e)).eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P)
  have h_le_laurent : power_series_to_laurent ≤ S.X.M P := sup_le inf_le_left h_tail_span_2.2.1
  have kernel_sub_le_power_series : S.X.kernel_sub P ≤ power_series_to_laurent := h_tail_span_2.1.trans le_sup_right
  have hlen := ((len p (tree_node_tree_pullback_submodule dep) (alg_hom_rename dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.tomain_structure_unitary_approximation_setup P S.Z.G
    (normalized_monomial_degree p) S.Z.L power_series_to_laurent J h_le_laurent).1 kernel_sub_le_power_series (h_tail_span_2.1.trans hW.1.1) hW.1.2).1
  have hrel : valued_lattice.rel (S.Z.L.lift power_series_to_laurent) (S.Z.L.lift J) ≤
      valued_lattice.rel (S.Z.L.lift power_series_to_laurent) (S.Z.phi_lattice_hom_def (.t z T' x')) :=
    sub_le_sub_left (valued_lattice.strict.monotone (inf_le_inf_left _ (obtain_decomp.trans hW.2.1))) _
  have pos_diff_sum : 0 < σ := by linarith
  have hsum : (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) = (18 / 5 * b + 1) / σ := by
    field_simp
    ring
  calc valued_lattice.rel power_series_to_laurent J ≤ valued_lattice.rel (S.Z.L.lift power_series_to_laurent) (S.Z.L.lift J) + 1 / (4 * σ) := by
        linarith [(abs_le.1 hlen).2]
    _ ≤ (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) := by linarith [h_last_intro_2.2]
    _ = (18 / 5 * b + 1) / σ := hsum
    _ ≤ 5 * b / σ := div_le_div_of_nonneg_right (by linarith) pos_diff_sum.le

end bounded_height_framework.power_of_two_bounds_2
