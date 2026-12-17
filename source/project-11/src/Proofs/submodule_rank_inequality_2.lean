import Proofs.tower_equidistribution_conjectures
import Proofs.dirichlet_volume_bounds

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.finite_strict_complete_distance entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (grid_index_type tree_node_tree_pullback_submodule weighted_finsupp_weight_graded_ideal_witt_constructions)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count gen_set_at_j)

section Images
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem sub_module_map_inf_le (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (B C : M.Sub Unit) :
    B.map_algEndo f ⊓ C ≤ (B ⊓ Sub.comap_algEndo f C).map_algEndo f := by
  rintro y ⟨⟨x, hx, rfl⟩, hy⟩
  exact ⟨x, ⟨hx, hy⟩, rfl⟩

private theorem sub_module_rank_inequality (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (B C : M.Sub Unit) :
    log_cubed_bound B - log_cubed_bound (B ⊓ Sub.comap_algEndo f C) ≤ valued_lattice.rel (B.map_algEndo f) C := by
  have existence_of_differentiable_determinant_function : B ⊓ Sub.comap_algEndo f C ⊓ Sub.comap_algEndo f ⊥ = B ⊓ Sub.comap_algEndo f ⊥ := by
    rw [inf_assoc, inf_eq_right.2 ((Sub.gc_map_comap_algEndo f).monotone_u bot_le)]
  have hB := entropy_comap_add f B
  have hU := entropy_comap_add f (B ⊓ Sub.comap_algEndo f C)
  have h_zero_locus_prop := val_strictMono_x.monotone (sub_module_map_inf_le f B C)
  rw [existence_of_differentiable_determinant_function] at hU
  rw [valued_lattice.rel, val_unfold, val_unfold]
  linarith

end Images

theorem main_implication_chain_instance_power_of_two_bounds : finite_place_valuation_bounds := by
  intro scale _ len tail_span res of_target word kernel h_col_matrix_zero p _ ι _ _ dep n a e σ S z T x K hT hx hK h_radius_bound_2
  set P := corner_pair (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ
  obtain ⟨hΔ, hN, heN, h_scale_result, -⟩ := scale _ n a e σ P S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (tree_node_tree_pullback_submodule dep) := by exact_mod_cast S.sizes.blocks
  have he := S.sizes.distance_p1X_2L
  have valuation_bound_submodule_2 : 0 < P.N := by linarith
  have hσ : 0 < σ := by linarith
  have b_norm_bound : 3 * (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) ≤ 2 * Fintype.card (tree_node_tree_pullback_submodule dep) * P.Δ := by nlinarith
  have h_bound_en : e * P.N ≤ P.N / 4 := by nlinarith
  set Z := S.Z
  set H : Set (tree_node_tree_pullback_submodule dep → ℕ) :=
    {t | ∀ β, P.Δ + 3 ≤ normalized_monomial_degree p t β ∧ normalized_monomial_degree p t β < 2 * P.Δ + 3}
  set f := Z.ϱ (S.E z)
  set C := K.eval Z.phi_lattice_hom_def
  set U := Z.G.sub_2 H ⊓ Sub.comap_algEndo f C
  have hsum : ∀ t ∈ H, ∑ β, normalized_monomial_degree p t β ≤ Fintype.card (tree_node_tree_pullback_submodule dep) * (2 * P.Δ + 3) :=
      fun t ht => by
    have := Finset.sum_le_card_nsmul Finset.univ (normalized_monomial_degree p t) (2 * P.Δ + 3)
      fun β _ => (ht β).2.le
    rwa [Finset.card_univ, nsmul_eq_mul] at this
  obtain ⟨ρ⟩ := res p ι dep Z.toalgebraic_framework ⌈P.N⌉₊
  have ideal_restriction_norm_bound : U ≤ Z.G.sub_2 {t | weighted_degree_sum_power_of_two_bounds p 1 t ≤ 2 * e * P.N} :=
    inf_le_left.trans (Z.G.fixed_points_monotone fun t ht _ => by
      have := hsum t ht
      simp only [Set.mem_ofPred_eq, weighted_degree_sum_power_of_two_bounds, Pi.one_apply, one_mul]
      linarith)
  have h_forall_b_y := h_col_matrix_zero p ι dep n a e σ S ρ z K U hK h_radius_bound_2 ideal_restriction_norm_bound ((Sub.gc_map_comap_algEndo f _ _).2 inf_le_right)
  have h_rho_short := ρ.short H U (fun t ht β => by
      have := Nat.le_ceil P.N
      linarith [(ht β).2]) inf_le_left fun t ht => h_forall_b_y _ (by
      rw [module_map_teichmuller.unitary_approximation_setup.rank_volume_bound.dirichlet_series_expansion]
      have := hsum t ht
      change ∑ β, normalized_monomial_degree p t β < _
      linarith)
  have height_product_bound_height_invariance_and_dependence : compute_bound_expression_power_of_two_bounds dep n a e - 3 / 2 * (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) / σ ≤
      log_cubed_bound (Z.G.sub_2 H) - log_cubed_bound (Z.G.sub_2 H ⊓ Z.kernel ⌈P.N⌉₊) := kernel p ι dep n a e σ S
  have h_zero_locus_prop : (Z.G.sub_2 H).map_algEndo f ≤ Z.L.lift (extract_node_data S.X.tomain_structure_unitary_approximation_setup P (.t z T x)) := by
    refine le_trans ?_ (of_target p ι dep n a e σ S z T x hT).1
    refine le_sup_of_le_left (submodule_rank_support.sub_map_le_of_le f (Z.G.fixed_points_monotone fun t ht _ => ?_))
    have hcard : ((gen_set_at_j dep T).card : ℝ) ≤ Fintype.card (tree_node_tree_pullback_submodule dep) := by
      exact_mod_cast Finset.card_le_univ _
    have hle := Finset.sum_le_card_nsmul (gen_set_at_j dep T)
      (fun β => normalized_monomial_degree p t β - P.Δ + 6) (P.Δ + 9) fun β _ => by linarith [(ht β).2]
    rw [nsmul_eq_mul] at hle
    have h_alpha_coord_eq : e * P.N ≤ x * P.N := mul_le_mul_of_nonneg_right hx valuation_bound_submodule_2.le
    have : ((gen_set_at_j dep T).card : ℝ) * (P.Δ + 9) ≤
        Fintype.card (tree_node_tree_pullback_submodule dep) * (P.Δ + 9) := mul_le_mul_of_nonneg_right hcard (by linarith)
    change ∑ β ∈ gen_set_at_j dep T, (normalized_monomial_degree p t β - P.Δ + 6) ≤ x * P.N
    nlinarith
  obtain ⟨hK0, h_tail_span, -⟩ := tail_span p ι dep n a e σ S
  obtain ⟨⟨h_open_cover, hKM⟩, -, h_intro_18⟩ := word p ι dep n a e σ S K hK
  have h_prob_le_bound : extract_node_data S.X.tomain_structure_unitary_approximation_setup P (.t z T x) ≤ S.X.M P := sup_le inf_le_left h_tail_span
  have hlift := (len p (tree_node_tree_pullback_submodule dep) _ S.Ω Z.N _ _ _ S.X.tomain_structure_unitary_approximation_setup P Z.G _ Z.L _ _ h_prob_le_bound).1
    (hK0.trans le_sup_right) (hK0.trans h_open_cover) hKM
  have hrel : log_cubed_bound (Z.G.sub_2 H) - log_cubed_bound U ≤ valued_lattice.rel ((Z.G.sub_2 H).map_algEndo f) C :=
    sub_module_rank_inequality f (Z.G.sub_2 H) C
  have h_valued_lattice_rel : valued_lattice.rel (Z.L.lift (K.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P))) C ≤
      (expression_node_count K : ℝ) * (5 * (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) / σ) := h_intro_18
  have hmono := valued_lattice.rel_mono_left_modular_lattice_metric_2 h_zero_locus_prop C
  have distance_triangle_ineq := valued_lattice.rel_triangle_inequality_modular_lattice_metric_3 (Z.L.lift (extract_node_data S.X.tomain_structure_unitary_approximation_setup P (.t z T x)))
    (Z.L.lift (K.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P))) C
  have habs : -(1 / (4 * σ)) ≤
      valued_lattice.rel (extract_node_data S.X.tomain_structure_unitary_approximation_setup P (.t z T x)) (K.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P)) -
      valued_lattice.rel (Z.L.lift (extract_node_data S.X.tomain_structure_unitary_approximation_setup P (.t z T x)))
        (Z.L.lift (K.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P))) :=
    (abs_le.1 hlift.1).1
  have h_sum_bound_2 : 3 / 2 * (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) / σ + 1 / (4 * σ) ≤
      5 * Fintype.card (tree_node_tree_pullback_submodule dep) / σ := by
    rw [div_add_div _ _ hσ.ne' (by positivity), div_le_div_iff₀ (by positivity) hσ]
    nlinarith
  have hsplit : ((expression_node_count K : ℝ) + 1) * (5 * (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) / σ) =
      (expression_node_count K : ℝ) * (5 * Fintype.card (tree_node_tree_pullback_submodule dep) / σ) + 5 * Fintype.card (tree_node_tree_pullback_submodule dep) / σ := by ring
  linarith

end bounded_height_framework.power_of_two_bounds_2
