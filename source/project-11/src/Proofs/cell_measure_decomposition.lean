import Proofs.tower_equidistribution_conjectures
import Proofs.idempotent_support_lattice
import Proofs.g_invariant_measurable

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.finite_strict_complete_distance entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (alg_closure_zmod_p_unitary_approximation_setup growth_parameters main_structure_unitary_approximation_setup sieve_parameter_conditions linear_2 finset_sum_zf product_gaussian_measure psi_beta alg_hom_rename gen_set_at_j)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.valuation_counting_bounds (is_g_invariant_measurable measurable_set_ratio_ge_valuation_counting_bounds_2 bilinear_general_zero
  bilinear_zero_single bilinear_single_single measure_cell_eq_real_measure sum_indicator_weight_eq_finset_sum)

section Sets
variable {B : Type}

private theorem bad_set_decomposition (P : sieve_parameter_conditions) : P.lower_bound_set \ P.band_bounded_set = P.lower_bound_set ∩
    ((⋃ β : B, {ω : growth_parameters B | P.A + P.Δ ≤ psi_beta ω β}) ∪ ⋃ β : B, {ω : growth_parameters B | P.R ≤ (ω β).2}) := by
  ext ω
  simp only [sieve_parameter_conditions.lower_bound_set, sieve_parameter_conditions.band_bounded_set, sieve_parameter_conditions.band_set, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hM, hg⟩
    refine ⟨hM, ?_⟩
    by_contra h
    push Not at h
    exact hg ⟨fun β => ⟨(hM β).1, h.1 β⟩, fun β => ⟨(hM β).2, h.2 β⟩⟩
  · rintro ⟨hM, h⟩
    refine ⟨hM, fun ⟨boolean_component_weight, hx⟩ => ?_⟩
    rcases h with ⟨β, hβ⟩ | ⟨β, hβ⟩
    · exact (not_le.2 (boolean_component_weight β).2) hβ
    · exact (not_le.2 (hx β).2) hβ

private theorem bad_set_subset (P : sieve_parameter_conditions) : (P.band_bounded_set : Set (growth_parameters B)) ⊆ P.lower_bound_set :=
  fun _ hω β => ⟨(hω.1 β).1, (hω.2 β).1⟩
end Sets

section section_start_2
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {κ : ℝ}

private theorem exists_order_iso_preserving_structure_power_of_two_bounds (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) (z : B → ℤ) :
    ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, log_cubed_bound (g S) = log_cubed_bound S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.kernel_sub P) = X.kernel_sub P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → is_g_invariant_measurable X.C g {ω | c ≤ linear_2 s t ω} := fun s t c h =>
    ⟨measurable_set_ratio_ge_valuation_counting_bounds_2 s t c, by rw [← X.transition_matrix_zero_u, hg, X.fix z s t c h]⟩
  have v : ∀ β c, is_g_invariant_measurable X.C g {ω | c ≤ psi_beta ω β} := fun β c => by
    simpa only [bilinear_single_single] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β c, is_g_invariant_measurable X.C g {ω : growth_parameters B | c ≤ (ω β).2} := fun β c => by
    simpa only [bilinear_zero_single] using level 0 (Pi.single β 1) c zero_le
  have M : is_g_invariant_measurable X.C g P.lower_bound_set := by
    have : P.lower_bound_set = ⋂ β : B, ({ω : growth_parameters B | P.A ≤ psi_beta ω β} ∩ {ω | 0 ≤ (ω β).2}) := by
      ext ω
      simp [sieve_parameter_conditions.lower_bound_set]
    rw [this]
    exact .convex_iInter_x fun β => (v β P.A).stab_inter (x β 0)
  have K : is_g_invariant_measurable X.C g (P.lower_bound_set \ P.band_bounded_set) := by
    rw [bad_set_decomposition]
    exact M.stab_inter ((is_g_invariant_measurable.is_g_invariant_measurable_iUnion fun β => v β _).stab_union (is_g_invariant_measurable.is_g_invariant_measurable_iUnion fun β => x β _))
  exact ⟨g, len, hg, M.2, K.2⟩

private theorem cell_measure_difference (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) {E : Set (growth_parameters B)}
    (hE : MeasurableSet E) :
    log_cubed_bound (X.C.cell E ⊓ X.M P) - log_cubed_bound (X.C.cell E ⊓ X.kernel_sub P) = (product_gaussian_measure j κ).real (E ∩ P.band_bounded_set) := by
  have hM := P.measurableSet_P_band_measure_sets_2 (B := B)
  have hK := hM.diff (P.measurableSet_P_band_measure_sets_5 (B := B))
  rw [main_structure_unitary_approximation_setup.M, main_structure_unitary_approximation_setup.kernel_sub, ← X.C.cell_inter_inf _ _ hE hM, ← X.C.cell_inter_inf _ _ hE hK,
    measure_cell_eq_real_measure X (hE.inter hM), measure_cell_eq_real_measure X (hE.inter hK), Set.inter_sdiff_distrib_left,
    measureReal_sdiff (Set.inter_subset_inter_right _ (bad_set_subset P))
      (hE.inter P.measurableSet_P_band_measure_sets_5)]
  ring

private theorem y_cell_measure_difference (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    log_cubed_bound (X.Y z s t c ⊓ X.M P) - log_cubed_bound (X.Y z s t c ⊓ X.kernel_sub P) =
      (product_gaussian_measure j κ).real ({ω | c ≤ linear_2 s t ω} ∩ P.band_bounded_set) := by
  obtain ⟨g, len, hg, hM, hK⟩ := exists_order_iso_preserving_structure_power_of_two_bounds X P z
  rw [← hg, ← hM, ← hK, ← g.map_inf, ← g.map_inf, len, len, X.transition_matrix_zero_u]
  exact cell_measure_difference X P (measurable_set_ratio_ge_valuation_counting_bounds_2 s t c)
end section_start_2

private theorem unit_implies_injective {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)}
    {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (h : IsUnit f) : Function.Injective f.1 := by
  obtain ⟨u, rfl⟩ := h
  refine Function.LeftInverse.injective (g := (↑u⁻¹ : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra).1) fun x => ?_
  calc (↑u⁻¹ : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra).1 ((u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra).1 x)
      = ((↑u⁻¹ * ↑u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra)).1 x := rfl
    _ = x := by rw [u.inv_mul]; rfl

theorem main_result_33 : parameter_inequality_conjecture_prop := by
  intro _ shift len approximating_set tail_span p _ ι _ _ dep n a e σ S z T θ hT
  set b := Fintype.card (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep)
  set P := corner_pair b n a e σ
  obtain ⟨h_k_prop, h_tail_span, -⟩ := tail_span p ι dep n a e σ S
  have hKM : S.X.kernel_sub P ≤ S.X.M P := h_k_prop.trans h_tail_span
  have hσ : 0 < σ := by
    obtain ⟨hb1, hn1, ⟨he, -⟩, ⟨ha, -⟩, hl⟩ := S.sizes
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    exact lt_of_lt_of_le (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hb' 3)) hn')
      (by linarith)) (pow_pos he 2)) hl
  obtain ⟨π, hd⟩ := S.dist
  set f := S.Z.ϱ (S.E z)
  have inj : Function.Injective f.1 :=
    unit_implies_injective ((shift p ι dep S.Z.toalgebraic_framework).2 _ (hd.e_zero_eq_one_antisymmetric_bilinear_lattice z))
  set U := gen_set_at_j dep T
  have hUne : U.Nonempty := by
    obtain ⟨l, hl⟩ := hT
    exact ⟨⟨(l, 0), (S.depth l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩
  set c : ℝ := U.card * P.A - θ * P.N with hc
  set H : Set (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) :=
    {t | ∑ β ∈ U, (normalized_monomial_degree p t β - P.Δ + 6) ≤ θ * P.N}
  set Y := S.X.Y (fun β => z β.1.1) (finset_sum_zf U) 0 c
  have hQ : (S.Z.G.sub_2 H).map_algEndo f ≤ S.Z.L.lift Y := by
    refine (Sub.gc_map_comap_algEndo f).l_le (S.Z.G.le_supr_of_le_singleton fun t ht => (Sub.gc_map_comap_algEndo f).le_u ?_)
    refine S.Z.point z U t c ?_
    have split : ∑ β ∈ U, (P.A + P.Δ - 6 - normalized_monomial_degree p t β) +
        ∑ β ∈ U, (normalized_monomial_degree p t β - P.Δ + 6) = U.card * P.A := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_const,
        nsmul_eq_mul]
    have ht' : ∑ β ∈ U, (normalized_monomial_degree p t β - P.Δ + 6) ≤ θ * P.N := ht
    linarith
  have mem_inf_left : S.Z.L.lift Y ≤ S.Z.L.lift (extract_node_data S.X.tomain_structure_unitary_approximation_setup P (.t z T θ)) := by
    rw [← S.Z.L.lift_meet_join_eq Y]
    exact S.Z.L.mono (sup_le_sup (inf_comm _ _).le h_k_prop)
  simp only [full_lifting_data.phi_lattice_hom_def, extract_node_data]
  refine ⟨sup_le (hQ.trans mem_inf_left) (S.Z.L.mono le_sup_right), ?_⟩
  have two := ((len p _ (alg_hom_rename dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.tomain_structure_unitary_approximation_setup P S.Z.G (normalized_monomial_degree p)
    S.Z.L (Y ⊓ S.X.M P ⊔ S.X.kernel_sub P) (S.X.computable_with_exp_bound P) (sup_le inf_le_right hKM)).1 le_sup_right h_k_prop h_tail_span).2
  have join : Y ⊓ S.X.M P ⊔ S.X.kernel_sub P ⊔ S.X.computable_with_exp_bound P = S.X.M P ⊓ Y ⊔ S.X.computable_with_exp_bound P := by
    rw [sup_assoc, sup_eq_right.2 h_k_prop, inf_comm]
  rw [join, S.Z.L.lift_meet_join_eq] at two
  have h_length_bound_3 := (S.Z.L.length Y).2
  have h_measure_diff := y_cell_measure_difference S.X.tomain_structure_unitary_approximation_setup P (fun β => z β.1.1) (finset_sum_zf U) 0 c
  set E' := {ω : growth_parameters (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) | c + 9 * U.card ≤ linear_2 (finset_sum_zf U) 0 ω}
  have mE' : MeasurableSet E' := measurable_set_ratio_ge_valuation_counting_bounds_2 _ _ _
  have cell_length := (S.Z.L.length (S.X.C.cell E')).1
  have h_measure_diff_2 := cell_measure_difference S.X.tomain_structure_unitary_approximation_setup P mE'
  have fiber_sum_bound_chart_section_projection : ∀ ω : growth_parameters (module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep), linear_2 (finset_sum_zf U) 0 ω = ∑ β ∈ U, (ω β).1 :=
    fun ω => by rw [bilinear_general_zero, sum_indicator_weight_eq_finset_sum]
  have hsub : S.Z.L.lift (S.X.C.cell E') ≤ S.Z.G.sub_2 H := by
    refine (S.Z.L.lift_le E' mE').trans (S.Z.G.fixed_points_monotone fun t ht _ => ?_)
    obtain ⟨ω, ⟨hω, -⟩, h_approx_bound_4⟩ := ht
    have h_linear_map_2 : c + 9 * U.card ≤ ∑ β ∈ U, (ω β).1 := by rw [← fiber_sum_bound_chart_section_projection]; exact hω
    have reindex_valuation : ∀ β ∈ U, normalized_monomial_degree p t β - P.Δ + 6 ≤ P.A + 9 - (ω β).1 := fun β _ => by
      have := (abs_le.1 (h_approx_bound_4 β)).1
      simp only [sieve_parameter_conditions.y] at this
      linarith
    have total := Finset.sum_le_sum reindex_valuation
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at total
    change ∑ β ∈ U, (normalized_monomial_degree p t β - P.Δ + 6) ≤ θ * P.N
    linarith
  have h_log_cubed_invariant : log_cubed_bound ((S.Z.G.sub_2 H).map_algEndo f) = log_cubed_bound (S.Z.G.sub_2 H) :=
    submodule_rank_support.rank_comap_eq_of_injective inj _
  have h_height_bound_4 := rank_mono_x hsub
  have h_bundle_exists := approximating_set _ (alg_hom_rename dep) σ c (9 * U.card) U hσ (by positivity) hUne
  have cover : {ω | c ≤ linear_2 (finset_sum_zf U) 0 ω} ∩ P.band_bounded_set ⊆ (E' ∩ P.band_bounded_set) ∪
      {ω | c ≤ ∑ β ∈ U, (ω β).1 ∧ ∑ β ∈ U, (ω β).1 ≤ c + 9 * U.card} := by
    rintro ω ⟨hω, hg⟩
    by_cases deep : c + 9 * U.card ≤ linear_2 (finset_sum_zf U) 0 ω
    · exact .inl ⟨deep, hg⟩
    · have h_omega_ge_half : c ≤ linear_2 (finset_sum_zf U) 0 ω := hω
      rw [fiber_sum_bound_chart_section_projection] at h_omega_ge_half deep
      exact .inr ⟨h_omega_ge_half, (not_le.1 deep).le⟩
  have mass := (measureReal_mono (μ := product_gaussian_measure (alg_hom_rename dep) (σ ^ 2)) cover (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have triangular_map := valued_lattice.rel_triangle_inequality_modular_lattice_metric_3 (S.Z.L.lift (S.X.M P ⊓ Y ⊔ S.X.computable_with_exp_bound P))
    (S.Z.L.lift Y ⊔ S.Z.L.lift (S.X.computable_with_exp_bound P)) ((S.Z.G.sub_2 H).map_algEndo f ⊔ S.Z.L.lift (S.X.computable_with_exp_bound P))
  have sup := valued_lattice.rel_join_le (S.Z.L.lift Y) ((S.Z.G.sub_2 H).map_algEndo f) (S.Z.L.lift (S.X.computable_with_exp_bound P))
  have lattice_rel_eq : valued_lattice.rel (S.Z.L.lift Y) ((S.Z.G.sub_2 H).map_algEndo f) =
      log_cubed_bound (S.Z.L.lift Y) - log_cubed_bound ((S.Z.G.sub_2 H).map_algEndo f) := by
    rw [valued_lattice.rel, inf_eq_right.2 hQ]
    rfl
  have card : (U.card : ℝ) ≤ b := Nat.cast_le.2 (Finset.card_le_univ U)
  have bound : 2 / 5 * (9 * U.card) / σ + 3 * (1 / (4 * σ)) ≤ (18 / 5 * b + 3 / 4) / σ := by
    rw [show 2 / 5 * (9 * (U.card : ℝ)) / σ + 3 * (1 / (4 * σ)) = (18 / 5 * U.card + 3 / 4) / σ by
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  linarith

end bounded_height_framework.power_of_two_bounds_2
