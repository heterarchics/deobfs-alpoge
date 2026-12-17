module

public import Proofs.lattice_pairing_shift_bounds

@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Top
open normed_smul_metric_space
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem ultraproduct_subgroup_coherence {I : Type} {𝒰 : Ultrafilter I} {P : I → finite_strict_complete_distance.{0} K} {N : finite_strict_complete_distance.{0} K} (U : finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, group_action_on_matroid (H i) (P i)) : ∃ (B : finite_strict_complete_distance.group_action_on_matroid Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.mk_word S) = U.mk_word fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.exists_action_lift fun i => ⟨(b i).togroup_action_on_matroid, (b i).log_cubed_bound⟩
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.lifted_map_surjective S
    rw [hB, hB]
    exact U.mk_word_eq_of_eq (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.log_cubed_bound (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

structure tower_data_probabilistic_independence_bounds (O : equivariant_module K (eventually_basis_fixing_subgroup p)) (Q : single_map_equivalence_data O.a) where
  N : ℕ → finite_strict_complete_distance.{0} K
  c : ∀ n, finite_strict_complete_distance.submodule_morphism O.M (N n)
  V' : ∀ n, (N n).F
  edge_point : ∀ n, finite_strict_complete_distance.isometric_submodule_morphism (c n) (step_integral Q (A p n)) (V' n)
  Ω : equivariant_module K (eventually_basis_fixing_subgroup p)
  U : finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation (hyperfilter ℕ) N Ω.M
  r_equivariance_under_sl2z : ∀ g ι [Fintype ι] (S : O.M.Sub ι),
    (U.map_gen_x c).full_step_window_sub ι ((O.a.hom g).app ι S) = (Ω.a.hom g).app ι ((U.map_gen_x c).full_step_window_sub ι S)
  ultrafilter_approx_cond : ∀ g (x : ℕ → O.M.F), (step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable (hyperfilter ℕ) fun n => (c n).to_module_map (x n) ⊞₂ V' n) →
    Ω.a.to_module_map g (U.limit_of_bounded_antitone fun n => (c n).to_module_map (x n) ⊞₂ V' n) = U.limit_of_bounded_antitone fun n => (c n).to_module_map (O.a.to_module_map g (x n)) ⊞₂ V' n

variable {O : equivariant_module K (eventually_basis_fixing_subgroup p)} {Q : single_map_equivalence_data O.a}
private theorem tail_span {s : ℕ → Prop} (h : ∀ᶠ n in atTop, s n) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n :=
  Nat.hyperfilter_le_atTop h

theorem hyperfilter_extension_nonempty (hQ : Q.support_function_maximizer_membership) : Nonempty (tower_data_probabilistic_independence_bounds O Q) := by
  choose O' c V' edge_point fix using fun n => invariant_vector_transfer (O.project_x (stab_u (A p n)).subtype) (step_integral Q (A p n))
    fun g => (epsilon_choice_equivariance hQ g.1 _).trans (congrArg _ (map_subspace_under_preserving_element_eq_self g.2))
  obtain ⟨Ω, ⟨U⟩⟩ := finite_strict_complete_distance.exists_nonempty_module_structure (hyperfilter ℕ) (fun n => (O' n).M) 1 fun n => (O' n).one.le
  obtain ⟨B, π, hπ, hB⟩ := ultraproduct_subgroup_coherence U _ (fun g => tail_span (eventually_in_subspace_preserving_group g)) fun n => (O' n).a
  have r_equivariance_under_sl2z : ∀ g, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : O.M.Sub ι),
      ((O' n).a.hom (π g n)).app ι ((c n).full_step_window_sub ι S) = (c n).full_step_window_sub ι ((O.a.hom g).app ι S) :=
    fun g => (hπ g).mono fun n hn ι _ S =>
      ((c n).r_equivariance_under_sl2z (π g n) ι S).symm.trans (congrArg (fun γ => (c n).full_step_window_sub ι ((O.a.hom γ).app ι S)) hn)
  refine ⟨{
    N := fun n => (O' n).M
    c := fun n => (c n).tosubmodule_morphism
    V' := V'
    edge_point := edge_point
    Ω := ⟨Ω, ⟨B.togroup_action_on_matroid, B.log_cubed_bound⟩, (U.map_gen_x fun n => (c n).tosubmodule_morphism).top_val.trans O.one⟩
    U := U
    r_equivariance_under_sl2z := fun g ι _ S => ((hB g ι _).trans (U.mk_word_eq_of_eq ((r_equivariance_under_sl2z g).mono fun n hn => hn ι S))).symm
    ultrafilter_approx_cond := fun g x hx => ?_ }⟩
  refine (U.map_commutes_with_ultrafilter_limit (b := B) (fun n => (O' n).a.log_cubed_bound (π g n)) (hB g Unit) hx).trans ?_
  refine (U.limit_submodule_lattice_hom Unit).ultrafilter_limit_congr_ultraproduct_limit_completeness_2 ((r_equivariance_under_sl2z g).mono fun n hn => ?_)
  rw [finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation]
  exact congrArg₂ _ (step_function_structure_entropy_decomposition_determinant.ext (funext fun t => hn Unit _)) (fix n (π g n))

namespace tower_data_probabilistic_independence_bounds
variable (T : tower_data_probabilistic_independence_bounds O Q)
def d : equivariant_matroid_morphism O.a T.Ω.a := ⟨T.U.map_gen_x T.c, T.r_equivariance_under_sl2z⟩
def low (φ : monic_homogeneous_degree_condition p) (n : ℕ) : (T.N n).F := (T.c n).to_module_map (step_integral Q (A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
def H (φ : monic_homogeneous_degree_condition p) : T.Ω.M.F := T.U.limit_of_bounded_antitone (T.low φ)

theorem d_apply_eq_ultraproduct_c (x : O.M.F) : T.d.to_module_map x = T.U.limit_of_bounded_antitone fun n => (T.c n).to_module_map x := T.U.to_submodule_morphism_coe T.c x
private theorem ultraproduct_inner_eq_zero {x y : ∀ n, (T.N n).F} (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable (hyperfilter ℕ) x) (hy : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable (hyperfilter ℕ) y)
    (h : ∀ᶠ n in atTop, inner_product_form (x n) (y n) = 0) : inner_product_form (T.U.limit_of_bounded_antitone x) (T.U.limit_of_bounded_antitone y) = 0 :=
  tendsto_nhds_unique ((T.U.limit_submodule_lattice_hom Unit).inner_product_tendsto hx hy) (tendsto_const_nhds.congr' (tail_span (h.mono fun _ => .symm)))

variable (hQ : Q.support_function_maximizer_membership) {u v : finsupp_zmod_p p} {φ ψ : monic_homogeneous_degree_condition p}
include hQ
theorem quotient_map_membership (h : φ u ≠ 0) : ∀ᶠ n in atTop, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((T.c n).to_module_map (Q.F u)) (T.low φ n) :=
  (eventually_in_approximating_subspace u).mono fun n hn => Top.quotient_map_membership hQ (T.edge_point n) hn h
theorem low_in_hyperfilter (h : φ ≠ 0) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 h
  exact .constant_measure_implies_cauchy (tail_span ((T.quotient_map_membership hQ hu).mono fun n hn => by rw [hn.C_measure_equals, d_map_snd]))
theorem H_dominates_image (h : φ u ≠ 0) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (T.d.to_module_map (Q.F u)) (T.H φ) := by
  have membership_implies_cauchy := T.low_in_hyperfilter hQ (φ := φ) fun e => h (by rw [e, LinearMap.zero_apply])
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, d_apply_eq_ultraproduct_c, H, ← ((T.U.limit_submodule_lattice_hom Unit).ultrafilter_limit_add (finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation.product_of_module_elements_is_bounded T.c _) membership_implies_cauchy).2,
    (T.U.limit_submodule_lattice_hom Unit).ultrafilter_limit_congr_ultraproduct_limit_completeness_2 (y := fun _ => step_function_structure_entropy_decomposition_determinant.const 0) (tail_span (T.quotient_map_membership hQ h)),
    ((T.U.limit_submodule_lattice_hom Unit).ultraprod_const_real 0).2, step_function_structure_entropy_decomposition_determinant.ultrametric_quotient_zero_mk]
theorem H_orthogonal_to_d_image (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    inner_product_form (T.d.to_module_map (Q.F u)) (T.d.to_module_map (Q.F v)) = 0 ∧ inner_product_form (T.d.to_module_map (Q.F u)) (T.H ψ) = 0 := by
  have level := ((eventually_in_approximating_subspace u).and (eventually_in_approximating_subspace v)).mono fun n hn =>
    Top.H_orthogonal_to_d_image hQ (T.edge_point n) hn.1 hn.2 u0 h₀ h₁
  rw [d_apply_eq_ultraproduct_c, d_apply_eq_ultraproduct_c]
  exact ⟨T.ultraproduct_inner_eq_zero (finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation.product_of_module_elements_is_bounded T.c _) (finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation.product_of_module_elements_is_bounded T.c _) (level.mono fun _ => And.left),
    T.ultraproduct_inner_eq_zero (finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation.product_of_module_elements_is_bounded T.c _) (T.low_in_hyperfilter hQ fun e => h₁ (by rw [e, LinearMap.zero_apply]))
      (level.mono fun _ => And.right)⟩
theorem H_join_decomposition (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) : inner_product_form (T.H φ) (T.H ψ) = 0 ∧ T.H φ ⊞₂ T.H ψ =
    T.U.limit_of_bounded_antitone fun n => (T.c n).to_module_map (step_integral Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ T.V' n := by
  have level := ((eventually_in_approximating_subspace u).and (eventually_in_approximating_subspace v)).mono fun n hn =>
    Top.H_join_decomposition hQ (T.edge_point n) hn.1 hn.2 hφ h₀ h₁
  have membership_implies_cauchy := T.low_in_hyperfilter hQ (φ := φ) fun e => hφ (by rw [e, LinearMap.zero_apply])
  have h_low_in_hyperfilter := T.low_in_hyperfilter hQ (φ := ψ) fun e => h₁ (by rw [e, LinearMap.zero_apply])
  exact ⟨T.ultraproduct_inner_eq_zero membership_implies_cauchy h_low_in_hyperfilter (level.mono fun _ => And.left), ((T.U.limit_submodule_lattice_hom Unit).ultrafilter_limit_add membership_implies_cauchy h_low_in_hyperfilter).2.symm.trans
    ((T.U.limit_submodule_lattice_hom Unit).ultrafilter_limit_congr_ultraproduct_limit_completeness_2 (tail_span (level.mono fun _ => And.right)))⟩
theorem a_apply_H_eq_H_of_action (g : eventually_basis_fixing_subgroup p) (h : φ ≠ 0) : T.Ω.a.to_module_map g (T.H φ) = T.H (finite_support_shift g φ) := by
  refine (T.ultrafilter_approx_cond g _ (T.low_in_hyperfilter hQ h)).trans ((T.U.limit_submodule_lattice_hom Unit).ultrafilter_limit_congr_ultraproduct_limit_completeness_2 (tail_span ?_))
  filter_upwards [eventually_in_subspace_preserving_group g] with n hn
  rw [epsilon_choice_equivariance hQ, map_kernel_intersection_under_preserving_element hn, low]
theorem d_preserves_join (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    T.d.to_module_map (Q.F u ⊞₂ Q.F v) = T.d.to_module_map (Q.F u) ⊞₂ T.d.to_module_map (Q.F v) :=
  d_map_add _ ((T.H_orthogonal_to_d_image hQ u0 h₀ h₁).1.trans_le (nonneg_inner_F_u_F_v Q u0 fun e => h₁ (by rw [e, map_zero])))

theorem d_H_isomorphism : good_pair_structure_probabilistic_independence_bounds T.Ω.a (fun v => T.d.to_module_map (Q.F v)) T.H where
  module_map_equiv g v boolean_component_weight := by rw [← T.d.iso_map_commutes_with_equiv, Q.module_map_equiv g v boolean_component_weight]
  module_map_eq g φ hφ := T.a_apply_H_eq_H_of_action hQ g hφ.1
  F_nnreal_smul c v hc := by rw [Q.F_nnreal_smul c v hc]
  H_nnreal_smul c φ hc := congrArg T.U.limit_of_bounded_antitone (funext fun n => by rw [low, low, LinearMap.ker_smul φ c hc])
  mean := (d_map_fst _ _).trans Q.mean
  H_dominates_image := T.H_dominates_image hQ (by simp)
  inner_product_zero := (T.H_orthogonal_to_d_image hQ (ψ := dual_eval_map p 1) (basis_ne_zero_x 0) (by simp) (by simp)).1
  inner_product_zero_2 := (T.H_orthogonal_to_d_image hQ (v := e p 1) (basis_ne_zero_x 0) (by simp) (by simp)).2
  orthogonality_eq := (T.H_join_decomposition hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  f_add_d_shifts_under_independent_pair := by
    have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (dual_eval_map p 0) h
    rw [← T.d_preserves_join hQ (ψ := dual_eval_map p 1 - dual_eval_map p 0) ne (by simp) (by simp),
      ← T.d_preserves_join hQ (ψ := dual_eval_map p 1) (basis_ne_zero_x 0) (by simp) (by simp), Q.f_add_d_shifts_under_independent_pair]
  h_entropy_sum_eq := by
    rw [(T.H_join_decomposition hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2,
      (T.H_join_decomposition hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    refine congrArg T.U.limit_of_bounded_antitone (funext fun n => congrArg (fun B => (T.c n).to_module_map (step_integral Q B) ⊞₂ T.V' n) ?_)
    ext v
    simp +contextual [mem_inf, and_assoc]

theorem step_bound_transfer {n n' : O.M.F} (ho : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (Q.F (e p i))) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (T.d.to_module_map n) (T.d.to_module_map n') ∧ ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (T.d.to_module_map n) (T.d.to_module_map n') (T.H (dual_eval_map p i)) := by
  have level := fun i m => relation_preservation_under_shift (T.edge_point m) ho (epsilon_choice_preserves_relation hQ ho hk _)
    (span_erase_meet_kernel_eq_span_erase (p := p) (Finset.range m) i ▸ epsilon_choice_preserves_relation hQ ho hk _)
  have H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (T.d.to_module_map n) (T.d.to_module_map n') := T.U.isometry_preserves_parallel T.c (.of_forall fun m => (level 0 m).1)
  refine ⟨H_dominates_image, fun i => (H_dominates_image.step_decomposition_iff _).2 ?_⟩
  have membership_implies_cauchy := T.low_in_hyperfilter hQ (dual_basis_finite_support i).1
  have lim := ((T.U.limit_submodule_lattice_hom Unit).inner_product_tendsto membership_implies_cauchy (finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation.product_of_module_elements_is_bounded T.c n)).add
    ((T.U.limit_submodule_lattice_hom Unit).inner_product_tendsto membership_implies_cauchy (finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation.product_of_module_elements_is_bounded T.c n'))
  rw [d_apply_eq_ultraproduct_c, d_apply_eq_ultraproduct_c]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m => (((level i m).1.step_decomposition_iff _).1 (level i m).2).symm)
end tower_data_probabilistic_independence_bounds

theorem exists_compatible_point_and_map (O : equivariant_module K (eventually_basis_fixing_subgroup p)) (Q : single_map_equivalence_data O.a) (hQ : Q.support_function_maximizer_membership) :
    ∃ (O' : equivariant_module K (eventually_basis_fixing_subgroup p)) (d : equivariant_matroid_morphism O.a O'.a) (P : full_equivalence_data O'.a), (∀ v ≠ 0, P.F v = d.to_module_map (Q.F v)) ∧
      ∀ G : full_equivalence_data O.a, Q.bounded_pairwise_condition G → ∃ G' : full_equivalence_data O'.a, d.perm_preserves_agreement_sets G G' ∧ full_equivalence_data.all_four_evals_vanish G' P := by
  obtain ⟨T⟩ := hyperfilter_extension_nonempty hQ
  refine ⟨T.Ω, T.d, (T.d_H_isomorphism hQ).good_pair_to_element, fun _ _ => rfl, fun G hG => ?_⟩
  obtain ⟨H_dominates_image, eval_with_bound⟩ := T.step_bound_transfer hQ G.H_dominates_image (valuation_nonneg_at_zero hG)
  have triple_relation_left := fun i => (triple_relation_preservation T.d.tosubmodule_morphism H_dominates_image (valuation_nonneg_at_zero hG i)).1
  exact ⟨G.map T.d H_dominates_image, full_equivalence_data.map_is_related_to_image_under_distance_map T.d H_dominates_image, full_equivalence_data.all_four_evals_vanish.symm ⟨triple_relation_left 0, eval_with_bound 0, triple_relation_left 1, eval_with_bound 1⟩⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.Top
