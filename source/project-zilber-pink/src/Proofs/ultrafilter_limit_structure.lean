module

public import Proofs.swap_symmetric_centroid
public import Proofs.eventually_fixed_dual_module
import Proofs.ultrafilter_bounded_approximation
import Proofs.sub_unit_predicate_lattice
import Proofs.lattice_step_functions

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {G : Type} [Group G]
def stewart_theorem_identity {I : Type} (𝒰 : Ultrafilter I) {N : I → finite_strict_complete_distance.{0} K} (x : ∀ i, (N i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).is_rat_trunc A) ≤ ε
structure ultrafilter_limit_structure_probabilistic_independence_bounds_3 {I : Type} (𝒰 : Ultrafilter I) (N : I → finite_strict_complete_distance.{0} K) (Ω : finite_strict_complete_distance.{0} K) where
  cls : ∀ (ι : Type) [Fintype ι], (∀ i, (N i).Sub ι) → Ω.Sub ι
  surj : ∀ ι [Fintype ι], Function.Surjective (cls ι)
  ultraproduct_map_preserves_inf : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊓ T i) = cls ι S ⊓ cls ι T
  ultraproduct_map_preserves_sup : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊔ T i) = cls ι S ⊔ cls ι T
  ultraproduct_map_commutes_with_linear_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls κ (fun i => (S i).map t) = (cls ι S).map t
  ultraproduct_map_commutes_with_preimage : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i => (S i).preimage_2 t) = (cls κ S).preimage_2 t
  ultraproduct_cls_top : ∀ ι [Fintype ι], cls ι (fun _ => ⊤) = ⊤
  ultralimit_map_preserves_rank : ∀ ι [Fintype ι] S, finite_strict_complete_distance.theta_log_map (cls ι S) = ultrafilter_limit_ennreal 𝒰 fun i => finite_strict_complete_distance.theta_log_map (S i)
  lim : (∀ i, (N i).F) → Ω.F
  ultralimit_step_eq : ∀ x, stewart_theorem_identity 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i => (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → finite_strict_complete_distance.{0} K} {M Ω Ω' : finite_strict_complete_distance.{0} K}
private theorem base_change_nonempty {ι : Type} [Fintype ι] (s : Set I) (f : ∀ i ∈ s, (N i).Sub ι) :
    ∃ F : ∀ i, (N i).Sub ι, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else ⊤, fun i hi => dite_eq_left hi⟩
theorem limit_exists_for_unit_rank (𝒰 : Ultrafilter I) (N : I → finite_strict_complete_distance.{0} K) (h : ∀ i, (N i).lift_sum_formula = 1) :
    ∃ Ω, Nonempty (ultrafilter_limit_structure_probabilistic_independence_bounds_3 𝒰 N Ω) := by
  obtain ⟨Ω, ⟨V⟩⟩ := finite_strict_complete_distance.ultraproduct_existence 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨⟨fun ι _ => V.zmod_char_group_homomorphism, fun ι _ => V.ultraproduct_map_surjective, fun ι _ => V.ultraproduct_map_preserves_inf,
    fun ι _ => V.ultraproduct_map_preserves_sup, V.ultraproduct_map_commutes_with_linear_map, V.ultraproduct_map_commutes_with_preimage, fun ι _ => V.ultraproduct_cls_top, fun ι _ => V.ultralimit_map_preserves_rank, V.ultralimit,
    fun _ hx => (V.ultraproduct_submodule_lattice_hom Unit).ultralimit_step_eq hx⟩⟩⟩
namespace ultrafilter_limit_structure_probabilistic_independence_bounds_3
variable (U : ultrafilter_limit_structure_probabilistic_independence_bounds_3 𝒰 N Ω) (h : ∀ i, (N i).lift_sum_formula = 1)
theorem ultraproduct_cls_bot (ι : Type) [Fintype ι] : U.cls ι (fun _ => ⊥) = ⊥ := by
  simpa using U.ultraproduct_map_commutes_with_linear_map (0 : Matrix ι ι K) fun _ => ⊤
private theorem exists_hom_extending_cls : ∃ φ : (matroid_structure_entropy_decomposition_determinant_4.iInf_mem_x fun i => (N i).tomatroid_structure_entropy_decomposition_determinant_4).Hom Ω.tomatroid_structure_entropy_decomposition_determinant_4,
    ∀ ι [Fintype ι] S, φ.app ι (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule S) = U.cls ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι (matroid_structure_entropy_decomposition_determinant_4.piLift_sections A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩,
    fun t A => ?_, fun t A => ?_⟩, fun ι _ S => congrArg _ (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_left_inverse S)⟩
  all_goals
    try obtain ⟨S, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.pi_submodule_bijective.2 A
    try obtain ⟨T, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.pi_submodule_bijective.2 B
  · simp only [← matroid_structure_entropy_decomposition_determinant_4.pi_submodule_sup, matroid_structure_entropy_decomposition_determinant_4.pi_submodule_left_inverse]; exact U.ultraproduct_map_preserves_sup ι S T
  · simp only [← matroid_structure_entropy_decomposition_determinant_4.pi_submodule_inf, matroid_structure_entropy_decomposition_determinant_4.pi_submodule_left_inverse]; exact U.ultraproduct_map_preserves_inf ι S T
  · simp only [← matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_preserves_top, matroid_structure_entropy_decomposition_determinant_4.pi_submodule_left_inverse]; exact U.ultraproduct_cls_top ι
  · simp only [← matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_preserves_bot, matroid_structure_entropy_decomposition_determinant_4.pi_submodule_left_inverse]; exact U.ultraproduct_cls_bot ι
  · show U.cls _ (matroid_structure_entropy_decomposition_determinant_4.piLift_sections _) = (U.cls _ (matroid_structure_entropy_decomposition_determinant_4.piLift_sections _)).map t
    simpa only [← matroid_structure_entropy_decomposition_determinant_4.pi_submodule_map_matrix_algebraic_endomorphism_submodule_3, matroid_structure_entropy_decomposition_determinant_4.pi_submodule_left_inverse] using U.ultraproduct_map_commutes_with_linear_map t S
  · show U.cls _ (matroid_structure_entropy_decomposition_determinant_4.piLift_sections _) = (U.cls _ (matroid_structure_entropy_decomposition_determinant_4.piLift_sections _)).preimage_2 t
    simpa only [← matroid_structure_entropy_decomposition_determinant_4.pi_submodule_comap_matrix_algebraic_endomorphism_submodule_3, matroid_structure_entropy_decomposition_determinant_4.pi_submodule_left_inverse] using U.ultraproduct_map_commutes_with_preimage t S
include h in
theorem exists_limit_object_matching_cls_and_lim : ∃ V : finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 N Ω, (∀ ι [Fintype ι] S, V.zmod_char_group_homomorphism S = U.cls ι S) ∧
    ∀ x, stewart_theorem_identity 𝒰 x → V.ultralimit x = U.lim x := by
  obtain ⟨φ, hφ⟩ := U.exists_hom_extending_cls
  refine ⟨⟨φ, fun ι _ B => ?_, fun ι _ S A hA => ?_, 1, .of_forall fun i => (h i).le⟩, hφ,
    fun x hx => ?_⟩
  · obtain ⟨S, rfl⟩ := U.surj ι B
    exact ⟨_, hφ ι S⟩
  · obtain rfl : A = matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule S := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => (hA x).trans matroid_structure_entropy_decomposition_determinant_4.mem_pi_submodule_iff_algebraic_endomorphism_submodule_3.symm
    rw [hφ]; exact U.ultralimit_map_preserves_rank ι S
  · refine step_function_structure_entropy_decomposition_determinant.ext (funext fun t => ?_)
    rw [valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation.ultralimit_step_eq _ hx, U.ultralimit_step_eq x hx]
    simp only [finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation.limit_submodule_cls_apply, finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation.zmod_char_group_homomorphism, hφ]
include U h
theorem lift_sum_formula : Ω.lift_sum_formula = 1 :=
  let ⟨V, _⟩ := U.exists_limit_object_matching_cls_and_lim h
  tendsto_nhds_unique V.ultraproduct_tendsto (by simp only [h]; exact tendsto_const_nhds)
theorem binary_op_continuous {x y} (hx : stewart_theorem_identity 𝒰 x) (hy : stewart_theorem_identity 𝒰 y) :
    Tendsto (fun i => fin_sum_inclusion (x i) (y i)) 𝒰 (𝓝 (fin_sum_inclusion (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, hV⟩ := U.exists_limit_object_matching_cls_and_lim h
  rw [← hV x hx, ← hV y hy]; exact valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation.binary_op_continuous _ hx hy
theorem lift_distance_convergence {x y} (hx : stewart_theorem_identity 𝒰 x) (hy : stewart_theorem_identity 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, hV⟩ := U.exists_limit_object_matching_cls_and_lim h
  rw [← hV x hx, ← hV y hy]; exact valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation.lift_distance_convergence _ hx hy
theorem tendsto_underlying_value {x} (hx : stewart_theorem_identity 𝒰 x) : Tendsto (fun i => (x i).step_mean) 𝒰 (𝓝 (U.lim x).step_mean) := by
  obtain ⟨V, -, hV⟩ := U.exists_limit_object_matching_cls_and_lim h
  rw [← hV x hx]; exact valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation.tendsto_underlying_value _ hx
theorem lim_add_x {x y} (hx : stewart_theorem_identity 𝒰 x) (hy : stewart_theorem_identity 𝒰 y) :
    U.lim (fun i => x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  obtain ⟨V, -, hV⟩ := U.exists_limit_object_matching_cls_and_lim h
  obtain ⟨hb, e⟩ := (V.ultraproduct_submodule_lattice_hom Unit).lim_add_x hx hy
  rw [← hV x hx, ← hV y hy, ← hV _ hb]; exact e
theorem lim_smul (t : ℝ≥0) {x} (hx : stewart_theorem_identity 𝒰 x) : U.lim (fun i => t • x i) = t • U.lim x := by
  obtain ⟨V, -, hV⟩ := U.exists_limit_object_matching_cls_and_lim h
  obtain ⟨hs, e⟩ := (V.ultraproduct_submodule_lattice_hom Unit).lim_smul hx (tendsto_const_nhds (x := t))
  rw [← hV x hx, ← hV _ hs]; exact e
theorem lim_apply_operator (A : ℝ≥0) {x} (hx : stewart_theorem_identity 𝒰 x) :
    U.lim (fun i => (x i).is_rat_trunc A) = (U.lim x).is_rat_trunc A := by
  obtain ⟨V, -, hV⟩ := U.exists_limit_object_matching_cls_and_lim h
  have hc : stewart_theorem_identity 𝒰 fun i => (x i).is_rat_trunc A :=
    ultrafilter_limit_structure.ultrafilter_approximable.integer_step_implies_bounded (.of_forall fun i => step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps _ A)
  rw [← hV x hx, ← hV _ hc]; exact valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation.lim_apply_operator _ hx A
private theorem lim_ultrafilter_limit_structure_2_2 {x : ℕ → ∀ i, (N i).F} (hx : ∀ n, stewart_theorem_identity 𝒰 (x n)) (n : ℕ) :
    stewart_theorem_identity 𝒰 (fun i => iterative_convex_combination (fun k => x k i) n) ∧
      U.lim (fun i => iterative_convex_combination (fun k => x k i) n) = iterative_convex_combination (fun k => U.lim (x k)) n := by
  obtain ⟨V, -, -⟩ := U.exists_limit_object_matching_cls_and_lim h
  have existence_of_torsion_free_subalgebra (c : ℝ≥0) {y : ∀ i, (N i).F} (hy : stewart_theorem_identity 𝒰 y) : stewart_theorem_identity 𝒰 fun i => c • y i :=
    ((V.ultraproduct_submodule_lattice_hom Unit).lim_smul hy tendsto_const_nhds).1
  induction n with
  | zero => exact ⟨hx 0, rfl⟩
  | succ n ih =>
    have ht : 1 / ((n : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)⟩
    simp only [iterative_convex_combination, geodesic_eq_op _ _ ht]
    have ha := existence_of_torsion_free_subalgebra (1 - 1 / ((n : ℝ) + 2)).toNNReal ih.1
    have hb := existence_of_torsion_free_subalgebra (1 / ((n : ℝ) + 2)).toNNReal (hx (n + 1))
    refine ⟨((V.ultraproduct_submodule_lattice_hom Unit).lim_add_x ha hb).1, ?_⟩
    rw [U.lim_add_x h ha hb, U.lim_smul h _ ih.1, U.lim_smul h _ (hx _), ih.2]
theorem lim_ultrafilter_limit_structure_2_3 {x : ℕ → ∀ i, (N i).F} (hx : stewart_theorem_identity 𝒰 (x 0)) (he : ∀ i, swap_symmetric_sequence fun n => x n i)
    (hl : ∀ n i, (x n i).measure_m_equals_opaque_constant = (x 0 i).measure_m_equals_opaque_constant) (coroot_commutes_with_other_e : swap_symmetric_sequence fun n => U.lim (x n)) :
    stewart_theorem_identity 𝒰 (fun i => swap_limit fun n => x n i) ∧
      U.lim (fun i => swap_limit fun n => x n i) = swap_limit fun n => U.lim (x n) := by
  obtain ⟨V, -, -⟩ := U.exists_limit_object_matching_cls_and_lim h
  have hxn n : stewart_theorem_identity 𝒰 (x n) := step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.ultraconvergent_congr hx (.of_forall (hl n))
  obtain ⟨B, hB⟩ : ∃ B, ∀ᶠ i in (𝒰 : Filter I), p_adic_norm_formula (x 0 i) ^ 2 < B :=
    ⟨_, (((V.ultraproduct_submodule_lattice_hom Unit).tendsto_norm_smul_seq hx).pow 2).eventually (gt_mem_nhds (lt_add_one _))⟩
  have Z_satisfies_relation n : ∀ᶠ i in (𝒰 : Filter I),
      dist (swap_limit fun k => x k i) (iterative_convex_combination (fun k => x k i) n) ≤ √(B / (n + 1)) :=
    hB.mono fun i hi => by
    rw [dist_comm]
    refine (le_abs_self _).trans (Real.abs_le_sqrt (((he i).iterate_converges_rate n).trans ?_))
    gcongr
    exact (((he i).dist_sq_decomposition_probabilistic_independence_bounds 0).trans_le (sub_le_self _ (sq_nonneg _))).trans hi.le
  have hr : Tendsto (fun n : ℕ => √(B / (n + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  have hT : stewart_theorem_identity 𝒰 fun i => swap_limit fun k => x k i := step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.bounded_of_approximable fun ε hε => by
    obtain ⟨n, hn⟩ := (hr.eventually (ge_mem_nhds hε)).exists
    exact ⟨_, (U.lim_ultrafilter_limit_structure_2_2 h hxn n).1, (Z_satisfies_relation n).mono fun i hi => hi.trans hn⟩
  refine ⟨hT, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hr)) coroot_commutes_with_other_e.limit_converges_to_c⟩
  rw [← (U.lim_ultrafilter_limit_structure_2_2 h hxn n).2, dist_comm]
  exact le_of_tendsto (U.lift_distance_convergence h hT (U.lim_ultrafilter_limit_structure_2_2 h hxn n).1) (Z_satisfies_relation n)
theorem pi_group_action_lift (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i)
    (b : ∀ i, group_action_on_matroid (Γ i) (N i)) :
    ∃ a : group_action_on_matroid G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  classical
  obtain ⟨V, hV, -⟩ := U.exists_limit_object_matching_cls_and_lim h
  obtain ⟨B, hB⟩ := V.pi_group_action_lift fun i => (⟨(b i).togroup_action_on_matroid, (b i).theta_log_map⟩ : finite_strict_complete_distance.group_action_on_matroid (Γ i) (N i))
  let π : G → ∀ i, Γ i := fun g i => if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, π g i = ⟨g, hg⟩ :=
    fun g => (hΓ g).mono fun i hg => ⟨hg, dite_eq_left hg⟩
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ A => ?_, fun g g' ι _ A => ?_⟩, fun g => B.theta_log_map (π g)⟩,
    fun g ι _ S T hT => ?_⟩
  · rw [show π 1 = 1 from funext fun i => dite_eq_left (Γ i).one_mem]; exact B.one ι A
  · obtain ⟨S, rfl⟩ := V.ultraproduct_map_surjective A
    simp only [hB]
    exact V.quotient_congruence (((hπ g).and (hπ g')).mono fun i ⟨⟨hg, e⟩, hg', e'⟩ => by
      rw [e, e', show π (g * g') i = ⟨g, hg⟩ * ⟨g', hg'⟩ from dite_eq_left ((Γ i).mul_mem hg hg')]
      exact (b i).mul _ _ ι _)
  · rw [← hV, ← hV]; show V.zmod_char_group_homomorphism T = (B.hom (π g)).app ι (V.zmod_char_group_homomorphism S); rw [hB]
    exact V.quotient_congruence ((hT.and (hπ g)).mono fun i ⟨⟨hg, e⟩, hg', e'⟩ => by rw [e, e'])
theorem exists_ultra_limit_morphism (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, finite_strict_complete_distance.chain_transfer_class M (N i)) :
    ∃ D : finite_strict_complete_distance.chain_transfer_class M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).to_onnf_abbrev ι S) → D.to_onnf_abbrev ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).to_module_map x) →
        stewart_theorem_identity 𝒰 y ∧ D.to_module_map x = U.lim y := by
  obtain ⟨V, hV, hl⟩ := U.exists_limit_object_matching_cls_and_lim h
  choose F hF using fun (ι : Type) (_ : Fintype ι) (A : M.Sub ι) =>
    base_change_nonempty s fun i hi => (d i hi).to_onnf_abbrev ι A
  have ev : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i = Y i) →
      V.zmod_char_group_homomorphism X = V.zmod_char_group_homomorphism Y := fun e => V.quotient_congruence (Filter.mem_of_superset hs e)
  have le : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i ≤ Y i) →
      V.zmod_char_group_homomorphism X ≤ V.zmod_char_group_homomorphism Y := fun {_ _ X Y} e =>
    (ev (Y := X ⊓ Y) fun i hi => (inf_eq_left.2 (e i hi)).symm).le.trans (V.ultraproduct_monotone inf_le_right)
  let D : finite_strict_complete_distance.chain_transfer_class M Ω := ⟨fun ι _ => ⟨fun A => V.zmod_char_group_homomorphism (F ι _ A), fun A B e =>
      le fun i hi => by simpa only [hF _ _ _ _ hi] using ((d i hi).to_onnf_abbrev ι).mono e⟩,
    fun ι _ A => by
      show finite_strict_complete_distance.theta_log_map (V.zmod_char_group_homomorphism _) = _
      rw [V.ultralimit_map_preserves_rank, ultrafilter_limit_congr_entropy_decomposition_determinant_3 (g := fun _ => finite_strict_complete_distance.theta_log_map A) (Filter.mem_of_superset hs fun i hi =>
        ((congrArg finite_strict_complete_distance.theta_log_map (hF _ _ _ _ hi)).trans ((d i hi).length_preserved_by_graded ι A) :)), ultrafilter_limit_constant],
    fun ι _ => (ev fun i hi => by rw [hF _ _ _ _ hi]; exact (d i hi).quotient_top_decomposition ι).trans V.ultraproduct_cls_top,
    fun t A => by
      show (V.zmod_char_group_homomorphism _).map t ≤ V.zmod_char_group_homomorphism _
      rw [← V.ultraproduct_map_commutes_with_linear_map]
      exact le fun i hi => by simpa only [hF _ _ _ _ hi] using (d i hi).map_le t A,
    fun t B => by
      show V.zmod_char_group_homomorphism _ ≤ (V.zmod_char_group_homomorphism _).preimage_2 t
      rw [← V.ultraproduct_map_commutes_with_preimage]
      exact le fun i hi => by simpa only [hF _ _ _ _ hi] using (d i hi).le_comap t B,
    fun A B => by
      show V.zmod_char_group_homomorphism _ = (V.zmod_char_group_homomorphism _).sum_submodule (V.zmod_char_group_homomorphism _)
      rw [← V.ultraproduct_map_commutes_with_pair]; exact ev fun i hi => by simp only [hF _ _ _ _ hi, (d i hi).saturated_commutes_with_quotient]⟩
  refine ⟨D, fun ι _ S T hT => ?_, fun x y hy => ?_⟩
  · rw [← hV]; exact ev fun i hi => by rw [hF _ _ _ _ hi, hT i hi]
  have ht : stewart_theorem_identity 𝒰 y := step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.bounded_of_constant_measure (μ := x.measure_m_equals_opaque_constant)
    (Filter.mem_of_superset hs fun i hi => (hy i hi ▸ inverse_isometry_preserves_probabilistic_independence_bounds_3 _ x :))
  refine ⟨ht, ?_⟩
  rw [← hl y ht]
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation.ultralimit_step_eq _ ht, (D.to_module_map x).left]
  exact iInf_congr fun b => iInf_congr fun _ => ev fun i hi => by rw [hF _ _ _ _ hi, hy i hi]; rfl
theorem ultrapower_hom_exists (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.tomatroid_structure_entropy_decomposition_determinant_4.Hom (N i).tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.theta_log_map (M := N i) ((φ i hi).app ι S) = finite_strict_complete_distance.theta_log_map S) :
    ∃ Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom Ω.tomatroid_structure_entropy_decomposition_determinant_4, ∀ ι [Fintype ι] (S : M.Sub ι),
      finite_strict_complete_distance.theta_log_map (M := Ω) (Φ.app ι S) = finite_strict_complete_distance.theta_log_map S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) →
        Φ.app ι S = U.cls ι T := by
  obtain ⟨V, hV, -⟩ := U.exists_limit_object_matching_cls_and_lim h
  choose F hF using fun (ι : Type) (_ : Fintype ι) (A : M.Sub ι) =>
    base_change_nonempty s fun i hi => (φ i hi).app ι A
  have ev : ∀ {ι : Type} [Fintype ι] {X Y : ∀ i, (N i).Sub ι}, (∀ i ∈ s, X i = Y i) →
      U.cls ι X = U.cls ι Y := fun e => by
    rw [← hV, ← hV]; exact V.quotient_congruence (Filter.mem_of_superset hs e)
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι (F ι _ A), fun A B => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact map_sup _ A B).trans (U.ultraproduct_map_preserves_sup ι _ _)⟩,
      fun A B => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact map_inf _ A B).trans (U.ultraproduct_map_preserves_inf ι _ _)⟩,
      (ev fun i hi => by rw [hF _ _ _ _ hi]; exact map_top _).trans (U.ultraproduct_cls_top ι),
      (ev fun i hi => by rw [hF _ _ _ _ hi]; exact map_bot _).trans (U.ultraproduct_cls_bot ι)⟩,
    fun t A => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact (φ i hi).eval_map_commutes_group_action_estimates t A).trans (U.ultraproduct_map_commutes_with_linear_map t _),
    fun t A => (ev fun i hi => by
      simp only [hF _ _ _ _ hi]; exact (φ i hi).reindex_t_app t A).trans (U.ultraproduct_map_commutes_with_preimage t _)⟩,
    fun ι _ S => ⟨(U.ultralimit_map_preserves_rank ι _).trans ((ultrafilter_limit_congr_entropy_decomposition_determinant_3 (g := fun _ => finite_strict_complete_distance.theta_log_map S)
      (Filter.mem_of_superset hs fun i hi =>
        ((congrArg finite_strict_complete_distance.theta_log_map (hF _ _ _ _ hi)).trans (hφ i hi ι S) :))).trans (ultrafilter_limit_constant _)),
      fun T hT => ev fun i hi => by rw [hF _ _ _ _ hi, hT i hi]⟩⟩
private theorem D_commutes_with_lim (U' : ultrafilter_limit_structure_probabilistic_independence_bounds_3 𝒰 N' Ω') (d : ∀ i, finite_strict_complete_distance.chain_transfer_class (N i) (N' i)) (D : finite_strict_complete_distance.chain_transfer_class Ω Ω')
    (hD : ∀ ι [Fintype ι] S, D.to_onnf_abbrev ι (U.cls ι S) = U'.cls ι fun i => (d i).to_onnf_abbrev ι (S i))
    {x} (hx : stewart_theorem_identity 𝒰 x) :
    D.to_module_map (U.lim x) = U'.lim fun i => (d i).to_module_map (x i) := by
  obtain ⟨V, hV, hl⟩ := U.exists_limit_object_matching_cls_and_lim h
  obtain ⟨V', hV', hl'⟩ := U'.exists_limit_object_matching_cls_and_lim fun i => (isometry_preserves_probabilistic_independence_bounds_2 (d i)).trans (h i)
  have hy : stewart_theorem_identity 𝒰 fun i => (d i).to_module_map (x i) := step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.ultraconvergent_congr hx (.of_forall fun i => inverse_isometry_preserves_probabilistic_independence_bounds_3 _ _)
  rw [← hl x hx, ← hl' _ hy]
  exact V.D_commutes_with_lim V' d (fun ι _ S => by rw [hV, hV', hD]) hx
theorem exists_morphism_commuting_with_limits (U' : ultrafilter_limit_structure_probabilistic_independence_bounds_3 𝒰 N' Ω') (d : ∀ i, finite_strict_complete_distance.chain_transfer_class (N i) (N' i)) :
    ∃ D : finite_strict_complete_distance.chain_transfer_class Ω Ω',
      (∀ ι [Fintype ι] S, D.to_onnf_abbrev ι (U.cls ι S) = U'.cls ι fun i => (d i).to_onnf_abbrev ι (S i)) ∧
      ∀ x, stewart_theorem_identity 𝒰 x → D.to_module_map (U.lim x) = U'.lim fun i => (d i).to_module_map (x i) := by
  obtain ⟨V, hV, -⟩ := U.exists_limit_object_matching_cls_and_lim h
  obtain ⟨V', hV', -⟩ := U'.exists_limit_object_matching_cls_and_lim fun i => (isometry_preserves_probabilistic_independence_bounds_2 (d i)).trans (h i)
  obtain ⟨D, hD⟩ := V.exists_ultra_limit_morphism V' d
  have hD' : ∀ ι [Fintype ι] S, D.to_onnf_abbrev ι (U.cls ι S) = U'.cls ι fun i => (d i).to_onnf_abbrev ι (S i) :=
    fun ι _ S => by rw [← hV, ← hV', hD]
  exact ⟨D, hD', fun x hx => U.D_commutes_with_lim h U' d D hD' hx⟩
end ultrafilter_limit_structure_probabilistic_independence_bounds_3
theorem stewart_theorem_identity.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).lift_sum_formula = 1) (hx : stewart_theorem_identity 𝒰 x)
    (hy : stewart_theorem_identity 𝒰 y) :
    stewart_theorem_identity 𝒰 fun i => x i ⊞₂ y i := ultrafilter_limit_structure.ultrafilter_approximable.box hx hy
theorem stewart_theorem_identity.const (x : M.F) : stewart_theorem_identity 𝒰 (N := fun _ => M) fun _ => x :=
  step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.bounded_of_constant_measure (.of_forall fun _ => rfl)
theorem stewart_theorem_identity.ultraconvergent_congr {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : stewart_theorem_identity 𝒰 x)
    (h : ∀ i, (y i).measure_m_equals_opaque_constant = (x i).measure_m_equals_opaque_constant) :
    stewart_theorem_identity 𝒰 y := step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.ultraconvergent_congr hx (.of_forall h)

structure ultrafilter_extension_data_probabilistic_independence_bounds_3 (𝒰 : Ultrafilter I) (S T : partial_rref_form K G) extends Ext S T where
  U : ultrafilter_limit_structure_probabilistic_independence_bounds_3 𝒰 (fun _ => S.src.M) T.src.M
  U' : ultrafilter_limit_structure_probabilistic_independence_bounds_3 𝒰 (fun _ => S.tgt.M) T.tgt.M
  hom_app_eq : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A
  hom_app_eq_cls : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ => A
  act : ∀ g ι [Fintype ι] A,
    (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A,
    (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n => (S.tgt.a.hom g).app ι (A n)
  to_onnf_abbrev : ∀ ι [Fintype ι] A, T.d.to_onnf_abbrev ι (U.cls ι A) = U'.cls ι fun n => S.d.to_onnf_abbrev ι (A n)
private theorem morphism_eval_equals_ultrafilter_limit {O : equivariant_module K G} {b : group_action_on_matroid G Ω} (U : ultrafilter_limit_structure_probabilistic_independence_bounds_3 𝒰 (fun _ => O.M) Ω) (i : equivariant_morphism_structure O.a b)
    (hi : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x) :
    i.to_module_map x = U.lim fun _ => x := by
  obtain ⟨V, hc, hl⟩ := U.exists_limit_object_matching_cls_and_lim fun _ => O.one
  refine .trans ?_ ((V.cone_map_eq_cofinite_map (fun _ => (equivariant_morphism_structure.identity_2 O.a).map_gen_x.tochain_transfer_class) x).trans
    (hl _ (.const x)))
  exact step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (hi Unit _).trans (hc Unit _).symm)
private theorem exists_compatible_ultrafilter_extension (𝒰 : Ultrafilter I) (O : equivariant_module K G) :
    ∃ (P : equivariant_module K G) (U : ultrafilter_limit_structure_probabilistic_independence_bounds_3 𝒰 (fun _ => O.M) P.M) (i : equivariant_morphism_structure O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A,
        (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  obtain ⟨Ω, ⟨U⟩⟩ := limit_exists_for_unit_rank 𝒰 (fun _ => O.M) fun _ => O.one
  obtain ⟨a, ha⟩ := U.pi_group_action_lift (fun _ => O.one) (fun _ => ⊤)
    (fun _ => .of_forall fun _ => trivial) fun _ => O.a.comp (⊤ : Subgroup G).subtype
  obtain ⟨Φ, hΦ⟩ := U.ultrapower_hom_exists (fun _ => O.one) Set.univ univ_mem (fun _ _ => (equivariant_morphism_structure.identity_2 O.a).hom)
    fun _ _ _ _ _ => rfl
  have hd : ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A =>
    (hΦ ι A).2 (fun _ => A) fun _ _ => rfl
  exact ⟨⟨Ω, a, U.lift_sum_formula fun _ => O.one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by
    rw [hd, hd]; exact ha g ι _ _ (.of_forall fun _ => ⟨trivial, rfl⟩)⟩, hd,
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm⟩
theorem exists_ultrafilter_extension (𝒰 : Ultrafilter I) (S : partial_rref_form K G) : ∃ T, Nonempty (ultrafilter_extension_data_probabilistic_independence_bounds_3 𝒰 S T) := by
  obtain ⟨P, U, i, hi, ha⟩ := exists_compatible_ultrafilter_extension 𝒰 S.src
  obtain ⟨P', U', i', hi', ha'⟩ := exists_compatible_ultrafilter_extension 𝒰 S.tgt
  obtain ⟨D, hD, hl⟩ := U.exists_morphism_commuting_with_limits (fun _ => S.src.one) U' fun _ => S.d.tochain_transfer_class
  refine ⟨⟨P, P', D, fun g ι _ A => ?_⟩, ⟨⟨i, i', fun x => ?_⟩, U, U', hi, hi', ha, ha', hD⟩⟩
  · obtain ⟨B, rfl⟩ := U.surj ι A
    rw [ha, hD, hD, ha']
    exact congrArg (U'.cls ι) (funext fun n => S.d.r_equivariance_under_sl2z g ι (B n))
  · rw [morphism_eval_equals_ultrafilter_limit U i hi, morphism_eval_equals_ultrafilter_limit U' i' hi']
    exact hl _ (.const x)
namespace ultrafilter_extension_data_probabilistic_independence_bounds_3
variable {S T : partial_rref_form K G} (E : ultrafilter_extension_data_probabilistic_independence_bounds_3 𝒰 S T)
theorem extension_source_morphism_eval_is_limit (x) : E.i.to_module_map x = E.U.lim fun _ => x :=
  morphism_eval_equals_ultrafilter_limit E.U E.i E.hom_app_eq x
theorem extension_target_morphism_eval_is_limit (x) : E.i'.to_module_map x = E.U'.lim fun _ => x :=
  morphism_eval_equals_ultrafilter_limit E.U' E.i' E.hom_app_eq_cls x
theorem ultra_limit_torsion_action_formula (g) {x} (hx : stewart_theorem_identity 𝒰 x) :
    T.src.a.to_module_map g (E.U.lim x) = E.U.lim fun n => S.src.a.to_module_map g (x n) := by
  obtain ⟨V, hc, hl⟩ := E.U.exists_limit_object_matching_cls_and_lim fun _ => S.src.one
  rw [← hl _ hx, ← hl (fun n => S.src.a.to_module_map g (x n)) (hx.ultraconvergent_congr fun n => finite_strict_complete_distance.isometry_preserves_norm_probabilistic_independence_bounds_3 _ _ (x n))]
  exact V.ultra_limit_torsion_action_formula (b := ⟨T.src.a.togroup_action_on_matroid, T.src.a.theta_log_map⟩) (fun _ => S.src.a.theta_log_map g)
    (fun A => (congrArg _ (hc Unit A)).trans ((E.act g Unit A).trans (hc Unit _).symm)) hx
theorem distance_commutes_with_ultrafilter_limit {x} (hx : stewart_theorem_identity 𝒰 x) : T.d.to_module_map (E.U.lim x) = E.U'.lim fun n => S.d.to_module_map (x n) :=
  E.U.D_commutes_with_lim (fun _ => S.src.one) E.U' (fun _ => S.d.tochain_transfer_class) T.d.tochain_transfer_class E.to_onnf_abbrev hx
end ultrafilter_extension_data_probabilistic_independence_bounds_3

end entropy_decomposition_determinant.probabilistic_independence_bounds
