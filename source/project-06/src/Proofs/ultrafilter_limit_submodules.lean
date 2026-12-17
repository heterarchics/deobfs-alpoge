module

public import Proofs.swap_isometry_equidistant
public import Proofs.dual_module_eventually_fixing
import Proofs.ultrafilter_bounded_approximation
import Proofs.orthogonal_pair_congruence
import Proofs.step_function_structure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {G : Type} [Group G]
def stewart_theorem_identity {I : Type} (𝒰 : Ultrafilter I) {N : I → finite_strict_complete_distance.{0} K} (x : ∀ i, (N i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).is_unit_dilation A) ≤ ε
structure ultrafilter_limit_structure_probabilistic_independence_bounds_2 {I : Type} (𝒰 : Ultrafilter I) (N : I → finite_strict_complete_distance.{0} K) (Ω : finite_strict_complete_distance.{0} K) where
  cls : ∀ (ι : Type) [Fintype ι], (∀ i, (N i).Sub ι) → Ω.Sub ι
  surj : ∀ ι [Fintype ι], Function.Surjective (cls ι)
  lattice_hom_map_inf : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊓ T i) = cls ι S ⊓ cls ι T
  lattice_hom_map_sup : ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊔ T i) = cls ι S ⊔ cls ι T
  ultralimit_map_commutes_with_matrix_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S, cls κ (fun i => (S i).map t) = (cls ι S).map t
  ultralimit_map_commutes_with_matrix_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) S,
    cls ι (fun i => (S i).reindex_T t) = (cls κ S).reindex_T t
  cls_top_eq_top : ∀ ι [Fintype ι], cls ι (fun _ => ⊤) = ⊤
  ultralimit_map_preserves_rank : ∀ ι [Fintype ι] S, finite_strict_complete_distance.log_cubed_bound (cls ι S) = ultrafilter_limit_ennreal 𝒰 fun i => finite_strict_complete_distance.log_cubed_bound (S i)
  lim : (∀ i, (N i).F) → Ω.F
  ultrafilter_limit_step_eq_iInf : ∀ x, stewart_theorem_identity 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i => (x i).step s
variable {I : Type} {𝒰 : Ultrafilter I} {N N' : I → finite_strict_complete_distance.{0} K} {M Ω Ω' : finite_strict_complete_distance.{0} K}
private theorem scalar_mult_preserves_approximability {x : ∀ i, (N i).F} (t : ℝ≥0) (hx : stewart_theorem_identity 𝒰 x) : stewart_theorem_identity 𝒰 fun i => t • x i := by
  obtain rfl | ht := eq_or_ne t 0
  · exact ultrafilter_limit_structure.ultrafilter_approximable.step_constant_implies_bounded (.of_forall fun i => by rw [normed_smul_metric_space.zero_smul']; exact step_function_structure_entropy_decomposition_determinant.zero_at_zero_orthogonal_pair_lattice_steps)
  · intro ε hε
    have pos : (0 : ℝ) < t := by positivity
    obtain ⟨A, hA⟩ := hx (ε / t) (by positivity)
    refine ⟨t * A, hA.mono fun i hi => ?_⟩
    rwa [step_function_structure_entropy_decomposition_determinant.smul_commute_orthogonal_pair_lattice_steps_2 ht, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, ← le_div_iff₀' pos]
private theorem partial_choice_extension {ι : Type} [Fintype ι] (s : Set I) (f : ∀ i ∈ s, (N i).Sub ι) :
    ∃ F : ∀ i, (N i).Sub ι, ∀ i (hi : i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi : i ∈ s then f i hi else ⊥, fun i hi => dite_eq_left hi⟩
theorem existence_of_ultrafilter_limit (𝒰 : Ultrafilter I) (N : I → finite_strict_complete_distance.{0} K) (h : ∀ i, (N i).top_val = 1) :
    ∃ Ω, Nonempty (ultrafilter_limit_structure_probabilistic_independence_bounds_2 𝒰 N Ω) := by
  obtain ⟨Ω, ⟨V⟩⟩ := finite_strict_complete_distance.exists_nonempty_module_structure 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨{
    cls _ _ := V.mk_word
    surj _ _ := V.lifted_map_surjective
    lattice_hom_map_inf _ _ := V.lattice_hom_map_inf
    lattice_hom_map_sup _ _ := V.lattice_hom_map_sup
    ultralimit_map_commutes_with_matrix_map := V.ultralimit_map_commutes_with_matrix_map
    ultralimit_map_commutes_with_matrix_comap := V.ultralimit_map_commutes_with_matrix_comap
    cls_top_eq_top _ _ := V.cls_top_eq_top
    ultralimit_map_preserves_rank _ _ := V.ultralimit_map_preserves_rank
    lim := V.limit_of_bounded_antitone
    ultrafilter_limit_step_eq_iInf _ hx := (V.limit_submodule_lattice_hom Unit).ultrafilter_limit_step_eq_iInf hx }⟩⟩
namespace ultrafilter_limit_structure_probabilistic_independence_bounds_2
variable (U : ultrafilter_limit_structure_probabilistic_independence_bounds_2 𝒰 N Ω) (h : ∀ i, (N i).top_val = 1)
theorem cls_bot_eq_bot (ι : Type) [Fintype ι] : U.cls ι (fun _ => ⊥) = ⊥ :=
  valued_complete_lattice.val_nonpos_eq_bot (by simp only [finite_strict_complete_distance.val_unfold, U.ultralimit_map_preserves_rank, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, ultrafilter_limit_constant, le_refl])
private theorem cls_is_natural_transformation : ∃ φ : (matroid_structure_entropy_decomposition_determinant_2.Sub_prod fun i => (N i).tomatroid_structure_entropy_decomposition_determinant_2).Hom Ω.tomatroid_structure_entropy_decomposition_determinant_2,
    ∀ ι [Fintype ι] S, φ.app ι (matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule S) = U.cls ι S := by
  choose π hπ using fun i => matroid_structure_entropy_decomposition_determinant_2.piLift_proj (N := fun i => (N i).tomatroid_structure_entropy_decomposition_determinant_2) i
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι fun i => (π i).app ι A, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩,
    fun t A => ?_, fun t A => ?_⟩, fun ι _ S => congrArg _ (funext fun i => hπ i ι S)⟩
  · exact (congrArg _ (funext fun i => (π i).hom_map_sup_hom_submodule_lattice_action_2 A B)).trans (U.lattice_hom_map_sup ι _ _)
  · exact (congrArg _ (funext fun i => (π i).hom_map_inf_hom_submodule_lattice_action_2 A B)).trans (U.lattice_hom_map_inf ι _ _)
  · exact (congrArg _ (funext fun i => (π i).hom_map_top_hom_submodule_lattice_action_2)).trans (U.cls_top_eq_top ι)
  · exact (congrArg _ (funext fun i => (π i).hom_map_bot_hom_submodule_lattice_action_2)).trans (U.cls_bot_eq_bot ι)
  · exact (congrArg _ (funext fun i => (π i).graded_component_homomorphism_compat t A)).trans (U.ultralimit_map_commutes_with_matrix_map t _)
  · exact (congrArg _ (funext fun i => (π i).reindex_t_app t A)).trans (U.ultralimit_map_commutes_with_matrix_comap t _)
include h in
theorem cls_and_lim_compatible_with : ∃ V : finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 N Ω, (∀ ι [Fintype ι] S, V.mk_word S = U.cls ι S) ∧
    ∀ x, stewart_theorem_identity 𝒰 x → V.limit_of_bounded_antitone x = U.lim x := by
  obtain ⟨φ, hφ⟩ := U.cls_is_natural_transformation
  let V : finite_strict_complete_distance.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 N Ω :=
    { hom := φ
      surj ι _ A := let ⟨S, hS⟩ := U.surj ι A; ⟨matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule S, (hφ ι S).trans hS⟩
      log_cubed_bound_app ι _ S A hA := by
        rw [show A = matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_algebraic_endomorphism_submodule S from matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => (hA x).trans matroid_structure_entropy_decomposition_determinant_2.pi_submodule_lift_membership_algebraic_endomorphism_submodule.symm, hφ, U.ultralimit_map_preserves_rank]
      bdd := ⟨1, .of_forall fun i => (h i).le⟩ }
  refine ⟨V, hφ, fun x hx => step_function_structure_entropy_decomposition_determinant.ext (funext fun t => ?_)⟩
  rw [U.ultrafilter_limit_step_eq_iInf x hx, (V.limit_submodule_lattice_hom Unit).ultrafilter_limit_step_eq_iInf hx]
  exact biInf_congr fun s _ => hφ Unit _
include U h
theorem top_val : Ω.top_val = 1 := by
  obtain ⟨V, -⟩ := U.cls_and_lim_compatible_with h
  exact tendsto_nhds_unique V.rank_tendsto_limit (tendsto_const_nhds.congr fun i => (h i).symm)
theorem inner_product_tendsto {x y} (hx : stewart_theorem_identity 𝒰 x) (hy : stewart_theorem_identity 𝒰 y) :
    Tendsto (fun i => inner_product_form (x i) (y i)) 𝒰 (𝓝 (inner_product_form (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.cls_and_lim_compatible_with h
  rw [← lim x hx, ← lim y hy]
  exact (V.limit_submodule_lattice_hom Unit).inner_product_tendsto hx hy
theorem distance_tendsto {x y} (hx : stewart_theorem_identity 𝒰 x) (hy : stewart_theorem_identity 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.cls_and_lim_compatible_with h
  rw [← lim x hx, ← lim y hy]
  exact (V.limit_submodule_lattice_hom Unit).distance_tendsto hx hy
theorem norm_tendsto {x} (hx : stewart_theorem_identity 𝒰 x) : Tendsto (fun i => (x i).step_mean) 𝒰 (𝓝 (U.lim x).step_mean) := by
  obtain ⟨V, -, lim⟩ := U.cls_and_lim_compatible_with h
  rw [← lim x hx]
  exact (V.limit_submodule_lattice_hom Unit).norm_tendsto hx
theorem ultrafilter_limit_add {x y} (hx : stewart_theorem_identity 𝒰 x) (hy : stewart_theorem_identity 𝒰 y) : U.lim (fun i => x i ⊞₂ y i) = U.lim x ⊞₂ U.lim y := by
  obtain ⟨V, -, lim⟩ := U.cls_and_lim_compatible_with h
  obtain ⟨kernel_trivial_on_subspace, e⟩ := (V.limit_submodule_lattice_hom Unit).ultrafilter_limit_add hx hy
  rwa [← lim x hx, ← lim y hy, ← lim _ kernel_trivial_on_subspace]
theorem ultralim_smul (t : ℝ≥0) {x} (hx : stewart_theorem_identity 𝒰 x) : U.lim (fun i => t • x i) = t • U.lim x := by
  obtain ⟨V, -, lim⟩ := U.cls_and_lim_compatible_with h
  obtain ⟨kernel_trivial_on_subspace, e⟩ := (V.limit_submodule_lattice_hom Unit).ultralim_smul hx (tendsto_const_nhds (x := t))
  rwa [← lim x hx, ← lim _ kernel_trivial_on_subspace]
theorem ultralim_val_commutes (A : ℝ≥0) {x} (hx : stewart_theorem_identity 𝒰 x) : U.lim (fun i => (x i).is_unit_dilation A) = (U.lim x).is_unit_dilation A := by
  obtain ⟨V, -, lim⟩ := U.cls_and_lim_compatible_with h
  rw [← lim x hx, ← lim _ (ultrafilter_limit_structure.ultrafilter_approximable.step_constant_implies_bounded (.of_forall fun i => step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support (x i) A))]
  exact (V.limit_submodule_lattice_hom Unit).ultralim_val_commutes hx A
private theorem ultralim_preserved {x : ℕ → ∀ i, (N i).F} (hx : ∀ n, stewart_theorem_identity 𝒰 (x n)) (n : ℕ) :
    stewart_theorem_identity 𝒰 (fun i => iterative_convex_combination (fun k => x k i) n) ∧
      U.lim (fun i => iterative_convex_combination (fun k => x k i) n) = iterative_convex_combination (fun k => U.lim (x k)) n := by
  induction n with
  | zero => exact ⟨hx 0, rfl⟩
  | succ n ih =>
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    simp only [iterative_convex_combination, convex_combo_eq_nnnreal_smul _ _ ht]
    refine ⟨ultrafilter_limit_structure.ultrafilter_approximable.box (scalar_mult_preserves_approximability _ ih.1) (scalar_mult_preserves_approximability _ (hx _)), ?_⟩
    rw [U.ultrafilter_limit_add h (scalar_mult_preserves_approximability _ ih.1) (scalar_mult_preserves_approximability _ (hx _)), U.ultralim_smul h _ ih.1, U.ultralim_smul h _ (hx _), ih.2]
theorem ultralim_commutes {x : ℕ → ∀ i, (N i).F} (hx : stewart_theorem_identity 𝒰 (x 0)) (he : ∀ i, swap_isometry_property fun n => x n i)
    (hl : ∀ n i, (x n i).C_measure_equals = (x 0 i).C_measure_equals) (coroot_commutes_with_other_e : swap_isometry_property fun n => U.lim (x n)) :
    stewart_theorem_identity 𝒰 (fun i => swap_limit fun n => x n i) ∧ U.lim (fun i => swap_limit fun n => x n i) = swap_limit fun n => U.lim (x n) := by
  have mean := U.ultralim_preserved h fun n => step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.bounded_respects hx (.of_forall (hl n))
  obtain ⟨V, -, -⟩ := U.cls_and_lim_compatible_with h
  obtain ⟨B, hB⟩ := (((V.limit_submodule_lattice_hom Unit).tendsto_evaluation_at_limit hx).pow 2).isBoundedUnder_le
  have error_bound_expression_approximation_error_bounds_3_3 : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I),
      dist (iterative_convex_combination (fun k => x k i) n) (swap_limit fun k => x k i) ≤ √(B / (n + 1)) := fun n => by
    filter_upwards [eventually_map.1 hB] with i hi
    refine Real.le_sqrt_of_sq_le (((he i).canonical_approx_convergence_bound n).trans ?_)
    gcongr
    linarith [(he i).dist_limit_sq_identity 0, sq_nonneg (poly_resultant (swap_limit fun k => x k i))]
  have small : Tendsto (fun n : ℕ => √(B / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  have kernel_trivial_on_subspace : stewart_theorem_identity 𝒰 fun i => swap_limit fun n => x n i := step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.approximable_implies_cauchy fun ε hε => by
    obtain ⟨n, hn⟩ := (small.eventually (eventually_le_nhds hε)).exists
    exact ⟨_, (mean n).1, (error_bound_expression_approximation_error_bounds_3_3 n).mono fun i hi => (dist_comm _ _).trans_le (hi.trans hn)⟩
  refine ⟨kernel_trivial_on_subspace, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) coroot_commutes_with_other_e.density_is_limit⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) small
  rw [← (mean n).2]
  exact le_of_tendsto (U.distance_tendsto h (mean n).1 kernel_trivial_on_subspace) (error_bound_expression_approximation_error_bounds_3_3 n)
theorem exists_action_lift (Γ : I → Subgroup G) (hΓ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ Γ i) (b : ∀ i, group_action_on_matroid (Γ i) (N i)) :
    ∃ a : group_action_on_matroid G Ω, ∀ g ι [Fintype ι] (S T : ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰 : Filter I), ∃ hg : g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  classical
  obtain ⟨V, cls, -⟩ := U.cls_and_lim_compatible_with h
  simp only [← cls]
  obtain ⟨B, hB⟩ := V.exists_action_lift (G := fun i => Γ i) fun i => ⟨(b i).togroup_action_on_matroid, (b i).log_cubed_bound⟩
  have germ : ∀ {σ τ : ∀ i, Γ i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := V.lifted_map_surjective S
    rw [hB, hB]
    exact V.mk_word_eq_of_eq (e.mono fun i hi => by rw [hi])
  let π : G → ∀ i, Γ i := fun g i => if hg : g ∈ Γ i then ⟨g, hg⟩ else 1
  have hπ : ∀ g i (hg : g ∈ Γ i), π g i = ⟨g, hg⟩ := fun g i hg => dite_eq_left hg
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.log_cubed_bound (π g)⟩,
    fun g ι _ S T e => ?_⟩
  · exact (germ (.of_forall fun i => hπ 1 i (one_mem _)) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hΓ g, hΓ g'] with i h₁ h₂
    rw [Pi.mul_apply, hπ g i h₁, hπ g' i h₂, hπ _ i (mul_mem h₁ h₂)]
    rfl
  · refine (V.mk_word_eq_of_eq ?_).trans (hB (π g) ι S).symm
    filter_upwards [e] with i ⟨hg, hi⟩
    rw [hi, hπ g i hg]
theorem morphism_preserves_relation (s : Set I) (hs : s ∈ 𝒰) (d : ∀ i ∈ s, finite_strict_complete_distance.submodule_morphism M (N i)) :
    ∃ D : finite_strict_complete_distance.submodule_morphism M Ω, (∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι),
        (∀ i (hi : i ∈ s), T i = (d i hi).full_step_window_sub ι S) → D.full_step_window_sub ι S = U.cls ι T) ∧
      ∀ (x : M.F) (y : ∀ i, (N i).F), (∀ i (hi : i ∈ s), y i = (d i hi).to_module_map x) →
        stewart_theorem_identity 𝒰 y ∧ D.to_module_map x = U.lim y := by
  obtain ⟨V, cls, -⟩ := U.cls_and_lim_compatible_with h
  have le : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i ≤ T i) → V.mk_word S ≤ V.mk_word T := fun e =>
    inf_eq_left.1 ((V.lattice_hom_map_inf _ _).symm.trans (V.mk_word_eq_of_eq (mem_of_superset hs fun i hi => inf_eq_left.2 (e i hi))))
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.mk_word S = V.mk_word T := fun e =>
    V.mk_word_eq_of_eq (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => partial_choice_extension s fun i hi => (d i hi).full_step_window_sub ι A
  let D : finite_strict_complete_distance.submodule_morphism M Ω :=
    { full_step_window_sub ι _ := ⟨fun A => V.mk_word (F ι A), fun A B hAB => le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact ((d i hi).full_step_window_sub ι).mono hAB⟩
      length_preserved_by_graded ι _ A := (V.ultralimit_map_preserves_rank _).trans ((ultrafilter_limit_congr_entropy_decomposition_determinant_2 (mem_of_superset hs fun i hi => by
        rw [Set.mem_ofPred_eq, hF _ _ i hi, (d i hi).length_preserved_by_graded])).trans (ultrafilter_limit_constant _))
      map_top_is_top ι _ := (eq fun i hi => (hF _ _ i hi).trans ((d i hi).map_top_is_top ι)).trans V.cls_top_eq_top
      map_le t A := (V.ultralimit_map_commutes_with_matrix_map t _).ge.trans (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).map_le t A)
      le_comap t B := (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).le_comap t B).trans (V.ultralimit_map_commutes_with_matrix_comap t _).le
      mul_commutes_graded_component_idempotent_decomposition_3 A B := (eq fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi, hF _ _ i hi, (d i hi).mul_commutes_graded_component_idempotent_decomposition_3]).trans (V.ultralimit_map_commutes_with_pairing _ _) }
  have full_step_window_sub : ∀ ι [Fintype ι] (S : M.Sub ι) (T : ∀ i, (N i).Sub ι), (∀ i (hi : i ∈ s), T i = (d i hi).full_step_window_sub ι S) →
      D.full_step_window_sub ι S = U.cls ι T := fun ι _ S T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)
  refine ⟨D, full_step_window_sub, fun x y e => ?_⟩
  have kernel_trivial_on_subspace : stewart_theorem_identity 𝒰 y := step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.constant_measure_implies_cauchy (μ := x.C_measure_equals) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, d_map_snd])
  refine ⟨kernel_trivial_on_subspace, step_function_structure_entropy_decomposition_determinant.ext (funext fun t => ?_)⟩
  rw [U.ultrafilter_limit_step_eq_iInf y kernel_trivial_on_subspace, (D.to_module_map x).left]
  exact biInf_congr fun r _ => full_step_window_sub Unit (x.step r) _ fun i hi => by rw [e i hi]; rfl
theorem ultraproduct_hom_extension (s : Set I) (hs : s ∈ 𝒰) (φ : ∀ i ∈ s, M.tomatroid_structure_entropy_decomposition_determinant_2.Hom (N i).tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ i hi ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := N i) ((φ i hi).app ι S) = finite_strict_complete_distance.log_cubed_bound S) :
    ∃ Φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom Ω.tomatroid_structure_entropy_decomposition_determinant_2, ∀ ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := Ω) (Φ.app ι S) = finite_strict_complete_distance.log_cubed_bound S ∧
      ∀ T : ∀ i, (N i).Sub ι, (∀ i (hi : i ∈ s), T i = (φ i hi).app ι S) → Φ.app ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.cls_and_lim_compatible_with h
  have eq : ∀ {ι} [Fintype ι] {S T : ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.mk_word S = V.mk_word T := fun e =>
    V.mk_word_eq_of_eq (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A : M.Sub ι) => partial_choice_extension (N := N) s fun i hi => (φ i hi).app ι A
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => V.mk_word (F ι A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => ⟨?_, fun T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)⟩⟩
  · exact (eq fun i hi => by simp only [Pi.sup_apply, hF _ _ i hi, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_sup_hom_submodule_lattice_action_2]).trans (V.lattice_hom_map_sup _ _)
  · exact (eq fun i hi => by simp only [Pi.inf_apply, hF _ _ i hi, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_inf_hom_submodule_lattice_action_2]).trans (V.lattice_hom_map_inf _ _)
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).hom_map_top_hom_submodule_lattice_action_2).trans V.cls_top_eq_top
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).hom_map_bot_hom_submodule_lattice_action_2).trans V.cls_bot_eq_bot
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).graded_component_homomorphism_compat]).trans (V.ultralimit_map_commutes_with_matrix_map t _)
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).reindex_t_app]).trans (V.ultralimit_map_commutes_with_matrix_comap t _)
  · exact (V.ultralimit_map_preserves_rank _).trans ((ultrafilter_limit_congr_entropy_decomposition_determinant_2 (mem_of_superset hs fun i hi => by
      rw [Set.mem_ofPred_eq, hF _ _ i hi, hφ])).trans (ultrafilter_limit_constant _))
private theorem embedding_preserves_ultralimit (U' : ultrafilter_limit_structure_probabilistic_independence_bounds_2 𝒰 N' Ω') (d : ∀ i, finite_strict_complete_distance.submodule_morphism (N i) (N' i)) (D : finite_strict_complete_distance.submodule_morphism Ω Ω')
    (hD : ∀ ι [Fintype ι] S, D.full_step_window_sub ι (U.cls ι S) = U'.cls ι fun i => (d i).full_step_window_sub ι (S i)) {x} (hx : stewart_theorem_identity 𝒰 x) :
    D.to_module_map (U.lim x) = U'.lim fun i => (d i).to_module_map (x i) := by
  obtain ⟨V, cls, lim⟩ := U.cls_and_lim_compatible_with h
  obtain ⟨V', cls', lim'⟩ := U'.cls_and_lim_compatible_with fun i => (submodule_invariant_field (d i)).trans (h i)
  rw [← lim x hx, ← lim' _ (step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.bounded_respects hx (.of_forall fun i => d_map_snd (d i) (x i)))]
  exact V.embedding_preserves_ultralimit V' d (fun ι _ S => by rw [cls, cls', hD]) hx
theorem embedding_ultraproduct_exists (U' : ultrafilter_limit_structure_probabilistic_independence_bounds_2 𝒰 N' Ω') (d : ∀ i, finite_strict_complete_distance.submodule_morphism (N i) (N' i)) :
    ∃ D : finite_strict_complete_distance.submodule_morphism Ω Ω', (∀ ι [Fintype ι] S, D.full_step_window_sub ι (U.cls ι S) = U'.cls ι fun i => (d i).full_step_window_sub ι (S i)) ∧
      ∀ x, stewart_theorem_identity 𝒰 x → D.to_module_map (U.lim x) = U'.lim fun i => (d i).to_module_map (x i) := by
  obtain ⟨V, cls, -⟩ := U.cls_and_lim_compatible_with h
  obtain ⟨V', cls', -⟩ := U'.cls_and_lim_compatible_with fun i => (submodule_invariant_field (d i)).trans (h i)
  obtain ⟨D, hD⟩ := V.morphism_preserves_relation V' d
  simp only [cls, cls'] at hD
  exact ⟨D, hD, fun x hx => U.embedding_preserves_ultralimit h U' d D hD hx⟩
end ultrafilter_limit_structure_probabilistic_independence_bounds_2
theorem stewart_theorem_identity.box {x y : ∀ i, (N i).F} (_h : ∀ i, (N i).top_val = 1) (hx : stewart_theorem_identity 𝒰 x) (hy : stewart_theorem_identity 𝒰 y) :
    stewart_theorem_identity 𝒰 fun i => x i ⊞₂ y i := ultrafilter_limit_structure.ultrafilter_approximable.box hx hy
theorem stewart_theorem_identity.const (x : M.F) : stewart_theorem_identity 𝒰 (N := fun _ => M) fun _ => x :=
  step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.constant_measure_implies_cauchy (.of_forall fun _ => rfl)
theorem stewart_theorem_identity.bounded_respects {x : ∀ i, (N i).F} {y : ∀ i, (N' i).F} (hx : stewart_theorem_identity 𝒰 x) (h : ∀ i, (y i).C_measure_equals = (x i).C_measure_equals) :
    stewart_theorem_identity 𝒰 y := step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.bounded_respects hx (.of_forall h)

structure ultrafilter_extension_data_probabilistic_independence_bounds_2 (𝒰 : Ultrafilter I) (S T : partial_rref_form K G) extends Ext S T where
  U : ultrafilter_limit_structure_probabilistic_independence_bounds_2 𝒰 (fun _ => S.src.M) T.src.M
  U' : ultrafilter_limit_structure_probabilistic_independence_bounds_2 𝒰 (fun _ => S.tgt.M) T.tgt.M
  hom_app_eq : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A
  hom_app_eq_cls : ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ => A
  act : ∀ g ι [Fintype ι] A, (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (S.src.a.hom g).app ι (A n)
  act' : ∀ g ι [Fintype ι] A, (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n => (S.tgt.a.hom g).app ι (A n)
  full_step_window_sub : ∀ ι [Fintype ι] A, T.d.full_step_window_sub ι (U.cls ι A) = U'.cls ι fun n => S.d.full_step_window_sub ι (A n)
private theorem embedding_map_is_ultralimit_const {O : equivariant_module K G} {b : group_action_on_matroid G Ω} (U : ultrafilter_limit_structure_probabilistic_independence_bounds_2 𝒰 (fun _ => O.M) Ω) (i : group_compatible_matroid_morphism O.a b)
    (hi : ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x) : i.to_module_map x = U.lim fun _ => x := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun t => ?_)
  rw [U.ultrafilter_limit_step_eq_iInf _ (stewart_theorem_identity.const x), (i.to_module_map x).left]
  exact biInf_congr fun r _ => hi Unit _
private theorem ultraproduct_object_exists (𝒰 : Ultrafilter I) (O : equivariant_module K G) :
    ∃ (P : equivariant_module K G) (U : ultrafilter_limit_structure_probabilistic_independence_bounds_2 𝒰 (fun _ => O.M) P.M) (i : group_compatible_matroid_morphism O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  have one : ∀ _ : I, O.M.top_val = 1 := fun _ => O.one
  obtain ⟨Ω, ⟨U⟩⟩ := existence_of_ultrafilter_limit 𝒰 (fun _ => O.M) one
  obtain ⟨a, ha⟩ := U.exists_action_lift one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun _ => O.a.comp (Subgroup.subtype ⊤)
  have act : ∀ g ι [Fintype ι] A, (a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) :=
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm
  obtain ⟨Φ, hΦ⟩ := U.ultraproduct_hom_extension one Set.univ univ_mem (fun _ _ => matroid_structure_entropy_decomposition_determinant_2.Hom.to_nnreal_instance _) fun _ _ _ _ _ => rfl
  have diag : ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A => (hΦ ι A).2 _ fun _ _ => rfl
  exact ⟨⟨Ω, a, U.top_val one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by rw [diag, diag, act]⟩, diag, act⟩
theorem ultrafilter_extension_exists (𝒰 : Ultrafilter I) (S : partial_rref_form K G) : ∃ T, Nonempty (ultrafilter_extension_data_probabilistic_independence_bounds_2 𝒰 S T) := by
  obtain ⟨P, U, i, diag, act⟩ := ultraproduct_object_exists 𝒰 S.src
  obtain ⟨P', U', i', diagonalizable_from_separable_polynomial, act'⟩ := ultraproduct_object_exists 𝒰 S.tgt
  obtain ⟨D, full_step_window_sub, to_module_map⟩ := U.embedding_ultraproduct_exists (fun _ => S.src.one) U' fun _ => S.d.tosubmodule_morphism
  have r_equivariance_under_sl2z : ∀ g ι [Fintype ι] A, D.full_step_window_sub ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.full_step_window_sub ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [act, act', full_step_window_sub, S.d.r_equivariance_under_sl2z]
  refine ⟨⟨P, P', ⟨D, r_equivariance_under_sl2z⟩⟩, ⟨⟨⟨i, i', fun x => ?_⟩, U, U', diag, diagonalizable_from_separable_polynomial, act, act', full_step_window_sub⟩⟩⟩
  rw [embedding_map_is_ultralimit_const U i diag, embedding_map_is_ultralimit_const U' i' diagonalizable_from_separable_polynomial]
  exact to_module_map _ (stewart_theorem_identity.const x)
namespace ultrafilter_extension_data_probabilistic_independence_bounds_2
variable {S T : partial_rref_form K G} (E : ultrafilter_extension_data_probabilistic_independence_bounds_2 𝒰 S T)
theorem constant_seq_limit_eq_embedding_i (x) : E.i.to_module_map x = E.U.lim fun _ => x := embedding_map_is_ultralimit_const E.U E.i E.hom_app_eq x
theorem constant_seq_limit_eq_embedding_i_prime (x) : E.i'.to_module_map x = E.U'.lim fun _ => x := embedding_map_is_ultralimit_const E.U' E.i' E.hom_app_eq_cls x
theorem map_commutes_with_ultrafilter_limit (g) {x} (hx : stewart_theorem_identity 𝒰 x) : T.src.a.to_module_map g (E.U.lim x) = E.U.lim fun n => S.src.a.to_module_map g (x n) := by
  obtain ⟨V, cls, lim⟩ := E.U.cls_and_lim_compatible_with fun _ => S.src.one
  rw [← lim x hx, ← lim (fun n => S.src.a.to_module_map g (x n)) (hx.bounded_respects fun n => finite_strict_complete_distance.map_preserves_first_component _ _ (x n))]
  exact V.map_commutes_with_ultrafilter_limit (b := ⟨T.src.a.togroup_action_on_matroid, T.src.a.log_cubed_bound⟩) (fun _ => S.src.a.log_cubed_bound g)
    (fun A => by rw [cls, cls]; exact E.act g Unit A) hx
theorem distance_commutes_with_ultrafilter_limit {x} (hx : stewart_theorem_identity 𝒰 x) : T.d.to_module_map (E.U.lim x) = E.U'.lim fun n => S.d.to_module_map (x n) :=
  E.U.embedding_preserves_ultralimit (fun _ => S.src.one) E.U' (fun _ => S.d.tosubmodule_morphism) T.d.tosubmodule_morphism E.full_step_window_sub hx
end ultrafilter_extension_data_probabilistic_independence_bounds_2

end entropy_decomposition_determinant.probabilistic_independence_bounds
