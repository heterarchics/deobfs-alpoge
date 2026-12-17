import Proofs.hahn_series_algebra_map
import Proofs.laurent_pole_approximation

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace implication_chain_h_holds

open bounded_height_framework.height_bound_conjectures_2

section Splitting
variable {E B ι : Type*} [TopologicalSpace E] [TopologicalSpace B] {q : E → B} {O : Set B}
  {σ : ι → B → E}

structure tale_covering_structure (q : E → B) (O : Set B) (σ : ι → B → E) : Prop where
  isOpen : IsOpen O
  continuousOn_proj : ContinuousOn q (q ⁻¹' O)
  continuousOn : ∀ i, ContinuousOn (σ i) O
  isOpen_image : ∀ i, IsOpen (σ i '' O)
  bijOn : ∀ b ∈ O, BijOn (fun i => σ i b) univ (q ⁻¹' {b})

theorem tale_covering_structure.local_section_left_inverse (h : tale_covering_structure q O σ) (i : ι) {b : B} (hb : b ∈ O) :
    q (σ i b) = b :=
  (h.bijOn b hb).mapsTo (mem_univ i)

theorem tale_covering_structure.preimage_eq_union_of_sections (h : tale_covering_structure q O σ) : q ⁻¹' O = ⋃ i, σ i '' O := by
  ext x
  simp only [mem_preimage, mem_iUnion, mem_image]
  constructor
  · intro hx
    obtain ⟨i, -, hi⟩ := (h.bijOn _ hx).surjOn (show x ∈ q ⁻¹' {q x} from rfl)
    exact ⟨i, q x, hx, hi⟩
  · rintro ⟨i, b, hb, rfl⟩
    rwa [h.local_section_left_inverse i hb]

theorem tale_covering_structure.image_of_open_under_sigma_is_open (h : tale_covering_structure q O σ) (i : ι) {O' : Set B}
    (h_comap_bound : IsOpen O') (hs : O' ⊆ O) : IsOpen (σ i '' O') := by
  have e : σ i '' O' = σ i '' O ∩ q ⁻¹' O' := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hs hb, rfl⟩, by rwa [mem_preimage, h.local_section_left_inverse i (hs hb)]⟩
    · rintro ⟨⟨b, hb, rfl⟩, hx⟩
      exact ⟨b, by rwa [mem_preimage, h.local_section_left_inverse i hb] at hx, rfl⟩
  rw [e]
  refine (h.continuousOn_proj.mono ?_).isOpen_inter_preimage (h.isOpen_image i) h_comap_bound
  rw [h.preimage_eq_union_of_sections]
  exact subset_iUnion (fun i => σ i '' O) i

theorem tale_covering_structure.fiber_is_evenly_covered_tale_etale_covering_fubini (h : tale_covering_structure q O σ) {b : B} (hb : b ∈ O) :
    IsEvenlyCovered q b (q ⁻¹' {b}) := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hmem (z : O × ι) : σ z.2 z.1 ∈ q ⁻¹' O := by
    rw [mem_preimage, h.local_section_left_inverse z.2 z.1.2]
    exact z.1.2
  let G : O × ι → q ⁻¹' O := fun z => ⟨σ z.2 z.1, hmem z⟩
  have hbij : Function.Bijective G := by
    constructor
    · rintro ⟨⟨c, hc⟩, i⟩ ⟨⟨c', hc'⟩, j⟩ e
      have e' : σ i c = σ j c' := congrArg Subtype.val e
      obtain rfl : c = c' := by rw [← h.local_section_left_inverse i hc, e', h.local_section_left_inverse j hc']
      rw [(h.bijOn c hc).injOn (mem_univ i) (mem_univ j) e']
    · rintro ⟨x, hx⟩
      obtain ⟨i, -, hi⟩ := (h.bijOn _ hx).surjOn (show x ∈ q ⁻¹' {q x} from rfl)
      exact ⟨(⟨q x, hx⟩, i), Subtype.ext hi⟩
  have hcont : Continuous G := by
    refine Continuous.subtype_mk (continuous_prod_of_discrete_right.mpr fun i => ?_) _
    exact continuousOn_iff_continuous_domRestrict.mp (h.continuousOn i)
  have hopen : IsOpenMap G := by
    refine isOpenMap_prod_of_discrete_right.mpr fun i V hV => ?_
    have e : (fun c : O => G (c, i)) '' V = Subtype.val ⁻¹' (σ i '' (Subtype.val '' V)) := by
      ext x
      simp only [mem_image, mem_preimage, exists_exists_and_eq_and, G, Subtype.ext_iff]
    rw [e]
    exact (h.image_of_open_under_sigma_is_open i (h.isOpen.isOpenMap_subtype_val V hV)
      (Subtype.coe_image_subset O V)).preimage continuous_subtype_val
  let H : O × ι ≃ₜ q ⁻¹' O := (Equiv.ofBijective G hbij).toHomeomorphOfContinuousOpen hcont hopen
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ι)
    ⟨inferInstance, O, hb, h.isOpen, ?_, H.symm, fun x => ?_⟩
  · rw [h.preimage_eq_union_of_sections]
    exact isOpen_iUnion h.isOpen_image
  · obtain ⟨z, rfl⟩ := H.surjective x
    rw [H.symm_apply_apply]
    exact (h.local_section_left_inverse z.2 z.1.2).symm

end Splitting


theorem chart_data_implies_manifold_structure {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} (hΔ : U.Δ ≠ 0)
    (sym_implies : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) (hp : ContinuousOn U.p U.Ω)
    (h : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∃ (ι : Type) (_ : Finite ι) (O : Set (lifting_data_valuation_ring_axioms n))
      (σ : ι → lifting_data_valuation_ring_axioms n → X), IsOpen O ∧ ξ ∈ O ∧ (∀ i, U.local_section O (σ i)) ∧
        (∀ i, ∀ ζ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ i ζ), σ i (U.p x) = x) ∧
        ∀ ζ ∈ O, BijOn (fun i => σ i ζ) univ (U.fiber_of_p ζ)) : U.valid_branch_chart := by
  classical
  have hc : Continuous (U.Ω.domRestrict U.p) := continuousOn_iff_continuous_domRestrict.mp hp
  refine ⟨hΔ, sym_implies, fun ξ hξ => ?_, fun ξ => ?_⟩
  · obtain ⟨ι, -, O, σ, hO, h_ball_exists, hs, hinv, hb⟩ := h ξ hξ
    let τ : ι → lifting_data_valuation_ring_axioms n → U.Ω := fun i ζ =>
      if hζ : ζ ∈ O then ⟨σ i ζ, ((hs i).2.2 ζ hζ).1⟩ else ⟨σ i ξ, ((hs i).2.2 ξ h_ball_exists).1⟩
    have hτ (i : ι) {ζ : lifting_data_valuation_ring_axioms n} (hζ : ζ ∈ O) : (τ i ζ : X) = σ i ζ :=
      congrArg Subtype.val (dite_eq_left hζ)
    refine tale_covering_structure.fiber_is_evenly_covered_tale_etale_covering_fubini (σ := τ) ⟨hO, hc.continuousOn, fun i => ?_, fun i => ?_,
      fun ζ hζ => ⟨fun i _ => ?_, fun i _ k _ e => ?_, fun x hx => ?_⟩⟩ h_ball_exists
    · exact IsInducing.subtypeVal.continuousOn_iff.mpr ((hs i).2.1.congr fun ζ hζ => hτ i hζ)
    · rw [isOpen_iff_mem_nhds]
      rintro _ ⟨ζ, hζ, rfl⟩
      have h₁ := hinv i ζ hζ
      rw [← hτ i hζ, nhdsWithin_eq_map_subtype_coe (τ i ζ).2, eventually_map] at h₁
      have h₂ : U.Ω.domRestrict U.p (τ i ζ) ∈ O := by
        change U.p (τ i ζ) ∈ O
        rwa [hτ i hζ, ((hs i).2.2 ζ hζ).2]
      filter_upwards [h₁, hc.continuousAt.preimage_mem_nhds (hO.mem_nhds h₂)] with x e hx
      exact ⟨U.p x, hx, Subtype.ext ((hτ i hx).trans e)⟩
    · change U.p (τ i ζ) = ζ
      rw [hτ i hζ, ((hs i).2.2 ζ hζ).2]
    · exact (hb ζ hζ).injOn (mem_univ i) (mem_univ k)
        ((hτ i hζ).symm.trans ((congrArg Subtype.val e).trans (hτ k hζ)))
    · obtain ⟨i, -, hi⟩ := (hb ζ hζ).surjOn (show x.1 ∈ U.fiber_of_p ζ from ⟨x.2, hx⟩)
      exact ⟨i, mem_univ i, Subtype.ext ((hτ i hζ).trans hi)⟩
  · by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
    · refine (finite_empty).subset fun x hx => sym_implies x hx.1 ?_
      rwa [(hx.2 : U.p x = ξ)]
    · obtain ⟨ι, _, O, σ, -, h_ball_exists, -, -, hb⟩ := h ξ hξ
      rw [← (hb ξ h_ball_exists).image_eq]
      exact finite_univ.image _

theorem eval_aeval_commute_matrix_quadratic_forms {σ τ : Type} (v : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval v (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

theorem valuation_subring_is_finite_place {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (v : lifting_data_valuation_ring_axioms n)
    (frame_derivative_formula : MvPolynomial.eval v P ≠ 0) : ∃ r > 0, ball v r ⊆ {w | MvPolynomial.eval w P ≠ 0} :=
  Metric.isOpen_iff.mp (isOpen_ne_fun (MvPolynomial.continuous_eval P) continuous_const) v frame_derivative_formula

theorem univariate_function_constant {X : Type} (f : X → lifting_data_valuation_ring_axioms 1) (x : X) : f x = fun _ => f x 0 := by
  funext i
  rw [Subsingleton.elim i 0]

variable {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y] {C : structure_with_polynomial_data B 1} {T : structure_with_polynomial_data Y 2}
  {q : Y → B}

theorem projection_decomposition_tale_etale_covering_fubini (hS : valid_fibration_data C T q) {y : Y} (hy : y ∈ T.Ω) : T.p y = ![C.p (q y) 0, T.p y 1] := by
  funext i
  fin_cases i
  · exact (hS.2.2.2.1 y hy).2
  · rfl

theorem discriminant_evaluation_formula (x : B) (ζ : lifting_data_valuation_ring_axioms 1) :
    MvPolynomial.eval ζ (fiber_construction_hahn_series_approximation C T q x).Δ = MvPolynomial.eval ![C.p x 0, ζ 0] T.Δ := by
  simp only [fiber_construction_hahn_series_approximation]
  rw [eval_aeval_commute_matrix_quadratic_forms]
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  fin_cases i <;> simp

theorem product_discriminant_evaluation (F : structure_with_polynomial_data Y 1) (N : ℕ) (ζ : lifting_data_valuation_ring_axioms N) :
    MvPolynomial.eval ζ (omega_tprod F N).Δ = ∏ j, MvPolynomial.eval (fun _ => ζ j) F.Δ := by
  simp only [omega_tprod, MvPolynomial.eval_prod, MvPolynomial.eval_rename]
  rfl

theorem iterated_discriminant_evaluation (N : ℕ) (ξ : lifting_data_valuation_ring_axioms (N + 1)) :
    MvPolynomial.eval ξ (joint_family_construction C T q N).Δ = MvPolynomial.eval (fun _ => ξ 0) C.Δ *
      ∏ j : Fin N, MvPolynomial.eval ![ξ 0, ξ j.succ] T.Δ := by
  simp only [joint_family_construction, map_mul, MvPolynomial.eval_prod, MvPolynomial.eval_rename]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  fin_cases i <;> rfl

theorem eval_slice_delta_eq_cons_eval_delta {X : Type} {n : ℕ} (U : structure_with_polynomial_data X (n + 1)) (c : ℂ) (v : lifting_data_valuation_ring_axioms n) :
    MvPolynomial.eval v (U.slice (Pi.single 0 c)).Δ = MvPolynomial.eval (Fin.cons c v) U.Δ := by
  simp only [structure_with_polynomial_data.slice]
  rw [eval_aeval_commute_matrix_quadratic_forms]
  refine congrArg (fun w => MvPolynomial.eval w _) (funext fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.succ_ne_zero]


theorem Le_implies_mem (l : entropy_admissibility) (hS : valid_fibration_data C T q) {forall_D_C_R : Set (lifting_data_valuation_ring_axioms 1)}
    {local_branch_valid : Fin C.degree_2 → lifting_data_valuation_ring_axioms 1 → B} (witt_vector_prop_2 : ∀ a, C.local_section forall_D_C_R (local_branch_valid a))
    (h_base_param_eq : ∀ η ∈ forall_D_C_R, BijOn (fun a => local_branch_valid a η) univ (C.fiber_of_p η)) {filtration_submodule_graded_ideal_witt_constructions : Set (lifting_data_valuation_ring_axioms 2)}
    {τ : lifting_data_valuation_ring_axioms 2 → Y} (hτ : T.local_section filtration_submodule_graded_ideal_witt_constructions τ) {w : lifting_data_valuation_ring_axioms 2} (hw : w ∈ filtration_submodule_graded_ideal_witt_constructions)
    (hw0 : (fun _ => w 0) ∈ forall_D_C_R) : ∃ a, ∀ᶠ v in 𝓝 w, q (τ v) = local_branch_valid a (fun _ => v 0) := by
  obtain ⟨-, -, -, h_coeff_bound_13, -⟩ := l.lintegral_tsum_ite_eq_change_of_vars 1 B C hS.1
  have hy := hτ.2.2 w hw
  have hq_mem : q (τ w) ∈ C.fiber_of_p (fun _ => w 0) := by
    refine ⟨(hS.2.2.2.1 _ hy.1).1, ?_⟩
    rw [mem_preimage, mem_singleton_iff, univariate_function_constant C.p (q (τ w)), ← (hS.2.2.2.1 _ hy.1).2, hy.2]
  obtain ⟨a, -, ha⟩ := (h_base_param_eq _ hw0).surjOn hq_mem
  refine ⟨a, ?_⟩
  have h1 := h_coeff_bound_13 forall_D_C_R (local_branch_valid a) (witt_vector_prop_2 a) _ hw0
  have ha' : local_branch_valid a (fun _ => w 0) = q (τ w) := ha
  rw [ha'] at h1
  have product_in_graded_ideal : filtration_submodule_graded_ideal_witt_constructions ∈ 𝓝 w := hτ.1.mem_nhds hw
  have h_scaling_factor : Tendsto τ (𝓝 w) (𝓝[T.Ω] (τ w)) :=
    tendsto_nhdsWithin_iff.2 ⟨hτ.2.1.continuousAt product_in_graded_ideal, Filter.mem_of_superset product_in_graded_ideal
      fun v frame_derivative_formula => (hτ.2.2 v frame_derivative_formula).1⟩
  have hqc : Tendsto (fun v => q (τ v)) (𝓝 w) (𝓝[C.Ω] (q (τ w))) :=
    tendsto_nhdsWithin_iff.2 ⟨((hS.2.2.1 _ hy.1).tendsto).comp h_scaling_factor, Filter.mem_of_superset product_in_graded_ideal
      fun v frame_derivative_formula => (hS.2.2.2.1 _ (hτ.2.2 v frame_derivative_formula).1).1⟩
  filter_upwards [hqc.eventually h1, product_in_graded_ideal] with v frame_derivative_formula h_val_psi_iff
  rw [univariate_function_constant C.p (q (τ v)), ← (hS.2.2.2.1 _ (hτ.2.2 v h_val_psi_iff).1).2, (hτ.2.2 v h_val_psi_iff).2] at frame_derivative_formula
  exact frame_derivative_formula.symm

theorem continuous_const_first_coord (N : ℕ) : Continuous fun ζ : lifting_data_valuation_ring_axioms (N + 1) => (fun _ : Fin 1 => ζ 0) :=
  continuous_pi fun _ => continuous_apply 0

theorem continuous_pair_first_and_succ_coord {N : ℕ} (j : Fin N) : Continuous fun ζ : lifting_data_valuation_ring_axioms (N + 1) => ![ζ 0, ζ j.succ] := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply j.succ

theorem injective_zero_and_succ_indices {N : ℕ} (j : Fin N) : Function.Injective ![(0 : Fin (N + 1)), j.succ] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all
  exact absurd h.symm (Fin.succ_ne_zero j)


theorem iterated_construction_is_admissible (l : entropy_admissibility) (hS : valid_fibration_data C T q) (N : ℕ) :
    (joint_family_construction C T q N).valid_branch_chart := by
  classical
  obtain ⟨h_aeval_eq_6, -, hCs, h_coeff_bound_13, -⟩ := l.lintegral_tsum_ite_eq_change_of_vars 1 B C hS.1
  obtain ⟨h_cd_positive, -, hTs, hTi, -⟩ := l.lintegral_tsum_ite_eq_change_of_vars 2 Y T hS.2.1
  refine chart_data_implies_manifold_structure ?_ (fun z hz => ?_) ?_ (fun ξ hξ => ?_)
  · simp only [joint_family_construction]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    · exact fun h => hS.1.1 (MvPolynomial.rename_injective _
        (Function.injective_of_subsingleton _) (by rw [h, map_zero]))
    · exact fun h => hS.2.1.1 (MvPolynomial.rename_injective _ (injective_zero_and_succ_indices j)
        (by rw [h, map_zero]))
  · rw [iterated_discriminant_evaluation]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    · have h := hS.1.2.1 _ hz.1
      rwa [univariate_function_constant C.p z.1] at h
    · have h := hS.2.1.2.1 _ (hz.2 j).1
      rw [projection_decomposition_tale_etale_covering_fubini hS (hz.2 j).1, (hz.2 j).2] at h
      exact h
  · refine continuousOn_pi.2 fun i => ?_
    induction i using Fin.cases with
    | zero =>
      show ContinuousOn (fun z : B × (Fin N → Y) => C.p z.1 0) (joint_family_construction C T q N).Ω
      exact (continuous_apply 0).comp_continuousOn
        (h_aeval_eq_6.comp continuous_fst.continuousOn fun z hz => hz.1)
    | succ j =>
      show ContinuousOn (fun z : B × (Fin N → Y) => T.p (z.2 j) 1) (joint_family_construction C T q N).Ω
      exact (continuous_apply 1).comp_continuousOn
        (h_cd_positive.comp ((continuous_apply j).comp continuous_snd).continuousOn fun z hz => (hz.2 j).1)
  rw [iterated_discriminant_evaluation] at hξ
  have h_mem_closure_3 : MvPolynomial.eval (fun _ => ξ 0) C.Δ ≠ 0 := left_ne_zero_of_mul hξ
  have h_mem_t_2 (j : Fin N) : MvPolynomial.eval ![ξ 0, ξ j.succ] T.Δ ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hξ) j (Finset.mem_univ j)
  obtain ⟨tower_hom_comp_constants_is_phi, h_r_ne_zero, h_finite_place⟩ := valuation_subring_is_finite_place C.Δ _ h_mem_closure_3
  obtain ⟨local_branch_valid, witt_vector_prop_2, h_base_param_eq⟩ := hCs _ isOpen_ball (convex_ball _ _) h_finite_place
  choose h_sum_cube_bound two_r_t_eq_rho valuation_subring_2 using fun j => valuation_subring_is_finite_place T.Δ _ (h_mem_t_2 j)
  choose h_ball_choice threshold_3 h_ball_bound_2 using fun j => hTs _ isOpen_ball (convex_ball _ _) (valuation_subring_2 j)
  choose A hA using fun j k => Le_implies_mem l hS witt_vector_prop_2 h_base_param_eq (threshold_3 j k) (mem_ball_self (two_r_t_eq_rho j))
    (by simp only [Matrix.cons_val_zero]; exact mem_ball_self h_r_ne_zero)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ ζ in 𝓝 ξ, (fun _ : Fin 1 => ζ 0) ∈ ball (fun _ : Fin 1 => ξ 0) tower_hom_comp_constants_is_phi ∧
      ∀ j, ![ζ 0, ζ j.succ] ∈ ball ![ξ 0, ξ j.succ] (h_sum_cube_bound j) ∧
        ∀ k, q (h_ball_choice j k ![ζ 0, ζ j.succ]) = local_branch_valid (A j k) (fun _ => ζ 0) := by
    have h0 : ∀ᶠ ζ in 𝓝 ξ, (fun _ : Fin 1 => ζ 0) ∈ ball (fun _ : Fin 1 => ξ 0) tower_hom_comp_constants_is_phi :=
      (continuous_const_first_coord N).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self h_r_ne_zero))
    have hj : ∀ j, ∀ᶠ ζ in 𝓝 ξ, ![ζ 0, ζ j.succ] ∈ ball ![ξ 0, ξ j.succ] (h_sum_cube_bound j) := fun j =>
      (continuous_pair_first_and_succ_coord j).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (two_r_t_eq_rho j)))
    have hk : ∀ j k, ∀ᶠ ζ in 𝓝 ξ, q (h_ball_choice j k ![ζ 0, ζ j.succ]) = local_branch_valid (A j k) (fun _ => ζ 0) :=
      fun j k => by
        have h := ((continuous_pair_first_and_succ_coord j).tendsto ξ).eventually (hA j k)
        simp only [Matrix.cons_val_zero] at h
        exact h
    exact h0.and (eventually_all.2 fun j => (hj j).and (eventually_all.2 (hk j)))
  obtain ⟨O, h_dim_result, hO, h_ball_exists⟩ := _root_.mem_nhds_iff.mp homogeneous_form_eval_diophantine_approximation_main_2
  let σ : {x : Fin C.degree_2 × (Fin N → Fin T.degree_2) // ∀ j, A j (x.2 j) = x.1} →
      lifting_data_valuation_ring_axioms (N + 1) → B × (Fin N → Y) := fun i ζ =>
    (local_branch_valid i.1.1 (fun _ => ζ 0), fun j => h_ball_choice j (i.1.2 j) ![ζ 0, ζ j.succ])
  have threshold_bound_2 : ∀ i, (joint_family_construction C T q N).local_section O (σ i) := by
    intro i
    refine ⟨hO, ?_, fun ζ hζ => ?_⟩
    · exact ((witt_vector_prop_2 i.1.1).2.1.comp (continuous_const_first_coord N).continuousOn fun ζ hζ => (h_dim_result hζ).1).prodMk
        (continuousOn_pi.2 fun j => (threshold_3 j (i.1.2 j)).2.1.comp (continuous_pair_first_and_succ_coord j).continuousOn
          fun ζ hζ => ((h_dim_result hζ).2 j).1)
    · obtain ⟨h0, hj⟩ := h_dim_result hζ
      refine ⟨⟨((witt_vector_prop_2 _).2.2 _ h0).1, fun j => ⟨((threshold_3 j _).2.2 _ (hj j).1).1, ?_⟩⟩, ?_⟩
      · change q (h_ball_choice j (i.1.2 j) ![ζ 0, ζ j.succ]) = local_branch_valid i.1.1 (fun _ => ζ 0)
        rw [(hj j).2 (i.1.2 j), i.2 j]
      · have valuation_compat_4 : C.p (local_branch_valid i.1.1 (fun _ => ζ 0)) = fun _ => ζ 0 := ((witt_vector_prop_2 _).2.2 _ h0).2
        have hsn_consequence : ∀ j, T.p (h_ball_choice j (i.1.2 j) ![ζ 0, ζ j.succ]) = ![ζ 0, ζ j.succ] :=
          fun j => ((threshold_3 j _).2.2 _ (hj j).1).2
        change Fin.cons (C.p (local_branch_valid i.1.1 (fun _ => ζ 0)) 0)
          (fun j => T.p (h_ball_choice j (i.1.2 j) ![ζ 0, ζ j.succ]) 1) = ζ
        simp only [valuation_compat_4, hsn_consequence]
        exact Fin.cons_self_tail ζ
  refine ⟨_, inferInstance, O, σ, hO, h_ball_exists, threshold_bound_2, fun i ζ hζ => ?_, fun ζ hζ => ?_⟩
  · obtain ⟨h0, hj⟩ := h_dim_result hζ
    have e1 := h_coeff_bound_13 _ _ (witt_vector_prop_2 i.1.1) _ h0
    have e2 := fun j => hTi _ _ (threshold_3 j (i.1.2 j)) _ (hj j).1
    have t1 : Tendsto Prod.fst (𝓝[(joint_family_construction C T q N).Ω] (σ i ζ)) (𝓝[C.Ω] (σ i ζ).1) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z hz => hz.1⟩
    have t2 (j : Fin N) : Tendsto (fun z : B × (Fin N → Y) => z.2 j)
        (𝓝[(joint_family_construction C T q N).Ω] (σ i ζ)) (𝓝[T.Ω] ((σ i ζ).2 j)) :=
      tendsto_nhdsWithin_iff.2 ⟨(((continuous_apply j).comp continuous_snd).tendsto _).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => (hz.2 j).1⟩
    filter_upwards [t1.eventually e1, eventually_all.2 fun j => (t2 j).eventually (e2 j),
      eventually_mem_nhdsWithin] with z h1 h2 hz
    have norm_nonneg_z : (fun _ : Fin 1 => (joint_family_construction C T q N).p z 0) = C.p z.1 := (univariate_function_constant C.p z.1).symm
    have h_val_cj_eq_cprime (j : Fin N) : ![(joint_family_construction C T q N).p z 0, (joint_family_construction C T q N).p z j.succ] =
        T.p (z.2 j) := by
      rw [projection_decomposition_tale_etale_covering_fubini hS (hz.2 j).1, (hz.2 j).2]
      rfl
    refine Prod.ext ?_ (funext fun j => ?_)
    · change local_branch_valid i.1.1 (fun _ => (joint_family_construction C T q N).p z 0) = z.1
      rw [norm_nonneg_z]
      exact h1
    · change h_ball_choice j (i.1.2 j) ![(joint_family_construction C T q N).p z 0, (joint_family_construction C T q N).p z j.succ] = z.2 j
      rw [h_val_cj_eq_cprime j]
      exact h2 j
  · obtain ⟨h0, hj⟩ := h_dim_result hζ
    refine ⟨fun i _ => ((threshold_bound_2 i).2.2 ζ hζ), fun i _ i' _ e => ?_, fun z hz => ?_⟩
    · have idempotent_commutes_with_a : i.1.1 = i'.1.1 :=
        (h_base_param_eq _ h0).injOn (mem_univ _) (mem_univ _) (congrArg Prod.fst e)
      have eval2_hom_from_base : ∀ j, i.1.2 j = i'.1.2 j := fun j =>
        (h_ball_bound_2 j _ (hj j).1).injOn (mem_univ _) (mem_univ _) (congrFun (congrArg Prod.snd e) j)
      exact Subtype.ext (Prod.ext idempotent_commutes_with_a (funext eval2_hom_from_base))
    · have h_z_pow_eq : (joint_family_construction C T q N).p z = ζ := hz.2
      have hp0 : C.p z.1 = fun _ => ζ 0 := by
        rw [univariate_function_constant C.p z.1, ← h_z_pow_eq]
        rfl
      have hpj : ∀ j, T.p (z.2 j) = ![ζ 0, ζ j.succ] := fun j => by
        rw [projection_decomposition_tale_etale_covering_fubini hS (hz.1.2 j).1, (hz.1.2 j).2, ← h_z_pow_eq]
        rfl
      obtain ⟨a, -, ha⟩ := (h_base_param_eq _ h0).surjOn ⟨hz.1.1, hp0⟩
      choose k _ hk using fun j => (h_ball_bound_2 j _ (hj j).1).surjOn ⟨(hz.1.2 j).1, hpj j⟩
      have hcomp : ∀ j, A j (k j) = a := fun j => (h_base_param_eq _ h0).injOn (mem_univ _) (mem_univ _)
        (((hj j).2 (k j)).symm.trans ((congrArg q (hk j)).trans ((hz.1.2 j).2.trans ha.symm)))
      exact ⟨⟨(a, k), hcomp⟩, mem_univ _, Prod.ext ha (funext hk)⟩


theorem fiber_at_point_is_admissible (l : entropy_admissibility) (hS : valid_fibration_data C T q) {x : B} (hx : x ∈ C.Ω) :
    (fiber_construction_hahn_series_approximation C T q x).valid_branch_chart := by
  classical
  obtain ⟨-, -, hCs, -, -⟩ := l.lintegral_tsum_ite_eq_change_of_vars 1 B C hS.1
  obtain ⟨h_cd_positive, -, hTs, hTi, -⟩ := l.lintegral_tsum_ite_eq_change_of_vars 2 Y T hS.2.1
  have hcx : C.p x = fun _ => C.p x 0 := univariate_function_constant C.p x
  refine chart_data_implies_manifold_structure (hS.2.2.2.2 x hx) (fun y hy => ?_) ?_ (fun η hη => ?_)
  · rw [discriminant_evaluation_formula]
    have h := hS.2.1.2.1 y hy.1
    rw [projection_decomposition_tale_etale_covering_fubini hS hy.1, hy.2] at h
    exact h
  · exact continuousOn_pi.2 fun _ =>
      (continuous_apply 1).comp_continuousOn (h_cd_positive.mono fun y hy => hy.1)
  · rw [discriminant_evaluation_formula] at hη
    obtain ⟨tower_hom_comp_constants_is_phi, h_r_ne_zero, h_finite_place⟩ := valuation_subring_is_finite_place C.Δ (fun _ => C.p x 0)
      (by rw [← hcx]; exact hS.1.2.1 x hx)
    obtain ⟨local_branch_valid, witt_vector_prop_2, h_base_param_eq⟩ := hCs _ isOpen_ball (convex_ball _ _) h_finite_place
    obtain ⟨h_sum_cube_bound, two_r_t_eq_rho, valuation_subring_2⟩ := valuation_subring_is_finite_place T.Δ ![C.p x 0, η 0] hη
    obtain ⟨h_ball_choice, threshold_3, h_ball_bound_2⟩ := hTs _ isOpen_ball (convex_ball _ _) valuation_subring_2
    have hc0 : (fun _ : Fin 1 => C.p x 0) ∈ ball (fun _ : Fin 1 => C.p x 0) tower_hom_comp_constants_is_phi := mem_ball_self h_r_ne_zero
    obtain ⟨a0, -, ha0⟩ := (h_base_param_eq _ hc0).surjOn (show x ∈ C.fiber_of_p (fun _ => C.p x 0) from ⟨hx, hcx⟩)
    choose A hA using fun k =>
      Le_implies_mem l hS witt_vector_prop_2 h_base_param_eq (threshold_3 k) (mem_ball_self two_r_t_eq_rho) (by simpa using hc0)
    have hρ : Continuous fun ζ : lifting_data_valuation_ring_axioms 1 => ![C.p x 0, ζ 0] := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_apply 0
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ ζ in 𝓝 η, ![C.p x 0, ζ 0] ∈ ball ![C.p x 0, η 0] h_sum_cube_bound ∧
        ∀ k, q (h_ball_choice k ![C.p x 0, ζ 0]) = local_branch_valid (A k) (fun _ => C.p x 0) := by
      have h1 : ∀ᶠ ζ in 𝓝 η, ![C.p x 0, ζ 0] ∈ ball ![C.p x 0, η 0] h_sum_cube_bound :=
        hρ.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self two_r_t_eq_rho))
      refine h1.and (eventually_all.2 fun k => ?_)
      simpa using (hρ.tendsto η).eventually (hA k)
    obtain ⟨O, h_dim_result, hO, h_eta_cond⟩ := _root_.mem_nhds_iff.mp homogeneous_form_eval_diophantine_approximation_main_2
    have threshold_bound_2 : ∀ k : {k : Fin T.degree_2 // A k = a0},
        (fiber_construction_hahn_series_approximation C T q x).local_section O (fun ζ => h_ball_choice k.1 ![C.p x 0, ζ 0]) := by
      intro k
      refine ⟨hO, (threshold_3 k.1).2.1.comp hρ.continuousOn fun ζ hζ => (h_dim_result hζ).1, fun ζ hζ => ?_⟩
      have hm := (threshold_3 k.1).2.2 _ (h_dim_result hζ).1
      refine ⟨⟨hm.1, ?_⟩, ?_⟩
      · rw [(h_dim_result hζ).2 k.1, k.2]
        exact ha0
      · funext i
        rw [Subsingleton.elim i 0]
        show T.p (h_ball_choice k.1 ![C.p x 0, ζ 0]) 1 = ζ 0
        rw [hm.2]
        rfl
    refine ⟨{k : Fin T.degree_2 // A k = a0}, inferInstance, O, fun k ζ => h_ball_choice k.1 ![C.p x 0, ζ 0], hO,
      h_eta_cond, threshold_bound_2, fun k ζ hζ => ?_, fun ζ hζ => ?_⟩
    · have e := hTi _ _ (threshold_3 k.1) _ (h_dim_result hζ).1
      filter_upwards [nhdsWithin_mono _ (fun y hy => hy.1) e, eventually_mem_nhdsWithin]
        with y h1 hy
      have hpy : T.p y = ![C.p x 0, T.p y 1] := by
        have h := projection_decomposition_tale_etale_covering_fubini hS hy.1
        rwa [hy.2] at h
      show h_ball_choice k.1 ![C.p x 0, T.p y 1] = y
      rw [← hpy]
      exact h1
    · refine ⟨fun k _ => ⟨((threshold_bound_2 k).2.2 ζ hζ).1, ((threshold_bound_2 k).2.2 ζ hζ).2⟩,
        fun k _ k' _ e => Subtype.ext ((h_ball_bound_2 _ (h_dim_result hζ).1).injOn (mem_univ _) (mem_univ _) e),
        fun y hy => ?_⟩
      have hp : (fiber_construction_hahn_series_approximation C T q x).p y = ζ := hy.2
      have hyp : T.p y = ![C.p x 0, ζ 0] := by
        rw [projection_decomposition_tale_etale_covering_fubini hS hy.1.1, hy.1.2, ← hp]
        rfl
      obtain ⟨k, -, hk⟩ := (h_ball_bound_2 _ (h_dim_result hζ).1).surjOn ⟨hy.1.1, hyp⟩
      have h_mul_le_mul_20 : A k = a0 := (h_base_param_eq _ hc0).injOn (mem_univ _) (mem_univ _)
        (((h_dim_result hζ).2 k).symm.trans ((congrArg q hk).trans (hy.1.2.trans ha0.symm)))
      exact ⟨⟨k, h_mul_le_mul_20⟩, mem_univ _, hk⟩

theorem iterated_fiber_construction_admissible (l : entropy_admissibility) {F : structure_with_polynomial_data Y 1} (hF : F.valid_branch_chart) (N : ℕ) :
    (omega_tprod F N).valid_branch_chart := by
  classical
  obtain ⟨h_point_map_additive, -, hFs, hFi, -⟩ := l.lintegral_tsum_ite_eq_change_of_vars 1 Y F hF
  refine chart_data_implies_manifold_structure ?_ (fun y hy => ?_) ?_ (fun ζ hζ => ?_)
  · simp only [omega_tprod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ h => hF.1 (MvPolynomial.rename_injective _
      (Function.injective_of_subsingleton _) (by rw [h, map_zero]))
  · rw [product_discriminant_evaluation]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have h := hF.2.1 _ (hy j)
    rw [univariate_function_constant F.p (y j)] at h
    exact h
  · exact continuousOn_pi.2 fun j => (continuous_apply 0).comp_continuousOn
      (h_point_map_additive.comp (continuous_apply j).continuousOn fun y hy => hy j)
  · rw [product_discriminant_evaluation] at hζ
    have delta_eval_ne_zero : ∀ j, MvPolynomial.eval (fun _ => ζ j) F.Δ ≠ 0 := fun j =>
      Finset.prod_ne_zero_iff.mp hζ j (Finset.mem_univ j)
    choose r hr hr' using fun j => valuation_subring_is_finite_place F.Δ _ (delta_eval_ne_zero j)
    choose h_choose_12 sigma_2 hbF using fun j => hFs _ isOpen_ball (convex_ball _ _) (hr' j)
    have hcj : ∀ j : Fin N, Continuous fun ζ' : lifting_data_valuation_ring_axioms N => (fun _ : Fin 1 => ζ' j) := fun j =>
      continuous_pi fun _ => continuous_apply j
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ ζ' in 𝓝 ζ, ∀ j, (fun _ : Fin 1 => ζ' j) ∈ ball (fun _ : Fin 1 => ζ j) (r j) :=
      eventually_all.2 fun j =>
        (hcj j).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (hr j)))
    obtain ⟨O, h_dim_result, hO, h_nhds⟩ := _root_.mem_nhds_iff.mp homogeneous_form_eval_diophantine_approximation_main_2
    have threshold_bound_2 : ∀ k : Fin N → Fin F.degree_2,
        (omega_tprod F N).local_section O (fun ζ' j => h_choose_12 j (k j) (fun _ => ζ' j)) := by
      intro k
      refine ⟨hO, continuousOn_pi.2 fun j => (sigma_2 j (k j)).2.1.comp (hcj j).continuousOn
        fun ζ' h => h_dim_result h j, fun ζ' h => ⟨fun j => ((sigma_2 j (k j)).2.2 _ (h_dim_result h j)).1,
        funext fun j => ?_⟩⟩
      show F.p (h_choose_12 j (k j) (fun _ => ζ' j)) 0 = ζ' j
      rw [((sigma_2 j (k j)).2.2 _ (h_dim_result h j)).2]
    refine ⟨Fin N → Fin F.degree_2, inferInstance, O, fun k ζ' j => h_choose_12 j (k j) (fun _ => ζ' j), hO,
      h_nhds, threshold_bound_2, fun k ζ' h => ?_, fun ζ' h => ?_⟩
    · have e : ∀ j, ∀ᶠ y in 𝓝[(omega_tprod F N).Ω] (fun j => h_choose_12 j (k j) (fun _ => ζ' j)),
          h_choose_12 j (k j) (F.p (y j)) = y j := by
        intro j
        have t : Tendsto (fun y : Fin N → Y => y j)
            (𝓝[(omega_tprod F N).Ω] (fun j => h_choose_12 j (k j) (fun _ => ζ' j)))
            (𝓝[F.Ω] (h_choose_12 j (k j) (fun _ => ζ' j))) :=
          tendsto_nhdsWithin_iff.2 ⟨((continuous_apply j).tendsto _).mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun y hy => hy j⟩
        exact t.eventually (hFi _ _ (sigma_2 j (k j)) _ (h_dim_result h j))
      filter_upwards [eventually_all.2 e] with y hy
      funext j
      show h_choose_12 j (k j) (fun _ => F.p (y j) 0) = y j
      rw [← univariate_function_constant F.p (y j)]
      exact hy j
    · refine ⟨fun k _ => (threshold_bound_2 k).2.2 ζ' h, fun k _ k' _ e => funext fun j =>
        (hbF j _ (h_dim_result h j)).injOn (mem_univ _) (mem_univ _) (congrFun e j), fun y hy => ?_⟩
      have hp : (omega_tprod F N).p y = ζ' := hy.2
      have h_rxj_in_o : ∀ j, y j ∈ F.fiber_of_p (fun _ => ζ' j) := fun j => by
        refine ⟨hy.1 j, ?_⟩
        show F.p (y j) = fun _ => ζ' j
        rw [univariate_function_constant F.p (y j), ← hp]
        rfl
      choose k _ hk using fun j => (hbF j _ (h_dim_result h j)).surjOn (h_rxj_in_o j)
      exact ⟨k, mem_univ _, funext hk⟩


theorem measurable_sum_over_fiber (l : entropy_admissibility) {n : ℕ} {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X n}
    (hU : U.valid_branch_chart) {G : X → ℝ≥0∞} (hG : ContinuousOn G U.Ω) :
    Measurable fun ξ => ∑' x : U.fiber_of_p ξ, G x := by
  let : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, h⟩ := (l.mass n X U hU).1.2.2.2
  exact (h G (continuousOn_iff_continuous_domRestrict.mp hG).measurable).1

theorem fiber_membership_product_characterization {N : ℕ} (t : ℂ) (ζ : lifting_data_valuation_ring_axioms N) (z : B × (Fin N → Y)) :
    z ∈ (joint_family_construction C T q N).fiber_of_p (Fin.cons t ζ) ↔
      z.1 ∈ C.fiber_of_p (fun _ => t) ∧ z.2 ∈ (omega_tprod (fiber_construction_hahn_series_approximation C T q z.1) N).fiber_of_p ζ := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h_g3_fixed : Fin.cons (C.p z.1 0) (fun j => T.p (z.2 j) 1) = (Fin.cons t ζ : lifting_data_valuation_ring_axioms (N + 1)) := h3
    rw [Fin.cons_inj] at h_g3_fixed
    exact ⟨⟨h1, show C.p z.1 = fun _ => t by rw [univariate_function_constant C.p z.1, h_g3_fixed.1]⟩, fun j => h2 j, h_g3_fixed.2⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    refine ⟨⟨h1, fun j => h2 j⟩, ?_⟩
    show Fin.cons (C.p z.1 0) (fun j => T.p (z.2 j) 1) = (Fin.cons t ζ : lifting_data_valuation_ring_axioms (N + 1))
    rw [Fin.cons_inj]
    exact ⟨congrFun h3 0, h4⟩

theorem fiber_sum_fubini_product {N : ℕ} (t : ℂ) (ζ : lifting_data_valuation_ring_axioms N) (G : B × (Fin N → Y) → ℝ≥0∞) :
    ∑' z : (joint_family_construction C T q N).fiber_of_p (Fin.cons t ζ), G z =
      ∑' x : C.fiber_of_p (fun _ => t), ∑' y : (omega_tprod (fiber_construction_hahn_series_approximation C T q x) N).fiber_of_p ζ, G (x, y) := by
  let e : (joint_family_construction C T q N).fiber_of_p (Fin.cons t ζ) ≃
      Σ x : C.fiber_of_p (fun _ => t), (omega_tprod (fiber_construction_hahn_series_approximation C T q x) N).fiber_of_p ζ :=
    { toFun := fun z => ⟨⟨z.1.1, ((fiber_membership_product_characterization t ζ z.1).1 z.2).1⟩,
        ⟨z.1.2, ((fiber_membership_product_characterization t ζ z.1).1 z.2).2⟩⟩
      invFun := fun w => ⟨(w.1.1, w.2.1), (fiber_membership_product_characterization t ζ _).2 ⟨w.1.2, w.2.2⟩⟩
      left_inv := fun z => rfl
      right_inv := fun w => rfl }
  exact (e.symm.tsum_eq (fun z => G z)).symm.trans (ENNReal.tsum_sigma'
    (fun w : Σ x : C.fiber_of_p (fun _ => t), (omega_tprod (fiber_construction_hahn_series_approximation C T q x) N).fiber_of_p ζ => G (w.1.1, w.2.1)))

theorem integral_fiber_sum_fubini (l : entropy_admissibility) (hS : valid_fibration_data C T q) {N : ℕ}
    {G : B × (Fin N → Y) → ℝ≥0∞} (hG : ContinuousOn G (joint_family_construction C T q N).Ω) (t : ℂ) :
    ∫⁻ ζ, ∑' z : (joint_family_construction C T q N).fiber_of_p (Fin.cons t ζ), G z =
      ∑' x : C.fiber_of_p (fun _ => t), (omega_tprod (fiber_construction_hahn_series_approximation C T q x) N).top_val fun y => G (x, y) := by
  have : Countable (C.fiber_of_p fun _ => t) := (hS.1.2.2.2 _).countable.to_subtype
  have hm : ∀ x : C.fiber_of_p (fun _ => t),
      AEMeasurable (fun ζ => ∑' y : (omega_tprod (fiber_construction_hahn_series_approximation C T q x) N).fiber_of_p ζ, G (x, y)) := fun x =>
    (measurable_sum_over_fiber l (iterated_fiber_construction_admissible l (fiber_at_point_is_admissible l hS x.2.1) N)
      (hG.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨x.2.1, fun j => hy j⟩)).aemeasurable
  calc ∫⁻ ζ, ∑' z : (joint_family_construction C T q N).fiber_of_p (Fin.cons t ζ), G z
      = ∫⁻ ζ, ∑' x : C.fiber_of_p (fun _ => t),
          ∑' y : (omega_tprod (fiber_construction_hahn_series_approximation C T q x) N).fiber_of_p ζ, G (x, y) :=
        lintegral_congr fun ζ => fiber_sum_fubini_product t ζ G
    _ = _ := lintegral_tsum hm


theorem integral_fubini_product_formula (l : entropy_admissibility) (hS : valid_fibration_data C T q) (N : ℕ) {G : B × (Fin N → Y) → ℝ≥0∞}
    (hG : ContinuousOn G (joint_family_construction C T q N).Ω) :
    (joint_family_construction C T q N).top_val G =
      C.top_val fun x => (omega_tprod (fiber_construction_hahn_series_approximation C T q x) N).top_val fun y => G (x, y) := by
  set S : lifting_data_valuation_ring_axioms (N + 1) → ℝ≥0∞ := fun ξ => ∑' z : (joint_family_construction C T q N).fiber_of_p ξ, G z with h_s_def_3
  have hmeas : Measurable S := measurable_sum_over_fiber l (iterated_construction_is_admissible l hS N) hG
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0
  have he : MeasurePreserving e (volume : Measure (lifting_data_valuation_ring_axioms (N + 1)))
      (volume : Measure (ℂ × lifting_data_valuation_ring_axioms N)) := volume_preserving_piFinSuccAbove (fun _ => ℂ) 0
  have hsymm : ∀ w : ℂ × lifting_data_valuation_ring_axioms N, e.symm w = Fin.cons w.1 w.2 := fun w => by
    simp [e, MeasurableEquiv.piFinSuccAbove]
    rfl
  let e1 := MeasurableEquiv.funUnique (Fin 1) ℂ
  have he1 : MeasurePreserving e1 (volume : Measure (lifting_data_valuation_ring_axioms 1)) (volume : Measure ℂ) :=
    volume_preserving_funUnique (Fin 1) ℂ
  have h1 : (joint_family_construction C T q N).top_val G = ∫⁻ w : ℂ × lifting_data_valuation_ring_axioms N, S (e.symm w) :=
    (he.symm.lintegral_comp_emb e.symm.measurableEmbedding S).symm
  rw [h1, Measure.volume_eq_prod, lintegral_prod (fun w : ℂ × lifting_data_valuation_ring_axioms N => S (e.symm w))
    (hmeas.comp e.symm.measurable).aemeasurable]
  rw [structure_with_polynomial_data.top_val, ← he1.symm.lintegral_comp_emb e1.symm.measurableEmbedding]
  refine lintegral_congr fun t => ?_
  simp only [hsymm, h_s_def_3]
  exact integral_fiber_sum_fubini l hS hG t

theorem slice_fiber_eq_cons_fiber {N : ℕ} (c : ℂ) (ζ : lifting_data_valuation_ring_axioms N) :
    ((joint_family_construction C T q N).slice (Pi.single 0 c)).fiber_of_p ζ =
      (joint_family_construction C T q N).fiber_of_p (Fin.cons c ζ) := by
  have key : ∀ v : lifting_data_valuation_ring_axioms (N + 1), v = Fin.cons c ζ ↔ v 0 = c ∧ Fin.tail v = ζ := fun v => by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h0, ht⟩
      rw [← Fin.cons_self_tail v, h0, ht]
  ext z
  simp only [structure_with_polynomial_data.fiber_of_p, structure_with_polynomial_data.slice, mem_inter_iff, mem_preimage, mem_singleton_iff,
    mem_ofPred_eq, key]
  simp [Fin.succ_ne_zero, and_assoc]

theorem slice_integral_fubini_formula (l : entropy_admissibility) (hS : valid_fibration_data C T q) {N : ℕ} {G : B × (Fin N → Y) → ℝ≥0∞}
    (hG : ContinuousOn G (joint_family_construction C T q N).Ω) (x : B) :
    ((joint_family_construction C T q N).slice (Pi.single 0 (C.p x 0))).top_val G =
      ∑' x' : C.fiber_of_p (C.p x), (omega_tprod (fiber_construction_hahn_series_approximation C T q x') N).top_val fun y => G (x', y) := by
  have hf : C.fiber_of_p (C.p x) = C.fiber_of_p (fun _ => C.p x 0) := congrArg C.fiber_of_p (univariate_function_constant C.p x)
  rw [hf]
  calc ((joint_family_construction C T q N).slice (Pi.single 0 (C.p x 0))).top_val G
      = ∫⁻ ζ, ∑' z : (joint_family_construction C T q N).fiber_of_p (Fin.cons (C.p x 0) ζ), G z :=
        lintegral_congr fun ζ => by rw [slice_fiber_eq_cons_fiber]
    _ = _ := integral_fiber_sum_fubini l hS hG (C.p x 0)

theorem slice_discriminant_nonzero_tale_etale_covering_fubini (hS : valid_fibration_data C T q) {N : ℕ} {x : B} (hx : x ∈ C.Ω) :
    ((joint_family_construction C T q N).slice (Pi.single 0 (C.p x 0))).Δ ≠ 0 := by
  obtain ⟨v, frame_derivative_formula⟩ : ∃ v : lifting_data_valuation_ring_axioms 1, MvPolynomial.eval v (fiber_construction_hahn_series_approximation C T q x).Δ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hS.2.2.2.2 x hx (MvPolynomial.funext fun v => by rw [h v, map_zero])
  intro h0
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin N => v 0)) h0
  rw [eval_slice_delta_eq_cons_eval_delta, map_zero, iterated_discriminant_evaluation] at h1
  rw [discriminant_evaluation_formula] at frame_derivative_formula
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => ?_) h1
  · simp only [Fin.cons_zero]
    rw [← univariate_function_constant C.p x]
    exact hS.1.2.1 x hx
  · simpa using frame_derivative_formula

theorem slice_function_preserves_property (l : entropy_admissibility) (hS : valid_fibration_data C T q) {N : ℕ} {x : B} (hx : x ∈ C.Ω)
    {F : B × (Fin N → Y) → ℂ} (hF : (joint_family_construction C T q N).monodromy_around_circle F) :
    (omega_tprod (fiber_construction_hahn_series_approximation C T q x) N).monodromy_around_circle fun y => F (x, y) := by
  have group_action_jet_smoothness := ((l.slice N _ (joint_family_construction C T q N) (iterated_construction_is_admissible l hS N)).2 _
    (slice_discriminant_nonzero_tale_etale_covering_fubini hS hx)).2.2.1 F hF
  intro O σ hσ
  refine group_action_jet_smoothness O (fun ζ => (x, σ ζ)) ⟨hσ.1, continuousOn_const.prodMk hσ.2.1, fun ζ hζ => ?_⟩
  refine ⟨⟨⟨hx, fun j => (hσ.2.2 ζ hζ).1 j⟩, ?_⟩, (hσ.2.2 ζ hζ).2⟩
  simp [joint_family_construction, Fin.succ_ne_zero]

theorem h_vanishes_on_U : box_twist_len_to_fibered_decomposition_implication := by
  intro l N B Y _ _ C T q hS
  exact ⟨iterated_construction_is_admissible l hS N, fun G hG => integral_fubini_product_formula l hS N hG, fun x hx =>
    ⟨fiber_at_point_is_admissible l hS hx, iterated_fiber_construction_admissible l (fiber_at_point_is_admissible l hS hx) N, slice_discriminant_nonzero_tale_etale_covering_fubini hS hx,
      fun F hF => slice_function_preserves_property l hS hx hF, fun G hG => slice_integral_fubini_formula l hS hG x⟩⟩

end implication_chain_h_holds

theorem implication_chain_h_holds : box_twist_len_to_fibered_decomposition_implication := by
  exact implication_chain_h_holds.h_vanishes_on_U

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
