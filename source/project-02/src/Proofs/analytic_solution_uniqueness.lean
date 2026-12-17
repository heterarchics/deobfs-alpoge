import Proofs.fiberwise_factorization_shift
import Proofs.twisted_coeff_curve_equiv
import Proofs.continuous_poly_solutions

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
open integral_covering_and_lifting (step_function_structure_matrix_step_filtration_foundations leading_term_at_k)
open discriminant_fiber_algebra (shift quadratic_extension_data)

variable {g n k d : ℕ}

private theorem uniqueness_of_solution_analytic_shift_and_subalgebra (relation_monotone_zero_level : fiberwise_factorization_existence) {M : extended_curve_data ℂ g n} (hM : M.good_hypotheses) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u v : resolution_configuration_properties k d n}
    (hu : shift_pair_condition M a a' u) (frame_derivative_formula : shift_pair_condition M a a' v) : u = v := by
  obtain ⟨w, θ, τ, -, -, -, h⟩ := relation_monotone_zero_level g n k d Unit ⊤ M.cardinality_delta_norm_bounds (fun _ => M) (fun _ => a) (fun _ => a') hk hg hd
    (fun _ => ⟨hM, rfl⟩) (fun _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  rw [((h ()).1 u).1 hu, ((h ()).1 v).1 frame_derivative_formula]

private theorem continuous_family_of_solutions (relation_monotone_zero_level : fiberwise_factorization_existence) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    {O : Set ℂ} (hO : IsOpen O) (kernel_nonzero : O.Nonempty) {G : Finset ℕ} {M : ℂ → extended_curve_data ℂ g n}
    (hM : ∀ s ∈ O, (M s).good_hypotheses ∧ (M s).cardinality_delta_norm_bounds = G) (hc : ∀ q, ContinuousOn (fun s => (M s).indicator_map q) O)
    {α : ℂ → Fin k → ℂ} {α' : ℂ → Fin (k + 1) → ℂ} (hα : ∀ j, ContinuousOn (fun s => α s j) O)
    (hα' : ∀ j, ContinuousOn (fun s => α' s j) O) (a : Fin k → ℂ) :
    ∃ v : ℂ × ℂ → resolution_configuration_properties k d n, ∀ s ∈ O, ∀ l, ContinuousAt v (s, l) ∧
      shift_pair_condition (M s) ((1 - l) • α s + l • a) ((1 - l) • α' s) (v (s, l)) := by
  classical
  obtain ⟨s₀, hs₀⟩ := kernel_nonzero
  let S : Subalgebra ℂ (ℂ × ℂ → ℂ) :=
    { carrier := {F | ContinuousOn F (O ×ˢ univ)}
      mul_mem' := fun h₁ h₂ => ContinuousOn.mul h₁ h₂
      add_mem' := fun h₁ h₂ => ContinuousOn.add h₁ h₂
      algebraMap_mem' := fun _ => continuousOn_const }
  have hfst : ∀ {F : ℂ → ℂ}, ContinuousOn F O → ContinuousOn (fun p : ℂ × ℂ => F p.1) (O ×ˢ univ) := fun h =>
    h.comp continuousOn_fst fun _ hp => hp.1
  have hsnd : ContinuousOn (fun p : ℂ × ℂ => 1 - p.2) (O ×ˢ univ) := continuousOn_const.sub continuousOn_snd
  let M₁ : ℂ × ℂ → extended_curve_data ℂ g n := fun p => if p.1 ∈ O then M p.1 else M s₀
  obtain ⟨v, θ, τ, h₁, h₂, h₃, h₄⟩ := relation_monotone_zero_level g n k d (ℂ × ℂ) S G M₁ (fun p => (1 - p.2) • α p.1 + p.2 • a)
    (fun p => (1 - p.2) • α' p.1) hk hg hd
    (fun p => by
      by_cases hp : p.1 ∈ O
      · simpa [M₁, hp] using hM p.1 hp
      · simpa [M₁, hp] using hM s₀ hs₀)
    (fun q => ContinuousOn.congr (hfst (hc q)) fun p hp => by simp [M₁, hp.1])
    (fun j => (hsnd.mul (hfst (hα j))).add (continuousOn_snd.mul continuousOn_const))
    fun j => hsnd.mul (hfst (hα' j))
  refine ⟨v, fun s hs l => ⟨?_, ?_⟩⟩
  · have hn : O ×ˢ (univ : Set ℂ) ∈ 𝓝 (s, l) := (hO.prod isOpen_univ).mem_nhds ⟨hs, trivial⟩
    have hC : ∀ {F : ℂ × ℂ → ℂ}, F ∈ S → ContinuousAt F (s, l) := fun hF => ContinuousOn.continuousAt hF hn
    exact ((continuousAt_pi.2 fun i => hC (h₁ i)).prodMk (continuousAt_pi.2 fun i => hC (h₂ i))).prodMk
      (continuousAt_pi.2 fun i => (hC (h₃ i).1).prodMk (hC (h₃ i).2))
  · have h := ((h₄ (s, l)).1 (v (s, l))).2 rfl
    simpa [M₁, hs] using h

private theorem finite_bad_parameters (relation_monotone_zero_level : fiberwise_factorization_existence) {M : extended_curve_data ℂ g n} (hM : M.good_hypotheses) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {α a : Fin k → ℂ} {α' : Fin (k + 1) → ℂ} {v : ℂ → resolution_configuration_properties k d n}
    (frame_derivative_formula : ∀ l, shift_pair_condition M ((1 - l) • α + l • a) ((1 - l) • α') (v l)) (h0 : (v 0).good_function_structure_probabilistic_independence_bounds) :
    {l | ¬(v l).good_function_structure_probabilistic_independence_bounds}.Finite := by
  let P : ℂ[X] →ₐ[ℂ] ℂ → ℂ := AlgHom.pi fun l => Polynomial.aeval l
  have hconst : ∀ c : ℂ, (fun _ => c) ∈ P.range := fun c => P.range.algebraMap_mem c
  have hX : (fun l : ℂ => l) ∈ P.range := (AlgHom.mem_range _).2 ⟨X, funext fun l => by simp [P]⟩
  obtain ⟨w, θ, τ, -, -, -, h⟩ := relation_monotone_zero_level g n k d ℂ P.range M.cardinality_delta_norm_bounds (fun _ => M) (fun l => (1 - l) • α + l • a)
    (fun l => (1 - l) • α') hk hg hd (fun _ => ⟨hM, rfl⟩) (fun q => hconst _)
    (fun j => add_mem (mul_mem (sub_mem (hconst 1) hX) (hconst (α j))) (mul_mem hX (hconst (a j))))
    fun j => mul_mem (sub_mem (hconst 1) hX) (hconst (α' j))
  have hw : ∀ l, v l = w l := fun l => ((h l).1 (v l)).1 (frame_derivative_formula l)
  obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 θ.2
  have hθ : ∀ l, θ.1 l = q.eval l := fun l => by rw [← hq]; simp [P]
  have zero_character_bounded_denominator : q ≠ 0 := fun h₀ => (h 0).2.1.2 (hw 0 ▸ h0) (by rw [hθ, h₀, eval_zero])
  refine (finite_setOfPred_isRoot zero_character_bounded_denominator).subset fun l hl => ?_
  by_contra hr
  exact hl (hw l ▸ (h l).2.1.1 (by rwa [hθ]))

private theorem evaluation_linearity_analytic_shift_and_subalgebra (p : ℕ → ℂ) (l : ℂ) (y y' : ℂ⸨X⸩) :
    gen_element_of_index_schanuel_main_existence p ((1 - l) • y + l • y') = (1 - l) * gen_element_of_index_schanuel_main_existence p y + l * gen_element_of_index_schanuel_main_existence p y' := by
  have hfin : ∀ z : ℂ⸨X⸩, (Function.support fun j : ℕ => z.coeff (-(j : ℤ)) * p j).Finite := fun z => by
    refine (Set.finite_Iic (-z.order).toNat).subset fun j hj => ?_
    by_contra h
    apply hj
    simp only [Set.mem_Iic, not_le] at h
    show z.coeff (-(j : ℤ)) * p j = 0
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_mul]
  simp only [gen_element_of_index_schanuel_main_existence, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul, add_mul, mul_assoc]
  rw [finsum_add_distrib ((hfin y).subset (Function.support_mul_subset_right _ _))
    ((hfin y').subset (Function.support_mul_subset_right _ _)), mul_finsum, mul_finsum]

private theorem shift_linearity (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (k : ℕ) (l : ℂ) (b b₁ : Fin k → ℂ) :
    shift C k ((1 - l) • b + l • b₁) = (1 - l) • shift C k b + l • shift C k b₁ := by
  simp only [shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, smul_add,
    Finset.smul_sum]
  module

private theorem solution_component_linearity {M : extended_curve_data ℂ g n} (l : ℂ) {b b₁ : Fin k → ℂ} {b' : Fin (k + 1) → ℂ}
    {v v₀ v₁ : resolution_configuration_properties k d n} (frame_derivative_formula : shift_pair_condition M ((1 - l) • b + l • b₁) ((1 - l) • b') v) (h₀ : shift_pair_condition M b b' v₀)
    (h₁ : shift_pair_condition M b₁ 0 v₁) (i : Fin n) : v.2 i = (1 - l) • v₀.2 i + l • v₁.2 i := by
  have h' : (1 - l) • b' = (1 - l) • b' + l • (0 : Fin (k + 1) → ℂ) := by simp
  rw [frame_derivative_formula.2 i, h₀.2 i, h₁.2 i, h', shift_linearity, shift_linearity, evaluation_linearity_analytic_shift_and_subalgebra, evaluation_linearity_analytic_shift_and_subalgebra]
  simp

private theorem continuity_of_composed_solution {κ : ℂ × ℂ → ℂ} {v : ℂ × ℂ → resolution_configuration_properties k d n} {x : ℂ × ℂ}
    (hκ : ContinuousAt κ x) (frame_derivative_formula : ContinuousAt v x) : ContinuousAt (fun x => resolution_configuration_properties.loc_scale (κ x) (v x)) x :=
  (discriminant_fiber_algebra.continuous_at_scaled_coefficient_composition hκ frame_derivative_formula.fst).prodMk (continuousAt_pi.2 fun i =>
    ((hκ.pow k).mul (continuousAt_pi.1 frame_derivative_formula.snd i).fst).prodMk ((hκ.pow (k + 1)).mul (continuousAt_pi.1 frame_derivative_formula.snd i).snd))

private theorem equivalence_transport_of_solution (cl : discriminant_fiber_algebra.conjecture_bundle_reduced_basis_valuation) (tr : wedge_base_change) (hk : 0 < k) (hg : 2 * g ≤ k)
    {M M' : extended_curve_data ℂ g n} (hM : M.good_hypotheses) (hM' : M'.good_hypotheses) {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : M.matroid_isomorphism M' μ Φ)
    {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u : resolution_configuration_properties k d n}
    (hu : shift_pair_condition M' (discriminant_fiber_algebra.twisted_coeff Φ μ k (shift M.tostep_function_structure_matrix_step_filtration_foundations k a))
      (discriminant_fiber_algebra.twisted_coeff Φ μ (k + 1) (shift M.tostep_function_structure_matrix_step_filtration_foundations (k + 1) a')) u) :
    shift_pair_condition M a a' (u.loc_scale ((μ : ℂ)⁻¹)) := by
  obtain ⟨φ, hφ, h_max_ideal_prop⟩ := cl.existence_shifted_curve hM.1 hg a
  obtain ⟨f, hf, hfm⟩ := cl.existence_shifted_curve hM.1 (hg.trans k.le_succ) a'
  obtain ⟨φ', hφ', h_phi_compat⟩ := discriminant_fiber_algebra.shift_coeff_relation cl hM'.1 h.1 h_max_ideal_prop
  obtain ⟨f', hf', eval_shifted⟩ := discriminant_fiber_algebra.shift_coeff_relation cl hM'.1 h.1 hfm
  have key := ((tr k d n μ⁻¹ u hk).2.2 g M M' Φ a a' (discriminant_fiber_algebra.twisted_coeff Φ μ k (shift M.tostep_function_structure_matrix_step_filtration_foundations k a))
    (discriminant_fiber_algebra.twisted_coeff Φ μ (k + 1) (shift M.tostep_function_structure_matrix_step_filtration_foundations (k + 1) a')) hg hM hM' (by rwa [inv_inv])).2
  rw [Units.val_inv_eq_inv_val] at key
  refine key ?_ ?_ hu
  · rw [← hφ, ← hφ']
    have e := congrArg Subtype.val h_phi_compat
    simp only [discriminant_fiber_algebra.equiv_of_related_curves, AlgEquiv.trans_apply] at e
    convert e using 1
    · rfl
    · rw [Algebra.smul_def]
      simp only [SubalgebraClass.coe_algebraMap, Subalgebra.coe_mul]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
  · rw [← hf, ← hf']
    have e := congrArg Subtype.val eval_shifted
    simp only [discriminant_fiber_algebra.equiv_of_related_curves, AlgEquiv.trans_apply] at e
    convert e using 1
    · rfl
    · rw [Algebra.smul_def]
      simp only [SubalgebraClass.coe_algebraMap, Subalgebra.coe_mul]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]

theorem aux_prop_analytic_shift_and_subalgebra : aux_prop_duality_transfer := by
  intro E relation_monotone_zero_level tr ce g n k d N e M M' a a' y hg h_k_pow_six_le hd hM hb h_meromorphic_on hy
  obtain ⟨hN, r, hr, hdiff, hC', Φ, hΦ, hiso⟩ := hM
  have cl := E.lattice_reduction_axioms
  have product_gaussian_measure := E.subalgebra_genus_properties_2
  have nm := E.conclusion_f_2
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hO : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) r \ {0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with s h₁ h₂
    exact ⟨h₁, h₂⟩
  have w_is_integral : ∀ m : ℤ, ContinuousOn (fun s : ℂ => s ^ m) (ball 0 r \ {0}) := fun m =>
    continuousOn_id.zpow₀ m fun s hs => Or.inl hs.2
  have hI : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∃ μ : ℂˣ, (μ : ℂ) = s ^ e ∧ (M (s ^ N)).matroid_isomorphism (M' s) μ (Φ s) := fun s hs =>
    ⟨_, Units.val_zpow_eq_zpow_val _ e, hiso (Units.mk0 s hs.2) (mem_ball_zero_iff.1 hs.1)⟩
  have proj_converges_ball : ∀ s ∈ ball (0 : ℂ) r \ {0}, (M' s).eventually_proj_converges := fun s hs => by
    obtain ⟨μ, -, h⟩ := hI s hs
    have h_19 := hy (s ^ N)
    refine ((tr k d n μ⁻¹ (y (s ^ N)) hk).2.2 g _ _ (Φ s) a a' a a' hg' h_19.1 (hC' s hs.1).2
      (by rwa [inv_inv])).1.1 ⟨(discriminant_fiber_algebra.shift_compatibility_discriminant_fiber_algebra.integrally_closed_iff_condition cl product_gaussian_measure nm h_19.1.1 hk hg' h_19.2.1.1).1 h_19.2.2.1.1.1,
        fun i j hij => h_19.2.2.2 ?_⟩
    show ((y (s ^ N)).2 i).2 = ((y (s ^ N)).2 j).2
    rw [h_19.2.1.2 i, h_19.2.1.2 j, hij]
  let z : Fin n → ℂ → ℂ := fun i s => (s ^ e) ^ k * ((y (s ^ N)).2 i).1
  let w : Fin n → ℂ → ℂ := fun i s => (s ^ e) ^ (k + 1) * ((y (s ^ N)).2 i).2
  have h_convolution_2 : ∀ i, MeromorphicAt (z i) 0 ∧ MeromorphicAt (w i) 0 := fun i => by
    have hp : AnalyticAt ℂ (fun s : ℂ => s ^ N) 0 := analyticAt_id.pow N
    have h0 : (fun s : ℂ => s ^ N) 0 = 0 := zero_pow hN.ne'
    have hs : MeromorphicAt (fun s : ℂ => s ^ e) 0 := analyticAt_id.meromorphicAt.zpow e
    have h₁ : MeromorphicAt (fun s => ((y s).2 i).1) ((fun s : ℂ => s ^ N) 0) := by rw [h0]; exact (h_meromorphic_on i).1
    have h₂ : MeromorphicAt (fun s => ((y s).2 i).2) ((fun s : ℂ => s ^ N) 0) := by rw [h0]; exact (h_meromorphic_on i).2
    exact ⟨(hs.pow k).mul (h₁.comp_analyticAt (g := fun s : ℂ => s ^ N) (x := 0) hp),
      (hs.pow (k + 1)).mul (h₂.comp_analyticAt (g := fun s : ℂ => s ^ N) (x := 0) hp)⟩
  have h_nilpotent_3 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (M' s).eventually_proj_converges ∧ Function.Injective fun i => w i s := by
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with s hs
    exact ⟨proj_converges_ball s hs, fun i j hij => (hy (s ^ N)).2.2.2
      (mul_left_cancel₀ (pow_ne_zero _ (zpow_ne_zero _ hs.2)) hij)⟩
  obtain ⟨a₁, u, hu, hgen, hcusp, hnorm, center_eq_comap_3⟩ := ce g n k d M' r z w hg hr h_k_pow_six_le hd hdiff hC' hb h_convolution_2 h_nilpotent_3
  obtain ⟨v, frame_derivative_formula⟩ := continuous_family_of_solutions relation_monotone_zero_level hk hg' hd hO homogeneous_form_eval_diophantine_approximation_main_2.exists (M := M') (G := (M' 0).cardinality_delta_norm_bounds)
    (fun s hs => ⟨(hC' s hs.1).2, (hC' s hs.1).1⟩) (fun q => (hdiff q).continuousOn.mono sdiff_subset)
    (discriminant_fiber_algebra.twisted_coeff_continuous (C := fun s => (M (s ^ N)).tostep_function_structure_matrix_step_filtration_foundations) hΦ (w_is_integral e) a)
    (discriminant_fiber_algebra.twisted_coeff_continuous (C := fun s => (M (s ^ N)).tostep_function_structure_matrix_step_filtration_foundations) hΦ (w_is_integral e) a') a₁
  refine ⟨u, ⟨hN, hu, hgen, hcusp, fun p => (v p).loc_scale (p.1 ^ (-e)), ?_⟩, hnorm⟩
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, center_eq_comap_3] with s hs hcs
  obtain ⟨psi_single_dot_v_eq_psi_v, cone_satisfaction, det_bound_divisibility⟩ := hcs
  obtain ⟨μ, hμ, hIs⟩ := hI s hs
  have h_19 := hy (s ^ N)
  have h_cond_second := (hC' s hs.1).2
  have hκ : (s ^ (-e) : ℂ) = (μ : ℂ)⁻¹ := by rw [zpow_neg, hμ]
  have hκ' : (s ^ (-e) : ℂ) = ((μ⁻¹ : ℂˣ) : ℂ) := by rw [Units.val_inv_eq_inv_val, hκ]
  have v_eval_ratio_eq := fun l => (frame_derivative_formula s hs l).2
  have h₀ := v_eval_ratio_eq 0
  simp only [sub_zero, one_smul, zero_smul, add_zero] at h₀
  have h₁ := v_eval_ratio_eq 1
  simp only [sub_self, zero_smul, one_smul, zero_add] at h₁
  have hv1 : v (s, 1) = u s := uniqueness_of_solution_analytic_shift_and_subalgebra relation_monotone_zero_level h_cond_second hk hg' hd h₁ psi_single_dot_v_eq_psi_v
  have h_alg_indep_apply : (v (s, 0)).loc_scale (s ^ (-e)) = y (s ^ N) := by
    rw [hκ]
    refine uniqueness_of_solution_analytic_shift_and_subalgebra relation_monotone_zero_level h_19.1 hk hg' hd (equivalence_transport_of_solution cl tr hk hg' h_19.1 h_cond_second hIs ?_) h_19.2.1
    rw [hμ]
    exact h₀
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ l, (((v (s, l)).loc_scale (s ^ (-e))).sub_equiv_mapped_inductive ↔ (v (s, l)).sub_equiv_mapped_inductive) ∧
      (((v (s, l)).loc_scale (s ^ (-e))).good_function_structure_probabilistic_independence_bounds ↔ (v (s, l)).good_function_structure_probabilistic_independence_bounds) := fun l => by
    rw [hκ']
    exact ⟨(tr k d n μ⁻¹ (v (s, l)) hk).1, (tr k d n μ⁻¹ (v (s, l)) hk).2.1⟩
  have hp0 : ∀ i, (v (s, 0)).2 i = (z i s, w i s) := fun i => by
    have h := congrArg (fun x : resolution_configuration_properties k d n => x.2 i) h_alg_indep_apply
    simp only [resolution_configuration_properties.loc_scale] at h
    have hs' : (s ^ e) * s ^ (-e) = 1 := by rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hs.2)]
    simp only [z, w, ← h, ← mul_assoc, ← mul_pow, hs', one_pow, one_mul]
  have intertwining_structured_decomposition_partition_3 : ∀ l i, (v (s, l)).2 i = (1 - l) • (z i s, w i s) + l • (u s).2 i := fun l i => by
    rw [← hp0, ← hv1]
    exact solution_component_linearity l (v_eval_ratio_eq l) h₀ h₁ i
  have hinj : ∀ l, Function.Injective (v (s, l)).2 := fun l i j hij => by
    by_contra kernel_nonzero
    apply det_bound_divisibility i j kernel_nonzero
    rw [intertwining_structured_decomposition_partition_3 l i, intertwining_structured_decomposition_partition_3 l j] at hij
    have e₁ := congrArg Prod.fst hij
    have e₂ := congrArg Prod.snd hij
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e₁ e₂
    linear_combination (((u s).2 i).2 - ((u s).2 j).2 - (w i s - w j s)) * e₁ +
      (z i s - z j s - (((u s).2 i).1 - ((u s).2 j).1)) * e₂
  have h_result_13 : (v (s, 0)).good_function_structure_probabilistic_independence_bounds := (eval2_homogeneous_scaling_compatible_embedding_lifting 0).2.1 (h_alg_indep_apply ▸ h_19.2.2.1)
  refine ⟨fun l => ⟨continuity_of_composed_solution (κ := fun p => p.1 ^ (-e))
      (((w_is_integral (-e)).continuousAt (hO.mem_nhds hs)).comp_of_eq continuousAt_fst rfl) (frame_derivative_formula s hs l).1,
    (eval2_homogeneous_scaling_compatible_embedding_lifting l).1.2 ⟨(discriminant_fiber_algebra.shift_compatibility_discriminant_fiber_algebra.integrally_closed_iff_condition cl product_gaussian_measure nm h_cond_second.1 hk hg' (v_eval_ratio_eq l).1).2 (proj_converges_ball s hs).1, hinj l⟩⟩,
    ?_, h_alg_indep_apply, by rw [← hv1], cone_satisfaction⟩
  exact (finite_bad_parameters relation_monotone_zero_level h_cond_second hk hg' hd (v := fun l => v (s, l)) v_eval_ratio_eq h_result_13).subset fun l hl h =>
    hl ((eval2_homogeneous_scaling_compatible_embedding_lifting l).2.2 h)

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
