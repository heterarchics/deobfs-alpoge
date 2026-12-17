module

public import Proofs.inner_product_shifted_projection

@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Top
open normed_smul_metric_space
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem ultrafilter_group_extension {I : Type} {𝒰 : Ultrafilter I} {P : I → finite_strict_complete_distance.{0} K} {N : finite_strict_complete_distance.{0} K}
    (U : finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, group_action_on_matroid (H i) (P i)) : ∃ (B : finite_strict_complete_distance.group_action_on_matroid Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S,
        (B.hom g).app ι (U.zmod_char_group_homomorphism S) = U.zmod_char_group_homomorphism fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g =>
    (hH g).mono fun i hi => by simp [π, hi]
  obtain ⟨b', hb'⟩ := U.pi_group_action_lift fun i => (⟨(b i).togroup_action_on_matroid, (b i).theta_log_map⟩ : finite_strict_complete_distance.group_action_on_matroid (H i) (P i))
  refine ⟨⟨⟨fun g => b'.hom (π g), fun ι _ A => ?_, fun g h ι _ A => ?_⟩, fun g => b'.theta_log_map (π g)⟩,
    π, hπ, fun g ι _ S => hb' (π g) ι S⟩ <;> obtain ⟨S, rfl⟩ := U.ultraproduct_map_surjective A <;>
    simp only [hb']
  · exact U.quotient_congruence ((hπ 1).mono fun i hi => by
      rw [show π 1 i = 1 from Subtype.ext hi]
      exact (b i).one ι (S i))
  · exact U.quotient_congruence (((hπ (g * h)).and ((hπ g).and (hπ h))).mono fun i hi => by
      rw [show π (g * h) i = π g i * π h i from
        Subtype.ext (by rw [Subgroup.coe_mul, hi.1, hi.2.1, hi.2.2])]
      exact (b i).mul _ _ ι (S i))

structure flat_sequence (O : equivariant_module K (eventually_basis_fixing_subgroup p)) (Q : single_map_equivalence_data O.a) where
  N : ℕ → finite_strict_complete_distance.{0} K
  c : ∀ n, finite_strict_complete_distance.chain_transfer_class O.M (N n)
  V' : ∀ n, (N n).F
  edge_point : ∀ n, finite_strict_complete_distance.asymptotic_cone_structure (c n) (step_integral Q (A p n)) (V' n)
  Ω : equivariant_module K (eventually_basis_fixing_subgroup p)
  U : finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation (hyperfilter ℕ) N Ω.M
  r_equivariance_under_sl2z : ∀ g ι [Fintype ι] (S : O.M.Sub ι),
    (U.map_gen_x c).to_onnf_abbrev ι ((O.a.hom g).app ι S) = (Ω.a.hom g).app ι ((U.map_gen_x c).to_onnf_abbrev ι S)
  ultrafilter_approx_cond : ∀ g (x : ℕ → O.M.F), (step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable (hyperfilter ℕ) fun n => (c n).to_module_map (x n) ⊞₂ V' n) →
    Ω.a.to_module_map g (U.ultralimit fun n => (c n).to_module_map (x n) ⊞₂ V' n) =
      U.ultralimit fun n => (c n).to_module_map (O.a.to_module_map g (x n)) ⊞₂ V' n

variable {O : equivariant_module K (eventually_basis_fixing_subgroup p)} {Q : single_map_equivalence_data O.a}
private theorem tail_span {s : ℕ → Prop} (h : ∀ᶠ n in atTop, s n) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n :=
  hyperfilter_le_cofinite (by rwa [Nat.cofinite_eq_atTop])

theorem hyperfilter_limit_nonempty (hQ : Q.support_function_maximizer_membership) : Nonempty (flat_sequence O Q) := by
  let a : ∀ n, group_action_on_matroid (lift_matrix_invariance (A p n)) O.M := fun n => O.a.comp (lift_matrix_invariance (A p n)).subtype
  have fix : ∀ n (g : lift_matrix_invariance (A p n)), (a n).to_module_map g (step_integral Q (A p n)) = step_integral Q (A p n) := fun n g => by
    rw [group_action_on_matroid.comp_coe_x, quadratic_form_map_equivariance hQ]
    exact congrArg (step_integral Q) (stabilizer_implies_map_eq_self g.2)
  choose N c V' b hc using fun n =>
    finite_strict_complete_distance.group_action_embedding_existence O.M (step_integral Q (A p n)) ⟨(a n).togroup_action_on_matroid, (a n).theta_log_map⟩ (fix n)
  have mass : ∀ n, (N n).lift_sum_formula = 1 := fun n => (isometry_preserves_probabilistic_independence_bounds_2 (c n)).trans O.one
  obtain ⟨h_module_structure, ⟨U⟩⟩ := finite_strict_complete_distance.ultraproduct_existence (hyperfilter ℕ) N 1 fun n => (mass n).le
  obtain ⟨B, π, hπ, hB⟩ := ultrafilter_group_extension U (fun n => lift_matrix_invariance (A p n))
    (fun g => tail_span (eventually_in_stabilizer g)) fun n => ⟨(b n).togroup_action_on_matroid, (b n).theta_log_map⟩
  have one : h_module_structure.lift_sum_formula = 1 :=
    tendsto_nhds_unique U.ultraproduct_tendsto (tendsto_const_nhds.congr fun n => (mass n).symm)
  let sign_form : ∀ n, group_action_on_matroid (lift_matrix_invariance (A p n)) (N n) := fun n => ⟨(b n).togroup_action_on_matroid, (b n).theta_log_map⟩
  refine ⟨⟨N, c, V', fun n => (hc n).1, ⟨h_module_structure, ⟨B.togroup_action_on_matroid, B.theta_log_map⟩, one⟩, U, fun g ι _ S => ?_,
    fun g x hx => ?_⟩⟩
  · show U.zmod_char_group_homomorphism (fun n => (c n).to_onnf_abbrev ι ((O.a.hom g).app ι S)) =
      (B.hom g).app ι (U.zmod_char_group_homomorphism fun n => (c n).to_onnf_abbrev ι S)
    rw [hB]
    exact U.quotient_congruence ((hπ g).mono fun n hn =>
      (congrArg (fun g' => (c n).to_onnf_abbrev ι ((O.a.hom g').app ι S)) hn.symm).trans
        ((hc n).2.1 (π g n) ι S))
  · refine (U.ultra_limit_torsion_action_formula (b := B) (φ := fun n => (b n).hom (π g n)) (fun n => (b n).hom_is_group_hom _)
      (hB g Unit) hx).trans ((U.ultraproduct_submodule_lattice_hom Unit).ultralimit_respects_ae_equality ((hπ g).mono fun n hn => ?_))
    have e2 := (congrArg (fun g' => (c n).to_module_map (O.a.to_module_map g' (x n))) hn.symm).trans
      (equivariant_matroid_morphism.morphism_equivariance (a := a n) (b := sign_form n) ⟨c n, (hc n).2.1⟩ (π g n) (x n))
    show (b n).to_module_map (π g n) ((c n).to_module_map (x n) ⊞₂ V' n) = _
    rw [finite_strict_complete_distance.group_action_on_matroid.equivariant_map_additive, (hc n).2.2.1]
    exact congrArg (· ⊞₂ V' n) e2.symm

namespace flat_sequence
variable (T : flat_sequence O Q)
def d : equivariant_matroid_morphism O.a T.Ω.a := ⟨T.U.map_gen_x T.c, T.r_equivariance_under_sl2z⟩
def low (φ : complex_structure_matrix p) (n : ℕ) : (T.N n).F := (T.c n).to_module_map (step_integral Q (A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
def H (φ : complex_structure_matrix p) : T.Ω.M.F := T.U.ultralimit (T.low φ)
theorem d_apply_eq_ultraproduct_c (x : O.M.F) : T.d.to_module_map x = T.U.ultralimit fun n => (T.c n).to_module_map x := T.U.cone_map_eq_cofinite_map T.c x
private theorem c_n_maps_to_hyperfilter (x : O.M.F) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable (hyperfilter ℕ) fun n => (T.c n).to_module_map x :=
  finite_strict_complete_distance.ultraproduct_module_structure_matroid_filtration_valuation.ultrafilter_limit_of_morphism_images T.c x
private theorem ultraproduct_inner_product_well_defined {x y : ∀ n, (T.N n).F} (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable (hyperfilter ℕ) x)
    (hy : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable (hyperfilter ℕ) y) (h : ∀ᶠ n in atTop, fin_sum_inclusion (x n) (y n) = 0) :
    fin_sum_inclusion (T.U.ultralimit x) (T.U.ultralimit y) = 0 :=
  tendsto_nhds_unique ((T.U.ultraproduct_submodule_lattice_hom Unit).binary_op_continuous hx hy)
    (tendsto_const_nhds.congr' ((tail_span h).mono fun _ e => e.symm))
variable (hQ : Q.support_function_maximizer_membership) {u v : finsupp_zmod_p p} {φ ψ : complex_structure_matrix p}
include hQ
theorem low_eventually_dominates (h : φ u ≠ 0) : ∀ᶠ n in atTop, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((T.c n).to_module_map (Q.F u)) (T.low φ n) :=
  (eventually_in_admissible_subspace u).mono fun n hn => Top.low_eventually_dominates hQ (T.edge_point n) hn h
theorem low_phi_in_hyperfilter (h : φ ≠ 0) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
    by_contra! e
    exact h (LinearMap.ext e)
  refine .bounded_of_constant_measure (μ := (Q.F u).measure_m_equals_opaque_constant.map Neg.neg) (tail_span ((T.low_eventually_dominates hQ hu).mono fun n hn => ?_))
  rw [hn.measure_m_equals_opaque_constant, (T.c n).determinant_preserves_first_component]
theorem weight_inverse_exists (h : φ u ≠ 0) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (T.d.to_module_map (Q.F u)) (T.H φ) := by
  have hφ : φ ≠ 0 := by rintro rfl; exact h rfl
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, T.d_apply_eq_ultraproduct_c, H, ← ((T.U.ultraproduct_submodule_lattice_hom Unit).lim_add_x (c_n_maps_to_hyperfilter T _) (T.low_phi_in_hyperfilter hQ hφ)).2,
    (T.U.ultraproduct_submodule_lattice_hom Unit).ultralimit_respects_ae_equality (y := fun _ => step_function_structure_entropy_decomposition_determinant.const 0) (tail_span (T.low_eventually_dominates hQ h)),
    ((T.U.ultraproduct_submodule_lattice_hom Unit).constant_seq_converges 0).2, step_function_structure_entropy_decomposition_determinant.zero_eq_const_zero]
theorem d_F_u_orthogonality (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    fin_sum_inclusion (T.d.to_module_map (Q.F u)) (T.d.to_module_map (Q.F v)) = 0 ∧ fin_sum_inclusion (T.d.to_module_map (Q.F u)) (T.H ψ) = 0 := by
  have hψ : ψ ≠ 0 := by rintro rfl; exact h₁ rfl
  have ev := ((eventually_in_admissible_subspace u).and (eventually_in_admissible_subspace v)).mono fun n hn =>
    Top.d_F_u_orthogonality hQ (T.edge_point n) hn.1 hn.2 u0 h₀ h₁
  simp only [d_apply_eq_ultraproduct_c]
  exact ⟨ultraproduct_inner_product_well_defined T (c_n_maps_to_hyperfilter T _) (c_n_maps_to_hyperfilter T _) (ev.mono fun _ h => h.1),
    ultraproduct_inner_product_well_defined T (c_n_maps_to_hyperfilter T _) (T.low_phi_in_hyperfilter hQ hψ) (ev.mono fun _ h => h.2)⟩
theorem kernel_projections_orthogonal_and_meet (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    fin_sum_inclusion (T.H φ) (T.H ψ) = 0 ∧ T.H φ ⊞₂ T.H ψ =
      T.U.ultralimit fun n =>
        (T.c n).to_module_map (step_integral Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ T.V' n := by
  have h_phi_ne_zero : φ ≠ 0 := by rintro rfl; exact hφ rfl
  have psi_prop : ψ ≠ 0 := by rintro rfl; exact h₁ rfl
  have ev := ((eventually_in_admissible_subspace u).and (eventually_in_admissible_subspace v)).mono fun n hn =>
    Top.kernel_projections_orthogonal_and_meet hQ (T.edge_point n) hn.1 hn.2 hφ h₀ h₁
  refine ⟨ultraproduct_inner_product_well_defined T (T.low_phi_in_hyperfilter hQ h_phi_ne_zero) (T.low_phi_in_hyperfilter hQ psi_prop) (ev.mono fun _ h => h.1), ?_⟩
  rw [H, H, ← ((T.U.ultraproduct_submodule_lattice_hom Unit).lim_add_x (T.low_phi_in_hyperfilter hQ h_phi_ne_zero) (T.low_phi_in_hyperfilter hQ psi_prop)).2]
  exact (T.U.ultraproduct_submodule_lattice_hom Unit).ultralimit_respects_ae_equality (tail_span (ev.mono fun _ h => h.2))
theorem Omega_a_action_on_H_phi (g : eventually_basis_fixing_subgroup p) (h : φ ≠ 0) : T.Ω.a.to_module_map g (T.H φ) = T.H (twist_by_subgroup_element g φ) := by
  refine (T.ultrafilter_approx_cond g (fun n => step_integral Q (A p n ⊓ LinearMap.ker φ)) (T.low_phi_in_hyperfilter hQ h)).trans ?_
  refine (T.U.ultraproduct_submodule_lattice_hom Unit).ultralimit_respects_ae_equality (tail_span ((eventually_in_stabilizer g).mono fun n hn => ?_))
  have := finiteDimensional_of_le (inf_le_left : A p n ⊓ LinearMap.ker φ ≤ A p n)
  simp only [low]
  rw [quadratic_form_map_equivariance hQ, submodule_map_inf_compatibility hn]
theorem d_F_additive (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    T.d.to_module_map (Q.F u ⊞₂ Q.F v) = T.d.to_module_map (Q.F u) ⊞₂ T.d.to_module_map (Q.F v) := by
  have v0 : v ≠ 0 := by rintro rfl; exact h₁ (map_zero ψ)
  have out : u ∉ row_update_single v := fun hu => by
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hu
    rw [map_smul, smul_eq_mul] at h₀
    rcases mul_eq_zero.1 h₀ with height_zero_real | e
    exacts [u0 (by rw [height_zero_real, zero_smul]), h₁ e]
  have step : ∀ n, u ∈ A p n ∧ v ∈ A p n →
      (T.c n).to_module_map (Q.F u ⊞₂ Q.F v) = (T.c n).to_module_map (Q.F u) ⊞₂ (T.c n).to_module_map (Q.F v) := fun n hn => by
    refine step_function_structure_entropy_decomposition_determinant.dist_eq_implies_midpoint _ _ _ ((T.edge_point n).lift_commute_and_matrix_identity ?_)
    have trace_zero_sl2_subalgebra : row_update_single u ≤ A p n := (span_singleton_le_iff_mem _ _).2 hn.1
    have e2_matrix_product : row_update_single v ≤ A p n := (span_singleton_le_iff_mem _ _).2 hn.2
    rw [← quadratic_form_singleton hQ v0, ← quadratic_form_extension hQ out, ← quadratic_form_singleton hQ u0, hermitian_trace_form_symmetric,
      subspace_pairing_value hQ (sup_le trace_zero_sl2_subalgebra e2_matrix_product), hermitian_trace_form_symmetric, subspace_pairing_value hQ trace_zero_sl2_subalgebra, hermitian_trace_form_symmetric, subspace_pairing_value hQ e2_matrix_product,
      adjoin_vector_increases_dim_by_one out, finrank_span_singleton u0, finrank_span_singleton v0]
    push_cast
    ring
  simp only [d_apply_eq_ultraproduct_c]
  rw [← ((T.U.ultraproduct_submodule_lattice_hom Unit).lim_add_x (c_n_maps_to_hyperfilter T _) (c_n_maps_to_hyperfilter T _)).2]
  exact (T.U.ultraproduct_submodule_lattice_hom Unit).ultralimit_respects_ae_equality
    (tail_span (((eventually_in_admissible_subspace u).and (eventually_in_admissible_subspace v)).mono step))
theorem Omega_a_isometry_instance : good_pair_structure_probabilistic_independence_bounds T.Ω.a (fun v => T.d.to_module_map (Q.F v)) T.H where
  module_map_equiv g v boolean_component_weight := by simp only [← T.d.morphism_equivariance, Q.module_map_equiv g v boolean_component_weight]
  module_map_eq g φ hφ := T.Omega_a_action_on_H_phi hQ g hφ.1
  f_map_smul c d hc := by simp only [Q.f_map_smul c d hc]
  h_map_smul c φ hc := by
    simp only [H]
    congr 1
    funext n
    simp only [low, LinearMap.ker_smul φ c hc]
  mean := (inverse_isometry_preserves_probabilistic_independence_bounds_2 (d := T.d.tochain_transfer_class) (Q.F (e p 0))).trans Q.mean
  weight_inverse_exists := T.weight_inverse_exists hQ (by simp)
  inner_product_zero := (T.d_F_u_orthogonality hQ (ψ := dual_eval_map p 1) (basis_ne_zero_x 0) (by simp) (by simp)).1
  inner_product_zero_3 := (T.d_F_u_orthogonality hQ (v := e p 1) (basis_ne_zero_x 0) (by simp) (by simp)).2
  orthogonality_eq := (T.kernel_projections_orthogonal_and_meet hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  f_add_indep_swap := by
    have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (dual_eval_map p 0) h
    beta_reduce
    rw [← T.d_F_additive hQ (ψ := dual_eval_map p 1 - dual_eval_map p 0) ne (by simp) (by simp),
      ← T.d_F_additive hQ (ψ := dual_eval_map p 1) (basis_ne_zero_x 0) (by simp) (by simp), Q.f_add_indep_swap]
  h_entropy_sum_eq := by
    have k : LinearMap.ker (dual_eval_map p 1) ⊓ LinearMap.ker (dual_eval_map p 0 + dual_eval_map p 1) =
        LinearMap.ker (dual_eval_map p 1) ⊓ LinearMap.ker (dual_eval_map p 0) := by
      ext w
      simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply, coeff_map_id]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by simpa [h1] using h2⟩
    rw [(T.kernel_projections_orthogonal_and_meet hQ (u := e p 0) (v := e p 1) (φ := dual_eval_map p 0 + dual_eval_map p 1) (by simp) (by simp)
      (by simp)).2, (T.kernel_projections_orthogonal_and_meet hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    simp only [inf_assoc, k]
theorem transitive_via {n n' : O.M.F} (ho : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hk : ∀ i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (Q.F (e p i))) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (T.d.to_module_map n) (T.d.to_module_map n') ∧
      ∀ i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (T.d.to_module_map n) (T.d.to_module_map n') (T.H (dual_eval_map p i)) := by
  have orthogonal_pair_prop : ∀ i m, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((T.c m).to_module_map n) ((T.c m).to_module_map n') ∧
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate ((T.c m).to_module_map n) ((T.c m).to_module_map n') (T.low (dual_eval_map p i) m) := fun i m =>
    congruence_preserved_under_shift (T.edge_point m) ho (relation_holds_on_finset_span hQ ho hk _)
      (by rw [supported_kernel_intersection]; exact relation_holds_on_finset_span hQ ho hk _)
  have o : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (T.d.to_module_map n) (T.d.to_module_map n') := T.U.isometry_preserves_eq_dist T.c (.of_forall fun m => (orthogonal_pair_prop 0 m).1)
  refine ⟨o, fun i => (step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.bilinear_form_tau_equivalence o _).2 ?_⟩
  have hi : dual_eval_map p i ≠ 0 := fun z => by simpa using congrArg (· (e p i)) z
  have lim := ((T.U.ultraproduct_submodule_lattice_hom Unit).binary_op_continuous (T.low_phi_in_hyperfilter hQ hi) (c_n_maps_to_hyperfilter T n)).add
    ((T.U.ultraproduct_submodule_lattice_hom Unit).binary_op_continuous (T.low_phi_in_hyperfilter hQ hi) (c_n_maps_to_hyperfilter T n'))
  rw [d_apply_eq_ultraproduct_c, d_apply_eq_ultraproduct_c]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m => (((orthogonal_pair_prop i m).1.bilinear_form_tau_equivalence _).1 (orthogonal_pair_prop i m).2).symm)

end flat_sequence

theorem existence_of_isometric_embedding (O : equivariant_module K (eventually_basis_fixing_subgroup p)) (Q : single_map_equivalence_data O.a) (hQ : Q.support_function_maximizer_membership) :
    ∃ (O' : equivariant_module K (eventually_basis_fixing_subgroup p)) (d : equivariant_matroid_morphism O.a O'.a) (P : full_equivalence_data O'.a),
      (∀ v ≠ 0, P.F v = d.to_module_map (Q.F v)) ∧
      ∀ G : full_equivalence_data O.a, Q.bounded_pairwise_condition G →
        ∃ G' : full_equivalence_data O'.a, d.perm_preserves_agreement_sets G G' ∧ full_equivalence_data.all_four_evals_vanish G' P := by
  obtain ⟨T⟩ := hyperfilter_limit_nonempty (O := O) hQ
  refine ⟨T.Ω, T.d, (T.Omega_a_isometry_instance hQ).dense_embedding_construction_dense_module_evaluation_3, fun v _ => rfl, fun G hG => ?_⟩
  obtain ⟨o, hk⟩ := T.transitive_via hQ G.weight_inverse_exists (eval_zero_on_generator hG)
  exact ⟨G.map T.d o, ⟨rfl, rfl⟩, full_equivalence_data.all_four_evals_vanish.symm
    ⟨(relation_triple_preserved_under_embedding (d := T.d.tochain_transfer_class) o (eval_zero_on_generator hG 0)).1, hk 0,
      (relation_triple_preserved_under_embedding (d := T.d.tochain_transfer_class) o (eval_zero_on_generator hG 1)).1, hk 1⟩⟩
