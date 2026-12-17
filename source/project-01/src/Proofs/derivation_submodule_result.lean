import Proofs.filtration_approximation_properties
import Proofs.wronskian_transcendence
import Proofs.dirichlet_span_products

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.wronskian_resultant_transcendence_invariance
open IntermediateField Set Filter
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent (approximation_transfer_3 lattice_structure real_span_lie CompatibleResidueMapClass)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring unit_congruence_pair GoodValuationFamily)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

section
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J
variable {k Ω R L L' τ κ I I' : Type} [Field k] [Field Ω] [Field R] [Field L] [Field L'] [Algebra Ω R] [Algebra Ω L] [Algebra k L]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] {μ : valuation_function_type Ω R} {t : τ → Ω} {y : κ → R}
  {ι : I → R →ₐ[Ω] L} {m c l : ℕ} {b : Fin l → Ω} {g : L}

variable (k μ t y ι m c b) in
def derivation_submodule_wronskian_resultant_transcendence_invariance : Submodule k L where
  carrier := {g | derivation_compatibility_condition_derivation_approximation_framework k μ t y ι m c b g}
  add_mem' p q D hD O hO π hπ := by
    rw [add_mul]
    exact (p D hD O hO π hπ).add (q D hD O hO π hπ)
  zero_mem' D _ O hO π _ := by
    rw [zero_mul]
    exact (pred_submodule D m _ k hO.2).zero_mem
  smul_mem' a g p D hD O hO π hπ := by
    rw [smul_mul_assoc]
    exact (pred_submodule D m _ k hO.2).smul_mem a (p D hD O hO π hπ)
theorem derivation_submodule_mem_iff : g ∈ derivation_submodule_wronskian_resultant_transcendence_invariance k μ t y ι m c b ↔ derivation_compatibility_condition_derivation_approximation_framework k μ t y ι m c b g := Iff.rfl

theorem derivation_submodule_algebra_map (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) [CharZero k] [Algebra k Ω] [Algebra Ω L'] [Algebra k L'] [IsScalarTower k Ω L] [IsScalarTower k Ω L']
    [Fintype I'] [DecidableEq I'] {D₀ : κ → Derivation Ω R R} (cross_term_matrix : graded_system k μ t y D₀) {ι' : I' → R →ₐ[Ω] L'} (e : I ≃ I') (α : L →ₐ[Ω] L')
    (hα : ∀ i a, α (ι i a) = ι' (e i) a) (power_sum_product_bound : good_reduction_existence ι) (scale_submodule : good_reduction_existence ι') (fg : field_extension_finitely_generated k L) (tb : IsTranscendenceBasis k (Z t y ι))
    (h : derivation_compatibility_condition_derivation_approximation_framework k μ t y ι m c b g) : derivation_compatibility_condition_derivation_approximation_framework k μ t y ι' m c b (α g) := by
  intro D' hD' O hO π' hπ
  have le : ⨆ i, (ι' i).fieldRange ≤ α.fieldRange := iSup_le fun i => by
    rintro _ ⟨a, rfl⟩
    exact ⟨ι (e.symm i) a, (hα _ a).trans (congrArg (fun j => ι' j a) (e.apply_symm_apply i))⟩
  have sj : Function.Surjective α := fun x => le (scale_submodule.1.ge mem_top)
  have em := cross_term_matrix.inv I I' L L' ι e.symm (AlgEquiv.ofBijective α ⟨α.toRingHom.injective, sj⟩) O power_sum_product_bound
  have block_index_injection : (fun i => ((AlgEquiv.ofBijective α ⟨α.toRingHom.injective, sj⟩ : L ≃ₐ[Ω] L') : L →ₐ[Ω] L').comp (ι (e.symm i))) = ι' :=
    funext fun i => AlgHom.ext fun a => (hα _ a).trans (congrArg (fun j => ι' j a) (e.apply_symm_apply i))
  rw [block_index_injection] at em
  replace em : μ I' L' ι' O = μ I L ι (O.comap (α : L →+* L')) := em
  obtain ⟨π, rfl⟩ := sj π'
  have eqv : (O.valuation.comap (α : L →+* L')).IsEquiv (O.comap (α : L →+* L')).valuation :=
    Valuation.isEquiv_iff_val_le_one.2 fun {a} => (O.valuation_le_one_iff _).trans ((O.comap (α : L →+* L')).valuation_le_one_iff a).symm
  have un : proper_analytic_action_data (O.comap (α : L →+* L')) π := ⟨fun z => hπ.1 (by rw [z, map_zero]), eqv.lt_one_iff_lt_one.1 hπ.2.1,
    fun a p => (eqv a π).1 (hπ.2.2 _ (eqv.lt_one_iff_lt_one.2 p))⟩
  have o := (valuation_ring_comap_dichotomy O hO.1 (α : L →+* L')).resolve_left fun a => by
    have p : O.valuation (α π⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (a π⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 hπ.1)] at p
    exact p.not_gt hπ.2.1
  obtain ⟨D, hD, -⟩ := (main_result_6_2 k L fg _ _ tb).1
  have := hD.adjoin_separable
  obtain ⟨ε, hz⟩ : ∃ ε : τ ⊕ I × κ ≃ τ ⊕ I' × κ, ∀ a, α (Z t y ι a) = Z t y ι' (ε a) :=
    ⟨Equiv.sumCongr (Equiv.refl τ) (e.prodCongr (Equiv.refl κ)), fun a => by
      rcases a with a | ⟨i, a⟩
      · exact α.commutes _
      · exact hα i _⟩
  have key : ∀ u : τ ⊕ I × κ → L, wronskian_2x2 D' (fun a => α (u (ε.symm a))) = α (wronskian_2x2 D u) := by
    intro u
    have e1 : wronskian_2x2 (D' ∘ ε) (α.restrictScalars k ∘ u) = wronskian_2x2 D' (fun a => α (u (ε.symm a))) := by
      refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self ε _)
      ext a b
      exact congrArg (fun x => D' (ε a) (α (u x))) (ε.symm_apply_apply b).symm
    have e2 : wronskian_2x2 (D' ∘ ε) (α.restrictScalars k ∘ Z t y ι) = 1 := wronskian_of_derivations_is_one fun a b =>
      ((congrArg (D' (ε a)) (hz b)).trans (hD'.dual _ _)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)
    rw [← e1, wronskian_jacobian_factorization (du := hD.dual) (j := α.restrictScalars k) (D' ∘ ε) u, e2, one_mul]
    rfl
  obtain ⟨u, hu, l⟩ := h D hD _ ⟨o, fun a => by
    show α.restrictScalars k (algebraMap k L a) ∈ O
    rw [AlgHom.commutes]
    exact hO.2 a⟩ π un
  obtain ⟨β, hβ, -, eβ⟩ := height_attained (algebraMap Ω L ∘ b) (O.comap (α : L →+* L'))
  beta_reduce at l
  rw [← eβ, ← map_pow, ← map_pow, ← map_mul] at l
  obtain ⟨⟨a, ha⟩, a_prime_decomposition⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 l
  replace a_prime_decomposition : a * (β ^ c * wronskian_2x2 D u ^ m) = g * π ^ (m - m ⌈/⌉ μ I L ι (O.comap (α : L →+* L'))) := a_prime_decomposition
  rw [em, ← map_pow α, ← map_mul α, ← a_prime_decomposition]
  refine ⟨fun a => α (u (ε.symm a)), fun _ => hu _, ?_⟩
  have l : O.valuation (α β) ≤ ht (algebraMap Ω L' ∘ b) O := by
    rcases hβ with rfl | ⟨i, rfl⟩
    · rw [map_one, map_one]
      exact height_one_le_derivation_approximation_framework _ _
    · exact (congrArg O.valuation (α.commutes (b i))).trans_le (valuation_le_height (algebraMap Ω L' ∘ b) O i)
  rw [key, map_mul α, map_mul α, map_pow α, map_pow α, map_mul, map_mul, map_pow, map_pow]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (mul_le_mul' (pow_le_pow_left' l c) le_rfl)

end

open Submodule derivation_approximation_framework.valuation_subring_weighted_homogeneous_transfer.dirichlet_finite_generation_span_products in
theorem main_result_from_power_and_bound (pow : derivation_approximation_framework.steinberg_definition) (bound_span : derivation_approximation_framework.existence_of_filtration_property) : derivation_approximation_framework.def_witness_condition_B := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ tangent_struct tb G_composition holds_commutation_under_algebra_map gt
  obtain ⟨W, hW⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.computable_int_mod (k := dual_algebraic_closure_Q)
  obtain ⟨m, m1, c, l, b, E, V, F, perm_invariant_family_pointwise, mu_prime_at_base, height_estimates, -, gt_implies_trivial_gt, hF, h⟩ := bound_span Ω R τ κ t y D μ tangent_struct tb G_composition holds_commutation_under_algebra_map gt W hW
  obtain ⟨r, ψ, li, rfl⟩ := basis_repr_decomposition perm_invariant_family_pointwise
  refine ⟨m, by omega, c, l, r, b, ψ, fun i => gt_implies_trivial_gt _ (subset_span ⟨i, rfl⟩), fun n L _ _ _ _ ι hι => ?_⟩
  obtain ⟨M, quadratic_form_expr, hM, ev⟩ := h (Fin n) L ι hι
  have r1 := finitely_generated_over_Q_transfer tangent_struct
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R G_composition.fg holds_commutation_under_algebra_map L (Fin n) ι hι
  have r2 : good_ring dual_algebraic_closure_Q R := finitely_generated_over_Q_transfer (tangent_struct.trans G_composition.fg)
  have real_inequality_convexity : good_ring dual_algebraic_closure_Q L := finitely_generated_over_Q_transfer (tangent_struct.trans fL)
  obtain ⟨e, exponential_bound_k_bounded_field_degree_framework, e0⟩ := (Submodule.ne_bot_iff E).1 mu_prime_at_base
  have mem : ∏ i, ι i e ∈ span Ω (M : Set L) := by
    obtain ⟨nat_index_eq, -, pair_three_eq_mul, pair_four_eq_neg⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.full_closure_structure_instance W hW Ω L
    have fr : ∃ᶠ p in approximation_transfer_3, p % m = 1 := dirichlet_theorem m1
    obtain ⟨p, p1, ⟨⟨o⟩, -⟩, main_composite_result_height_bounds, primrec2_pair_fst, primrec2_const_second, hecke_Hv_satisfies_condition⟩ := (fr.and_eventually (nat_index_eq.and ((pair_three_eq_mul _ (finite_singleton (∏ i, ι i e))).and
      ((pair_four_eq_neg _ _ (fg_span (finite_singleton (∏ i, ι i e))) (span_finite_generation quadratic_form_expr)).1.and ((hW.mem R e).and ev))))).exists
    refine primrec2_pair_fst.2.2 ?_ (mem_span_singleton_self _)
    rw [main_composite_result_height_bounds.1, image_singleton, span_singleton_le_iff_mem]
    have := hecke_Hv_satisfies_condition p1 _ rfl (subset_span ⟨fun _ => e, fun _ => (hF p e).1 exponential_bound_k_bounded_field_degree_framework primrec2_const_second, rfl⟩)
    refine span_mono ?_ this
    rintro a ⟨-, g, ceil_ratio_k, rfl⟩
    exact ⟨g, subset_span ceil_ratio_k, rfl⟩
  obtain ⟨a, rescaled_y_flow, a0⟩ := F_b_relation ψ ι (ind _ ψ li) (height_estimates exponential_bound_k_bounded_field_degree_framework) e0 M (fun g hg => (hM g hg).2) mem
  exact ⟨a, (hM _ rescaled_y_flow).1, a0⟩


open transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism in
theorem main_result_full_hypotheses_wronskian_resultant_transcendence_invariance (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (pow : derivation_approximation_framework.steinberg_definition) (ultrafilter_limit_property_via_transfer : derivation_approximation_framework.elementary_transfer_algebraically_closed) (bound_span : derivation_approximation_framework.existence_of_filtration_property) : derivation_approximation_framework.def_witness_condition_A := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ tangent_struct tb hD holds_commutation_under_algebra_map gt
  have : Algebra.IsAlgebraic ℚ dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.computable_int_mod (k := dual_algebraic_closure_Q)
  obtain ⟨m, m1, c, l, b, E, V, F, perm_invariant_family_pointwise, e0, height_estimates, top, gt_implies_trivial_gt, hF, hM⟩ := bound_span Ω R τ κ t y D μ tangent_struct tb hD holds_commutation_under_algebra_map gt W hW
  have := mv_poly_zero_coeff dual_algebraic_closure_Q Ω
  have : good_ring dual_algebraic_closure_Q dual_algebraic_closure_Q := finitely_generated_over_Q_transfer (fg_top_iff.2 inferInstance)
  have := finitely_generated_over_Q_transfer tangent_struct
  have := finitely_generated_over_Q_transfer (tangent_struct.trans hD.fg)
  obtain ⟨ν, ψ, li, rfl⟩ := fg_implies_finite_span perm_invariant_family_pointwise
  obtain ⟨U, hU, hm⟩ := subfield_map_via_germs m m1
  replace hU : (U : Filter ℕ) ≤ approximation_transfer_3 := hU
  obtain ⟨r, B, hB⟩ := uniform_basis_across_ultrafilter U (fun p => lattice_structure (W Ω p)) fun p => subgroup_map (residue_ring_hom_residue_ring_homomorphism (W Ω p)) ψ (F p)
  have hF' : ∀ᶠ p in U, ∀ g ∈ F p, ∃ a : Fin ν → W Ω p, ∑ j, (a j : Ω) • ψ j = g := by
    filter_upwards [hU (fiber_over_set hW Ω R), hU (eventually_finite_set_in_reduction hW ψ), hU (hW.ind Ω R _ _ li)] with p o m1 l1 g hg
    obtain ⟨o⟩ := o
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 ((hF p g).2 hg).1
    exact ⟨fun j => ⟨a j, (co m1 l1 ((hF p _).2 hg).2).1 j⟩, rfl⟩
  have all : ∀ N : ℕ, ∃ (n : ℕ) (w : Fin n → (Fin N × Fin r → Fin ν) → Ω) (T : ℕ → Fin n → dual_algebraic_closure_Q), LinearIndependent dual_algebraic_closure_Q w ∧
      (∀ (s : Fin n → dual_algebraic_closure_Q) (I : Type) [Fintype I] [DecidableEq I] (e : Fin N × Fin r ≃ I), universal_embedding_property dual_algebraic_closure_Q Ω R I fun _ _ _ _ _ ι =>
        derivation_compatibility_condition_derivation_approximation_framework dual_algebraic_closure_Q μ t y ι m c b (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, s i • w i))) ∧ ∀ᶠ p in U, reduction_valuation_roth.value_group_of_family (W dual_algebraic_closure_Q p) (T p) = 1 ∧
        ∃ (a : (Fin N × Fin r → Fin ν) → W Ω p) (c : lattice_structure (W Ω p)), ∑ i, T p i • w i = (W Ω p).subtype ∘ a ∧
          residue_ring_hom_residue_ring_homomorphism (W Ω p) ∘ a = fun J => c * product_of_dets_over_lambda (B p) J := by
    intro N
    obtain ⟨L, _, _, ι, power_sum_product_bound⟩ := pow.1 Ω R hD.fg (Fin N × Fin r)
    let _ : Algebra dual_algebraic_closure_Q L := ((algebraMap Ω L).comp (algebraMap dual_algebraic_closure_Q Ω)).toAlgebra
    have : IsScalarTower dual_algebraic_closure_Q Ω L := .of_algebraMap_eq fun _ => rfl
    obtain ⟨fL, -, -, h_convex_comb_3, lL, -, mp⟩ := pow.2 Ω R hD.fg holds_commutation_under_algebra_map L _ ι power_sum_product_bound
    have := finitely_generated_over_Q_transfer (tangent_struct.trans fL)
    obtain ⟨M, quadratic_form_expr, ceil_ratio_k, sM⟩ := hM _ L ι power_sum_product_bound
    obtain ⟨n, w, T, lw, hw, hT⟩ := hensel_derivative_val_one_factorization hW hU ψ ι (lL _ ψ li) hF' hB quadratic_form_expr (fun g hg => element_in_span_is_evaluation ψ ι (ceil_ratio_k g hg).2)
      (by
        filter_upwards [hU sM, hm] with p h1 h2
        intro _ T e
        exact h1 h2 T e)
    refine ⟨n, w, T, lw, fun s I _ _ e L' _ _ _ _ ι' scale_submodule => derivation_submodule_mem_iff.1 ?_, hT⟩
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha, e1⟩ := hw i
    rw [← e1, ev_of_multilinear_vector]
    refine sum_mem fun π _ => zsmul_mem ?_ _
    obtain ⟨α, hα⟩ := mp L' I ι' ((Equiv.prodCongrRight π).trans e).toEmbedding scale_submodule
    have g1 := derivation_submodule_algebra_map main_result_6_2 gt ((Equiv.prodCongrRight π).trans e) α hα power_sum_product_bound scale_submodule (tangent_struct.trans fL) (transcendence_basis_glue tb (h_convex_comb_3 κ y hD.tb)) (ceil_ratio_k _ ha).1
    rw [homogeneous_submodule_maps_to_span_power] at g1
    simp only [hα] at g1
    exact derivation_submodule_mem_iff.2 g1
  choose n w T lw prod_X_over_list hT using all
  obtain ⟨T', n0, H⟩ := ultrafilter_limit_property_via_transfer W hW U hU n (fun p v => T v.1 p v.2) fun N => (hT N).mono fun p h => h.1
  have s0 : ∀ N, ∑ i, T' ⟨N, i⟩ • w N i ≠ 0 := fun N z =>
    (n0 N).elim fun i h => h (Fintype.linearIndependent_iff.1 (lw N) (fun i => T' ⟨N, i⟩) z i)
  obtain ⟨J₁, left_kernel_of_one_minus_eps⟩ := Function.ne_iff.1 (s0 1)
  obtain ⟨J₀, rfl⟩ : ∃ J₀ : Fin r → Fin ν, J₁ = J₀ ∘ Prod.snd :=
    ⟨fun x => J₁ (0, x), funext fun p => congrArg J₁ (Prod.ext (Subsingleton.elim _ _) rfl)⟩
  obtain ⟨r1, r2⟩ := pass (κ := fun p => lattice_structure (W Ω p)) (O := fun p => W Ω p) (fun p => residue_ring_hom_residue_ring_homomorphism (W Ω p))
    (fun p a z => (residue_map_eq_zero_iff_valuation_lt_one a.2).1 ((residue_coeq a).trans z)) B w (fun p v => T v.1 p v.2) T'
    (H Ω) (fun N => (hT N).mono fun p h => h.2) J₀
  obtain ⟨u, exists_derivative_operator⟩ : ∃ u : (Fin r → Fin ν) → Ω, (fun J : Fin r → Fin ν => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) = u := ⟨_, rfl⟩
  have u0 : u J₀ ≠ 0 := fun z => left_kernel_of_one_minus_eps ((congrFun exists_derivative_operator J₀).trans z)
  rw [exists_derivative_operator] at r1 r2
  have pr := fun N => ae_proportional u0 (s0 N) (r1 N)
  have h_indep_pair_12 := indep_pair_indep li (A := ad u J₀) (J := J₀) fun z => by
    obtain ⟨g, -, e⟩ := pr 1
    refine left_kernel_of_one_minus_eps ((congrFun e _).trans ?_)
    rw [Pi.smul_apply, product_of_dets_over_lambda, Fin.prod_univ_one]
    exact (congrArg (g • ·) z).trans (smul_zero g)
  obtain ⟨poly_f, top'⟩ := delta_implies_algebraic_independence h_indep_pair_12 e0 (fun g hg => by
    obtain ⟨e, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (height_estimates hg)
    refine vanishing_dual_implies_span_membership ψ u0 (r2 e ?_)
    filter_upwards [hB, hU (eventually_finite_set_in_reduction hW e), hU (hW.mem R (∑ j, e j • ψ j))] with p hB m1 rho_inv_mul_eq_one
    exact ⟨fun j => ⟨e j, m1 j⟩, rfl, hB.2.1 ⟨fun j => ⟨e j, m1 j⟩, (hF p _).1 hg rho_inv_mul_eq_one, rfl⟩⟩) top
  refine ⟨m, by omega, c, l, r, b, _, ⟨poly_f, h_indep_pair_12, top'⟩, fun i => gt_implies_trivial_gt _ (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)),
    fun Λ _ _ => ?_⟩
  obtain ⟨g, g_at_base, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, g_at_base, fun L _ _ _ _ ι power_sum_product_bound => ?_⟩
  have g1 := prod_X_over_list _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι power_sum_product_bound
  beta_reduce at g1
  rw [e, map_smul, ev_of_determinant_vector] at g1
  have e2 : single_element (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [single_element, map_sum, map_smul]
  show derivation_compatibility_condition_derivation_approximation_framework dual_algebraic_closure_Q μ t y ι m c b (g • single_element (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1


theorem final_consequence_unconditional : derivation_approximation_framework.final_implication_chain_derivation_approximation_framework_2 := fun main_result_6_2 _ pow _ ultrafilter_limit_property_via_transfer bound_span => ⟨main_result_full_hypotheses_wronskian_resultant_transcendence_invariance main_result_6_2 pow ultrafilter_limit_property_via_transfer bound_span, main_result_from_power_and_bound pow bound_span⟩

end derivation_approximation_framework.wronskian_resultant_transcendence_invariance
