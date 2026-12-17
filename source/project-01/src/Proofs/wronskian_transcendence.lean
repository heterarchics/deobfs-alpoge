import Proofs.spanning_set_filtration
import Proofs.residue_ring_hom_props
import Proofs.char_zero_valuation_subring
import Proofs.alternant_wronskian_resultant
import Proofs.wronskian_transcendence_basis

set_option autoImplicit false
namespace derivation_approximation_framework.wronskian_resultant_transcendence_invariance
open IntermediateField Set Filter
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent (approximation_transfer_3 lattice_structure real_span_lie CompatibleResidueMapClass)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring unit_congruence_pair GoodValuationFamily)
open transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem finitely_generated_over_Q_transfer {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (h : field_extension_finitely_generated dual_algebraic_closure_Q K) : good_ring dual_algebraic_closure_Q K :=
  { mv_poly_zero_coeff dual_algebraic_closure_Q K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }

section
variable {K K' ι : Type} [Field K] [Field K'] [Algebra K K'] {O : ValuationSubring K} {O' : ValuationSubring K'} [CompatibleResidueMapClass O O'] [Fintype ι]
  {f : ι → K'} (h : ∀ i, f i ∈ O') (l : LinearIndependent (lattice_structure O) (real_span_lie O' ∘ f))
include h
theorem map_sum_linear (a : ι → O) : real_span_lie O' (∑ i, (O.subtype ∘ a) i • f i) = ∑ i, residue_ring_hom_residue_ring_homomorphism O (a i) • real_span_lie O' (f i) :=
  (reduction_map_finite_linear_comb (W := O) Finset.univ h fun i => (a i).2).2.trans (Finset.sum_congr rfl fun i _ => congrArg (· • real_span_lie O' (f i)) (residue_coeq (a i)))
include l
theorem coeff_in_ring_if_nonzero {a : ι → K} (z : real_span_lie O' (∑ i, a i • f i) ≠ 0) (i : ι) : a i ∈ O :=
  (co h l (by_contra fun n => z (residue_of_not_mem n))).1 i
theorem valuation_eq_one_from_nonzero_comb {a : ι → K} (z : real_span_lie O' (∑ i, a i • f i) ≠ 0) : reduction_valuation_roth.value_group_of_family O a = 1 := by
  have m := coeff_in_ring_if_nonzero h l z
  refine le_antisymm (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (m i)) (not_lt.1 fun c => z ?_)
  rw [(reduction_map_finite_linear_comb (W := O) Finset.univ h m).2]
  exact Finset.sum_eq_zero fun i _ => by rw [(residue_map_eq_zero_iff_valuation_lt_one (m i)).2 ((valuation_le_sup_weight O a i).trans_lt c), zero_smul]
end

theorem hensel_derivative_val_one_factorization {W : unit_congruence_pair dual_algebraic_closure_Q} (hW : GoodValuationFamily W) {U : Filter ℕ} [U.NeBot] (hU : U ≤ approximation_transfer_3) {Ω R L Λ ρ ν : Type} [Field Ω] [Field R] [Field L] [Algebra dual_algebraic_closure_Q Ω]
    [Algebra Ω R] [Algebra Ω L] [Algebra dual_algebraic_closure_Q L] [IsScalarTower dual_algebraic_closure_Q Ω L] [good_ring dual_algebraic_closure_Q dual_algebraic_closure_Q] [good_ring dual_algebraic_closure_Q Ω] [good_ring dual_algebraic_closure_Q L] [Fintype Λ] [DecidableEq Λ]
    [Fintype ρ] [DecidableEq ρ] [Fintype ν] (ψ : ν → R) (ι : Λ × ρ → R →ₐ[Ω] L) (li : LinearIndependent Ω (symmetric_poly_homogeneous fun i j => ι i (ψ j)))
    {F : ℕ → Set R} (hF : ∀ᶠ p in U, ∀ g ∈ F p, ∃ a : ν → W Ω p, ∑ j, (a j : Ω) • ψ j = g) {B : ∀ p, ρ → ν → lattice_structure (W Ω p)}
    (hB : ∀ᶠ p in U, (∀ x, B p x ∈ subgroup_map (residue_ring_hom_residue_ring_homomorphism (W Ω p)) ψ (F p)) ∧ subgroup_map (residue_ring_hom_residue_ring_homomorphism (W Ω p)) ψ (F p) ⊆ Submodule.span (lattice_structure (W Ω p)) (range (B p)) ∧
      LinearIndependent (lattice_structure (W Ω p)) (B p)) {M : Submodule dual_algebraic_closure_Q L} (fg : M.FG) (hM : ∀ g ∈ M, ∃ a, g = ev Ω (fun i j => ι i (ψ j)) a)
    (h : ∀ᶠ p in U, ∀ [CompatibleResidueMapClass (W Ω p) (W L p)] (T : Submodule (lattice_structure (W Ω p)) (lattice_structure (W L p))),
      T = Submodule.span _ {a | ∃ g : Λ × ρ → R, (∀ i, g i ∈ F p) ∧ a = real_span_lie _ (∏ i, ι i (g i))} →
        T ≤ Submodule.span _ {a | a ∈ T ∧ a ∈ real_span_lie (W L p) '' M}) :
    ∃ (n : ℕ) (w : Fin n → (Λ × ρ → ν) → Ω) (T : ℕ → Fin n → dual_algebraic_closure_Q), LinearIndependent dual_algebraic_closure_Q w ∧
      (∀ i, ∃ a, ev Ω (fun i j => ι i (ψ j)) a ∈ M ∧ alternant_sum a = w i) ∧ ∀ᶠ p in U, reduction_valuation_roth.value_group_of_family (W dual_algebraic_closure_Q p) (T p) = 1 ∧
        ∃ (a : (Λ × ρ → ν) → W Ω p) (c : lattice_structure (W Ω p)), ∑ i, T p i • w i = (W Ω p).subtype ∘ a ∧ residue_ring_hom_residue_ring_homomorphism (W Ω p) ∘ a = fun J => c * product_of_dets_over_lambda (B p) J := by
  obtain ⟨n, w, lw, hw, swap_flag⟩ := finite_gen_lift_independent_evaluation li fg
  have main : ∀ᶠ p in U, ∃ T : Fin n → dual_algebraic_closure_Q, reduction_valuation_roth.value_group_of_family (W dual_algebraic_closure_Q p) T = 1 ∧
      ∃ (a : (Λ × ρ → ν) → W Ω p) (c : lattice_structure (W Ω p)), ∑ i, T i • w i = (W Ω p).subtype ∘ a ∧ residue_ring_hom_residue_ring_homomorphism (W Ω p) ∘ a = fun J => c * product_of_dets_over_lambda (B p) J := by
    filter_upwards [hF, hB, h, hU (fiber_over_set hW Ω L), hU (fiber_over_set hW dual_algebraic_closure_Q L), hU (eventually_finite_set_in_reduction hW (symmetric_poly_homogeneous fun i j => ι i (ψ j))),
      hU (eventually_finite_set_in_reduction hW fun i => ev Ω (fun i j => ι i (ψ j)) (w i)), hU (hW.ind Ω L _ _ li), hU (hW.ind dual_algebraic_closure_Q L _ _ lw)]
      with p hF hB h one_le_I1 one_le_two_pow_nat m1 rho_inv_mul_eq_one l1 sum_type_cardinality_bound
    obtain ⟨one_le_I1⟩ := one_le_I1
    obtain ⟨one_le_two_pow_nat⟩ := one_le_two_pow_nat
    obtain ⟨a, a', c, rescaled_y_flow, z, e1, e2⟩ := valuation_span_proportionality_main (residue_ring_hom_residue_ring_homomorphism (W Ω p)) ψ ι hF hB.1 hB.2.1 hB.2.2 (real_span_lie (W L p)) l1
      (fun a => by rw [ev_proj_commutes]; exact map_sum_linear m1 a) (fun a z => by rw [ev_proj_commutes] at z; exact coeff_in_ring_if_nonzero m1 l1 z) hM h
    obtain ⟨T, hT⟩ := swap_flag a rescaled_y_flow
    refine ⟨T, valuation_eq_one_from_nonzero_comb rho_inv_mul_eq_one sum_type_cardinality_bound ?_, a', c, hT.trans e1, e2⟩
    rw [← hT, map_sum] at z
    simpa only [LinearMap.map_smul_of_tower] using z
  obtain ⟨T, hT⟩ := main.choice
  exact ⟨n, w, T, LinearIndependent.of_comp ((ev Ω fun i j => ι i (ψ j)).restrictScalars dual_algebraic_closure_Q) lw, hw, hT⟩

theorem implies_main_result_wronskian_resultant_transcendence_invariance : derivation_approximation_framework.covering_space_implication := by
  intro main_result_6_2 _ pow ultrafilter_limit_property_via_transfer bound_span Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D tangent_struct tb hD holds_commutation_under_algebra_map gt
  have : Algebra.IsAlgebraic ℚ dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.computable_int_mod (k := dual_algebraic_closure_Q)
  obtain ⟨m, m1, c, l, b, E, V, F, perm_invariant_family_pointwise, e0, height_estimates, top, -, hF, hM⟩ := bound_span Ω R τ κ t y D tangent_struct tb hD holds_commutation_under_algebra_map gt W hW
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
        good_basis_data dual_algebraic_closure_Q t y ι m c b (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, s i • w i))) ∧ ∀ᶠ p in U, reduction_valuation_roth.value_group_of_family (W dual_algebraic_closure_Q p) (T p) = 1 ∧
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
    refine ⟨n, w, T, lw, fun s I _ _ e L' _ _ _ _ ι' scale_submodule => pred_extension_iff.1 ?_, hT⟩
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha, e1⟩ := hw i
    rw [← e1, ev_of_multilinear_vector]
    refine sum_mem fun π _ => zsmul_mem ?_ _
    obtain ⟨α, hα⟩ := mp L' I ι' ((Equiv.prodCongrRight π).trans e).toEmbedding scale_submodule
    have g1 := comap_map_preserves_property main_result_6_2 (t := t) (y := y) ((Equiv.prodCongrRight π).trans e) α hα (tangent_struct.trans fL) (transcendence_basis_glue tb (h_convex_comb_3 κ y hD.tb)) (ceil_ratio_k _ ha).1
    rw [homogeneous_submodule_maps_to_span_power] at g1
    simp only [hα] at g1
    exact pred_extension_iff.2 g1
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
  refine ⟨m, by omega, c, l, r, b, _, ⟨poly_f, h_indep_pair_12, top'⟩, fun Λ _ _ => ?_⟩
  obtain ⟨g, g_at_base, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, g_at_base, fun L _ _ _ _ ι power_sum_product_bound => ?_⟩
  have g1 := prod_X_over_list _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι power_sum_product_bound
  beta_reduce at g1
  rw [e, map_smul, ev_of_determinant_vector] at g1
  have e2 : single_element (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [single_element, map_sum, map_smul]
  show good_basis_data dual_algebraic_closure_Q t y ι m c b (g • single_element (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1

end derivation_approximation_framework.wronskian_resultant_transcendence_invariance
