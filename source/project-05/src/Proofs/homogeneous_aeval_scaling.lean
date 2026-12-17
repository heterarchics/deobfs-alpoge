module
public import Proofs.transcendence_setup
public import Proofs.integral_coefficient_vanishing
public import Proofs.aeval_option_substitution
import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace existence_of_good_extension

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private theorem aeval_rep_vanishes_iff {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {P : ω.pointed_stalk_hom L}
    {x : Fin (r + 1) → L} (h : P.compatibility_condition_extension_data_boundedness x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.kernel_eq_image_pi_smul h (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation P)
  rw [hx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem aeval_zero_implies_algebraic {E Ω : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Algebra E Ω]
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) {c : Ω} (hc : aeval (fun _ => c) μ = 0) :
    ∃ e, algebraMap E Ω e = c := by
  have morphism_evaluation_at_points : IsAlgebraic ℤ c := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Unit => c := algebraicIndependent_unique_type_iff.2 h
    exact hμ (hind (hc.trans (map_zero _).symm))
  have hint : IsIntegral E c := (morphism_evaluation_at_points.extendScalars (algebraMap ℤ E).injective_int).isIntegral
  exact RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E c
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)))

theorem invariant_under_equiv_aeval_homogeneous_invariance {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : bounded_dependence_with_constant g y a) : bounded_dependence_with_constant g (y ∘ e) a := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_alg_indep_apply ?_, h_second_component_16.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

end existence_of_good_extension

theorem step_conditional_height_bound_derivation_height_main_2 : step_conditional_height_bound_derivation_height_main_3 := by
  classical
  intro hC G G' hG bound_result_2 S g θ hS K _ _ o ζ hgen
  obtain ⟨_, hD, -⟩ := hS
  have place_log_norm_eq : S.r + 1 ≤ g := hD.2.2.2.1
  obtain ⟨μ, hμ0, mu_factor, poly_vanishing_at_theta⟩ := hD.2.1
  have fiber_product_construction : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  obtain ⟨K₀, _, _, _, _, Z, ⟨orthogonal_pair_l, ξ, hξ, h_e_on_witt_generators, -⟩, h_mem_z⟩ := S.existence_of_special_extension_derivation_height_main hC hgen
  haveI : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.k K₀).injective
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let x : Option (Fin (S.r + 1)) → K₀ := fun i => i.elim (algebraMap S.k K₀ θ) ξ
  obtain ⟨m, Ω, _, _, _, W, T, hgm, subgroup_index_finite, hspec, hbasis, hsize, h_subsolution⟩ :=
    bound_result_2 g (Option (Fin (S.r + 1))) K₀ x (by simp; omega)
  letI : Algebra S.E Ω := ((algebraMap K₀ Ω).comp (algebraMap S.E K₀)).toAlgebra
  letI : Algebra S.k Ω := ((algebraMap K₀ Ω).comp (algebraMap S.k K₀)).toAlgebra
  haveI : IsScalarTower S.E K₀ Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S.k K₀ Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap K₀ Ω (algebraMap S.k K₀ c) = algebraMap K₀ Ω (algebraMap S.E K₀ (algebraMap S.k S.E c))
    exact congrArg (algebraMap K₀ Ω) (IsScalarTower.algebraMap_apply S.k S.E K₀ c)
  have h_iterate_le_6 : m ≤ G' g := (Function.id_le_iterate_of_id_le fiber_product_construction 50 m).trans subgroup_index_finite
  have h2 : 2 ≤ G^[50] m :=
    le_trans (le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (m + 2)) (hG.2 m)))
      (Function.id_le_iterate_of_id_le fiber_product_construction 49 (G m))
  have h_homogeneous_in_set : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, bounded_height_number_field_structure (G^[50] m) h → aeval x h = 0 →
      aeval W h = 0 := fun h hh hx => by_contra fun kernel_nonzero => h_subsolution h hh kernel_nonzero hx
  have h_g_dominates : g ≤ G^[50] m := hgm.trans (Function.id_le_iterate_of_id_le fiber_product_construction 50 m)
  have h_extra_14 : W none = algebraMap K₀ Ω (algebraMap S.k K₀ θ) := by
    have h_aeval_det : aeval (fun _ : Unit => W none) μ = 0 := by
      have h := h_homogeneous_in_set (rename (fun _ => none) μ) ((mu_factor.rename _).mono h_g_dominates) (by
        rw [aeval_rename]
        have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k K₀).toIntAlgHom μ
        rw [poly_vanishing_at_theta, map_zero] at h
        exact h.symm)
      rwa [aeval_rename] at h
    obtain ⟨e, he⟩ := existence_of_good_extension.aeval_zero_implies_algebraic (E := S.E) hμ0 h_aeval_det
    have hx0 := hspec (X none - C (algebraMap S.E K₀ e)) (by
      rw [map_sub, aeval_X, aeval_C, ← he]
      exact sub_self _)
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at hx0
    rw [← he]
    exact congrArg (algebraMap K₀ Ω) hx0.symm
  let ζ' : Fin (S.r + 1) → Ω := fun l => W (some l)
  have h_one_le_rho : ∀ i, aeval ζ' (S.ρ i) = 0 := by
    intro i
    obtain ⟨q, hq, h_q_norm_lt_rho⟩ := hD.2.2.2.2.2.2.1 i
    have hx0 : aeval x q = 0 := by
      rw [derivations_and_power_series_independence.aeval_option_elimination θ q x rfl, h_q_norm_lt_rho]
      exact hξ.2.2 i
    have h := h_homogeneous_in_set q (hq.mono h_g_dominates) hx0
    rwa [derivations_and_power_series_independence.aeval_option_elimination θ q W h_extra_14, h_q_norm_lt_rho] at h
  have h_eval_at_points : ζ' orthogonal_pair_l = 1 := by
    have h := h_homogeneous_in_set (X (some orthogonal_pair_l) - 1) (((poly_variable_degree_bound _).sub_2 (one_is_approximable_at_every_degree 1)).mono h2) (by
      rw [map_sub, aeval_X, map_one]
      exact sub_eq_zero.2 hξ.2.1)
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  obtain ⟨Z', hZ'⟩ :=
    gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous h_one_le_rho ⟨orthogonal_pair_l, hξ.1, by rw [h_eval_at_points]; exact one_ne_zero⟩
  have hnone : none ∉ T := by
    intro hT
    refine hbasis.1.transcendental ⟨none, hT⟩ ?_
    change IsAlgebraic K₀ (W none)
    rw [h_extra_14]
    exact isAlgebraic_algebraMap _
  let T₀ : Finset (Fin (S.r + 1)) := Finset.univ.filter fun l => some l ∈ T
  let e : T₀ ≃ T := Equiv.ofBijective (fun t => ⟨some t.1, (Finset.mem_filter.1 t.2).2⟩) (by
    constructor
    · intro a b hab
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val hab))
    · rintro ⟨_ | l, hl⟩
      · exact absurd hl hnone
      · exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, rfl⟩)
  have hind : AlgebraicIndependent S.E fun t : T₀ => ζ' t :=
    (hbasis.1.comp e e.injective).restrictScalars (algebraMap S.E K₀).injective
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, Z', orthogonal_pair_l, ζ', T₀,
    ⟨⟨hξ.1, h_eval_at_points, h_one_le_rho⟩, hZ', hind, fun l => ?_⟩, ?_⟩
  · exact (existence_of_good_extension.invariant_under_equiv_aeval_homogeneous_invariance e (hsize (some l))).mono h_iterate_le_6
  ·
    refine Set.eq_univ_of_forall fun p => ?_
    intro q d hq h0
    have h1 : aeval ζ' q = 0 := (existence_of_good_extension.aeval_rep_vanishes_iff hZ' hq).1 h0
    have h2 : aeval ξ q = 0 := by
      have h := hspec (rename some (map (algebraMap S.E K₀) q)) (by
        rw [aeval_rename, aeval_map_algebraMap]
        exact h1)
      rwa [aeval_rename, aeval_map_algebraMap] at h
    have hp : p ∈ S.frobenius_twisted_vector Z := by rw [h_mem_z]; trivial
    exact hp q d hq ((existence_of_good_extension.aeval_rep_vanishes_iff h_e_on_witt_generators hq).2 h2)

end valuation_height_bounds_4.derivation_height_main
