module
public import Proofs.transcendence_setup
public import Proofs.specialization_transcendence
public import Proofs.aeval_option_substitution
import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.schur_vanishing_and_height_bounds
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem aeval_zero_implies_algebraic {E Ω : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Algebra E Ω]
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) {c : Ω} (hc : aeval (fun _ => c) μ = 0) : ∃ e, algebraMap E Ω e = c := by
  have morphism_evaluation_at_points : IsAlgebraic ℤ c := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Unit => c := algebraicIndependent_unique_type_iff.2 h
    exact hμ (hind (hc.trans (map_zero _).symm))
  have hint : IsIntegral E c := (morphism_evaluation_at_points.extendScalars (algebraMap ℤ E).injective_int).isIntegral
  exact RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E c
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)))

private theorem invariant_under_equiv_aeval_homogeneous_invariance {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : bounded_dependence_with_constant g y a) : bounded_dependence_with_constant g (y ∘ e) a := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_alg_indep_apply ?_, h_second_component_16.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem transcendence_basis_extension_schur_vanishing_and_height_bounds {G G' : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (bound_result_2 : algebraic_independence_and_fast_growing_iterates G G') (S : number_field_setup) {g : ℕ} {θ : S.k}
    (hS : S.setup_satisfies_conditions g θ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (bounded_dependence_10 : ∀ i, field_extension_data g θ (σ i))
    {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → S.E} (hx : S.ω.base_point_condition o x) (h_x_decomposition : ∀ i, aeval x (σ i) = 0) {g₀ : ℕ}
    (hg₀ : g ≤ g₀) :
    ∃ (m : ℕ) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω)
      (_ : IsScalarTower S.k S.E Ω) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))),
      g₀ ≤ m ∧ G^[50] m ≤ G' g₀ ∧ S.ω.base_point_condition o ξ ∧ (∀ i, aeval ξ (σ i) = 0) ∧
      IsTranscendenceBasis S.E (fun t : T => ξ t) ∧ (∀ l, bounded_dependence_with_constant m (fun t : T => ξ t) (ξ l)) ∧
      def_specialization S.E ξ x ∧ ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, bounded_height_number_field_structure (G^[50] m) h →
        aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 → aeval (fun i => i.elim (algebraMap S.k S.E θ) x) h ≠ 0 := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  have h_field_ext : ∀ i, field_extension_data g θ (S.ρ i) := hD.2.2.2.2.2.2.1
  have place_log_norm_eq : S.r + 1 ≤ g := hD.2.2.2.1
  obtain ⟨μ, hμ0, mu_factor, poly_vanishing_at_theta⟩ := hD.2.1
  have fiber_product_construction : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  let off_diag_param : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x
  obtain ⟨m, Ω, instF, instC, alg_struct_morphism, W, T, hgm, subgroup_index_finite, hspec, hbasis, hsize, h_subsolution⟩ :=
    bound_result_2 g₀ (Option (Fin (S.r + 1))) S.E off_diag_param (by simp; omega)
  letI inst_field : Algebra S.k Ω := ((algebraMap S.E Ω).comp (algebraMap S.k S.E)).toAlgebra
  haveI instT : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h2 : 2 ≤ G^[50] m :=
    le_trans (le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (m + 2)) (hG.2 m)))
      (Function.id_le_iterate_of_id_le fiber_product_construction 49 (G m))
  have h_homogeneous_in_set : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, bounded_height_number_field_structure (G^[50] m) h → aeval off_diag_param h = 0 →
      aeval W h = 0 := fun h hh hx => by_contra fun kernel_nonzero => h_subsolution h hh kernel_nonzero hx
  have h_g_dominates : g ≤ G^[50] m := (hg₀.trans hgm).trans (Function.id_le_iterate_of_id_le fiber_product_construction 50 m)
  have h_extra_14 : W none = algebraMap S.k Ω θ := by
    have h_aeval_det : aeval (fun _ : Unit => W none) μ = 0 := by
      have h := h_homogeneous_in_set (rename (fun _ => none) μ) ((mu_factor.rename _).mono h_g_dominates) (by
        rw [aeval_rename]
        have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k S.E).toIntAlgHom μ
        rw [poly_vanishing_at_theta, map_zero] at h
        exact h.symm)
      rwa [aeval_rename] at h
    obtain ⟨e, he⟩ := aeval_zero_implies_algebraic (E := S.E) hμ0 h_aeval_det
    have hx0 := hspec (X none - C e) (by
      rw [map_sub, aeval_X, aeval_C, ← he]
      exact sub_self _)
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at hx0
    rw [← he, ← hx0]
    exact (IsScalarTower.algebraMap_apply S.k S.E Ω θ).symm
  let ξ : Fin (S.r + 1) → Ω := fun l => W (some l)
  have h_t_prop : (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) = W := by
    funext i
    rcases i with _ | l
    · exact h_extra_14.symm
    · rfl
  have h_intro_var_32 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, field_extension_data g θ p → aeval x p = 0 → aeval ξ p = 0 := by
    intro p ⟨q, hq, hqp⟩ hp
    have hx0 : aeval off_diag_param q = 0 := by
      rw [derivations_and_power_series_independence.aeval_option_elimination θ q off_diag_param rfl, hqp]
      exact hp
    have h := h_homogeneous_in_set q (hq.mono h_g_dominates) hx0
    rwa [derivations_and_power_series_independence.aeval_option_elimination θ q W h_extra_14, hqp] at h
  have h_inr_eq_one : ξ o = 1 := by
    have h := h_homogeneous_in_set (X (some o) - 1) (((poly_variable_degree_bound _).sub_2 (one_is_approximable_at_every_degree 1)).mono h2) (by
      rw [map_sub, aeval_X, map_one]
      exact sub_eq_zero.2 hx.2.1)
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  have hnone : none ∉ T := by
    intro hT
    refine hbasis.1.transcendental ⟨none, hT⟩ ?_
    change IsAlgebraic S.E (W none)
    rw [h_extra_14, IsScalarTower.algebraMap_apply S.k S.E Ω]
    exact isAlgebraic_algebraMap _
  let T₀ : Finset (Fin (S.r + 1)) := Finset.univ.filter fun l => some l ∈ T
  let e : T₀ ≃ T := Equiv.ofBijective (fun t => ⟨some t.1, (Finset.mem_filter.1 t.2).2⟩) (by
    constructor
    · intro a b hab
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val hab))
    · rintro ⟨_ | l, hl⟩
      · exact absurd hl hnone
      · exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, rfl⟩)
  have transcendence_basis : IsTranscendenceBasis S.E fun t : T₀ => ξ t := by
    refine ⟨hbasis.1.comp e e.injective, fun s hs hsub => ?_⟩
    have hr : Set.range (fun t : T₀ => ξ t) = Set.range fun t : T => W t :=
      EquivLike.range_comp (fun t : T => W t) e
    rw [hr] at hsub ⊢
    exact hbasis.2 s hs hsub
  have eventually_near_zero : S.ω.base_point_condition o ξ := ⟨hx.1, h_inr_eq_one, fun i => h_intro_var_32 _ (h_field_ext i) (hx.2.2 i)⟩
  have h_is_pull_family_4 : ∀ i, aeval ξ (σ i) = 0 := fun i => h_intro_var_32 _ (bounded_dependence_10 i) (h_x_decomposition i)
  have hcomp : (fun t : T₀ => ξ t) = (fun t : T => W t) ∘ e := funext fun t => rfl
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ l, bounded_dependence_with_constant m (fun t : T₀ => ξ t) (ξ l) := by
    intro l
    rw [hcomp]
    exact invariant_under_equiv_aeval_homogeneous_invariance e (hsize (some l))
  have homogeneous_submodule_as_span : def_specialization S.E ξ x := by
    intro q hq
    have h := hspec (rename some q) (by rw [aeval_rename]; exact hq)
    rwa [aeval_rename] at h
  have bounded_height_impl : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, bounded_height_number_field_structure (G^[50] m) h →
      aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 → aeval off_diag_param h ≠ 0 := by
    intro h hb kernel_nonzero
    rw [h_t_prop] at kernel_nonzero
    exact h_subsolution h hb kernel_nonzero
  exact ⟨m, Ω, instF, instC, inst_field, alg_struct_morphism, instT, ξ, T₀, hgm, subgroup_index_finite, eventually_near_zero, h_is_pull_family_4, transcendence_basis, log_height_upper_bound_height_bounds_and_monotonicity, homogeneous_submodule_as_span, bounded_height_impl⟩

end valuation_height_bounds_4.derivation_height_main.schur_vanishing_and_height_bounds
