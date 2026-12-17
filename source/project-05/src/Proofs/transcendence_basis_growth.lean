module
public import Proofs.valuation_height_bound_2
public import Proofs.valuation_ring_homomorphism_3
public import Proofs.aeval_option_substitution
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace growth_derivations_and_transcendence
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

theorem transcendence_basis_existence_growth_derivations_and_transcendence {G G' : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (bound_result_2 : algebraic_independence_and_fast_growing_iterates G G') {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (hρ : aeval_scaling_coefficients ρ) {ω : gluing_data_structure_derivation_height_main ρ} (hD : bounded_complexity_condition_derivation_height_main g θ ρ ω) {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hξ : ω.good_point_condition_good_points_derivations o ξ) :
    ∃ (m : ℕ) (T : Finset (Fin (r + 1))), g ≤ m ∧ G^[50] m ≤ G' g ∧
      IsTranscendenceBasis ℚ (fun t : T => ξ t) ∧ ∀ l, bounded_dependence_with_constant m (fun t : T => ξ t) (ξ l) := by
  classical
  have place_log_norm_eq : r + 1 ≤ g := hD.2.2.2.1
  have term_fceebf : ∀ i, field_extension_data g θ (ρ i) := hD.2.2.2.2.2.2.1
  obtain ⟨μ, hμ0, mu_factor, poly_vanishing_at_theta⟩ := hD.2.1
  have fiber_product_construction : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  let y : Option (Fin (r + 1)) → K := fun i => i.elim (algebraMap k K θ) ξ
  let x : Option (Fin (r + 1)) → AlgebraicClosure K := fun i => algebraMap K (AlgebraicClosure K) (y i)
  obtain ⟨m, Ω, _, _, _, W, T, hgm, subgroup_index_finite, hspec, hbasis, hsize, h_subsolution⟩ :=
    bound_result_2 g (Option (Fin (r + 1))) (AlgebraicClosure K) x (by simp; omega)
  letI inst_field : Algebra k Ω := ((algebraMap (AlgebraicClosure K) Ω).comp
    ((algebraMap K (AlgebraicClosure K)).comp (algebraMap k K))).toAlgebra
  have h2 : 2 ≤ G^[50] m :=
    le_trans (le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (m + 2)) (hG.2 m)))
      (Function.id_le_iterate_of_id_le fiber_product_construction 49 (G m))
  have h_g_dominates : g ≤ G^[50] m := hgm.trans (Function.id_le_iterate_of_id_le fiber_product_construction 50 m)
  have hxy : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ,
      aeval x h = algebraMap K (AlgebraicClosure K) (aeval y h) :=
    fun h => (comp_aeval_apply (f := y) (algebraMap K (AlgebraicClosure K)).toIntAlgHom h).symm
  have h_homogeneous_in_set : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ, bounded_height_number_field_structure (G^[50] m) h → aeval y h = 0 →
      aeval W h = 0 := fun h hh hy =>
    by_contra fun kernel_nonzero => h_subsolution h hh kernel_nonzero ((hxy h).trans (by rw [hy, map_zero]))
  have h_rk_apply : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ, aeval W h = 0 → aeval y h = 0 := by
    intro h hW
    have h1 := hspec (MvPolynomial.map (algebraMap ℤ (AlgebraicClosure K)) h)
      (by rw [aeval_map_algebraMap]; exact hW)
    rw [aeval_map_algebraMap, hxy] at h1
    exact (algebraMap K (AlgebraicClosure K)).injective (h1.trans (map_zero _).symm)
  have h_extra_14 : W none = algebraMap k Ω θ := by
    have h_aeval_det : aeval (fun _ : Unit => W none) μ = 0 := by
      have h := h_homogeneous_in_set (rename (fun _ => none) μ) ((mu_factor.rename _).mono h_g_dominates) (by
        rw [aeval_rename]
        have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap k K).toIntAlgHom μ
        rw [poly_vanishing_at_theta, map_zero] at h
        exact h.symm)
      rwa [aeval_rename] at h
    obtain ⟨e, he⟩ := aeval_zero_implies_algebraic (E := AlgebraicClosure K) hμ0 h_aeval_det
    have hx0 := hspec (X none - C e) (by
      rw [map_sub, aeval_X, aeval_C, ← he]
      exact sub_self _)
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at hx0
    rw [← he, ← hx0]
    rfl
  let index_map_2 : Fin (r + 1) → Ω := fun l => W (some l)
  have h_intro_var_32 : ∀ p : MvPolynomial (Fin (r + 1)) k, field_extension_data g θ p → aeval ξ p = 0 → aeval index_map_2 p = 0 := by
    intro p ⟨q, hq, hqp⟩ hp
    have hy0 : aeval y q = 0 := by
      rw [derivations_and_power_series_independence.aeval_option_elimination θ q y rfl, hqp]
      exact hp
    have h := h_homogeneous_in_set q (hq.mono h_g_dominates) hy0
    rwa [derivations_and_power_series_independence.aeval_option_elimination θ q W h_extra_14, hqp] at h
  have h_eval_one : index_map_2 o = 1 := by
    have h := h_homogeneous_in_set (X (some o) - 1) (((poly_variable_degree_bound _).sub_2 (one_is_approximable_at_every_degree 1)).mono h2) (by
      rw [map_sub, aeval_X, map_one]
      exact sub_eq_zero.2 hξ.1.2.1)
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  have aeval_zero_2 : ∀ i, aeval index_map_2 (ρ i) = 0 := fun i => h_intro_var_32 _ (term_fceebf i) (hξ.1.2.2 i)
  have hrel : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval index_map_2 p = 0 := by
    intro p hp
    have h := valuations_heights.normalized_zero_of_nonzero_coord ω hρ hξ index_map_2 aeval_zero_2 (by rw [h_eval_one]; exact one_ne_zero) p hp
    have he : (fun l => index_map_2 l / index_map_2 o) = index_map_2 := by
      funext l
      rw [h_eval_one, div_one]
    rwa [he] at h
  have hnone : none ∉ T := by
    intro hT
    refine hbasis.1.transcendental ⟨none, hT⟩ ?_
    change IsAlgebraic (AlgebraicClosure K) (W none)
    rw [h_extra_14]
    exact isAlgebraic_algebraMap (algebraMap K (AlgebraicClosure K) (algebraMap k K θ))
  let T₀ : Finset (Fin (r + 1)) := Finset.univ.filter fun l => some l ∈ T
  let e : T₀ ≃ T := Equiv.ofBijective (fun t => ⟨some t.1, (Finset.mem_filter.1 t.2).2⟩) (by
    constructor
    · intro a b hab
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val hab))
    · rintro ⟨_ | l, hl⟩
      · exact absurd hl hnone
      · exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, rfl⟩)
  have h_aeval_injective : ∀ p : MvPolynomial T₀ k, aeval (fun t : T₀ => index_map_2 t) p = 0 → p = 0 := by
    intro p hp
    have hE : AlgebraicIndependent (AlgebraicClosure K) fun t : T₀ => index_map_2 t := hbasis.1.comp e e.injective
    have h0 := algebraicIndependent_iff.1 hE
      (MvPolynomial.map ((algebraMap K (AlgebraicClosure K)).comp (algebraMap k K)) p) (by
        rw [aeval_def, eval₂_map]
        exact hp)
    exact MvPolynomial.map_injective _ (RingHom.injective _) (h0.trans (map_zero _).symm)
  have alg_indep_proof : AlgebraicIndependent k fun t : T₀ => ξ t := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply h_aeval_injective p
    have h := hrel (rename (fun t : T₀ => t.1) p) (by rw [aeval_rename]; exact hp)
    rwa [aeval_rename] at h
  have alg_indep_2 : AlgebraicIndependent ℚ fun t : T₀ => ξ t :=
    alg_indep_proof.restrictScalars (algebraMap ℚ k).injective
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ l, bounded_dependence_with_constant m (fun t : T₀ => ξ t) (ξ l) := by
    intro l
    obtain ⟨H, h_alg_indep_apply, h_second_component_16, hH⟩ := invariant_under_equiv_aeval_homogeneous_invariance e (hsize (some l))
    refine ⟨H, h_alg_indep_apply, h_second_component_16, ?_⟩
    let f : Option T₀ → Option (Fin (r + 1)) := fun o => o.elim (some l) fun t => some t.1
    have h := h_rk_apply (rename f H) (by
      rw [aeval_rename]
      refine (congrArg (fun v => aeval v H) ?_).trans hH
      funext o
      cases o <;> rfl)
    rw [aeval_rename] at h
    refine (congrArg (fun v => aeval v H) ?_).trans h
    funext o
    cases o <;> rfl
  have h_all_algebraic : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => ξ t)) (ξ l) := by
    intro l
    have hnot : ¬ AlgebraicIndependent ℚ (fun o : Option T₀ => o.elim (ξ l) fun t : T₀ => ξ t) := by
      intro hi
      obtain ⟨H, h_alg_indep_apply, -, hH⟩ := log_height_upper_bound_height_bounds_and_monotonicity l
      exact h_alg_indep_apply ((hi.restrictScalars (algebraMap ℤ ℚ).injective_int) (hH.trans (map_zero _).symm))
    rw [alg_indep_2.option_iff_transcendental] at hnot
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_contra hc
    exact hnot hc
  have h_forall_c : ∀ c : k,
      IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => ξ t)) (algebraMap k K c) := by
    intro c
    have hc : IsAlgebraic ℚ (algebraMap k K c) := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap
    exact IsAlgebraic.tower_top _ hc
  have cubic_diophantine_bound_for_helper_fn : ∀ z : K, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => ξ t)) z := by
    let L : IntermediateField k K :=
      (algebraicClosure (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => ξ t)) K).toSubfield.toIntermediateField
        fun c => mem_algebraicClosure_iff.2 (h_forall_c c)
    have hle : IntermediateField.adjoin k (Set.range ξ) ≤ L :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun l => mem_algebraicClosure_iff.2 (h_all_algebraic l))
    intro z
    have hz : z ∈ L := hle (by rw [hξ.2.1]; exact IntermediateField.mem_top)
    exact mem_algebraicClosure_iff.1 hz
  have h_transcendence_basis_3 : IsTranscendenceBasis ℚ fun t : T₀ => ξ t := by
    rw [alg_indep_2.isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨cubic_diophantine_bound_for_helper_fn⟩
  exact ⟨m, T₀, hgm, subgroup_index_finite, h_transcendence_basis_3, log_height_upper_bound_height_bounds_and_monotonicity⟩

end growth_derivations_and_transcendence
end valuation_height_bounds_4.derivation_height_main
