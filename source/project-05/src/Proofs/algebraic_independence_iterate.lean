module
public import Proofs.transcendence_setup
public import Proofs.bounded_step_existence
public import Proofs.schur_polynomial_transfer
public import Proofs.power_series_independence
import Proofs.mv_polynomial_l1_norm_2
import Proofs.height_integrality_etale

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace algebraic_independence_and_fast_growing_iterates

private theorem ring_hom_commutes_with_aeval_derivations_and_power_series_independence {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →+* B) (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R B r)
    (g : σ → A) (P : MvPolynomial σ R) : φ (aeval g P) = aeval (fun s => φ (g s)) P := by
  rw [map_aeval, show φ.comp (algebraMap R A) = algebraMap R B from RingHom.ext hφ]
  rfl

theorem algebraic_independent_shifted_vars {ι F : Type} [Field F] (T : Finset ι) (x : ι → F)
    (w : ι → MvPowerSeries T F)
    (h_w_mem_t : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) :
    AlgebraicIndependent F (fun t : T => algebraMap _ (FractionRing (MvPowerSeries T F)) (w t)) := by
  set K := FractionRing (MvPowerSeries T F)
  have hinj : Function.Injective (algebraMap (MvPowerSeries T F) K) := IsFractionRing.injective _ _
  rw [algebraicIndependent_iff]
  intro P hP
  have is_unit_preserved_under_ring_map : aeval (fun t : T => algebraMap _ K (w t)) P = algebraMap _ K (aeval (fun t : T => w t) P) :=
    (ring_hom_commutes_with_aeval_derivations_and_power_series_independence (algebraMap _ K) (fun r => (IsScalarTower.algebraMap_apply F _ K r).symm) _ P).symm
  rw [is_unit_preserved_under_ring_map, map_eq_zero_iff _ hinj] at hP
  simp only [h_w_mem_t] at hP
  set Q : MvPolynomial T F := aeval (fun t : T => C (x t) + X t) P with q_zero_eq
  have hQ : MvPolynomial.coeToMvPowerSeries.ringHom Q =
      aeval (fun t : T => algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) P := by
    rw [q_zero_eq, ring_hom_commutes_with_aeval_derivations_and_power_series_independence _ (fun r => by simp [MvPowerSeries.algebraMap_apply])]
    refine congrArg (fun g => aeval g P) (funext fun t => ?_)
    simp [MvPowerSeries.algebraMap_apply]
  rw [hP, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_eq_zero_iff] at hQ
  have hshift := ring_hom_commutes_with_aeval_derivations_and_power_series_independence (R := F)
    (aeval (fun t : T => (X t - C (x t) : MvPolynomial T F))).toRingHom
    (fun r => by simp) (fun t : T => (C (x t) + X t : MvPolynomial T F)) P
  rw [← q_zero_eq, hQ, map_zero] at hshift
  simpa using hshift.symm

theorem approximant_is_algebraic {E K τ : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {y : τ → K}
    (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : bounded_dependence_with_constant g y x) :
    IsAlgebraic (Algebra.adjoin E (Set.range y)) x := by
  obtain ⟨H, h_alg_indep_apply, -, hH⟩ := hx
  refine not_not.mp fun h => h_alg_indep_apply ?_
  have hind := (hy.option_iff_transcendental x).mpr h
  refine MvPolynomial.map_injective (algebraMap ℤ E) (RingHom.injective_int _) (hind ?_)
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact hH

private theorem iterate_fixed_point_lower_bound (w : ℕ → ℕ) (j m : ℕ) :
    m ≤ (derivations_and_power_series_independence.algebraic_independence_bounding.bound_via_function w)^[j] m :=
  Function.id_le_iterate_of_id_le (fun m => le_max_left m _) j m

theorem grows_at_least_b_plus_two {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b)

theorem integral_le_refl {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) (grows_at_least_b_plus_two hG b)

theorem iterate_bound_by_iterate_G {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (j b : ℕ) :
    (derivations_and_power_series_independence.algebraic_independence_bounding.bound_via_function fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] b ≤ G^[54 * j] b := by
  have fiber_product_construction := integral_le_refl hG
  have house_pow_le_pow_house : ∀ b, (b + 1) ^ (b + 1) ≤ G b := fun b =>
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))) (hG.2 b)
  have hS : ∀ n b, G (G^[n] b) = G^[n + 1] b := fun n b => (Function.iterate_succ_apply' G n b).symm
  have h_approx_bound_11 : ∀ M, derivations_and_power_series_independence.algebraic_independence_bounding.bound_via_function (fun M => G (max (G^[51] M) (G (G^[51] M)))) M ≤
      G^[54] M := by
    intro M
    have hw : G (max (G^[51] M) (G (G^[51] M))) = G^[53] M := by
      rw [max_eq_right (fiber_product_construction _), hS, hS]
    simp only [derivations_and_power_series_independence.algebraic_independence_bounding.bound_via_function, derivations_and_power_series_independence.algebraic_independence_bounding.max_with_power_bound, hw]
    refine max_le (Function.id_le_iterate_of_id_le fiber_product_construction 54 M) ?_
    exact (house_pow_le_pow_house _).trans (hS 53 M).le
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', show 54 * (j + 1) = 54 + 54 * j by ring, Function.iterate_add_apply]
    exact (h_approx_bound_11 _).trans ((hG.1.iterate 54) ih)

theorem iterate_comparison_G_Gprime {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (g j : ℕ) (hj : j ≤ g + 1) :
    G^[50] (G ((derivations_and_power_series_independence.algebraic_independence_bounding.bound_via_function fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1))) ≤
      G' g := by
  have hG := left_kernel_of_one_minus_eps.1
  have fiber_product_construction := integral_le_refl hG
  have h_j_le_span : iterated_99_composition G g ≤ G' g := by simpa using left_kernel_of_one_minus_eps.2 g
  refine le_trans ?_ h_j_le_span
  have hmono := fun n => hG.1.iterate n
  have h_factorization_7 : 52 + 54 * j ≤ G^[99] g := by
    have hy : g + 2 ≤ G g := grows_at_least_b_plus_two hG g
    have h4 : (G g + 2) ^ 4 ≤ G (G g) :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (hG.2 (G g))
    have h_size_bound : 64 ≤ (G g + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ G g + 2 by omega) 3)
    have he : (G g + 2) ^ 4 = (G g + 2) ^ 3 * (G g + 2) := pow_succ _ _
    have h_iterate_bound_33 : G^[2] g ≤ G^[99] g := Function.monotone_iterate_of_id_le fiber_product_construction (by norm_num : 2 ≤ 99) g
    have h2 : G^[2] g = G (G g) := rfl
    have hm := Nat.mul_le_mul_right (G g + 2) h_size_bound
    nlinarith
  calc G^[50] (G ((derivations_and_power_series_independence.algebraic_independence_bounding.bound_via_function fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)))
      = G^[51] ((derivations_and_power_series_independence.algebraic_independence_bounding.bound_via_function fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)) :=
        (Function.iterate_succ_apply G 50 _).symm
    _ ≤ G^[51] (G^[54 * j] (g + 1)) := hmono 51 (iterate_bound_by_iterate_G hG j _)
    _ ≤ G^[51] (G^[54 * j] (G g)) := hmono 51 (hmono _ (le_trans (by omega) (grows_at_least_b_plus_two hG g)))
    _ = G^[51 + 54 * j + 1] g := by rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    _ ≤ G^[G^[99] g] g := Function.monotone_iterate_of_id_le fiber_product_construction (by omega) g

theorem injective_aeval_iff {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (f : A →ₐ[R] B) (hf : Function.Injective f) (v : σ → A) (q : MvPolynomial σ R) :
    aeval (fun i => f (v i)) q = 0 ↔ aeval v q = 0 := by
  rw [← comp_aeval_apply, map_eq_zero_iff f hf]

theorem aeval_map_int_compat {σ E B : Type*} [CommRing E] [CommRing B] [Algebra E B] (v : σ → B)
    (f : MvPolynomial σ ℤ) : aeval v (map (algebraMap ℤ E) f) = aeval v f :=
  aeval_map_algebraMap E v f

theorem aeval_int_alg_hom_unique {σ B : Type*} [CommRing B] (P Q : Algebra ℤ B) (v : σ → B) (f : MvPolynomial σ ℤ) :
    @aeval ℤ B σ _ _ P v f = @aeval ℤ B σ _ _ Q v f := by
  have : P = Q := Algebra.algebra_ext P Q fun r =>
    (eq_intCast (@algebraMap ℤ B _ _ P) r).trans (eq_intCast (@algebraMap ℤ B _ _ Q) r).symm
  subst this
  rfl

def embed_into_algebraic_closure (E : Type) {K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K) :
    ι → AlgebraicClosure (IntermediateField.adjoin E (Set.range w)) :=
  fun l => IsScalarTower.toAlgHom E (IntermediateField.adjoin E (Set.range w))
    (AlgebraicClosure (IntermediateField.adjoin E (Set.range w)))
    ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem aeval_algebraic_closure_iff {E K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K)
    (q : MvPolynomial ι E) : aeval (embed_into_algebraic_closure E w) q = 0 ↔ aeval w q = 0 := by
  let L := IntermediateField.adjoin E (Set.range w)
  let inductive_step_propagation : ι → L := fun l => ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  exact (injective_aeval_iff (IsScalarTower.toAlgHom E L (AlgebraicClosure L)) (algebraMap L _).injective inductive_step_propagation q).trans
    (injective_aeval_iff L.val Subtype.val_injective inductive_step_propagation q).symm

theorem transcendence_basis_from_algebraic_closure {E K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K)
    (T : Finset ι) (hind : AlgebraicIndependent E fun t : T => embed_into_algebraic_closure E w t)
    (halg : ∀ l, IsAlgebraic (Algebra.adjoin E (Set.range fun t : T => embed_into_algebraic_closure E w t)) (embed_into_algebraic_closure E w l)) :
    IsTranscendenceBasis E fun t : T => embed_into_algebraic_closure E w t := by
  let L := IntermediateField.adjoin E (Set.range w)
  let Ω := AlgebraicClosure L
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top]
  refine ⟨hind, ?_⟩
  set is_fourier_type := IntermediateField.adjoin E (Set.range fun t : T => embed_into_algebraic_closure E w t)
  have h_integral_4 : ∀ l, IsIntegral is_fourier_type (embed_into_algebraic_closure E w l) := fun l =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (halg l)).isIntegral
  set N := IntermediateField.adjoin is_fourier_type (Set.range (embed_into_algebraic_closure E w))
  haveI hN : Algebra.IsAlgebraic is_fourier_type N :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨l, rfl⟩; exact h_integral_4 l)
  have hψ : ∀ y : L, algebraMap L Ω y ∈ N := by
    rintro ⟨y, hy⟩
    refine IntermediateField.adjoin_induction (F := E) (s := Set.range w)
      (p := fun y hy => algebraMap L Ω ⟨y, hy⟩ ∈ N) ?_ ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨l, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
    · intro r
      show algebraMap L Ω (algebraMap E L r) ∈ N
      rw [← IsScalarTower.algebraMap_apply]
      exact N.algebraMap_mem ⟨algebraMap E Ω r, is_fourier_type.algebraMap_mem r⟩
    · intro y z hy hz h1 h2
      have e : (⟨y + z, add_mem hy hz⟩ : L) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
      rw [e, map_add]
      exact add_mem h1 h2
    · intro y hy h1
      have e : (⟨y⁻¹, inv_mem hy⟩ : L) = (⟨y, hy⟩ : L)⁻¹ := rfl
      rw [e, map_inv₀]
      exact inv_mem h1
    · intro y z hy hz h1 h2
      have e : (⟨y * z, mul_mem hy hz⟩ : L) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [e, map_mul]
      exact mul_mem h1 h2
  have all_algebraic : ∀ z : Ω, IsAlgebraic N z := by
    intro z
    letI : Algebra L N := ((algebraMap L Ω).codRestrict N hψ).toAlgebra
    haveI : IsScalarTower L N Ω := IsScalarTower.of_algebraMap_eq fun y => rfl
    exact (Algebra.IsAlgebraic.isAlgebraic (R := L) z).extendScalars (RingHom.injective _)
  haveI : Algebra.IsAlgebraic N Ω := ⟨all_algebraic⟩
  exact Algebra.IsAlgebraic.trans is_fourier_type N Ω

end algebraic_independence_and_fast_growing_iterates

theorem step_base_height_bound_derivation_height_main_2 : step_base_height_bound_derivation_height_main_3 := by
  classical
  intro G G' left_kernel_of_one_minus_eps hT g ι E _ _ _ x hcard
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have hL : size_bound_class.entropy_admissibility G := hT.1
  have h_lt_two_pow_2 : Field.jacobian_determinant_nonvanishing := hT.2.1
  have h_deriv_nonvanishing : jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ : Finset ι) (fun _ => (0 : MvPolynomial ι ℤ)) x :=
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v boolean_component_weight _ => funext fun l => boolean_component_weight l (Finset.mem_univ l)⟩
  obtain ⟨j, T, ρ, hj, -, hxs, hbs, -, hex⟩ :=
    derivations_and_power_series_independence.algebraic_independence_bounding.bounded_step_from_initial (m₀ := g + 1) h_deriv_nonvanishing
      (fun i hi => absurd (Finset.mem_univ i) hi) (fun M => G (max (G^[51] M) (G (G^[51] M))))
  set M := (derivations_and_power_series_independence.algebraic_independence_bounding.bound_via_function fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)
  have h_vec_mul_zero_2 : g + 1 ≤ M := algebraic_independence_and_fast_growing_iterates.iterate_fixed_point_lower_bound _ _ _
  have card_option_le : Fintype.card ι ≤ M := hcard.trans h_vec_mul_zero_2
  have m_le_g : M ≤ G^[51] M := Function.id_le_iterate_of_id_le (algebraic_independence_and_fast_growing_iterates.integral_le_refl hG) _ _
  have hjc : j ≤ g + 1 := hj.trans ((Finset.card_le_univ _).trans hcard)
  obtain ⟨b, corollary_Q, h_ball_bound_2, hb⟩ := derivations_and_power_series_independence.exists_power_series_satisfying_relations T ρ x hxs
  let K := FractionRing (MvPowerSeries T E)
  let w' : ι → K := fun l => algebraMap _ K (b l)
  have h_alg_indep_11 : AlgebraicIndependent E (fun t : T => w' t) :=
    algebraic_independence_and_fast_growing_iterates.algebraic_independent_shifted_vars T x b h_ball_bound_2
  let Ω := AlgebraicClosure (IntermediateField.adjoin E (Set.range w'))
  let W : ι → Ω := algebraic_independence_and_fast_growing_iterates.embed_into_algebraic_closure E w'
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have v_le_bound_expr : ∀ q : MvPolynomial ι E, aeval W q = 0 ↔ aeval b q = 0 := fun q =>
    (algebraic_independence_and_fast_growing_iterates.aeval_algebraic_closure_iff w' q).trans
      (algebraic_independence_and_fast_growing_iterates.injective_aeval_iff (IsScalarTower.toAlgHom E (MvPowerSeries T E) K)
        (IsFractionRing.injective (MvPowerSeries T E) K) b q)
  have h_def_specialization_2 : def_specialization E W x := by
    intro q hq
    have h := algebraic_independence_and_fast_growing_iterates.ring_hom_commutes_with_aeval_derivations_and_power_series_independence (R := E)
      (MvPowerSeries.constantCoeff : MvPowerSeries T E →+* E) (fun r => by simp [MvPowerSeries.algebraMap_apply]) b q
    rw [(v_le_bound_expr q).1 hq, map_zero, show (fun s => MvPowerSeries.constantCoeff (b s)) = x from funext corollary_Q] at h
    exact h.symm
  have hspec : structure_equivalence_under_substitution W x := by
    intro f hf
    have h := h_def_specialization_2 (map (algebraMap ℤ E) f) ((algebraic_independence_and_fast_growing_iterates.aeval_map_int_compat W f).trans hf)
    rwa [algebraic_independence_and_fast_growing_iterates.aeval_map_int_compat] at h
  have spectral_independence := fun i (hi : i ∉ T) => (algebraic_independence_and_fast_growing_iterates.aeval_map_int_compat W (ρ i)).symm.trans
    ((v_le_bound_expr _).2 ((algebraic_independence_and_fast_growing_iterates.aeval_map_int_compat b (ρ i)).trans
      ((algebraic_independence_and_fast_growing_iterates.aeval_int_alg_hom_unique _ _ b (ρ i)).trans (hb i hi))))
  have h_alg_indep_5 : AlgebraicIndependent E (fun t : T => W t) := by
    let L := IntermediateField.adjoin E (Set.range w')
    have hL' : AlgebraicIndependent E
        (fun t : T => (⟨w' t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩ : L)) :=
      AlgebraicIndependent.of_comp L.val h_alg_indep_11
    exact hL'.map' (f := IsScalarTower.toAlgHom E L Ω) (algebraMap L Ω).injective
  have linear_indep_lifts : AlgebraicIndependent ℚ (fun t : T => W t) := h_alg_indep_5.restrictScalars (algebraMap ℚ E).injective
  have h_spec_result := h_lt_two_pow_2 ι Ω E T ρ W x hspec spectral_independence hxs
  have hsize : ∀ l, bounded_dependence_with_constant (G M) (fun t : T => W t) (W l) := hL.etale_composition_result M ι Ω T ρ W card_option_le hbs h_spec_result
  refine ⟨G M, Ω, inferInstance, inferInstance, inferInstance, W, T, ?_, ?_, h_def_specialization_2, ?_, hsize, ?_⟩
  · exact le_trans (by omega) (h_vec_mul_zero_2.trans (algebraic_independence_and_fast_growing_iterates.integral_le_refl hG M))
  · exact algebraic_independence_and_fast_growing_iterates.iterate_comparison_G_Gprime left_kernel_of_one_minus_eps g j hjc
  · exact algebraic_independence_and_fast_growing_iterates.transcendence_basis_from_algebraic_closure w' T h_alg_indep_5 fun l =>
      algebraic_independence_and_fast_growing_iterates.approximant_is_algebraic h_alg_indep_5 (hsize l)
  · intro h hh kernel_nonzero
    exact derivations_and_power_series_independence.algebraic_independence_bounding.schur_polynomial_nonvanishing_transfer hL.norm hL.etale_composition_result h_lt_two_pow_2 hxs
      (fun i hi => (hbs i hi).mono m_le_g) (card_option_le.trans m_le_g) W hspec spectral_independence linear_indep_lifts hex h hh kernel_nonzero

end valuation_height_bounds_4.derivation_height_main
