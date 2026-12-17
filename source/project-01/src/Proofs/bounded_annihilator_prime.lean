import Proofs.gauge_data_framework
import Proofs.algebraic_independence_finite
import Proofs.minimal_prime_bounds

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.C.minimal_prime_bounds
open MvPolynomial NumberField Module IntermediateField derivation_frame_existence ideal_saturation_main_theorems.bounded_degree_ideal_equigenericity ideal_saturation_main_theorems.B ideal_saturation_main_theorems.B.reindex_chart_construction
variable {N n d c : ℕ} {K : Type} [Field K] [NumberField K]

def Q (P : Ideal (MvPolynomial (Fin (n + 1)) (AlgebraicClosure K))) (I : Ideal (exponential_map_posdef N K)) : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : Algebra (AlgebraicClosure K) R) (x : Fin N → R) (t : Fin (n + 1) → R),
    good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ adjoin (AlgebraicClosure K) (Set.range t) = ⊤ ∧
      RingHom.ker (aeval t : _ →ₐ[AlgebraicClosure K] R) = P

theorem F_b_relation (pointwise_subset_of_family_eq : saturation_axioms) (gb : graded_system_axioms) (fb : field_extension_ideal_axioms) (ge : is_denominator) (gl_integral_lift : good_point_uniqueness_and_base_change) (pb : existence_good_point_prime_generates) {S} {B : ℝ} {I : Ideal (exponential_map_posdef N K)}
    (g : bounded_degree_ideal_equigenericity.bounded_degree_ideal n d S I) (h : bounded_degree_extension_effective_nullstellensatz_framework n c B I) : n + 1 ≤ N ∧ ∃ χ : exponential_map_posdef (n + 1) K, χ ≠ 0 ∧ χ.totalDegree ≤ c ∧
      (∀ α, Height.logHeight₁ (χ.coeff α) ≤ B) ∧ ∃ P ∈ (Ideal.span {map (algebraMap K (AlgebraicClosure K)) χ}).minimalPrimes, Q P I := by
  classical
  let Ω := AlgebraicClosure K
  obtain ⟨L, R, _, _, _, _, _, x, t, χ, lc, fx, gt, c0, bound_card_product_function_space, commutator_N_d, ht⟩ := h
  have ex_mem_degree_sum : entropy_axioms_full n d 0 0 (I.map (map (algebraMap K L))) := up pointwise_subset_of_family_eq fb ⟨g.2.1, g.1.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _,
    fun k _ φ y residual_vector z => (g.1.smooth k φ y residual_vector z).imp fun w q => ⟨1, q.1, q.2, one_ne_zero, fun _ _ => by simp⟩⟩
  obtain ⟨s, G_composition, e⟩ := fg_implies_finite_span pointwise_subset_of_family_eq gb ge ex_mem_degree_sum
  obtain ⟨R₀, _, _, x₀, g₀, r₀, u₀⟩ := pb N n d L s _ G_composition (by rw [vpolynomial_gen_commutes_with_map fb, e]; exact (from_2 pointwise_subset_of_family_eq (up pointwise_subset_of_family_eq fb ex_mem_degree_sum)).2.1)
  have nested_aeval_evaluation_map : specializes_from_closed_point (Subtype.val : s → _) x := ⟨⟨fun z => g₀.1.1 (funext fun l => ((from_2 pointwise_subset_of_family_eq ex_mem_degree_sum).2.2 l ((fx.1 _ 1 (isHomogeneous_X L l)).2 (by simp [z]))).elim),
    fun p k h => (Iff.of_eq (congrArg (p ∈ ·) e)).trans (fx.1 p k h)⟩, fx.2⟩
  obtain ⟨pt, -, un, ex⟩ := gl_integral_lift N d L R s _ x G_composition.1 nested_aeval_evaluation_map
  obtain ⟨ε⟩ := un R₀ x₀ g₀
  let φ : L →ₐ[K] Ω := IsAlgClosed.lift
  obtain ⟨⟨R', _, _, j, li⟩, ex⟩ := ex Ω φ.toRingHom
  have h_renaming_exists := (ex R' j (fun a h => (IntermediateField.mem_bot.1 (u₀ _ (h.algHom ε.toAlgHom))).elim fun b q => IntermediateField.mem_bot.2 ⟨b, ε.injective ((ε.commutes b).trans q)⟩) li).1
  let _ : Algebra L Ω := φ.toRingHom.toAlgebra
  have e' : saturation_2 (gen (span_2 φ.toRingHom (Subtype.val : s → _))) = I.map (map (algebraMap K Ω)) := (vpolynomial_gen_commutes_with_map fb _).trans (by
    rw [e, Ideal.map_map]
    exact congrArg (Ideal.map · I) (RingHom.ext fun p => (MvPolynomial.map_map _ _ p).trans (congrArg (map · p) φ.comp_algebraMap)))
  have to_algebra_object : ∀ p, aeval (j ∘ t) (map φ.toRingHom p) = j (aeval t p) := RingHom.congr_fun (show (aeval (j ∘ t) : _ →ₐ[Ω] R').toRingHom.comp (map φ.toRingHom) = j.comp (aeval t : _ →ₐ[L] R).toRingHom from
    ringHom_ext (fun a => by simp [li.1]) fun i => by simp)
  have gt' : adjoin Ω (Set.range (j ∘ t)) = ⊤ := top_le_iff.1 (li.2.1.ge.trans (adjoin_le_iff.2 (by
    rintro _ ⟨a, rfl⟩
    obtain ⟨p, q, rfl⟩ := (mem_adjoin_range_iff L t a).1 (gt.ge trivial)
    exact (mem_adjoin_range_iff Ω _ _).2 ⟨map φ.toRingHom p, map φ.toRingHom q, by rw [to_algebra_object, to_algebra_object, map_div₀]⟩)))
  have fx' : good_point_bounded_degree_ideal_equigenericity (I.map (map (algebraMap K Ω))) (j ∘ x) := ⟨fun p k h => (Iff.of_eq (congrArg (p ∈ ·) e')).symm.trans (h_renaming_exists.1.2 p k h), h_renaming_exists.2⟩
  have mm : map φ.toRingHom (map (algebraMap K L) χ) = map (algebraMap K Ω) χ :=
    (MvPolynomial.map_map _ _ χ).trans (congrArg (map · χ) φ.comp_algebraMap)
  refine ⟨?_, χ, c0, commutator_N_d, ht, _, kernel_in_minimal_primes (j ∘ t) gt' (li.2.2.trans (ε.trdeg_eq.trans r₀))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K Ω).injective)).2 c0) (by rw [← mm, to_algebra_object, bound_card_product_function_space, map_zero]), R', _, _, _, _, fx', gt', rfl⟩
  have on := ((pointwise_subset_of_family_eq N L _).2.2.2.1 R (algebraMap L R) x).1.2 pt.1
  obtain ⟨w, hw, -⟩ := g.1.smooth R ((algebraMap L R).comp (algebraMap K L)) x on.1 fun f m =>
    (eval₂_map (algebraMap K L) x (algebraMap L R) f).symm.trans (on.2 _ (e.ge (Ideal.mem_map_of_mem _ m)))
  simpa using hw.fintype_card_le_finrank
end ideal_saturation_main_theorems.C.minimal_prime_bounds

namespace ideal_saturation_main_theorems.C
open NumberField Module ideal_saturation_main_theorems.B
theorem ideal_height_bound_from_spectral_data : structure_gauge_data → ideal_height_bound_via_spectrum → finite_ideal_covering := by
  rintro o ⟨c, cc, hc⟩
  classical
  have ad := fun f g a b => ((o.closure_under_arithmetic_2 f g).2 a b).1
  have mu := fun f g a b => ((o.closure_under_arithmetic_2 f g).2 a b).2.1
  have power_sum_product_bound := fun f g a b => ((o.closure_under_arithmetic_2 f g).2 a b).2.2.1
  have c1 := ad _ _ cc (Computable.const 1)
  refine ⟨fun σ => 16 * σ ^ 2 * (c σ + 1) * (c σ + 1) ^ σ + c σ, ad _ _ (mu _ _ (mu _ _ (mu _ _ (Computable.const 16)
    (power_sum_product_bound _ _ Computable.id (Computable.const 2))) c1) (power_sum_product_bound _ _ c1 Computable.id)) cc, fun σ N n d K _ _ S l => ?_⟩
  have k := fun I g => minimal_prime_bounds.F_b_relation o.sat o.gen o.field o.unit_ratio_nonvanishing o.valuation_divisibility_axioms o.good_point_exists g (hc σ N n d K S l I g)
  by_cases nN : n + 1 ≤ N
  swap
  · exact ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; exact (Real.exp_pos _).le, fun I g => (nN (k I g).1).elim⟩
  have u1 : 1 ≤ derivation_frame_existence.computable_ideal_enumeration.computable_cond S := by
    have a : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
    have b := Real.log_intCast_nonneg (discr K)
    rw [derivation_frame_existence.computable_ideal_enumeration.computable_cond, Real.log_abs]
    linarith
  have c0 : (0 : ℝ) ≤ c σ := Nat.cast_nonneg _
  obtain ⟨T, t1, t2⟩ := o.h_height_bounds K ((c σ + 1) * derivation_frame_existence.computable_ideal_enumeration.computable_cond S) (by nlinarith)
  obtain ⟨F, f1, f2⟩ := minimal_prime_bounds.fiber_card (algebraMap K (AlgebraicClosure K)) T (m := n + 1) (σ := σ) u1 (by omega) (by omega) t1
  refine ⟨F.image fun P => Classical.epsilon fun J => bounded_degree_ideal_equigenericity.bounded_degree_ideal n d S J ∧ minimal_prime_bounds.Q P J, (Nat.cast_le.2 Finset.card_image_le).trans f1, fun I g => ?_⟩
  obtain ⟨-, χ, x0, commutator_N_d, ht, P, m, q⟩ := k I g
  obtain ⟨g₁, R₁, _, _, x₁, t₁, f₁, a₁, k₁⟩ := Classical.epsilon_spec (p := fun J => bounded_degree_ideal_equigenericity.bounded_degree_ideal n d S J ∧ minimal_prime_bounds.Q P J) ⟨I, g, q⟩
  obtain ⟨R, _, _, x, t, f, a, e⟩ := q
  obtain ⟨η, w⟩ := reindex_chart_construction.main_assembly t₁ t a₁ a (k₁.trans e.symm)
  exact ⟨_, Finset.mem_image_of_mem _ (f2 χ x0 commutator_N_d (fun α => t2 _ ((ht α).trans (by nlinarith))) P m), g₁, R, _, _, _, _, f, reindex_chart_construction.eval_sum_elim_poly f₁ η w⟩
end ideal_saturation_main_theorems.C
