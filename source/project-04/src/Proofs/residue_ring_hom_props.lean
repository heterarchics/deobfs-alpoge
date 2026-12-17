import Proofs.good_valuation_family
set_option autoImplicit false

namespace transcendence_bounded_freeness.char_zero_reduction_valuation
open transcendence_bounded_freeness.dual_pair_separation hiding good_ring def_bounded_approximation_arrays_2 GoodValuationFamily exists_reduction_family uniform_over_all_families reduction_preserves_module_structure reduction_preserves_trace_and_derivatives existence_of_bounding_finset good_function_structure_probabilistic_independence_bounds is_special_valuation_point uniform_inductive_bound finite_net_property valuation_ring_axiom fg_intersection_closed valuation_bound_on_basis reduction_main_inequality main_theorem_implication_chain_foundations corollary_implication_foundations
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open IntermediateField Filter Submodule IsLocalRing
noncomputable section
namespace residue_ring_homomorphism
section
variable {K K' : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'} {a b : K}
def residue_ring_hom_residue_ring_homomorphism (W : ValuationSubring K) : W →+* residue_field_of_W W := residue W
theorem residue_of_mem (h : a ∈ W) : reduction_mod_W W a = residue_ring_hom_residue_ring_homomorphism W ⟨a, h⟩ := dif_pos h
theorem residue_coeq (a : W) : reduction_mod_W W a = residue_ring_hom_residue_ring_homomorphism W a := dif_pos a.2
theorem residue_of_not_mem (h : a ∉ W) : reduction_mod_W W a = 0 := dif_neg h
theorem indicator_of_zero_is_zero : reduction_mod_W W 0 = 0 := (residue_coeq 0).trans (map_zero _)
theorem norm_one_residue_norm_map : reduction_mod_W W 1 = 1 := (residue_coeq 1).trans (map_one _)
theorem indicator_additive_on_set (h : a ∈ W) (k : b ∈ W) : reduction_mod_W W (a + b) = reduction_mod_W W a + reduction_mod_W W b :=
  (residue_coeq ((⟨a, h⟩ : W) + ⟨b, k⟩)).trans (by rw [map_add, residue_of_mem h, residue_of_mem k])
theorem indicator_subtractive_on_set (h : a ∈ W) (k : b ∈ W) : reduction_mod_W W (a - b) = reduction_mod_W W a - reduction_mod_W W b :=
  (residue_coeq ((⟨a, h⟩ : W) - ⟨b, k⟩)).trans (by rw [map_sub, residue_of_mem h, residue_of_mem k])
theorem indicator_multiplicative_on_set (h : a ∈ W) (k : b ∈ W) : reduction_mod_W W (a * b) = reduction_mod_W W a * reduction_mod_W W b :=
  (residue_coeq ((⟨a, h⟩ : W) * ⟨b, k⟩)).trans (by rw [map_mul, residue_of_mem h, residue_of_mem k])
theorem reduction_map_pow (h : a ∈ W) (n : ℕ) : reduction_mod_W W (a ^ n) = reduction_mod_W W a ^ n := (residue_coeq ((⟨a, h⟩ : W) ^ n)).trans (by rw [map_pow, residue_of_mem h])
theorem norm_sum_x {ι : Type} (s : Finset ι) {f : ι → K} (h : ∀ i, f i ∈ W) : reduction_mod_W W (∑ i ∈ s, f i) = ∑ i ∈ s, reduction_mod_W W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact indicator_of_zero_is_zero
  | insert a s n ih => rw [Finset.sum_insert n, Finset.sum_insert n, indicator_additive_on_set (h a) (sum_mem fun i _ => h i), ih]
theorem residue_map_finset_prod {ι : Type} (s : Finset ι) {f : ι → K} (h : ∀ i, f i ∈ W) : reduction_mod_W W (∏ i ∈ s, f i) = ∏ i ∈ s, reduction_mod_W W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact norm_one_residue_norm_map
  | insert a s n ih => rw [Finset.prod_insert n, Finset.prod_insert n, indicator_multiplicative_on_set (h a) (prod_mem fun i _ => h i), ih]
theorem residue_map_surjective_residue_ring_homomorphism (x : residue_field_of_W W) : ∃ a ∈ W, reduction_mod_W W a = x := let ⟨a, e⟩ := residue_surjective (R := W) x; ⟨a, a.2, (residue_coeq a).trans e⟩
theorem residue_map_eq_zero_iff_valuation_lt_one (h : a ∈ W) : reduction_mod_W W a = 0 ↔ W.valuation a < 1 := by
  rw [residue_of_mem h]; exact (residue_eq_zero_iff _).trans (W.valuation_lt_one_iff ⟨a, h⟩)
theorem residue_map_eq_zero_iff_not_unit (h : a ∈ W) : reduction_mod_W W a = 0 ↔ a = 0 ∨ a⁻¹ ∉ W := (residue_map_eq_zero_iff_valuation_lt_one h).trans (W.mem_nonunits_iff.symm.trans W.mem_nonunits_iff_or)
theorem residue_map_inv (a : K) : reduction_mod_W W a⁻¹ = (reduction_mod_W W a)⁻¹ := by
  by_cases z : a = 0
  · simp [z, indicator_of_zero_is_zero]
  by_cases h : a ∈ W <;> by_cases k : a⁻¹ ∈ W
  · exact eq_inv_of_mul_eq_one_left (by rw [← indicator_multiplicative_on_set k h, inv_mul_cancel₀ z, norm_one_residue_norm_map])
  · rw [residue_of_not_mem k, (residue_map_eq_zero_iff_not_unit h).2 (.inr k), inv_zero]
  · rw [residue_of_not_mem h, (residue_map_eq_zero_iff_not_unit k).2 (.inr (by rwa [inv_inv])), inv_zero]
  · exact ((W.mem_or_inv_mem a).elim h k).elim
theorem residue_field_perfect_of_char_p {W : ValuationSubring 𝕜} {p : ℕ} [hp : Fact p.Prime] [CharP (residue_field_of_W W) p] : PerfectField (residue_field_of_W W) := by
  let := ZMod.algebra (residue_field_of_W W) p
  have : Algebra.IsAlgebraic (ZMod p) (residue_field_of_W W) := ⟨fun x => by
    obtain ⟨a, h, rfl⟩ := residue_map_surjective_residue_ring_homomorphism x
    obtain ⟨f, n, e⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ 𝕜).2 (Algebra.IsAlgebraic.isAlgebraic a)
    refine ⟨f.primPart.map (Int.castRingHom _), fun z => (Nat.prime_iff_prime_int.1 hp.1).not_unit (f.isPrimitive_primPart _
      ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
        (by simpa using congrArg (·.coeff i) z))), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, residue_of_mem h, RingHom.ext_int (RingHom.comp _ _) ((residue_ring_hom_residue_ring_homomorphism W).comp (Int.castRingHom W)),
      ← Polynomial.hom_eval₂, W.subtype_injective (a₂ := 0) ((Polynomial.hom_eval₂ _ _ W.subtype _).trans (by
        rw [RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ 𝕜)]; exact Polynomial.aeval_primPart_eq_zero n e)), map_zero]⟩
  exact Algebra.IsAlgebraic.perfectField (ZMod p)
theorem exists_lift_ring_hom {α : K →+* K'} (e : W'.comap α = W) : ∃ β, compatible_ring_hom_pair W W' α β := by
  subst e
  refine ⟨Ideal.Quotient.lift _ ((residue_ring_hom_residue_ring_homomorphism W').comp ((α.comp (W'.comap α).subtype).codRestrict W' fun a => a.2)) fun a h =>
    (residue_of_mem (W := W') (a := α a) a.2).symm.trans ((residue_map_eq_zero_iff_not_unit (W := W') (a := α a) a.2).2 (((residue_map_eq_zero_iff_not_unit a.2).1 ((residue_coeq a).trans ((residue_eq_zero_iff a).2 h))).imp
      (fun z => by rw [z, map_zero]) fun z t => z (show α _ ∈ W' by rwa [map_inv₀]))), rfl, fun a => ?_⟩
  by_cases h : a ∈ W'.comap α
  · rw [residue_of_mem h, residue_of_mem (show α a ∈ W' from h)]; rfl
  · rw [residue_of_not_mem h, residue_of_not_mem (show α a ∉ W' from h)]; exact RingHom.map_zero _
variable [Algebra K K'] [o : CompatibleResidueMapClass W W'] {g : K'} {U : Submodule K K'}
theorem algebra_map_mem_iff : algebraMap K K' a ∈ W' ↔ a ∈ W := by rw [← o.monomial_X_mul_ball_containment.1]; rfl
theorem residue_map_algebra_map_commutes (a : K) : reduction_mod_W W' (algebraMap K K' a) = algebraMap (residue_field_of_W W) (residue_field_of_W W') (reduction_mod_W W a) := (o.monomial_X_mul_ball_containment.2 a).symm
theorem smul_mem_valuation_subring (h : a ∈ W) (k : g ∈ W') : a • g ∈ W' := (Algebra.smul_def a g).symm ▸ mul_mem (algebra_map_mem_iff.2 h) k
theorem reduction_map_smul_compat (h : a ∈ W) (k : g ∈ W') : reduction_mod_W W' (a • g) = reduction_mod_W W a • reduction_mod_W W' g := by
  rw [Algebra.smul_def, Algebra.smul_def, indicator_multiplicative_on_set (algebra_map_mem_iff.2 h) k, residue_map_algebra_map_commutes (W := W)]
theorem reduction_map_mem_iff_exists_preimage {x : residue_field_of_W W'} : x ∈ map_stab W W' U ↔ ∃ g ∈ U, g ∈ W' ∧ reduction_mod_W W' g = x := by
  refine ⟨fun h => ?_, fun ⟨g, a, _, e⟩ => subset_span ⟨g, a, e⟩⟩
  induction h using span_induction with
  | mem x h =>
    obtain ⟨g, a, rfl⟩ := h
    by_cases k : g ∈ W'
    exacts [⟨g, a, k, rfl⟩, ⟨0, zero_mem _, zero_mem _, indicator_of_zero_is_zero.trans (residue_of_not_mem k).symm⟩]
  | zero => exact ⟨0, zero_mem _, zero_mem _, indicator_of_zero_is_zero⟩
  | add x y _ _ a b =>
    obtain ⟨g, a, c, rfl⟩ := a
    obtain ⟨g', b, d, rfl⟩ := b
    exact ⟨_, add_mem a b, add_mem c d, indicator_additive_on_set c d⟩
  | smul c x _ a =>
    obtain ⟨g, a, b, rfl⟩ := a
    obtain ⟨t, d, rfl⟩ := residue_map_surjective_residue_ring_homomorphism c
    exact ⟨_, U.smul_mem t a, smul_mem_valuation_subring d b, reduction_map_smul_compat d b⟩
variable {ι : Type} {f : ι → K'}
theorem reduction_map_finite_linear_comb (s : Finset ι) (h : ∀ i, f i ∈ W') {c : ι → K} (k : ∀ i, c i ∈ W) :
    ∑ i ∈ s, c i • f i ∈ W' ∧ reduction_mod_W W' (∑ i ∈ s, c i • f i) = ∑ i ∈ s, reduction_mod_W W (c i) • reduction_mod_W W' (f i) :=
  ⟨sum_mem fun i _ => smul_mem_valuation_subring (k i) (h i), (norm_sum_x s fun i => smul_mem_valuation_subring (k i) (h i)).trans
    (Finset.sum_congr rfl fun i _ => reduction_map_smul_compat (k i) (h i))⟩
theorem reduction_map_nonvanishing_coefficient [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (residue_field_of_W W) (reduction_mod_W W' ∘ f)) (c : ι → K) (z : c ≠ 0) :
    ∃ j, c j ≠ 0 ∧ (∀ i, (c j)⁻¹ * c i ∈ W) ∧ reduction_mod_W W' (∑ i, ((c j)⁻¹ * c i) • f i) ≠ 0 := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 z
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, m⟩ := Finite.exists_max fun i => W.valuation (c i)
  have ring_int_embedding : c j ≠ 0 := fun e => n (by simpa [e] using m i)
  have k : ∀ i, (c j)⁻¹ * c i ∈ W := fun i => (W.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (m i) zero_le)
  refine ⟨j, ring_int_embedding, k, fun e => ?_⟩
  have := Fintype.linearIndependent_iff.1 l _ ((reduction_map_finite_linear_comb _ h k).2.symm.trans e) j
  rw [inv_mul_cancel₀ ring_int_embedding, norm_one_residue_norm_map] at this
  exact one_ne_zero this
theorem co [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (residue_field_of_W W) (reduction_mod_W W' ∘ f)) {c : ι → K} (k : ∑ i, c i • f i ∈ W') :
    (∀ i, c i ∈ W) ∧ (reduction_mod_W W' (∑ i, c i • f i) = 0 → ∀ i, reduction_mod_W W (c i) = 0) := by
  suffices t : ∀ i, c i ∈ W from ⟨t, fun e => Fintype.linearIndependent_iff.1 l _ ((reduction_map_finite_linear_comb _ h t).2.symm.trans e)⟩
  by_cases z : c = 0
  · simp [z]
  obtain ⟨j, ring_int_embedding, a, b⟩ := reduction_map_nonvanishing_coefficient h l c z
  have : c j ∈ W := by_contra fun n => b (by
    simp only [mul_smul, ← Finset.smul_sum]
    rw [reduction_map_smul_compat ((W.mem_or_inv_mem _).resolve_left n) k, residue_map_inv, residue_of_not_mem n, inv_zero, zero_smul])
  exact fun i => mul_inv_cancel_left₀ ring_int_embedding (c i) ▸ mul_mem this (a i)
theorem reduction_map_span_le_span [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (residue_field_of_W W) (reduction_mod_W W' ∘ f)) :
    map_stab W W' (span K (Set.range f)) ≤ span _ (Set.range (reduction_mod_W W' ∘ f)) := fun x k => by
  obtain ⟨g, a, b, rfl⟩ := reduction_map_mem_iff_exists_preimage.1 k
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 a
  rw [(reduction_map_finite_linear_comb _ h (co h l b).1).2]
  exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
theorem reduction_map_adjoin_preserved (h : ∀ i, f i ∈ W') (l : AlgebraicIndependent (residue_field_of_W W) (reduction_mod_W W' ∘ f)) (k : g ∈ adjoin K (Set.range f)) :
    reduction_mod_W W' g ∈ adjoin (residue_field_of_W W) (Set.range (reduction_mod_W W' ∘ f)) := by
  have m : ∀ μ : ι →₀ ℕ, (μ.prod fun i n => f i ^ n) ∈ W' ∧ reduction_mod_W W' (μ.prod fun i n => f i ^ n) = μ.prod fun i n => reduction_mod_W W' (f i) ^ n := fun μ =>
    ⟨prod_mem fun i _ => pow_mem (h i) _, (residue_map_finset_prod _ fun i => pow_mem (h i) _).trans (Finset.prod_congr rfl fun i _ => reduction_map_pow (h i) _)⟩
  have t : ∀ P : MvPolynomial ι K, ∃ c : K, ∃ u ∈ W', reduction_mod_W W' u ≠ 0 ∧ reduction_mod_W W' u ∈ adjoin (residue_field_of_W W) (Set.range (reduction_mod_W W' ∘ f)) ∧
      MvPolynomial.aeval f P = algebraMap K K' c * u := fun P => by
    by_cases z : P = 0
    · exact ⟨0, 1, one_mem _, norm_one_residue_norm_map (W := W') ▸ one_ne_zero, norm_one_residue_norm_map (W := W') ▸ one_mem _, by simp [z]⟩
    obtain ⟨μ, n⟩ := MvPolynomial.support_nonempty.2 z
    obtain ⟨j, ring_int_embedding, a, b⟩ := reduction_map_nonvanishing_coefficient (W := W) (fun μ : P.support => (m μ.1).1) (by
      convert ((MvPolynomial.basisMonomials ι (residue_field_of_W W)).linearIndependent.map' (MvPolynomial.aeval (reduction_mod_W W' ∘ f)).toLinearMap
        (LinearMap.ker_eq_bot.2 l)).comp _ (Subtype.val_injective (p := (· ∈ P.support))) using 1
      exact funext fun μ => by simp [(m μ.1).2, MvPolynomial.aeval_monomial]) (fun μ => P.coeff μ.1)
      (Function.ne_iff.2 ⟨⟨μ, n⟩, MvPolynomial.mem_support_iff.1 n⟩)
    have := reduction_map_finite_linear_comb Finset.univ (fun μ : P.support => (m μ.1).1) a
    refine ⟨P.coeff j.1, _, this.1, b, this.2 ▸ sum_mem fun μ _ => IntermediateField.smul_mem _ ((m μ.1).2 ▸ prod_mem fun i _ =>
      pow_mem (subset_adjoin _ _ (Set.mem_range_self i)) _), ?_⟩
    rw [← Algebra.smul_def, Finset.smul_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun μ _ => by rw [smul_smul, mul_inv_cancel_left₀ ring_int_embedding, Algebra.smul_def]; rfl
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff K f g).1 k
  obtain ⟨c, u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, e⟩ := t P
  obtain ⟨d, v, v1, v2, v3, e'⟩ := t Q
  have i := fun {u} (a : u ∈ W') (b : reduction_mod_W W' u ≠ 0) => not_or.1 (mt (residue_map_eq_zero_iff_not_unit a).2 b)
  rw [e, e', ← div_mul_div_comm, ← map_div₀, div_eq_mul_inv u]
  by_cases n : algebraMap K K' (c / d) ∈ W'
  · rw [indicator_multiplicative_on_set n (mul_mem u1 (not_not.1 (i v1 v2).2)), indicator_multiplicative_on_set u1 (not_not.1 (i v1 v2).2), residue_map_inv, residue_map_algebra_map_commutes (W := W)]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (mul_mem witt_vector_generator_root_height_bounds_3_2 (inv_mem v3))
  · rw [residue_of_not_mem fun z => n (by
      have := (i u1 primrec_snd_unpair).1
      have := (i v1 v2).1
      convert mul_mem (mul_mem z v1) (not_not.1 (i u1 primrec_snd_unpair).2) using 1
      field_simp)]
    exact zero_mem _
omit o in
theorem fg_implies_finite_span (h : U.FG) : ∃ (n : ℕ) (f : Fin n → K'), LinearIndependent K f ∧ span K (Set.range f) = U :=
  have := Module.Finite.iff_fg.2 h
  ⟨_, U.subtype ∘ Module.finBasis K U, (Module.finBasis K U).linearIndependent.map' _ U.ker_subtype, by
    rw [Set.range_comp, ← map_span, Module.Basis.span_eq, map_subtype_top]⟩
end
instance trivial_extension_instance : good_ring 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩
theorem intermediate_field_fg_has {K : Type} [Field K] [Algebra 𝕜 K] [good_ring 𝕜 K] {E : IntermediateField 𝕜 K} (h : E.FG) : good_ring 𝕜 E :=
  have := algebraRat.charZero 𝕜
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap 𝕜 E).injective
  ⟨fg_top_iff.2 (essFiniteType_iff.2 h), fun a k => let ⟨q, e⟩ := IntermediateField.mem_bot.1 (good_ring.reg a.1 (k.algHom E.val))
    IntermediateField.mem_bot.2 ⟨q, Subtype.ext e⟩⟩
theorem exists_alg_ind_ep_finite_dim (K : Type) [Field K] [Algebra 𝕜 K] [good_ring 𝕜 K] : ∃ (ι : Type) (_ : Finite ι) (z : ι → K), AlgebraicIndependent 𝕜 z ∧
    FiniteDimensional (adjoin 𝕜 (Set.range z)) K := by
  obtain ⟨s, e⟩ := good_ring.fg (k := 𝕜) (K := K)
  have : Algebra.IsAlgebraic (Algebra.adjoin 𝕜 (s : Set K)) K := isAlgebraic_adjoin_iff_top.1 ⟨fun a =>
    isAlgebraic_algebraMap (⟨a, e.ge trivial⟩ : adjoin 𝕜 (s : Set K))⟩
  obtain ⟨t, a, b⟩ := exists_isTranscendenceBasis_subset (R := 𝕜) (s : Set K)
  have := b.isAlgebraic_field
  have : Algebra.EssFiniteType 𝕜 K := fg_top_iff.1 good_ring.fg
  have := Algebra.EssFiniteType.of_comp 𝕜 (adjoin 𝕜 (Set.range ((↑) : t → K))) K
  exact ⟨t, s.finite_toSet.subset a, _, b.1, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩
theorem eventually_prime_residue_ring_homomorphism : ∀ᶠ p in approximation_transfer_3, p.Prime := eventually_inf_principal.2 (.of_forall fun _ h => h)
variable {W : def_bounded_approximation_arrays_2 𝕜} (r : GoodValuationFamily W) {K K' : Type} [Field K] [Field K'] [Algebra 𝕜 K] [good_ring 𝕜 K] [Algebra 𝕜 K'] [good_ring 𝕜 K'] [Algebra K K']
  [IsScalarTower 𝕜 K K']
include r
variable (K K') in
theorem eventually_nonempty_reduction : ∀ᶠ p in approximation_transfer_3, Nonempty (CompatibleResidueMapClass (W K p) (W K' p)) :=
  (r.map K K' (IsScalarTower.toAlgHom 𝕜 K K')).mono fun _ e => let ⟨β, h⟩ := exists_lift_ring_hom e; ⟨β, h⟩
theorem eventually_finite_set_in_reduction {ι : Type} [Finite ι] (f : ι → K') : ∀ᶠ p in approximation_transfer_3, ∀ i, f i ∈ W K' p := eventually_all.2 fun i => r.mem K' (f i)
theorem main_product_construction : ∀ᶠ p in approximation_transfer_3, CharP (residue_field_of_W (W K p)) p ∧ PerfectField (residue_field_of_W (W 𝕜 p)) := by
  filter_upwards [eventually_prime_residue_ring_homomorphism, r.main_product_construction, eventually_nonempty_reduction r 𝕜 K] with p hp l ⟨o⟩
  have e : (p : residue_field_of_W (W 𝕜 p)) = 0 := (map_natCast (residue_ring_hom_residue_ring_homomorphism _) p).symm.trans ((residue_coeq _).symm.trans ((residue_map_eq_zero_iff_valuation_lt_one (natCast_mem _ p)).2 l))
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 e
  exact ⟨(CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast o.β, e, map_zero]), residue_field_perfect_of_char_p (p := p)⟩
theorem eventually_span_reduction_eq {s : Set K'} (h : s.Finite) :
    ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)], map_stab (W K p) (W K' p) (span K s) = span _ (reduction_mod_W _ '' s) := by
  obtain ⟨b, a, e, l⟩ := exists_linearIndependent K s
  have := (h.subset a).fintype
  filter_upwards [eventually_finite_set_in_reduction r ((↑) : b → K'), r.ind K K' b _ l] with p m i o
  refine le_antisymm (.trans (by rw [Subtype.range_coe, e]) ((reduction_map_span_le_span m i).trans (span_mono ?_))) (span_mono (Set.image_mono subset_span))
  rintro _ ⟨x, rfl⟩
  exact ⟨x, a x.2, rfl⟩
theorem adjoin_element_reduction_mod_p {s : Set K'} {a : K'} (h : a ∈ adjoin K s) :
    ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)], reduction_mod_W (W K' p) a ∈ adjoin (residue_field_of_W (W K p)) (reduction_mod_W (W K' p) '' s) := by
  induction h using adjoin_induction with
  | mem x h => exact .of_forall fun p o => subset_adjoin _ _ ⟨x, h, rfl⟩
  | algebraMap x => exact .of_forall fun p o => (residue_map_algebra_map_commutes (W := W K p) (W' := W K' p) x).symm ▸ IntermediateField.algebraMap_mem _ _
  | add x y _ _ a b =>
    filter_upwards [a, b, r.mem K' x, r.mem K' y] with p a b c d o
    rw [indicator_additive_on_set c d]; exact add_mem a b
  | inv x _ a =>
    filter_upwards [a] with p a o
    rw [residue_map_inv]; exact inv_mem a
  | mul x y _ _ a b =>
    filter_upwards [a, b, r.mem K' x, r.mem K' y] with p a b c d o
    rw [indicator_multiplicative_on_set c d]; exact mul_mem a b
variable (K') in
theorem gen : ∃ (ι : Type) (_ : Finite ι) (f : ι → K'), ∀ᶠ p in approximation_transfer_3, ∀ F : Subfield (residue_field_of_W (W K' p)), (∀ i, reduction_mod_W _ (f i) ∈ F) →
    (∀ c, reduction_mod_W _ (algebraMap 𝕜 K' c) ∈ F) → ∀ x, x ∈ F := by
  obtain ⟨ι, _, z, a, _⟩ := exists_alg_ind_ep_finite_dim (𝕜 := 𝕜) K'
  have := intermediate_field_fg_has (fg_adjoin_of_finite (F := 𝕜) (Set.finite_range z))
  let b := Module.finBasis (adjoin 𝕜 (Set.range z)) K'
  refine ⟨_, inferInstance, Sum.elim z b, ?_⟩
  filter_upwards [eventually_nonempty_reduction r 𝕜 K', eventually_nonempty_reduction r (adjoin 𝕜 (Set.range z)) K', eventually_finite_set_in_reduction r z, eventually_finite_set_in_reduction r b, r.reduction_map_adjoin_preserved K' ι z a, r.ind _ K' _ b b.linearIndependent]
    with p ⟨o⟩ ⟨o'⟩ m m' g i F h h' x
  obtain ⟨x, k, rfl⟩ := residue_map_surjective_residue_ring_homomorphism x
  rw [← b.sum_repr x] at k ⊢
  rw [(reduction_map_finite_linear_comb _ m' (co m' i k).1).2]
  refine sum_mem fun j _ => ?_
  rw [Algebra.smul_def, ← residue_map_algebra_map_commutes]
  refine mul_mem ((adjoin_le_iff (S := Set.range (reduction_mod_W (W K' p) ∘ z)) (T := F.toIntermediateField fun c : residue_field_of_W (W 𝕜 p) => ?_)).2
    (Set.range_subset_iff.2 fun i => h (.inl i)) (reduction_map_adjoin_preserved m g (b.repr x j).2)) (h (.inr j))
  obtain ⟨c, -, rfl⟩ := residue_map_surjective_residue_ring_homomorphism c
  exact (o.monomial_X_mul_ball_containment.2 c).symm ▸ h' c
theorem linear_map_preserves_reduction {U : Submodule K K'} (h : U.FG) (T : K' →ₗ[K] K') : ∀ᶠ p in approximation_transfer_3, ∀ g ∈ U, g ∈ W K' p → (T g ∈ W K' p ∧
    (reduction_mod_W (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ reduction_mod_W (W K' p) g' = reduction_mod_W _ g)) ∧ (reduction_mod_W (W K' p) g = 0 → reduction_mod_W (W K' p) (T g) = 0) := by
  obtain ⟨_, b, l', e'⟩ := fg_implies_finite_span (h.map T)
  choose c c1 c2 using fun i => e'.le (subset_span ⟨i, rfl⟩)
  obtain ⟨_, a, l, e⟩ := fg_implies_finite_span h
  filter_upwards [eventually_nonempty_reduction r K K', eventually_finite_set_in_reduction r a, eventually_finite_set_in_reduction r (T ∘ a), eventually_finite_set_in_reduction r b, eventually_finite_set_in_reduction r c, r.ind K K' _ a l, r.ind K K' _ b l']
    with p ⟨o⟩ m1 double_poly_map implication_chain galois_division_valuation i i' g u v
  obtain ⟨x, q⟩ := (mem_span_range_iff_exists_fun K).1 (e.ge u)
  obtain ⟨y, q'⟩ := (mem_span_range_iff_exists_fun K).1 (e'.ge ⟨g, u, rfl⟩)
  have t := co m1 i (q ▸ v)
  have t' := reduction_map_finite_linear_comb Finset.univ double_poly_map t.1
  rw [show ∑ i, x i • (T ∘ a) i = T g by simp [← q]] at t'
  refine ⟨⟨t'.1, fun z => ?_⟩, fun z => by simp [t'.2, t.2 (q ▸ z)]⟩
  have s := co implication_chain i' (q' ▸ t'.1)
  have s' := reduction_map_finite_linear_comb Finset.univ galois_division_valuation s.1
  exact ⟨g - ∑ i, y i • c i, sub_mem u (sum_mem fun i _ => U.smul_mem _ (c1 i)), by simp [c2, q'], by
    simp [indicator_subtractive_on_set v s'.1, s'.2, s.2 (q' ▸ z)]⟩
theorem submodule_order_reflects_mod_p {U U' : Submodule K K'} (h : U'.FG) :
    ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W K p) (W K' p)], map_stab (W K p) (W K' p) U ≤ map_stab _ _ U' → U ≤ U' := by
  by_cases n : U ≤ U'
  · exact .of_forall fun _ _ _ => n
  obtain ⟨g, u, v⟩ := SetLike.not_le_iff_exists.1 n
  obtain ⟨_, a, l, rfl⟩ := fg_implies_finite_span h
  filter_upwards [eventually_finite_set_in_reduction r a, r.ind K K' _ (fun i => Option.elim i g a) (linearIndependent_option.2 ⟨l, v⟩)] with p m i o t
  have := linearIndependent_option.1 i
  exact (this.2 (reduction_map_span_le_span m this.1 (t (subset_span ⟨g, u, rfl⟩)))).elim
end residue_ring_homomorphism
open residue_ring_homomorphism

theorem full_closure_structure_instance : reduction_preserves_module_structure 𝕜 := by
  intro W r K K' _ _ _ _ _ _ _ _
  refine ⟨(eventually_nonempty_reduction r K K').and (main_product_construction r), fun _ _ _ _ => reduction_map_mem_iff_exists_preimage, fun s h => ?_, fun U U' h h' => ⟨?_, fun T =>
    (linear_map_preserves_reduction r h T).mono fun _ k g a b => (k g a b).1⟩⟩
  · by_cases e : adjoin K s = ⊤
    · obtain ⟨ι, _, f, k⟩ := gen r K'
      filter_upwards [eventually_span_reduction_eq (K := K) r h, k, eventually_all.2 fun i => adjoin_element_reduction_mod_p r (e.ge (mem_top (x := f i)))] with p a b c o
      exact ⟨a, fun _ => eq_top_iff.2 fun x _ => b (adjoin (residue_field_of_W (W K p)) (reduction_mod_W (W K' p) '' s)).toSubfield (fun i => c i) (fun c => by
        rw [IsScalarTower.algebraMap_apply 𝕜 K K', ← o.monomial_X_mul_ball_containment.2]; exact IntermediateField.algebraMap_mem _ _) x⟩
    · filter_upwards [eventually_span_reduction_eq (K := K) r h] with p a o
      exact ⟨a, fun z => (e z).elim⟩
  have k := submodule_order_reflects_mod_p r (U := U) h'
  obtain ⟨s, a, rfl⟩ := Submodule.fg_def.1 h
  obtain ⟨t, b, rfl⟩ := Submodule.fg_def.1 h'
  have := a.to_subtype
  have := b.to_subtype
  filter_upwards [k, eventually_span_reduction_eq (K := K) r a, eventually_span_reduction_eq (K := K) r b, eventually_span_reduction_eq (K := K) r (a.mul b), eventually_span_reduction_eq (K := K) r (a.union b),
    eventually_finite_set_in_reduction r ((↑) : s → K'), eventually_finite_set_in_reduction r ((↑) : t → K')] with p k e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_with_lifting_main_implication_chains m m' o
  refine ⟨?_, by rw [← span_union, bounded_rational_projection_with_lifting_main_implication_chains, e1, e2, Set.image_union, span_union], k⟩
  rw [span_mul_span, eval_rename_sum_inr_eq_aeval_map, e1, e2, span_mul_span, ← Set.image2_mul, ← Set.image2_mul, Set.image_image2, Set.image2_image_left,
    Set.image2_image_right, Set.image2_congr fun x u y v => indicator_multiplicative_on_set (m ⟨x, u⟩) (m' ⟨y, v⟩)]
theorem step_indicator_diff_orthogonal_pair_lattice_steps : fg_intersection_closed 𝕜 := by
  intro W r L σ _ _ _ _ _ z D s G I H _ _ _ _ M Ω _ _ _ _ _ U m u a b
  obtain ⟨τ, e⟩ := U.mkQ.exists_rightInverse_of_surjective U.range_mkQ
  obtain ⟨t, f, q⟩ := Submodule.fg_def.1 m
  have l : ∀ g ∈ M, g ∈ span Ω t := fun g h => span_subset_span 𝕜 Ω t (q.ge h)
  filter_upwards [a, b, linear_map_preserves_reduction r ((fg_span f).sup u) (τ ∘ₗ U.mkQ), linear_map_preserves_reduction r m ((τ ∘ₗ U.mkQ).restrictScalars 𝕜)]
    with p a b c d o C k j n i v g h
  obtain ⟨x, x1, C0prime_lower_bound⟩ := a C k j n i v g h
  obtain ⟨y, parameter_y_at_least_one, y2⟩ := b C k j n i v g h
  by_cases z : C g = 0
  · exact ⟨0, ⟨zero_mem M, zero_mem U⟩, indicator_of_zero_is_zero.trans z.symm⟩
  have n0_cubed_le_n : x ∈ W L p := by_contra fun w => z (C0prime_lower_bound.symm.trans (residue_of_not_mem w))
  have h_zero_set_cover : y ∈ W L p := by_contra fun w => z (y2.symm.trans (residue_of_not_mem w))
  have := (c _ (sub_mem (mem_sup_left (l x x1)) (mem_sup_right parameter_y_at_least_one)) (sub_mem n0_cubed_le_n h_zero_set_cover)).2 (by rw [indicator_subtractive_on_set n0_cubed_le_n h_zero_set_cover, C0prime_lower_bound, y2, sub_self])
  rw [map_sub, show (τ ∘ₗ U.mkQ) y = 0 from (congrArg τ ((Quotient.mk_eq_zero U).2 parameter_y_at_least_one)).trans (map_zero τ), sub_zero] at this
  obtain ⟨w, period_matrix_col0, period_matrix_col1, weight_vector_root_height_bounds_3_3⟩ := (d x x1 n0_cubed_le_n).1.2 this
  exact ⟨w, ⟨period_matrix_col0, (Quotient.mk_eq_zero U).1 ((LinearMap.congr_fun e _).symm.trans ((congrArg U.mkQ period_matrix_col1).trans (map_zero _)))⟩, weight_vector_root_height_bounds_3_3.trans C0prime_lower_bound⟩

end
end transcendence_bounded_freeness.char_zero_reduction_valuation
