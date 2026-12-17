import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace valuation_order_and_truncation
open bounded_height_framework.height_bound_conjectures_2.Field Module IntermediateField
open scoped LaurentSeries

theorem integral_iff_valuation_subring_membership_valuation_order_and_truncation {k K : Type} [Field k] [Field K] [Algebra k K] (φ f : K) :
    IsIntegral (Algebra.adjoin k {φ}) f ↔
      ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → φ ∈ P → f ∈ P := by
  have key : ∀ P : ValuationSubring K, (Algebra.adjoin k {φ} : Set K) ⊆ P.toSubring ↔
      (∀ a, algebraMap k K a ∈ P) ∧ φ ∈ P := fun P =>
    ⟨fun h => ⟨fun a => h (Subalgebra.algebraMap_mem _ a), h (Algebra.subset_adjoin rfl)⟩,
      fun h x hx => by
        induction hx using Algebra.adjoin_induction with
        | mem x hx => exact hx ▸ h.2
        | algebraMap a => exact h.1 a
        | add x y _ _ hx hy => exact P.add_mem _ _ hx hy
        | mul x y _ _ hx hy => exact P.mul_mem _ _ hx hy⟩
  have h := SetLike.ext_iff.1
    (iInf_valuationSubring_superset (s := (Algebra.adjoin k {φ} : Set K))) f
  have e : Subring.closure (Algebra.adjoin k {φ} : Set K) = (Algebra.adjoin k {φ}).toSubring :=
    Subring.closure_eq (Algebra.adjoin k {φ}).toSubring
  rw [e, Subring.mem_iInf] at h
  refine Iff.trans h.symm ⟨fun H P h1 h2 => H ⟨P, (key P).2 ⟨h1, h2⟩⟩, fun H P => ?_⟩
  exact H P.1 ((key _).1 P.2).1 ((key _).1 P.2).2

theorem order_of_algebra_map_is_zero {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩)
    (a : k) : (j (algebraMap k K a)).order = 0 := by
  rw [j.commutes, height_bound_conjectures_2.integral_covering_and_lifting.hahn_algebra_map_single_zero]
  exact HahnSeries.order_C

theorem valuation_order_mul {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) {f h : K}
    (hf : f ≠ 0) (hh : h ≠ 0) : (j (f * h)).order = (j f).order + (j h).order := by
  rw [map_mul, HahnSeries.order_mul ((map_ne_zero j).2 hf) ((map_ne_zero j).2 hh)]

theorem valuation_order_inv {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (f : K) :
    (j f⁻¹).order = -(j f).order := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  · have := valuation_order_mul j hf (inv_ne_zero hf)
    rw [mul_inv_cancel₀ hf, map_one, HahnSeries.order_one] at this
    omega

theorem valuation_order_div_pow {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) {f y : K}
    (hf : f ≠ 0) (hy : y ≠ 0) (m : ℕ) :
    (j (f / y ^ m)).order = (j f).order - m * (j y).order := by
  have := valuation_order_mul j (div_ne_zero hf (pow_ne_zero m hy)) (pow_ne_zero m hy)
  rw [div_mul_cancel₀ _ (pow_ne_zero m hy), map_pow, HahnSeries.order_pow, nsmul_eq_mul] at this
  linarith

theorem j_smul_compat {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (a : k)
    (f : K) : j (a • f) = a • j f := by
  rw [Algebra.smul_def, map_mul, j.commutes, height_bound_conjectures_2.integral_covering_and_lifting.smul_eq_algebraMap_mul]

def valuation_power_stabilizer {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (N : ℕ) :
    Submodule k K where
  carrier := {f | field_membership_via_valuation_subring j f ∧ ∀ i < -(N : ℤ), (j f).coeff i = 0}
  add_mem' := fun ha hb => ⟨fun P hP hz => add_mem (ha.1 P hP hz) (hb.1 P hP hz), fun n hn => by
    rw [map_add, HahnSeries.coeff_add, ha.2 n hn, hb.2 n hn, add_zero]⟩
  zero_mem' := ⟨fun P _ _ => zero_mem P, fun n _ => by rw [map_zero, HahnSeries.coeff_zero]⟩
  smul_mem' := fun a f hf =>
    ⟨fun P hP hz => Algebra.smul_def a f ▸ mul_mem (hP a) (hf.1 P hP hz), fun n hn => by
      rw [j_smul_compat, HahnSeries.coeff_smul, hf.2 n hn, smul_zero]⟩

theorem valuation_truncation_monotone {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) {N N' : ℕ}
    (h : N ≤ N') : valuation_power_stabilizer j N ≤ valuation_power_stabilizer j N' :=
  fun _ hf => ⟨hf.1, fun i hi => hf.2 i (by omega)⟩

theorem valuation_ring_equiv_truncation {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
    {y : K} (hy : field_membership_via_valuation_subring j y) (h : (j y).order < 0) (f : K) : f ∈ convex_closure k y ↔ field_membership_via_valuation_subring j f := by
  change IsIntegral (Algebra.adjoin k {y}) f ↔ _
  rw [integral_iff_valuation_subring_membership_valuation_order_and_truncation]
  exact ⟨fun hf P hP hz => hf P hP (hy P hP hz), fun hf P hP h_y_exists_8 => hf P hP ⟨y, h_y_exists_8, h⟩⟩

theorem valuation_ideal_equals_truncation {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {y : K}
    {n : ℕ} {P₀ : ValuationSubring K} (h₀ : ∀ f, 0 ≤ (j f).order ↔ f ∈ P₀)
    (hp : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
      (∀ z ∈ P, 0 ≤ (j z).order) → ∀ z, 0 ≤ (j z).order → z ∈ P)
    (hy : field_membership_via_valuation_subring j y) (hn : (j y).order = -(n : ℤ)) (h0 : 0 < n) (m : ℕ) :
    integral_submodule_height_bound_conjectures_3 k y m = valuation_power_stabilizer j (n * m) := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero, HahnSeries.order_zero] at hn
    omega
  have e : {f | IsIntegral (Algebra.adjoin k {y}) f ∧
      IsIntegral (Algebra.adjoin k {y⁻¹}) (f / y ^ m)} = (valuation_power_stabilizer j (n * m) : Set K) := by
    ext f
    change _ ↔ field_membership_via_valuation_subring j f ∧ ∀ i < -((n * m : ℕ) : ℤ), (j f).coeff i = 0
    simp only [Set.mem_ofPred_eq]
    rw [integral_iff_valuation_subring_membership_valuation_order_and_truncation, integral_iff_valuation_subring_membership_valuation_order_and_truncation]
    have hoff : (∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → y ∈ P → f ∈ P) ↔
        field_membership_via_valuation_subring j f :=
      ⟨fun hf P hP hz => hf P hP (hy P hP hz), fun hf P hP h_y_exists_8 => hf P hP ⟨y, h_y_exists_8, by omega⟩⟩
    rw [hoff]
    refine and_congr_right fun hf => ?_
    rcases eq_or_ne f 0 with rfl | rational_in_zmultiples_implies_zero
    · simp
    have key : (∀ i < -((n * m : ℕ) : ℤ), (j f).coeff i = 0) ↔ 0 ≤ (j (f / y ^ m)).order := by
      rw [← HahnSeries.le_order_iff_forall ((map_ne_zero j).2 rational_in_zmultiples_implies_zero), valuation_order_div_pow j rational_in_zmultiples_implies_zero hy0, hn]
      push_cast
      constructor <;> intro H <;> linarith
    rw [key]
    constructor
    · intro H
      refine (h₀ _).2 (H P₀ (fun a => (h₀ _).1 (order_of_algebra_map_is_zero j a).ge) ((h₀ _).1 ?_))
      rw [valuation_order_inv]
      omega
    · intro H P hP h_y_exists_8
      by_cases hz : ∃ z ∈ P, (j z).order < 0
      · rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (hf P hP hz) (pow_mem h_y_exists_8 m)
      · exact hp P hP (fun z element_in_b => not_lt.1 fun h => hz ⟨z, element_in_b, h⟩) _ H
  change Submodule.span k _ = _
  rw [e, Submodule.span_eq]

theorem valuation_truncation_dim_increments {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (N : ℕ)
    [FiniteDimensional k (valuation_power_stabilizer j (N + 1))]
    (hex : ∃ f ∈ valuation_power_stabilizer j (N + 1), (j f).coeff (-((N + 1 : ℕ) : ℤ)) ≠ 0) :
    finrank k (valuation_power_stabilizer j (N + 1)) = finrank k (valuation_power_stabilizer j N) + 1 := by
  let L : valuation_power_stabilizer j (N + 1) →ₗ[k] k :=
    { toFun := fun f => (j f.1).coeff (-((N + 1 : ℕ) : ℤ))
      map_add' := fun f g => by
        simp only [Submodule.coe_add, map_add, HahnSeries.coeff_add]
      map_smul' := fun a f => by
        simp only [Submodule.coe_smul, j_smul_compat, HahnSeries.coeff_smul, smul_eq_mul,
          RingHom.id_apply] }
  have hL : Function.Surjective L := by
    obtain ⟨f, hf, h⟩ := hex
    intro c
    refine ⟨(c / (j f).coeff (-((N + 1 : ℕ) : ℤ))) • ⟨f, hf⟩, ?_⟩
    change (j ((c / (j f).coeff (-((N + 1 : ℕ) : ℤ))) • f)).coeff _ = c
    rw [j_smul_compat, HahnSeries.coeff_smul, smul_eq_mul, div_mul_cancel₀ _ h]
  have existence_of_differentiable_determinant_function : LinearMap.ker L = (valuation_power_stabilizer j N).comap (valuation_power_stabilizer j (N + 1)).subtype := by
    ext ⟨f, hf⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · intro h0
      refine ⟨hf.1, fun i hi => ?_⟩
      rcases lt_or_eq_of_le (show i ≤ -((N + 1 : ℕ) : ℤ) by omega) with h' | h'
      · exact hf.2 i h'
      · subst h'
        exact h0
    · intro h
      exact h.2 _ (by omega)
  have := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.2 hL, finrank_top, finrank_self, existence_of_differentiable_determinant_function,
    (Submodule.comapSubtypeEquivOfLe (valuation_truncation_monotone j (Nat.le_succ N))).finrank_eq] at this
  omega

end valuation_order_and_truncation

theorem valuation_order_and_truncation : prop_def_1 := by
  intro b k K _ _ _ _ g j hg ⟨t, ht⟩ y n hy hn h0
  have hl := b.main_hypotheses_bundle k K g j hg ⟨t, ht⟩
  have sieve_nonzero_cond := (b.cardinality_delta_norm_bounds k K g j hg ⟨t, ht⟩).1
  have hneg : (j y).order < 0 := by omega
  obtain ⟨pred_trace, hfd, homogeneous_form_eval_diophantine_approximation_main_2⟩ :=
    hg.2 y fun ⟨a, e⟩ => hneg.ne (e ▸ valuation_order_and_truncation.order_of_algebra_map_is_zero j a)
  obtain ⟨P₀, -, h₀⟩ := (b.valuation_embeddings k K).2 j
  refine ⟨pred_trace, ?_, fun f => valuation_order_and_truncation.valuation_ring_equiv_truncation hy hneg f⟩
  have degree_bound_eq_2 := valuation_order_and_truncation.valuation_ideal_equals_truncation h₀ hl.2 hy hn h0
  have hfin : ∀ N, FiniteDimensional k (valuation_order_and_truncation.valuation_power_stabilizer j N) := by
    intro N
    have := (b.power_degree_formula_2 k K ⟨y, pred_trace, hfd⟩ y N pred_trace).1
    rw [degree_bound_eq_2] at this
    exact Submodule.finiteDimensional_of_le
      (valuation_order_and_truncation.valuation_truncation_monotone j (Nat.le_mul_of_pos_left N h0))
  obtain ⟨B, hB⟩ := (Set.finite_of_encard_eq_coe sieve_nonzero_cond.2).bddAbove
  have reduce_polynomial_identity_to_S : ∀ N, B ≤ N → Module.finrank k (valuation_order_and_truncation.valuation_power_stabilizer j (N + 1)) =
      Module.finrank k (valuation_order_and_truncation.valuation_power_stabilizer j N) + 1 := by
    intro N hN
    have := hfin (N + 1)
    apply valuation_order_and_truncation.valuation_truncation_dim_increments
    have hnot : N + 1 ∉ {i : ℕ | ∀ f ∈ valuation_adjoin_subalgebra j, f.order ≠ -(i : ℤ)} := fun h => by
      have := hB h
      omega
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hnot
    obtain ⟨F, hF, h_map_sum⟩ := hnot
    obtain ⟨f, hf, rfl⟩ := (hl.1 F).1 hF
    have hF0 : j f ≠ 0 := fun h => by
      rw [h, HahnSeries.order_zero] at h_map_sum
      omega
    refine ⟨f, ⟨hf, fun i hi => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩, ?_⟩
    exact h_map_sum ▸ mt HahnSeries.coeff_order_eq_zero.1 hF0
  have bound_add_diophantine_approximation_bounds_7 : ∀ N a, B ≤ N → Module.finrank k (valuation_order_and_truncation.valuation_power_stabilizer j (N + a)) =
      Module.finrank k (valuation_order_and_truncation.valuation_power_stabilizer j N) + a := by
    intro N a hN
    induction a with
    | zero => rfl
    | succ a ih => rw [← add_assoc, reduce_polynomial_identity_to_S _ (by omega), ih, add_assoc]
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 homogeneous_form_eval_diophantine_approximation_main_2
  have h1 := hM (M + B + 1) (by omega)
  have h2 := hM (M + B + 1 + 1) (by omega)
  rw [degree_bound_eq_2] at h1 h2
  have h3 := bound_add_diophantine_approximation_bounds_7 (n * (M + B + 1)) n (le_trans (by omega) (Nat.le_mul_of_pos_left _ h0))
  rw [show n * (M + B + 1 + 1) = n * (M + B + 1) + n by ring, h3, add_mul, one_mul] at h2
  omega

end bounded_height_framework.smooth_proper_integral_curve
