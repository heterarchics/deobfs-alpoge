import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

namespace multi_implication_chain_to_slice_extension_bound

section

variable {F K L : Type} [Field F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] [Field L]
  [Algebra F L] (ρ : (dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) →* (K ≃+* K)) (j : L →+* K)

theorem algebraic_independent_cons (h_semiconj_of_real : ∀ γ c, ρ γ (algebraMap dual_algebraic_closure_Q K c) = algebraMap dual_algebraic_closure_Q K (γ c))
    (hfix : ∀ γ f, ρ γ (j f) = j f)
    (hj : ∀ a : F, j (algebraMap F L a) = algebraMap dual_algebraic_closure_Q K (algebraMap F dual_algebraic_closure_Q a))
    (fixed_element_is_scalar : ∀ a : dual_algebraic_closure_Q, (∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, γ a = a) → ∃ c : F, algebraMap F dual_algebraic_closure_Q c = a)
    (n : ℕ) : ∀ (s : Finset L), s.card = n → LinearIndepOn F id (s : Set L) →
      ∀ a : L → dual_algebraic_closure_Q, ∑ f ∈ s, algebraMap dual_algebraic_closure_Q K (a f) * j f = 0 → ∀ f ∈ s, a f = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs hli a ha pair_zero_eq_encode_decode_state rational_in_zmultiples_implies_zero
  by_contra h0
  have corollary_Q : ∑ f ∈ s, algebraMap dual_algebraic_closure_Q K (a f / a pair_zero_eq_encode_decode_state) * j f = 0 := by
    have e1 : ∑ f ∈ s, algebraMap dual_algebraic_closure_Q K (a f / a pair_zero_eq_encode_decode_state) * j f
        = algebraMap dual_algebraic_closure_Q K (a pair_zero_eq_encode_decode_state)⁻¹ * ∑ f ∈ s, algebraMap dual_algebraic_closure_Q K (a f) * j f := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [div_eq_mul_inv, map_mul]; ring
    rw [e1, ha, mul_zero]
  have h_gal_fixes_ratio : ∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, ∀ f ∈ s, γ (a f / a pair_zero_eq_encode_decode_state) = a f / a pair_zero_eq_encode_decode_state := by
    intro γ
    have h1 : ∑ f ∈ s, algebraMap dual_algebraic_closure_Q K (γ (a f / a pair_zero_eq_encode_decode_state) - a f / a pair_zero_eq_encode_decode_state) * j f = 0 := by
      have h2 : ρ γ (∑ f ∈ s, algebraMap dual_algebraic_closure_Q K (a f / a pair_zero_eq_encode_decode_state) * j f)
          = ∑ f ∈ s, algebraMap dual_algebraic_closure_Q K (γ (a f / a pair_zero_eq_encode_decode_state)) * j f := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [map_mul, h_semiconj_of_real, hfix]
      rw [corollary_Q, map_zero] at h2
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← h2, corollary_Q, sub_zero]
    have h3 : γ (a pair_zero_eq_encode_decode_state / a pair_zero_eq_encode_decode_state) - a pair_zero_eq_encode_decode_state / a pair_zero_eq_encode_decode_state = 0 := by rw [div_self h0, map_one, sub_self]
    rw [← Finset.sum_erase_add _ _ rational_in_zmultiples_implies_zero, h3, map_zero, zero_mul, add_zero] at h1
    have hcard : (s.erase pair_zero_eq_encode_decode_state).card < n := by
      rw [Finset.card_erase_of_mem rational_in_zmultiples_implies_zero, ← hs]
      exact Nat.sub_lt (Finset.card_pos.2 ⟨pair_zero_eq_encode_decode_state, rational_in_zmultiples_implies_zero⟩) one_pos
    have h4 := ih _ hcard (s.erase pair_zero_eq_encode_decode_state) rfl
      (hli.mono (by rw [Finset.coe_erase]; exact Set.sdiff_subset)) _ h1
    intro f hf
    by_cases hff : f = pair_zero_eq_encode_decode_state
    · subst hff; rw [div_self h0, map_one]
    · exact sub_eq_zero.1 (h4 f (Finset.mem_erase.2 ⟨hff, hf⟩))
  have hex : ∀ f ∈ s, ∃ c : F, algebraMap F dual_algebraic_closure_Q c = a f / a pair_zero_eq_encode_decode_state :=
    fun f hf => fixed_element_is_scalar _ fun γ => h_gal_fixes_ratio γ f hf
  choose! e he using hex
  have hsum : ∑ f ∈ s, e f • (id f : L) = 0 := by
    apply j.injective
    rw [map_sum, map_zero, ← corollary_Q]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [id, Algebra.smul_def, map_mul, hj, he f hf]
  have h5 := linearIndepOn_finset_iff.1 hli e hsum pair_zero_eq_encode_decode_state rational_in_zmultiples_implies_zero
  have reduction_coordinate_height_dichotomy := he pair_zero_eq_encode_decode_state rational_in_zmultiples_implies_zero
  rw [h5, map_zero, div_self h0] at reduction_coordinate_height_dichotomy
  exact zero_ne_one reduction_coordinate_height_dichotomy

theorem derivation_transfer (E : Type) [Field E] [Algebra E dual_algebraic_closure_Q] (R : Set K)
    (h_semiconj_of_real : ∀ γ c, ρ γ (algebraMap dual_algebraic_closure_Q K c) = algebraMap dual_algebraic_closure_Q K (γ c))
    (hfix : ∀ γ f, ρ γ (j f) = j f)
    (hj : ∀ a : F, j (algebraMap F L a) = algebraMap dual_algebraic_closure_Q K (algebraMap F dual_algebraic_closure_Q a))
    (fixed_element_is_scalar : ∀ a : dual_algebraic_closure_Q, (∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, γ a = a) → ∃ c : F, algebraMap F dual_algebraic_closure_Q c = a)
    (h_galois_fix_condition : ∀ a : dual_algebraic_closure_Q, (∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, (∀ x : E, γ (algebraMap E dual_algebraic_closure_Q x) =
      algebraMap E dual_algebraic_closure_Q x) → γ a = a) → ∃ c : E, algebraMap E dual_algebraic_closure_Q c = a)
    (hR : ∀ (s : Finset L) (e : L → E),
      ∑ f ∈ s, algebraMap dual_algebraic_closure_Q K (algebraMap E dual_algebraic_closure_Q (e f)) * j f ∈ R)
    (n : ℕ) : ∀ (s : Finset L), s.card = n → ∀ (a : L → dual_algebraic_closure_Q) (y : K),
      y = ∑ f ∈ s, algebraMap dual_algebraic_closure_Q K (a f) * j f →
      (∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, (∀ x : E, γ (algebraMap E dual_algebraic_closure_Q x) = algebraMap E dual_algebraic_closure_Q x) →
        ρ γ y = y) → y ∈ R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs a y hy hfy
  by_cases hli : LinearIndepOn F id (s : Set L)
  · have bilinear_form_add_left_pointwise_product_bilinear_shift : ∀ f ∈ s, ∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, (∀ x : E, γ (algebraMap E dual_algebraic_closure_Q x) =
        algebraMap E dual_algebraic_closure_Q x) → γ (a f) = a f := by
      intro f hf γ hγ
      have h1 : ∑ f ∈ s, algebraMap dual_algebraic_closure_Q K (γ (a f) - a f) * j f = 0 := by
        have h2 : ρ γ y = ∑ f ∈ s, algebraMap dual_algebraic_closure_Q K (γ (a f)) * j f := by
          rw [hy, map_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [map_mul, h_semiconj_of_real, hfix]
        rw [hfy γ hγ] at h2
        simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← h2, ← hy, sub_self]
      exact sub_eq_zero.1 (algebraic_independent_cons ρ j h_semiconj_of_real hfix hj fixed_element_is_scalar _ s rfl hli _ h1 f hf)
    have hex : ∀ f ∈ s, ∃ c : E, algebraMap E dual_algebraic_closure_Q c = a f :=
      fun f hf => h_galois_fix_condition _ (bilinear_form_add_left_pointwise_product_bilinear_shift f hf)
    choose! e he using hex
    have h3 : y = ∑ f ∈ s, algebraMap dual_algebraic_closure_Q K (algebraMap E dual_algebraic_closure_Q (e f)) * j f := by
      rw [hy]; exact Finset.sum_congr rfl fun f hf => by rw [he f hf]
    rw [h3]; exact hR s e
  · obtain ⟨g, hg, pair_zero_eq_encode_decode_state, rational_in_zmultiples_implies_zero, hg0⟩ := not_linearIndepOn_finset_iff.1 hli
    have hg' : ∑ f ∈ s, algebraMap dual_algebraic_closure_Q K (algebraMap F dual_algebraic_closure_Q (g f)) * j f = 0 := by
      rw [← map_zero j, ← hg, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [id, Algebra.smul_def, map_mul, hj]
    have hu : algebraMap F dual_algebraic_closure_Q (g pair_zero_eq_encode_decode_state) ≠ 0 := (_root_.map_ne_zero _).2 hg0
    have hy' : y = ∑ f ∈ s.erase pair_zero_eq_encode_decode_state, algebraMap dual_algebraic_closure_Q K
        (a f - a pair_zero_eq_encode_decode_state / algebraMap F dual_algebraic_closure_Q (g pair_zero_eq_encode_decode_state) * algebraMap F dual_algebraic_closure_Q (g f)) * j f := by
      have h1 : ∑ f ∈ s, algebraMap dual_algebraic_closure_Q K
          (a f - a pair_zero_eq_encode_decode_state / algebraMap F dual_algebraic_closure_Q (g pair_zero_eq_encode_decode_state) * algebraMap F dual_algebraic_closure_Q (g f)) * j f = y := by
        have h4 : ∑ f ∈ s, algebraMap dual_algebraic_closure_Q K (a pair_zero_eq_encode_decode_state / algebraMap F dual_algebraic_closure_Q (g pair_zero_eq_encode_decode_state)) *
            algebraMap dual_algebraic_closure_Q K (algebraMap F dual_algebraic_closure_Q (g f)) * j f = 0 := by
          simp only [mul_assoc, ← Finset.mul_sum, hg', mul_zero]
        simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, ← hy, h4, sub_zero]
      have h2 : a pair_zero_eq_encode_decode_state - a pair_zero_eq_encode_decode_state / algebraMap F dual_algebraic_closure_Q (g pair_zero_eq_encode_decode_state) * algebraMap F dual_algebraic_closure_Q (g pair_zero_eq_encode_decode_state) = 0 := by
        rw [div_mul_cancel₀ _ hu, sub_self]
      rw [← h1, ← Finset.sum_erase_add _ _ rational_in_zmultiples_implies_zero, h2, map_zero, zero_mul, add_zero]
    have hcard : (s.erase pair_zero_eq_encode_decode_state).card < n := by
      rw [Finset.card_erase_of_mem rational_in_zmultiples_implies_zero, ← hs]
      exact Nat.sub_lt (Finset.card_pos.2 ⟨pair_zero_eq_encode_decode_state, rational_in_zmultiples_implies_zero⟩) one_pos
    exact ih _ hcard (s.erase pair_zero_eq_encode_decode_state) rfl _ y hy' hfy

theorem span_closed (hj : ∀ a : F, j (algebraMap F L a) = algebraMap dual_algebraic_closure_Q K (algebraMap F dual_algebraic_closure_Q a))
    (hint : ∀ c : dual_algebraic_closure_Q, IsIntegral F c)
    (hadj : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range j) = ⊤) (y : K) :
    ∃ (s : Finset L) (a : L → dual_algebraic_closure_Q), y = ∑ f ∈ s, algebraMap dual_algebraic_closure_Q K (a f) * j f := by
  let : Algebra L K := j.toAlgebra
  have hintA : ∀ x ∈ Algebra.adjoin dual_algebraic_closure_Q (Set.range j), IsIntegral L x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact isIntegral_algebraMap (R := L) (A := K) (x := f)
    | algebraMap c =>
      obtain ⟨q, hq, zero_character_bounded_denominator⟩ := hint c
      refine ⟨q.map (algebraMap F L), hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have e1 : (algebraMap L K).comp (algebraMap F L)
          = (algebraMap dual_algebraic_closure_Q K).comp (algebraMap F dual_algebraic_closure_Q) := RingHom.ext fun a => hj a
      rw [e1, ← Polynomial.hom_eval₂, zero_character_bounded_denominator, map_zero]
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  have hinv : ∀ x ∈ Algebra.adjoin dual_algebraic_closure_Q (Set.range j),
      x⁻¹ ∈ Algebra.adjoin dual_algebraic_closure_Q (Set.range j) := by
    intro x hx
    let dominates_level : Subalgebra L K :=
      { (Algebra.adjoin dual_algebraic_closure_Q (Set.range j)).toSubsemiring with
        algebraMap_mem' := fun f => Algebra.subset_adjoin ⟨f, rfl⟩ }
    have e2 : Algebra.adjoin L {x} ≤ dominates_level := Algebra.adjoin_le (Set.singleton_subset_iff.2 hx)
    exact e2 (hintA x hx).inv_mem_adjoin
  have cubic_diophantine_bound_for_helper_fn : ∀ x, x ∈ Algebra.adjoin dual_algebraic_closure_Q (Set.range j) := by
    intro x
    have h1 : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range j) ≤
        (Algebra.adjoin dual_algebraic_closure_Q (Set.range j)).toIntermediateField hinv :=
      IntermediateField.adjoin_le_iff.2 fun z hz => Algebra.subset_adjoin hz
    have h2 : x ∈ IntermediateField.adjoin dual_algebraic_closure_Q (Set.range j) := by
      rw [hadj]; exact IntermediateField.mem_top
    exact h1 h2
  have hy : y ∈ Submodule.span dual_algebraic_closure_Q (Set.range j) := by
    have h1 : y ∈ Subalgebra.toSubmodule (Algebra.adjoin dual_algebraic_closure_Q (Set.range j)) := cubic_diophantine_bound_for_helper_fn y
    rw [Algebra.adjoin_eq_span] at h1
    refine Submodule.span_mono ?_ h1
    intro z hz
    have h3 : Submonoid.closure (Set.range j) ≤ MonoidHom.mrange j :=
      Submonoid.closure_le.2 (by rintro _ ⟨f, rfl⟩; exact ⟨f, rfl⟩)
    obtain ⟨f, hf⟩ := h3 hz
    exact ⟨f, hf⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  refine ⟨c.support, c, ?_⟩
  rw [← hc, Finsupp.sum]
  exact Finset.sum_congr rfl fun f _ => Algebra.smul_def _ _

end

end multi_implication_chain_to_slice_extension_bound

theorem multi_implication_chain_to_slice_extension_bound : multi_implication_prop := by
  intro hS hPL F K _ _ _ _ _ _ C j hL n P hP E _ _ _ _ C' p hcomp hbc
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨i, hi1, norm_inv_two_i_complex_le_one, -⟩ := hS.field_morphism_lift F E C C' p hbc
  let : Algebra C.field C'.field := i.toAlgebra
  let : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F C.field C'.field := IsScalarTower.of_algebraMap_eq fun a => (hi1 a).symm
  have : IsScalarTower F E C'.field := IsScalarTower.of_algebraMap_eq fun a => rfl
  have group_morphism_eq_of_hom_eq := hS.pushout_preserves F C.field E C'.field (hS.feasible_set_def F C).1 inferInstance norm_inv_two_i_complex_le_one
  have := group_morphism_eq_of_hom_eq.1
  let : Algebra F K := ((algebraMap dual_algebraic_closure_Q K).comp (algebraMap F dual_algebraic_closure_Q)).toAlgebra
  let f : C.field →ₐ[F] K := { j with commutes' := fun a => hL.1 a }
  let g : E →ₐ[F] K :=
    { (algebraMap dual_algebraic_closure_Q K).comp (algebraMap E dual_algebraic_closure_Q) with
      commutes' := fun a => congrArg (algebraMap dual_algebraic_closure_Q K) (hcomp a) }
  let J := Algebra.pushoutDesc C'.field f g fun x y => mul_comm _ _
  have hJi : ∀ x, J (i x) = j x := fun x => Algebra.pushoutDesc_left C'.field f g _ x
  have scaled_lambda_bound_2 : ∀ e, J (algebraMap E C'.field e) = algebraMap dual_algebraic_closure_Q K (up e) :=
    fun e => Algebra.pushoutDesc_right C'.field f g _ e
  have h_rho_fixes_j : ∀ (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) x, P.ρ γ (j x) = j x :=
    fun γ x => (hP (j x)).2 ⟨x, rfl⟩ γ fun a => γ.commutes a
  refine ⟨J.toRingHom, ⟨fun e => scaled_lambda_bound_2 e, ?_⟩, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · rw [eq_top_iff, ← hL.2]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨i x, hJi x⟩
  · have : IsScalarTower F E dual_algebraic_closure_Q := IsScalarTower.of_algebraMap_eq fun a => (hcomp a).symm
    have : IsScalarTower ℚ F dual_algebraic_closure_Q := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have fixed_implies_in_base_2 : ∀ a : dual_algebraic_closure_Q, (∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, γ a = a) → ∃ c : F, up c = a :=
      fun a h => (hPL.plain F).2.2.1 a h
    have h_galois_fix_condition : ∀ a : dual_algebraic_closure_Q, (∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, (∀ x : E, γ (up x) = up x) → γ a = a) →
        ∃ c : E, up c = a :=
      fun a h => (hPL.plain E).2.2.1 a fun γ => h (γ.restrictScalars F) fun x => γ.commutes x
    have hint : ∀ c : dual_algebraic_closure_Q, IsIntegral F c :=
      fun c => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).isIntegral.tower_top
    obtain ⟨s, a, hsa⟩ := multi_implication_chain_to_slice_extension_bound.span_closed j hL.1 hint hL.2 y
    refine multi_implication_chain_to_slice_extension_bound.derivation_transfer P.ρ j E _ P.aeval_intertwining h_rho_fixes_j hL.1 fixed_implies_in_base_2 h_galois_fix_condition ?_ _ s rfl a y hsa hy
    intro s e
    refine ⟨∑ x ∈ s, algebraMap E C'.field (e x) * i x, ?_⟩
    show J _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_mul, scaled_lambda_bound_2, hJi]
  · rintro ⟨c, rfl⟩
    let T : Subfield K :=
      { carrier := {y | P.is_fixed E y}
        mul_mem' := fun {a b} ha hb γ hγ => by rw [map_mul, ha γ hγ, hb γ hγ]
        one_mem' := fun γ _ => map_one _
        add_mem' := fun {a b} ha hb γ hγ => by rw [map_add, ha γ hγ, hb γ hγ]
        zero_mem' := fun γ _ => map_zero _
        neg_mem' := fun {a} ha γ hγ => by rw [map_neg, ha γ hγ]
        inv_mem' := fun a ha γ hγ => by rw [map_inv₀, ha γ hγ] }
    let T' : IntermediateField E C'.field :=
      (T.comap J.toRingHom).toIntermediateField fun e γ hγ => by
        show P.ρ γ (J (algebraMap E C'.field e)) = J (algebraMap E C'.field e)
        rw [scaled_lambda_bound_2, P.aeval_intertwining, hγ]
    have h1 : IntermediateField.adjoin E (Set.range i) ≤ T' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩ γ _
      show P.ρ γ (J (i x)) = J (i x)
      rw [hJi, h_rho_fixes_j]
    rw [norm_inv_two_i_complex_le_one] at h1
    exact h1 IntermediateField.mem_top

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
