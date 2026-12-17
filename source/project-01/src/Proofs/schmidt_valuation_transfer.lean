import Proofs.irreducibility_framework
import Proofs.valuation_growth_bounds_2

set_option autoImplicit false

open derivation_frame_existence ideal_saturation_main_theorems.valuation_growth_bounds

namespace ideal_saturation_main_theorems

theorem valuation_growth_bounds.tensor_contraction {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι] {p : ℕ} (φ : A →+* B) (π : (ι → Fin p) → A)
    (v : ι → Fin p → A) : φ (rel_prod_x π v) = rel_prod_x (fun I => φ (π I)) fun i c => φ (v i c) := by simp only [rel_prod_x, map_sum, map_mul, map_prod]

theorem valuation_growth_bounds.mem_and_inv_mem_implies_reduction_nonzero (swap_flag : valuation_bound_with_derivations_derivation_frame_existence) {E H ι : Type} [Field E] [Algebra ℂ E] [Fintype H] [Fintype ι] [DecidableEq ι] {p n : ℕ} (A : Subalgebra ℂ E)
    [IsFractionRing A E] (τ : Fin p → A) (δ : Fin p → Derivation ℂ A A) (W : (A →ₐ[ℂ] ℂ) → ℝ) {κ : H → Type} [∀ h, Fintype (κ h)]
    (f : (ι → Fin p) → A) (M : H → Fin p → Fin p → A) (a : ∀ h, κ h → A) (b : H → A) (p0 : 0 < p) (fg : A.FG)
    (tb : IsTranscendenceBasis ℂ fun i => (τ i : E)) (du : ∀ i j, δ i (τ j) = if i = j then 1 else 0)
    (ex : ∀ i, ∃ D : Derivation ℂ E E, ∀ x : A, (δ i x : E) = D x) (weight_sum_equals_fderiv_ratio : analytic_weight_continuity δ W) {I₀ : ι → Fin p} (pair_zero_eq_eq : (f I₀ : E) ≠ 0)
    (mollified_bound : ∀ h (I : ι → Fin p), ∃ B : ℝ, ∀ φ : A →ₐ[ℂ] ℂ, W φ * ‖rel_prod_x (fun I => φ (f I)) (fun q c => φ (M h (I q) c)) * φ (b h) ^ n‖ ^ 2 ≤
      B * ∑ β : Fin n → κ h, ‖∏ i, φ (a h (β i))‖ ^ 2) : ∃ (m : ℕ) (π : (Fin m → Fin p) → E), π ≠ 0 ∧ ∀ O : ValuationSubring E, Over ℂ O → ∀ h,
      (∀ β, (a h β : E) ∈ O) → O.valuation (b h : E) = 1 → ∀ i (I : Fin m → Fin p), (one_2 τ i : A) * rel_prod_x π (fun t c => (M h (I t) c : E)) ∈ O := by
  obtain ⟨c, hc⟩ : ∃ c : H × (ι → Fin p) → A, ∀ x, c x = rel_prod_x f (fun q => M x.1 (x.2 q)) * b x.1 ^ n := ⟨_, fun _ => rfl⟩
  have := Fintype.ofFinite {x // c x ≠ 0}
  obtain ⟨k, s, var_index_eq, s0, hs⟩ := swap_flag ℂ E {x // c x ≠ 0} p A τ δ W (fun x => Fin n → κ x.1.1) (fun x β => ∏ i, a x.1.1 (β i)) (fun x => c x.1) p0 fg tb du ex weight_sum_equals_fderiv_ratio
    fun x => ⟨x.2, (mollified_bound x.1.1 x.1.2).imp fun B h φ => by
      have e : φ (rel_prod_x f fun q => M x.1.1 (x.1.2 q)) = rel_prod_x (fun I => φ (f I)) fun q c => φ (M x.1.1 (x.1.2 q) c) := tensor_contraction (φ : A →+* ℂ) _ _
      simpa only [hc, map_mul, map_pow, map_prod, e] using h φ⟩
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin k × ι)
  refine ⟨m, fun I => s * ∏ t, (f fun q => I (e (t, q)) : E), fun z => ?_, fun O fiber_over_set h ha ratio_le_sum_cross i I => ?_⟩
  · have := congrFun z fun l => I₀ (e.symm l).2
    simp only [Equiv.symm_apply_apply] at this
    exact mul_ne_zero s0 (Finset.prod_ne_zero_iff.2 fun _ _ => pair_zero_eq_eq) this
  · rw [rel_prod_x, shifted_n e s (fun I => (f I : E)) fun t c => (M h (I t) c : E)]
    refine mem_2 O var_index_eq (n := n) ratio_le_sum_cross _ fun t n0 => ?_
    have e1 : (c (h, fun q => I (e (t, q))) : E) = (∑ I' : ι → Fin p, (f I' : E) * ∏ q, (M h (I (e (t, q))) (I' q) : E)) * (b h : E) ^ n := by
      simp only [hc, rel_prod_x, MulMemClass.coe_mul, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum, SubmonoidClass.coe_finsetProd]
    rw [← e1] at n0 ⊢
    obtain ⟨β, l⟩ := hs O fiber_over_set i ⟨_, fun z => n0 (congrArg Subtype.val z)⟩
    refine ⟨_, ?_, l⟩
    rw [SubmonoidClass.coe_finsetProd]
    exact prod_mem fun i _ => ha (β i)

section
variable {A J' H : Type} [CommRing A] [Algebra ℂ A] {σ : monomial_kind} {p : ℕ} {ϑ : multilinear_map_type σ J'} {ν : (J' → hermitian_complex_structure σ.N') → algebraic_patch_data σ ℂ → ℝ}
  {δ : Fin p → Derivation ℂ A A} {G' : J' → exponential_map_posdef σ.N' A} {P : algebraic_patch_data σ A} {κ : Type} [Fintype κ] {M : Matrix (Fin p) (Fin p) A} {a : κ → A} {b : A}

theorem valuation_growth_bounds.extend_derivations_to_adjoin (cn : ∀ φ φ' : A →ₐ[ℂ] ℂ, ν (span_2 (φ : A →+* ℂ) G') (P.span_2 (φ : A →+* ℂ)) = ν (span_2 (φ' : A →+* ℂ) G') (P.span_2 (φ' : A →+* ℂ)))
    (fb : matrix_norm_bound_ideal_saturation_main_theorems ϑ ν δ G' P M a b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : A →ₐ[ℂ] ℂ) (j : ℕ) (I : Fin j → Fin p),
      ‖iterate_bounded_function_transfer ϑ δ G' P φ fun i c => φ (M (I i) c)‖ ^ 2 * ‖φ b‖ ^ (2 * j) ≤ (C * ∑ β, ‖φ (a β)‖ ^ 2) ^ j * ‖iterate_bounded_function_transfer ϑ δ G' P φ ![]‖ ^ 2 := by
  obtain ⟨n₀, hn⟩ : ∃ n₀, ∀ φ : A →ₐ[ℂ] ℂ, ν (span_2 (φ : A →+* ℂ) G') (P.span_2 (φ : A →+* ℂ)) = n₀ :=
    (isEmpty_or_nonempty (A →ₐ[ℂ] ℂ)).elim (fun e => ⟨0, e.elim⟩) fun ⟨φ⟩ => ⟨_, fun φ' => cn φ' φ⟩
  obtain ⟨C, hC⟩ := fb
  refine ⟨|C * (1 + n₀ ^ 2)|, abs_nonneg _, fun φ j I => (hC φ j I).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq ?_) (sq_nonneg _))⟩
  rw [hn, abs_pow, abs_mul, abs_of_nonneg (Finset.sum_nonneg fun β _ => sq_nonneg ‖φ (a β)‖)]

variable {C B : ℝ} {τ : Fin p → A} (C0 : 0 ≤ C) (hC : ∀ (φ : A →ₐ[ℂ] ℂ) (j : ℕ) (I : Fin j → Fin p),
      ‖iterate_bounded_function_transfer ϑ δ G' P φ fun i c => φ (M (I i) c)‖ ^ 2 * ‖φ b‖ ^ (2 * j) ≤ (C * ∑ β, ‖φ (a β)‖ ^ 2) ^ j * ‖iterate_bounded_function_transfer ϑ δ G' P φ ![]‖ ^ 2)
  (hB : ∀ φ : A →ₐ[ℂ] ℂ, ‖iterate_bounded_function_transfer ϑ δ G' P φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (τ i)‖ ^ 2) ≤ B)
include C0 hC hB

theorem valuation_growth_bounds.coeff_in_W_of_sum_mem {ι : Type} {y : ι → A} (t : Algebra.adjoin ℂ (Set.range y) = ⊤) (m1 : M = 1) (bu : IsUnit b) : ∃ (K : ℝ) (c : ℕ),
    ∀ (φ : A →ₐ[ℂ] ℂ) (R : ℝ) (j : ℕ) (I : Fin j → Fin p), 1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) →
      ‖iterate_bounded_function_transfer ϑ δ G' P φ fun i => Pi.single (I i) 1‖ ≤ (K * R ^ c) ^ (j + 1) := by
  obtain ⟨K, c, hK⟩ := first t a bu C0 B
  refine ⟨K, c, fun φ R j I r l => ?_⟩
  have e : (fun i => Pi.single (I i) 1 : Fin j → Fin p → ℂ) = fun i c => φ (M (I i) c) := funext fun i => funext fun c => by
    rw [m1, Matrix.one_apply, apply_ite φ, map_one, map_zero, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [e]
  exact hK φ R r l j _ _ ((le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _))).trans (hB φ)) (hC φ j I)

theorem valuation_growth_bounds.action_2 (gb : gram_determinant_properties) {j ρ : ℕ} {W : (A →ₐ[ℂ] ℂ) → ℝ} {f : (Fin ρ × Fin j → Fin p) → A} {g : A} (li : proliferation_data ϑ δ G' P W f g)
    (I : Fin ρ × Fin j → Fin p) : ∃ B' : ℝ, ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 → W φ * (1 + ∑ i, ‖φ (τ i)‖ ^ 2) ^ ρ *
      ‖rel_prod_x (fun I => φ (f I)) (fun q c => φ (M (I q) c)) * φ b ^ (j * ρ)‖ ^ 2 ≤ B' * ∑ β : Fin (j * ρ) → κ, ‖∏ i, φ (a (β i))‖ ^ 2 := by
  refine ⟨ρ.factorial * (C ^ j * B) ^ ρ, fun φ n => ?_⟩
  have : Nonempty (Fin ρ) := ⟨⟨0, li.pos.1⟩⟩
  obtain ⟨t, ht⟩ := Finite.exists_max fun t : Fin ρ => ‖iterate_bounded_function_transfer ϑ δ G' P φ fun i c => φ (M (I (t, i)) c)‖
  have g1 := (gb ρ lp_two_complex fun t => iterate_bounded_function_transfer ϑ δ G' P φ fun i c => φ (M (I (t, i)) c)).2.2.2 _ ht
  have g2 := (li.gram φ n).2 fun q c => φ (M (I q) c)
  exact finset_inr_embedding (fun β => φ (a β)) C0 (by positivity) (g2.trans_le g1) (hC φ j fun i => I (t, i)) (hB φ)
end

theorem valuation_growth_bounds.to_nat_primrec (lp : proliferation_implies_weight_bound) (sum_is_type_fn : proliferation_functoriality) {A A' J J' : Type} [CommRing A] [Algebra ℂ A] [CommRing A'] [Algebra ℂ A'] [Fintype J] [Fintype J']
    {σ : monomial_kind} {p j ρ u u' : ℕ} {θ ϑ ν} {δ : Fin p → Derivation ℂ A A} {δ' : Fin p → Derivation ℂ A' A'} {G : J → exponential_map_posdef σ.N A} {G' : J' → exponential_map_posdef σ.N' A}
    {P : algebraic_patch_data σ A} (st : iterative_bound_structure ℂ u u' θ ϑ ν G G' P) {W : (A →ₐ[ℂ] ℂ) → ℝ} {f : (Fin ρ × Fin j → Fin p) → A} {g : A} (li : proliferation_data ϑ δ G' P W f g)
    (ι : A →ₐ[ℂ] A') (h : ∀ i x, δ' i (ι x) = ι (δ i x)) (un : IsUnit (ι g)) (g_at_base : ι g ≠ 0) {τ : Fin p → A'}
    (du : ∀ i l, δ' i (τ l) = if i = l then 1 else 0) : analytic_weight_continuity δ' fun φ => W (φ.comp ι) * (1 + ∑ i, ‖φ (τ i)‖ ^ 2) ^ ρ := by
  obtain ⟨st', tr, -⟩ := sum_is_type_fn ℂ ℂ A A' J J' σ p u u' θ ϑ ν (ι : A →+* A') δ δ' G G' P (fun φ => φ.comp ι) (fun _ _ => rfl) h st
  refine lp A' J J' σ p j ρ u u' θ ϑ ν τ δ' _ _ _ (fun φ => W (φ.comp ι)) (fun I => ι (f I)) (ι g) st'
    ⟨⟨li.pos.1, g_at_base, li.pos.2.2.imp fun I e => congrArg ι e⟩, fun φ v => (tr φ _ v).trans (li.last _ v), fun φ n => ?_⟩ un du
  simp only [tr]
  exact li.gram (φ.comp ι) n

theorem main_theorem_assembly_ideal_saturation_main_theorems_3 : auxiliary_data_spectral_sl2_analytic → finite_set_extension_ideal_saturation_main_theorems → triviality_implies_triviality → abstract_proliferation_locally_constant → main_theorems_and_valuation_conditions → proliferation_implies_weight_bound → proliferation_functoriality → valuation_membership_over_complex := by
  intro o reflection_fixes_v co lc li lp sum_is_type_fn E _ _ p m A τ δ₀ δ y hb hr hδ σ J J' H _ _ _ κ _ u u' θ ϑ ν G G' P M a b B p0 st hB fb ⟨h₀, m1, bu⟩
  have cn := lc E p m A τ δ₀ δ y hb hr hδ (fun φ => ν (span_2 (φ : A →+* ℂ) G') (P.span_2 (φ : A →+* ℂ))) fun U Φ s =>
    st.iter.const p U _ _ _ ((co p ℂ A J J' U Φ s.1 s.2.1).2 σ G G' P st.base st.top st.patch)
  choose C C0 hC using fun h => extend_derivations_to_adjoin cn (fb h)
  obtain ⟨K, c, hK⟩ := coeff_in_W_of_sum_mem (C0 h₀) (hC h₀) hB (top hr.gen) m1 bu
  obtain ⟨j, ρ, W, f, g, ln⟩ := li E p m A τ δ₀ δ y hb hr hδ σ J J' u u' θ ϑ ν G G' P K c st hK
  have mollified_bound := fun h => action_2 (C0 h) (hC h) hB o.gram_det_props ln
  obtain ⟨Δ, A', -, hr', gi⟩ := (reflection_fixes_v ℂ E p _ δ₀ {(g : E)⁻¹} hb (Set.finite_singleton _)).2 m _ A hr
  have le : A ≤ A' := hr.gen.trans_le (le_of_le_of_eq (by exact Algebra.adjoin_mono (Set.range_subset_iff.2 fun i => ⟨i.succ, rfl⟩)) hr'.gen.symm)
  obtain ⟨ι, hι⟩ : ∃ ι : A →ₐ[ℂ] A', ∀ x, (ι x : E) = x := ⟨Subalgebra.inclusion le, fun _ => rfl⟩
  choose δ' h_delta_prime_bound using fun i => project_x A' (δ₀ i) (hr'.keep i)
  obtain ⟨-, g_at_base, I₀, hI⟩ := ln.pos
  have g1 : (g : E) ≠ 0 := fun e => g_at_base (Subtype.ext e)
  have un : IsUnit (ι g) := IsUnit.of_mul_eq_one ⟨_, gi rfl⟩ (Subtype.ext ((congrArg (· * (g : E)⁻¹) (hι g)).trans (mul_inv_cancel₀ g1)))
  have du : ∀ i l, δ' i (ι (τ l)) = if i = l then 1 else 0 := fun i l => Subtype.ext (by
    rw [h_delta_prime_bound, hι, hb.dual i l]
    split_ifs <;> rfl)
  have weight_sum_equals_fderiv_ratio := to_nat_primrec lp sum_is_type_fn st ln ι (fun i x => Subtype.ext (by rw [h_delta_prime_bound, hι, hι, hδ])) un un.ne_zero du
  have := hr'.lift_fraction_ring
  obtain ⟨k, π, pi_ne_zero_3, hπ⟩ := mem_and_inv_mem_implies_reduction_nonzero o.valuation_bound_derivation A' (fun i => ι (τ i)) δ' _ (fun I => ι (f I)) (fun h i c => ι (M h i c)) (fun h β => ι (a h β))
    (fun h => ι (b h)) p0 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, hr'.gen.symm⟩) (by simpa only [hι] using hb.basis) du (fun i => ⟨_, h_delta_prime_bound i⟩) weight_sum_equals_fderiv_ratio
    (I₀ := I₀) (by rwa [hι, hI]) fun h I => (mollified_bound h I).imp fun B' q φ => q (φ.comp ι) (un.map φ).ne_zero
  simp only [hι] at hπ
  refine ⟨k, π, pi_ne_zero_3, fun O fiber_over_set h ha ratio_le_sum_cross i I => ?_⟩
  have e : ((one_2 (fun i => ι (τ i)) i : A') : E) = (one_2 τ i : A) := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact hι _
  rw [← e]
  exact hπ O fiber_over_set h ha ratio_le_sum_cross i I

end ideal_saturation_main_theorems
