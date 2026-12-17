import Proofs.parametrization_bound_framework
import Proofs.bounded_degree_properties
set_option autoImplicit false

namespace parametrization_bound_main_framework.transcendence_degree_ideals
open MvPolynomial IntermediateField reduction_valuation_roth reduction_valuation_roth.compatible_tau_lie E291425 transcendence_bounded_freeness transcendence_bounded_freeness.reduction_norm_bound hilbert_function_degree_bounds Pointwise
open Fintype (card)
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness
section
variable {k L ι ι' : Type} [Field k] [Field L] [Algebra k L] {x : ι → L}

theorem span_power_as_homogeneous_aeval {n : ℕ} {a : L} :
    a ∈ Submodule.span k (Set.range x) ^ n ↔ ∃ P : MvPolynomial ι k, P.IsHomogeneous n ∧ aeval x P = a := by
  have : Submodule.span k (Set.range x) = (homogeneousSubmodule ι k 1).map (aeval x : MvPolynomial ι k →ₐ[k] L).toLinearMap := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
    congr 2
    ext i
    simp
  rw [this, ← Submodule.map_pow, homogeneousSubmodule_one_pow]
  rfl
theorem nat_exp_growth_bound [Fintype ι] [Fintype ι'] {n : ℕ} {A : ι' → MvPolynomial ι k} (h : ∀ j, (A j).IsHomogeneous n)
    (li : LinearIndependent k fun j => aeval x (A j)) : card ι' ≤ card ι ^ n := by
  classical
  refine (linearIndependent_le_span_aux' _ li ((Finset.univ.image x ^ n : Finset L) : Set L) ?_).trans ?_
  · rintro _ ⟨j, rfl⟩
    rw [Finset.coe_pow, ← Submodule.span_pow, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact span_power_as_homogeneous_aeval.2 ⟨_, h j, rfl⟩
  · exact (Fintype.card_of_finset' _ fun _ => Iff.rfl).trans_le (Finset.card_pow_le.trans (Nat.pow_le_pow_left Finset.card_image_le n))
theorem top_iff_adjoin_eq_top : Top k x ↔ adjoin k (Set.range x) = ⊤ := by
  refine ⟨fun h => top_le_iff.1 fun b _ => ?_, fun h b => ?_⟩
  · obtain ⟨G, H, -, e⟩ := h b
    exact (mem_adjoin_range_iff k x b).2 ⟨G, H, e⟩
  · obtain ⟨G, H, e⟩ := (mem_adjoin_range_iff k x b).1 (h.ge mem_top)
    by_cases h0 : aeval x H = 0
    · exact ⟨0, 1, by simp, by simp [e, h0]⟩
    · exact ⟨G, H, h0, e⟩
theorem sigma_tendsto_at_top (U : Submodule k L) (φ : L →ₗ[k] L) (δ : ℕ) : ∃ V ≤ U, V.map φ ≤ V ^ δ ∧ ∀ W ≤ U, W.map φ ≤ W ^ δ → W ≤ V :=
  ⟨sSup {W | W ≤ U ∧ W.map φ ≤ W ^ δ}, sSup_le fun _ h => h.1, Submodule.map_le_iff_le_comap.2 (sSup_le fun _ h =>
    Submodule.map_le_iff_le_comap.1 (h.2.trans (pow_le_pow_left' (le_sSup h) δ))), fun _ a b => le_sSup ⟨a, b⟩⟩
theorem extend_derivations_to_adjoin {Y : Set (ι → k)} (V : Submodule k L) [Module.Finite k V] (ratio_le_sum_cross : ∀ p ∈ Y, ∀ b ∈ V, ∃ c, (b, c) ∈ set_indicator_representation x p)
    (hd : ∀ b ∈ V, b ≠ 0 → ∃ p ∈ Y, ∀ c, (b, c) ∈ set_indicator_representation x p → c ≠ 0) : ∃ (n : ℕ) (w : Module.Basis (Fin n) k V) (p : Fin n → ι → k),
    ∀ i, p i ∈ Y ∧ ∀ b : V, ((b : L), w.repr b i) ∈ set_indicator_representation x (p i) := by
  let S : Set (V →ₗ[k] k) := {f | ∃ p ∈ Y, ∀ b : V, ((b : L), f b) ∈ set_indicator_representation x p}
  have h1 : Submodule.span k S = ⊤ := Submodule.span_eq_top_of_ne_zero fun b hb => by
    let β := Module.finBasis k V
    obtain ⟨p, hp, a2⟩ := hd b b.2 fun e => hb (Subtype.ext e)
    choose z a1 using fun j => ratio_le_sum_cross p hp _ (β j).2
    have a3 : ∀ b : V, ((b : L), β.constr k z b) ∈ set_indicator_representation x p := fun b => by
      have : (⊤ : Submodule k V) ≤ (Subalgebra.toSubmodule (set_indicator_representation x p)).comap (V.subtype.prod (β.constr k z)) := by
        rw [← β.span_eq, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        show ((β j : L), β.constr k z (β j)) ∈ set_indicator_representation x p
        rw [β.constr_basis]; exact a1 j
      exact this (Submodule.mem_top (x := b))
    exact ⟨β.constr k z, ⟨p, hp, a3⟩, a2 _ (a3 b)⟩
  obtain ⟨f, a1, a2, a3⟩ := Submodule.exists_fun_fin_finrank_span_eq k S
  choose p hp hp' using a1
  let β := Module.Basis.mk a3 (a2.trans h1).ge
  refine ⟨_, β.dualBasis.map (Module.evalEquiv k V).symm, p, fun i => ⟨hp i, fun b => ?_⟩⟩
  convert hp' i b using 2
  simp [β]
theorem transcendence_degree_anti_mono [Fintype ι] {L' : Type} [Field L'] [Algebra k L'] {z : ι → L'} (h : witt_ideal k x ≤ witt_ideal k z) : height_chain_conjectures.K.rank_in_subset k z ≤ height_chain_conjectures.K.rank_in_subset k x := by
  obtain ⟨I, -, a, b⟩ := height_chain_conjectures.K.alg_indep_extend_to_maximal (k := k) z (J := ∅) algebraicIndependent_empty_type
  have := height_chain_conjectures.K.alg_indep_preserved_under_kernel_order h (fun i : I => X i.1) (by simpa using a)
  exact (height_chain_conjectures.K.alg_indep_rank_monotone b).trans ((height_chain_conjectures.K.trans_degree_le_card _).trans ((height_chain_conjectures.K.alg_indep_iff_rank_eq_card.1 this).trans (height_chain_conjectures.K.alg_indep_rank_monotone fun i => height_chain_conjectures.K.alg_indep_aeval _ _)))

variable [Fintype ι] [IsAlgClosed k] [CharZero k] (h : Top k x) (hh : Hom (witt_ideal k x)) {l : ι} (hl : x l ≠ 0)
include h hh hl
theorem hom_from_bounded_degree_family {r : ℕ} {w : ι' → L} (hw : ∀ j, w j ∈ B k x (r + 1)) : Hom (witt_ideal k w) := fun P hP j => homogeneous_component_vanishing_valuation_filtration (fun c hc => by
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c r.succ_pos
  replace hc : c ≠ 0 := fun h => hc (by simp [h])
  obtain ⟨s, hs⟩ := h.loc_scale hh hc
  rw [map_pow, ← funext fun j => h.alg_equiv_scales_bounded_element hh hl s ((map_ne_zero _).2 hc) hs (hw j), ← comp_aeval_apply,
    show aeval w P = 0 from hP, map_zero]) j
theorem scale_lattice_mod_M {δ : ℕ} (φ : L →ₐ[k] L) (τ : k →+* k) (ψ : L →+* L) (card_le_two_pow_threshold : ∀ c, ψ (algebraMap k L c) = algebraMap k L (τ c))
    (complex_expression_le_bound : ∀ i, ψ (x i) = x i) (p1 : ∀ i, φ (x i) ∈ B k x δ) (p2 : ∀ i, x i ^ δ ∈ B k (fun j => φ (x j)) 1)
    (c2 : ∀ i j, ψ (φ (x i)) * φ (x j) = ψ (φ (x j)) * φ (x i)) : ∃ u : k, ∀ b ∈ B k x 1, φ (ψ b) = u • ψ (φ b) := by
  have hx : x ≠ 0 := Function.ne_iff.2 ⟨l, hl⟩
  have c1 := (map_ne_zero φ).2 hl
  have c0 := (map_ne_zero ψ).2 c1
  have bound_le_two_pow_threshold : ∀ a ∈ adjoin k (ratio_in_field x), ψ (φ a) = φ (ψ a) := alg_hom_agree_on_adjoin (ψ.comp φ.toRingHom) (φ.toRingHom.comp ψ)
    (fun c => by show ψ (φ _) = φ (ψ _); rw [φ.commutes, card_le_two_pow_threshold, φ.commutes]) fun i i' => by
      show ψ (φ _) = φ (ψ _)
      by_cases h0 : x i' = 0
      · simp [h0]
      have c1 := (map_ne_zero φ).2 h0
      rw [map_div₀, map_div₀, map_div₀, complex_expression_le_bound, complex_expression_le_bound, map_div₀, div_eq_div_iff ((map_ne_zero ψ).2 c1) c1]
      exact (c2 i i').trans (mul_comm _ _)
  have choice_I2_lower_bound : IsIntegral (⊥ : Subalgebra k L) (φ (x l) / ψ (φ (x l))) := integral_criterion_valuation_subrings _ fun O hO _ => by
    obtain ⟨m, m0, m1⟩ := torsion_max_exists O (a := fun j => ψ (φ (x j))) (Function.ne_iff.2 ⟨l, c0⟩)
    obtain ⟨i, hi⟩ := bounded_valuation_bound hx (p1 m) O hO
    have := ring_hom_preserves_bounded_valuation_transfer_blowup_scaling ψ (fun c => ⟨_, card_le_two_pow_threshold c⟩) (Function.ne_iff.2 ⟨l, c1⟩) (p2 i) O hO
    rw [map_pow ψ, complex_expression_le_bound, pow_one, m1] at this
    rw [(div_eq_div_iff c0 m0).2 ((mul_comm _ _).trans ((c2 m l).trans (mul_comm _ _))), ← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hi.trans this) zero_le
  obtain ⟨u, hu⟩ := minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k
    (minpoly.irreducible (isIntegral_trans (R := k) _ choice_I2_lower_bound)))
  refine ⟨u, fun b hb => ?_⟩
  have := bound_le_two_pow_threshold _ (h.ratio_of_same_ball_in_adjoin hh hl hb (span_range_le_B_one (Submodule.subset_span ⟨l, rfl⟩)))
  rw [map_div₀, map_div₀, map_div₀, map_div₀, complex_expression_le_bound, div_eq_div_iff c0 c1] at this
  rw [Algebra.smul_def, hu, div_mul_eq_mul_div, eq_div_iff c0, ← this, mul_comm]
end

theorem rational_iff_galois_invariant {a : dual_algebraic_closure_Q} : (∃ q : ℚ, a = q) ↔ ∀ τ : dual_algebraic_closure_Q ≃+* dual_algebraic_closure_Q, τ.toRingHom a = a := by
  refine ⟨fun ⟨q, e⟩ τ => by rw [e, map_ratCast], fun h => ?_⟩
  obtain ⟨q, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) a).2 fun t => h t.toRingEquiv
  exact ⟨q, e.symm.trans (eq_ratCast _ q)⟩
theorem power_sum_product_bound {x c y : ℕ} (h : c ≤ Q.T 20 y) (h' : y ≤ 3 * x) : x ^ c ≤ T 6 x := T_inequality_via_sum_indices 6 0 ((Le.le_of_le_R (shifted_iterate_le_self _ _)).pow (.Le_antitone h
  ((((Le.mul Le.le_of_le_default (Le.le_of_le_R (shifted_iterate_le_self _ _))).Le_antitone h').add Le.le_of_le_default).pow ((Le.mul (a := 1024) (b := 1024) Le.le_of_le_default Le.le_of_le_default).Le_antitone (by norm_num)))))
theorem monotone_in_g_independence_valuation {L ι κ : Type} [Field L] [Algebra dual_algebraic_closure_Q L] [Fintype ι] [Fintype κ] {x : ι → L} {S : Set (MvPolynomial ι dual_algebraic_closure_Q)} {R : ℕ}
    (two : 2 ≤ R) (d : height_chain_conjectures.K.filtered_ring_structure_witt_verschiebung_filtration S R) (t : height_chain_conjectures.K.Top S x) {A : κ → MvPolynomial ι dual_algebraic_closure_Q} (hA : ∀ j, (A j).totalDegree ≤ R) (l : card ι ≤ R) (l' : card κ ≤ R) :
    ∃ I : Finset κ, char_zero_reduction_valuation dual_algebraic_closure_Q (T 6 R) (fun i : I => aeval x (A i)) fun j => aeval x (A j) := by
  obtain ⟨I, -, a, b⟩ := height_chain_conjectures.K.alg_indep_extend_to_maximal (k := dual_algebraic_closure_Q) (fun j => aeval x (A j)) (J := ∅) algebraicIndependent_empty_type
  have n : card I ≤ R := (Fintype.card_subtype_le _).trans l'
  refine ⟨I, a, T_inequality_via_sum_indices 1 0 ((Le.le_of_le_R (T_lower_bound_via_x 0)).add (Le.le_of_le_R (T_lower_bound_via_x 0))), fun j => ?_⟩
  obtain ⟨c, c1, g⟩ := height_chain_conjectures.K.index_type_main.nonvanishing_witness_property_holds ι (Option I)
  have e : (fun o : Option I => aeval x (o.elim (A j) fun i => A i)) = fun o => o.elim (aeval x (A j)) fun i => aeval x (A i) :=
    funext fun o => by cases o <;> rfl
  obtain ⟨χ, x1, C0prime_lower_bound, n0_cubed_le_n⟩ := g R S L x (fun o => o.elim (A j) fun i => A i) two d t (fun o => by cases o <;> exact hA _) fun i =>
    (AlgebraicIndependent.option_iff.1 (e ▸ i)).2 (b j)
  exact ⟨χ, x1, C0prime_lower_bound.trans (power_sum_product_bound c1 (by rw [Fintype.card_option]; omega)), e ▸ n0_cubed_le_n⟩

variable {M κ δ k G : ℕ} {D : diagonal_structure M κ δ} (ok : D.density_condition_good_points_density k G)
include ok
theorem den {H : tangent_space_structure M dual_algebraic_closure_Q} {e : ℕ} (h : H.IsHomogeneous e) (l : e ≤ G) (z : ∀ p ∈ D.P G, aeval p H = 0) : H ∈ D.I := by_contra fun n =>
  let ⟨p, a, b⟩ := ok.dense H ⟨n, e, l, h⟩; b (z p a)
theorem implies_4 (l : k ≤ G) (τ : dual_algebraic_closure_Q ≃+* dual_algebraic_closure_Q) {P : tangent_space_structure M dual_algebraic_closure_Q} (hP : P ∈ D.I) : MvPolynomial.map τ.toRingHom P ∈ D.I := by
  haveI := D.prime
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := dual_algebraic_closure_Q) D.I, mem_vanishingIdeal_iff]
  intro v ratio_le_sum_cross
  have s := ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling τ.toRingHom τ.toRingHom (fun _ => rfl) (x := fun i => τ.symm (v i)) (y := v) fun i => τ.apply_symm_apply _
  rw [← s, map_eq_zero]
  refine ok.cut _ (fun H m d => (map_eq_zero τ.toRingHom).1 ((s H).trans (ratio_le_sum_cross _ ?_))) hP
  rw [← sum_homogeneousComponent H, map_sum]
  refine sum_mem fun j hj => den ok ((homogeneousComponent_isHomogeneous j H).map _)
    ((Nat.le_of_lt_succ (Finset.mem_range.1 hj)).trans (d.trans l)) fun p hp => ?_
  rw [← ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling τ.toRingHom τ.toRingHom (fun _ => rfl) fun i => rational_iff_galois_invariant.1 (hp.2.2.1 i) τ, map_eq_zero]
  exact hp.2.1 (D.hom H m j)
theorem top {L : Type} [Field L] [Algebra dual_algebraic_closure_Q L] {x : Fin (M + 1) → L} (e : witt_ideal dual_algebraic_closure_Q x = D.I) :
    height_chain_conjectures.K.Top {P ∈ D.I | P.totalDegree ≤ k} x := ⟨fun _ m => e.ge m.1, fun _ _ _ _ z o _ => transcendence_degree_anti_mono (e.le.trans fun P m => by
  haveI : (witt_ideal dual_algebraic_closure_Q z).IsPrime := RingHom.ker_isPrime _
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := dual_algebraic_closure_Q) (witt_ideal dual_algebraic_closure_Q z), mem_vanishingIdeal_iff]
  exact fun v ratio_le_sum_cross => ok.cut v (fun H a b => ratio_le_sum_cross H (o H ⟨a, b⟩)) m)⟩
end parametrization_bound_main_framework.transcendence_degree_ideals
