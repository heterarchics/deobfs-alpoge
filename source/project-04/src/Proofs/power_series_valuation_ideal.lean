import Proofs.derivations_tau_algebraicity

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.reduction_mod_ideal_transfer
open IntermediateField GT reduction_valuation_roth Submodule Set Filter Module MvPowerSeries
open scoped TensorProduct
section
variable {F K σ : Type} [Field F] [Field K] [Algebra F K]
def embed_single_coord [DecidableEq σ] (i : σ) : MvPowerSeries σ K →+* PowerSeries K where
  toFun s := PowerSeries.mk fun m => coeff (Finsupp.single i m) s
  map_one' := PowerSeries.ext fun m => by simp [PowerSeries.coeff_one, MvPowerSeries.coeff_one]
  map_mul' a b := PowerSeries.ext fun m => by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
    simp
  map_zero' := PowerSeries.ext fun m => by simp
  map_add' a b := PowerSeries.ext fun m => by simp
theorem mvps_coeff_extract_coeff [DecidableEq σ] (i : σ) (s : MvPowerSeries σ K) (m : ℕ) : PowerSeries.coeff m (embed_single_coord i s) = coeff (Finsupp.single i m) s :=
  PowerSeries.coeff_mk m fun m => coeff (Finsupp.single i m) s
theorem mvps_coeff_extract_constant [DecidableEq σ] (i : σ) (a : K) : embed_single_coord i (C a) = PowerSeries.C a := PowerSeries.ext fun m => by
  simp [mvps_coeff_extract_coeff, PowerSeries.coeff_C, MvPowerSeries.coeff_C]
theorem low (p : PowerSeries K) {s : PowerSeries K} {m : ℕ} (h : ∀ l < m, PowerSeries.coeff l s = 0) :
    PowerSeries.coeff m (p * s) = PowerSeries.coeff 0 p * PowerSeries.coeff m s := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single_of_mem (0, m) (by simp)]
  rintro ⟨x, y⟩ a b
  have a : x + y = m := by simpa using a
  rw [h y (Nat.lt_of_le_of_ne (by omega) fun e => b (Prod.ext (show x = 0 by omega) e)), mul_zero]
theorem linear_independence_bound_reduction_mod_ideal_transfer (ψ : K →+* PowerSeries K) (h0 : ∀ a, PowerSeries.coeff 0 (ψ a) = a) (hF : ∀ f : F, ψ (algebraMap F K f) = PowerSeries.C (algebraMap F K f)) (V : Submodule F K) (perm_invariant_family_pointwise : V.FG)
    (g : ℕ) (h : ∀ m < g, ∃ (n : ℕ) (u c : Fin n → K), range u ⊆ V ∧ PowerSeries.coeff m (∑ i, PowerSeries.C (u i) * ψ (c i)) ≠ 0 ∧
      ∀ l < m, PowerSeries.coeff l (∑ i, PowerSeries.C (u i) * ψ (c i)) = 0) : g ≤ finrank F V := by
  have : Module.Finite F V := Module.Finite.iff_fg.2 perm_invariant_family_pointwise
  let w := Module.finBasis F V
  have : ∀ m : Fin g, ∃ x : Fin (finrank F V) → K, PowerSeries.coeff m (∑ i, PowerSeries.C (w i : K) * ψ (x i)) ≠ 0 ∧
      ∀ l < (m : ℕ), PowerSeries.coeff l (∑ i, PowerSeries.C (w i : K) * ψ (x i)) = 0 := fun m => by
    obtain ⟨n, u, c, a, b⟩ := h m m.2
    refine ⟨fun l => ∑ i, algebraMap F K (w.repr ⟨u i, a ⟨i, rfl⟩⟩ l) * c i, ?_⟩
    have e : ∑ l, PowerSeries.C (w l : K) * ψ (∑ i, algebraMap F K (w.repr ⟨u i, a ⟨i, rfl⟩⟩ l) * c i) = ∑ i, PowerSeries.C (u i) * ψ (c i) := by
      simp only [map_sum, map_mul, hF, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e := congrArg Subtype.val (w.sum_repr ⟨u i, a ⟨i, rfl⟩⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at e
      rw [← Finset.sum_mul]
      refine congrArg (· * _) (Eq.trans ?_ (congrArg PowerSeries.C e))
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [← map_mul, Submodule.coe_smul, Algebra.smul_def, mul_comm]
    rwa [e]
  choose x h1 h2 using this
  have li : LinearIndependent K x := Fintype.linearIndependent_iff.2 fun a z => by
    have e : ∑ m, ψ (a m) * ∑ i, PowerSeries.C (w i : K) * ψ (x m i) = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrArg (fun y => PowerSeries.C (w i : K) * ψ (y i)) z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.mul_sum, Pi.zero_apply, map_zero, mul_zero] at this
      exact (Finset.sum_congr rfl fun m _ => mul_left_comm _ _ _).trans this
    intro m
    induction m using WellFoundedLT.induction with
    | ind m ih =>
      have := congrArg (PowerSeries.coeff m) e
      rw [map_sum, map_zero, Finset.sum_eq_single_of_mem m (Finset.mem_univ m), low _ (h2 m), h0] at this
      · exact (mul_eq_zero.1 this).resolve_right (h1 m)
      · intro m' _ ne
        rcases lt_or_gt_of_ne ne with l | l
        · rw [ih m' l, map_zero, zero_mul, map_zero]
        · rw [low _ fun y b => h2 m' y (b.trans l), h2 m' m l, mul_zero]
  simpa using li.fintype_card_le_finrank
end
section
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] {τ : F →ₐ[k] MvPowerSeries σ F} {U U' : Submodule k K}
omit [Algebra k K] in
theorem valuation_membership_from_span {ι : Type} [Fintype ι] {S : Set K} {u : ι → K} (c : ι → F) (h : range u ⊆ S) : linear_combination_tau τ u c ∈ poly_degree_bound_structure τ S :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, (range_comp_subset_range _ _).trans h, (Equiv.sum_comp (Fintype.equivFin ι).symm _).symm⟩
theorem valuation_ideal_mul_reduction_mod_ideal_transfer {s s' : MvPowerSeries σ K} (h : s ∈ poly_degree_bound_structure τ (U : Set K)) (h' : s' ∈ poly_degree_bound_structure τ (U' : Set K)) : s * s' ∈ poly_degree_bound_structure τ ((U * U' :) : Set K) := by
  obtain ⟨n, u, c, a, rfl⟩ := h
  obtain ⟨n', u', c', a', rfl⟩ := h'
  have := valuation_membership_from_span (τ := τ) (S := ((U * U' :) : Set K)) (u := fun p : Fin n × Fin n' => u p.1 * u' p.2) (fun p => c p.1 * c' p.2)
    (by rintro _ ⟨p, rfl⟩; exact mul_mem_mul (a ⟨_, rfl⟩) (a' ⟨_, rfl⟩))
  convert this using 1
  simp only [linear_combination_tau, Fintype.sum_prod_type, Finset.sum_mul_sum, map_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
theorem valuation_ideal_power {s : MvPowerSeries σ K} (h : s ∈ poly_degree_bound_structure τ (U : Set K)) {a : ℕ} (o : (a : ℕ∞) ≤ s.order) (c : ℕ) :
    s ^ (c + 1) ∈ poly_degree_bound_structure τ ((U ^ (c + 1) :) : Set K) ∧ (((c + 1) * a : ℕ) : ℕ∞) ≤ (s ^ (c + 1)).order := by
  induction c with
  | zero => simpa using ⟨h, o⟩
  | succ c ih =>
    rw [pow_succ s, pow_succ U, add_one_mul, Nat.cast_add]
    exact ⟨valuation_ideal_mul_reduction_mod_ideal_transfer ih.1 h, (add_le_add ih.2 o).trans le_order_mul⟩
theorem span_power_restrict_scalars [IsScalarTower k F K] (j : ℕ) : U ^ j ≤ (span F (U : Set K) ^ j).restrictScalars k := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_le, restrictScalars_mem]
    exact Submodule.one_le.1 le_rfl
  | succ j ih =>
    rw [pow_succ, pow_succ]
    refine mul_le.2 fun a p b q => ?_
    have := ih p
    rw [restrictScalars_mem] at this ⊢
    exact mul_mem_mul this (subset_span q)
end
theorem to_fin_conversion (binomial_matrix_filtration_bounds_and_binomial_weights : derivation_approximation_framework.main_conjecture_derivation_approximation_framework) (existence_nonzero_denominator : derivation_approximation_framework.cross_coefficient_transfer_for_char_zero_fields) (instance_filtered_submodule_leading_term_transcendence : derivation_approximation_framework.spectral_character_approximation) (main_result_instance_submodule_growth_bound : derivation_approximation_framework.submodule_growth_bound_derivation_approximation_framework) : derivation_approximation_framework.order_growth_and_power_condition := by
  intro k K _ _ _ _ property_transfer_to_module n t D τ U T fU
  have := char_zero_extension k K
  have pointwise_eq_of_set_family : ∀ {m : ℕ} (u c : Fin m → K), linear_combination_tau τ u c = ∑ i, C (u i) * τ (c i) := fun u c => by simp [linear_combination_tau]
  have idx_2 : ∃ B, main_existence_theorem τ U B := by
    have : ∀ i : Fin n, ∃ B : ℕ, ∀ j > 0, ∀ γ ∈ minimal_support_exponents τ ((U ^ j :) : Set K), γ i ≤ B * j := fun i => by
      let F := adjoin k (t '' {i}ᶜ)
      have z : ∀ f ∈ F, D i f = 0 := fun f m => by
        induction m using adjoin_induction with
        | mem x h => obtain ⟨l, h, rfl⟩ := h; rw [T.dual, if_neg fun e => h e.symm]
        | algebraMap x => exact (D i).map_algebraMap x
        | add x y _ _ a b => rw [map_add, a, b, add_zero]
        | inv x _ a => rw [Derivation.leibniz_inv, a, smul_zero]
        | mul x y _ _ a b => rw [Derivation.leibniz, a, b, smul_zero, smul_zero, add_zero]
      have : Algebra.IsAlgebraic (Algebra.adjoin F {t i}) K := ⟨fun x => (T.tb.isAlgebraic.1 x).tower_top_of_subalgebra_le
        (B := (Algebra.adjoin F {t i}).restrictScalars k) (Algebra.adjoin_le (by
          rintro _ ⟨l, rfl⟩
          by_cases e : l = i
          · exact e ▸ Algebra.self_mem_adjoin_singleton F (t l)
          · exact (Algebra.adjoin F {t i}).algebraMap_mem ⟨t l, subset_adjoin _ _ ⟨l, e, rfl⟩⟩))⟩
      have perm_invariant_family_pointwise : (span F (U : Set K)).FG := by
        obtain ⟨S, rfl⟩ := fU
        exact ⟨S, (span_span_of_tower k F _).symm⟩
      have := char_zero_extension k F
      obtain ⟨B, hB⟩ := (main_result_instance_submodule_growth_bound F K _ 1 perm_invariant_family_pointwise ((Algebra.IsAlgebraic.trdeg_le_cardinalMk F {t i}).trans (by simp))).1
      refine ⟨2 * B, fun j ring_int_embedding γ m => ?_⟩
      have h0 : ∀ a, PowerSeries.coeff 0 (embed_single_coord i (τ a)) = a := fun a => by rw [mvps_coeff_extract_coeff, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, T.const]
      have := (linear_independence_bound_reduction_mod_ideal_transfer ((embed_single_coord i).comp (τ : K →+* _)) h0 (fun f : F => PowerSeries.ext fun l => ?_) _ (perm_invariant_family_pointwise.pow j) (γ i) fun l b => ?_).trans (hB j)
      · rw [pow_one] at this
        nlinarith
      · rcases l with _ | l
        · exact (h0 _).trans (PowerSeries.coeff_zero_C _).symm
        · have := T.shift_deriv f i (Finsupp.single i l)
          rw [z f f.2, map_zero, map_zero, ← Finsupp.single_add] at this
          exact ((mvps_coeff_extract_coeff i _ _).trans ((mul_eq_zero.1 this.symm).resolve_left (Nat.cast_add_one_ne_zero _))).trans (PowerSeries.coeff_succ_C).symm
      · obtain ⟨_, ⟨r, u, c, a, rfl⟩, p, q⟩ := (instance_filtered_submodule_leading_term_transcendence k K K T.fg property_transfer_to_module n t D τ _ T (fU.pow j)).1 (Finsupp.single_le_iff.2 b.le) m
        have e : ∑ y, PowerSeries.C (u y) * (embed_single_coord i).comp (τ : K →+* _) (c y) = embed_single_coord i (linear_combination_tau τ u c) := by
          rw [pointwise_eq_of_set_family, map_sum]
          exact Finset.sum_congr rfl fun y _ => by rw [map_mul, mvps_coeff_extract_constant]; rfl
        refine ⟨r, u, c, a.trans (span_power_restrict_scalars j), by rwa [e, mvps_coeff_extract_coeff], fun y lt => ?_⟩
        rw [e, mvps_coeff_extract_coeff]
        by_contra h
        have := Finsupp.DegLex.monotone_degree (q _ h)
        simp only [ofDegLex_toDegLex, Finsupp.degree_single] at this
        omega
    choose B hB using this
    refine ⟨∑ i, B i, fun j ring_int_embedding s m s0 => ?_⟩
    obtain ⟨γ, p, q⟩ := (instance_filtered_submodule_leading_term_transcendence k K K T.fg property_transfer_to_module n t D τ _ T (fU.pow j)).2.1 s m s0
    rw [q, Nat.cast_le, Finsupp.degree_eq_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hB i j ring_int_embedding γ p
  refine ⟨fun b l => ?_, idx_2, fun b index_three c c0 ⟨s, m, s0, o⟩ => ?_⟩
  · have : Module.Finite k U := Module.Finite.iff_fg.2 fU
    let u : Fin (finrank k U) → K := U.subtype ∘ Module.finBasis k U
    have li : LinearIndependent k u := (Module.finBasis k U).linearIndependent.map' _ U.ker_subtype
    obtain ⟨c, p, c0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.mulVecLin (Matrix.of fun (β : Fin n → Fin b) i =>
      coeff (Finsupp.equivFunOnFinite.symm fun y => (β y : ℕ)) (τ (u i)))) (by simpa using l))
    refine ⟨linear_combination_tau τ u c, valuation_membership_from_span c (by rintro _ ⟨i, rfl⟩; exact Subtype.property _), fun z => c0 ?_, nat_le_order fun α lt => ?_⟩
    · have := congrArg (TensorProduct.comm k K K) ((binomial_matrix_filtration_bounds_and_binomial_weights.2 k K K T.fg property_transfer_to_module n t D τ U T fU _ u c).1 z)
      refine funext (Fintype.linearIndependent_iff.1 (Module.Flat.linearIndependent_one_tmul (S := K) li) c ?_)
      simpa [map_sum, TensorProduct.smul_tmul'] using this
    · have := existence_nonzero_denominator k K K K (Fin n) (Fin n) _ t D τ t D τ (.id k K) (.id k K) c u b T T (fun α lt => ?_) α lt
      · rw [pointwise_eq_of_set_family, map_sum]
        exact (Finset.sum_congr rfl fun i _ => (coeff_C_mul _ _ _).trans (mul_comm _ _)).trans this
      · have := congrFun (LinearMap.mem_ker.1 p) fun y => ⟨α y, (Finsupp.le_degree y α).trans_lt lt⟩
        have e : (Finsupp.equivFunOnFinite.symm fun y => α y) = α := Finsupp.equivFunOnFinite.symm_apply_apply α
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, e] at this
        exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans this
  · classical
    obtain ⟨B, hB⟩ := idx_2
    let P : ℕ → Prop := fun x => ∃ j > 0, ∃ s ∈ poly_degree_bound_structure τ ((U ^ j :) : Set K), s ≠ 0 ∧ ((x * j : ℕ) : ℕ∞) ≤ s.order
    have le : ∀ x, P x → x ≤ B := fun x ⟨j, ring_int_embedding, s, m, s0, o⟩ => Nat.le_of_mul_le_mul_right (Nat.cast_le.1 (o.trans (hB j ring_int_embedding s m s0))) ring_int_embedding
    have pb : P b := ⟨1, one_pos, s, by rwa [pow_one], s0, by rwa [mul_one]⟩
    have A_is_normal : ∀ x, P x → x ≤ Nat.findGreatest P B := fun x h => Nat.le_findGreatest (le x h) h
    have l1 := A_is_normal b pb
    obtain ⟨j, ring_int_embedding, s, m, s0, o⟩ := Nat.findGreatest_spec (le b pb) pb
    generalize Nat.findGreatest P B = x at A_is_normal l1 o
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero c0.ne'
    obtain ⟨p, q⟩ := valuation_ideal_power m o c
    rw [← pow_mul] at p
    refine ⟨j * (c + 1), by positivity, x * j, ?_, fun j' divisibility_bound s' m' h_divisibility => ?_, _, p, pow_ne_zero _ s0, q⟩
    · rw [← mul_assoc, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ l1)
    · by_contra h
      rw [← pow_mul] at m'
      have := A_is_normal (2 * x) ⟨_, by positivity, s', m', h_divisibility, le_trans (Nat.cast_le.2 (le_of_eq (by rw [Nat.succ_eq_add_one]; ring))) (not_le.1 h).le⟩
      omega
end derivation_approximation_framework.reduction_mod_ideal_transfer
