import Proofs.k_data_frame_bundle
set_option autoImplicit false

open derivation_approximation_framework
namespace ideal_saturation_main_theorems.K.unified_hypotheses_bundle
variable {k E K : Type} [Field k] [Field E] [Field K] {p m q : ℕ}

theorem dehomogenization (π : (Fin m → Fin p) → K) (t : Fin p → Fin q → K) (f : Fin m → Fin q → K) :
    rel_prod_x π (fun s a => ∑ l, t a l * f s l) = ∑ J : Fin m → Fin q, (∏ s, f s (J s)) * rel_prod_x π fun s a => t a (J s) := by
  simp only [rel_prod_x, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I _ => by ring

theorem index_type_constructor [Algebra k K] {O : ValuationSubring K} {Z : Set K} {τ : Fin p → K} {π : (Fin m → Fin p) → K} (h : integral_condition_over_base k O Z τ π)
    (D : Fin m → Derivation k K K) (c : Fin m → K) (hc : ∀ s, ∀ z ∈ Z, c s * D s z / z ∈ O) (j : Fin (p + 1)) :
    derivation_frame_existence.one_2 τ j * rel_prod_x π (fun s a => D s (τ a)) * ∏ s, c s ∈ O := by
  obtain ⟨q, z, t, hz, e, i⟩ := h
  simp only [e]
  rw [dehomogenization π t fun s l => D s (z l) / z l, Finset.mul_sum, Finset.sum_mul]
  refine sum_mem fun J _ => ?_
  have := mul_mem (i j J) (prod_mem (t := Finset.univ) fun s _ => hc s _ (hz (J s)).2)
  simp only [mul_div_assoc, Finset.prod_mul_distrib] at this
  convert this using 1
  ring

theorem ring_hom_commutes_with_symmetric_functions (f : E →+* K) (τ : Fin p → E) (π : (Fin m → Fin p) → E) (v : Fin m → Fin p → E) (j : Fin (p + 1)) :
    f (derivation_frame_existence.one_2 τ j * rel_prod_x π v) = derivation_frame_existence.one_2 (f ∘ τ) j * rel_prod_x (f ∘ π) fun s a => f (v s a) := by
  rw [map_mul]
  congr 1
  · exact Fin.cases (map_one f) (fun _ => rfl) j
  · simp only [rel_prod_x, map_sum, map_mul, map_prod, Function.comp_apply]

theorem valuation_le_height {O : ValuationSubring K} {τ : Fin p → K} {a : K} (h : ∀ j, derivation_frame_existence.one_2 τ j * a ∈ O) : O.valuation a ≤ (ht τ O)⁻¹ := by
  by_cases z : a = 0
  · rw [z, map_zero]; exact zero_le
  have a0 := O.valuation.pos_iff.2 z
  have l : ∀ j, O.valuation (derivation_frame_existence.one_2 τ j) ≤ (O.valuation a)⁻¹ := fun j => by
    rw [← one_div, le_div_iff₀ a0, ← map_mul, O.valuation_le_one_iff]; exact h j
  exact (le_inv_comm₀ (one_pos.trans_le (le_max_left _ _)) a0).1 (max_le (O.valuation.map_one.ge.trans (l 0)) (Finset.sup_le fun i _ => l i.succ))

theorem product_of_ite_equals_power_of_count (I : Fin m → Fin p) (i : Fin p) (ρ : K) :
    ∏ s, (if I s = i then ρ else 1) = ρ ^ (Finset.univ.filter fun s => I s = i).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem field_sum_sq_bound {O : ValuationSubring K} (d : IsDiscreteValuationRing O) {π x : K} (u : proper_analytic_action_data O π) (x0 : x ≠ 0) (l : O.valuation x < 1) :
    ∃ e, 0 < e ∧ O.valuation x = O.valuation π ^ e := by
  obtain ⟨ϖ, i⟩ := IsDiscreteValuationRing.exists_irreducible O
  have w : O.valuation (ϖ : K) < 1 := (O.valuation_le_one ϖ).lt_of_ne fun e => i.not_isUnit ((O.valuation_eq_one_iff ϖ).2 e)
  have s : ∀ x : K, x ≠ 0 → O.valuation x < 1 → ∃ e, 0 < e ∧ O.valuation x = O.valuation (ϖ : K) ^ e := fun x x0 l => by
    obtain ⟨n, c, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨x, (O.valuation_le_one_iff x).1 l.le⟩ : O)) (fun z => x0 (congrArg Subtype.val z)) i
    have e' : O.valuation x = O.valuation (ϖ : K) ^ n := by
      have := congrArg (fun t : O => O.valuation (t : K)) e
      simpa using this
    exact ⟨n, Nat.pos_of_ne_zero fun z => l.ne (by rw [e', z, pow_zero]), e'⟩
  obtain ⟨n, n0, e⟩ := s π u.1 u.2.1
  rw [le_antisymm (e.trans_le (pow_le_of_le_one zero_le w.le n0.ne')) (u.2.2 _ w)]
  exact s x x0 l

theorem lift_equiv_unique (f : E →+* K) (O : ValuationSubring K) : (O.comap f).valuation.IsEquiv (O.valuation.comap f) :=
  (Valuation.isEquiv_iff_val_le_one).2 fun {x} => by
    rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]; rfl

theorem abs_val (f : E →+* K) {O : ValuationSubring K} (d : IsDiscreteValuationRing O) : ∃ e, 0 < e ∧ ∀ π₀ π, proper_analytic_action_data (O.comap f) π₀ → proper_analytic_action_data O π →
    O.valuation (f π₀) = O.valuation π ^ e := by
  by_cases h : ∃ π₀ π, proper_analytic_action_data (O.comap f) π₀ ∧ proper_analytic_action_data O π
  · obtain ⟨a, b, p, q⟩ := h
    obtain ⟨e, e0, h⟩ := field_sum_sq_bound d q ((map_ne_zero f).2 p.1) ((lift_equiv_unique f O).lt_one_iff_lt_one.1 p.2.1)
    refine ⟨e, e0, fun a' b' p' q' => ?_⟩
    rw [le_antisymm (q.2.2 _ q'.2.1) (q'.2.2 _ q.2.1), ← h]
    exact (lift_equiv_unique f O).eq_iff.1 (le_antisymm (p.2.2 _ p'.2.1) (p'.2.2 _ p.2.1))
  · exact ⟨1, one_pos, fun a b p q => absurd ⟨a, b, p, q⟩ h⟩

theorem le_of_le_default (t w : ℕ) : t * w < (t + 1) * (w - w ⌈/⌉ (t + 1) + 1) := by
  have l : (t + 1) * (w ⌈/⌉ (t + 1)) ≤ w + t := Nat.mul_div_le (w + (t + 1) - 1) (t + 1)
  generalize w ⌈/⌉ (t + 1) = c at l
  rcases le_total c w with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    nlinarith
  · rw [Nat.sub_eq_zero_of_le h]
    nlinarith

theorem alg_indep_elim (f : E →+* K) {O : ValuationSubring K} {u x : E} {π : K} {e w : ℕ} (p : proper_analytic_action_data (O.comap f) u) (q : proper_analytic_action_data O π) (e0 : 0 < e)
    (r : O.valuation (f u) = O.valuation π ^ e) (h : f x * (f u / π) ^ w ∈ O) : x * u ^ (w - w ⌈/⌉ e) ∈ O.comap f := by
  obtain ⟨t, rfl⟩ : ∃ t, e = t + 1 := ⟨e - 1, by omega⟩
  have pi_ne_zero_3 := O.valuation.pos_iff.2 q.1
  by_contra c
  have x0 : f x ≠ 0 := (map_ne_zero f).2 fun z => c (by rw [z, zero_mul]; exact zero_mem _)
  rw [← ValuationSubring.valuation_le_one_iff, not_le] at c
  have c0 := one_pos.trans c
  have l := p.2.2 (x * u ^ (w - w ⌈/⌉ (t + 1)))⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ c)
  rw [map_inv₀, inv_le_iff_one_le_mul₀' c0, ← map_mul, mul_assoc, ← pow_succ, (lift_equiv_unique f O).one_le_iff_one_le, Valuation.comap_apply,
    map_mul, map_mul, map_pow, map_pow, r, ← pow_mul] at l
  rw [← O.valuation_le_one_iff, map_mul, map_pow, map_div₀, r, pow_succ, mul_div_cancel_right₀ _ pi_ne_zero_3.ne', ← pow_mul] at h
  exact (l.trans_lt (mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ pi_ne_zero_3 q.2.1 (le_of_le_default t w)) (O.valuation.pos_iff.2 x0))).not_ge h

end ideal_saturation_main_theorems.K.unified_hypotheses_bundle

namespace ideal_saturation_main_theorems.K
open Set IntermediateField unified_hypotheses_bundle

theorem main_theorem_implication_chain_derivation_valuation_framework_3 : k_data_bundle_structure → derivation_extension_lattice_reduction → valuation_extension_compatibility → valuation_subring_transcendence_property := by
  intro o fl zeta_norm_bounds k E K _ _ _ _ _ _ _ _ fg p r finrank_eigenspace_bound_and_ker_condition gamma_def m q τ π y ℬ _ top ty mv_polynomial_family_pullback_morphism fin hB fr
  classical
  obtain ⟨S, hS⟩ : ∃ S : ValuationSubring E → Set ℕ, ∀ h_valuation_subring_6 e, e ∈ S h_valuation_subring_6 ↔ 0 < e ∧ ∃ O ∈ ℬ, O.comap (algebraMap E K) = h_valuation_subring_6 ∧ all_splitting_conditions (E := E) O e :=
    ⟨fun h_valuation_subring_6 => {e | _}, fun _ _ => Iff.rfl⟩
  refine ⟨fun h_valuation_subring_6 => if ∀ i, y i ∈ h_valuation_subring_6 then 1 else sInf (S h_valuation_subring_6), ⟨top, fun O h => if_pos h, (fin.image (·.comap (algebraMap E K))).subset ?_⟩,
    fun h_valuation_subring_6 u i D adjugate_times_eval un G_composition I => valuation_le_height fun j => ?_, fun O m => ?_⟩
  · rintro h_valuation_subring_6 ⟨h, z⟩
    obtain ⟨e, he⟩ := Nat.nonempty_of_pos_sInf (Nat.pos_of_ne_zero ((if_neg h).symm.trans_ne z))
    obtain ⟨-, O, m, c, -⟩ := (hS _ _).1 he
    exact ⟨O, m, c⟩
  · have key : ∀ (O : ValuationSubring K) (w : Fin r → K), transcendence_basis_special_element k O (Sum.elim (algebraMap E K ∘ u) w) (.inl i) → ∃ ϖ, proper_analytic_action_data O ϖ ∧
        algebraMap E K (derivation_frame_existence.one_2 τ j * rel_prod_x π fun s a => D (I s) (τ a)) * algebraMap E K (u i) ^ wt I i ∈ O ∧
        (O ∈ ℬ → algebraMap E K (derivation_frame_existence.one_2 τ j * rel_prod_x π fun s a => D (I s) (τ a)) * (algebraMap E K (u i) / ϖ) ^ wt I i ∈ O) := fun O w d => by
      obtain ⟨D', h_tangent_struct, -⟩ := (o.main_result_6_2 k K fg _ _ d.1).1
      obtain ⟨⟨-, fiber_over_set⟩, -, ⟨ϖ, hϖ⟩, -⟩ := o.valuation_extension_property_instance k K fg _ O _ _ d
      have e : ∀ b x, algebraMap E K (D b x) = D' (.inl b) (algebraMap E K x) := fun b x => by
        have : ∀ a, D' (.inl b) (algebraMap E K (u a)) = if b = a then 1 else 0 := fun a => by simpa using h_tangent_struct.dual (.inl b) (.inl a)
        rw [((o.derivation_axioms_2 k K).2.2 E).2 p u D adjugate_times_eval.1 G_composition.dual]
        simp [this]
      have f := fun s z => fl k K fg _ O _ _ D' ϖ d h_tangent_struct hϖ (.inl (I s)) z
      simp only [Sum.inl.injEq, Sum.elim_inl, Function.comp_apply] at f
      rw [ring_hom_commutes_with_symmetric_functions]
      simp only [e, wt, ← product_of_ite_equals_power_of_count]
      refine ⟨ϖ, hϖ, index_type_constructor (fr O fiber_over_set) _ _ (fun s z _ => (f s z).1) j, fun m => index_type_constructor (fr O fiber_over_set) _ _ (fun s z hz => ?_) j⟩
      rw [← O.valuation_le_one_iff, map_div₀, hz m, div_one, O.valuation_le_one_iff]
      exact (f s z).2 ((O.valuation_le_one_iff z).1 (hz m).le)
    rw [← mul_assoc]
    beta_reduce
    split_ifs with h
    · have t : ∀ a, τ a ∈ h_valuation_subring_6 := fun a => (ty ⟨a, rfl⟩).elim fun l e => e ▸ h l
      refine mul_mem (mul_mem (Fin.cases h_valuation_subring_6.one_mem t j) (sum_mem fun J _ => mul_mem ((mv_polynomial_family_pullback_morphism ⟨J, rfl⟩).elim fun l e => e ▸ h l)
        (prod_mem fun s _ => ?_))) (pow_mem ((h_valuation_subring_6.valuation_le_one_iff _).1 un.2.1.le) _)
      have := (fl k E G_composition.fg _ h_valuation_subring_6 u i D _ adjugate_times_eval G_composition un (I s) (τ (J s))).2 (t _)
      rwa [div_self un.1, ite_self, one_mul] at this
    · rcases (S h_valuation_subring_6).eq_empty_or_nonempty with z | z
      · obtain ⟨O, w, rfl, d⟩ := (zeta_norm_bounds k E K fg p r finrank_eigenspace_bound_and_ker_condition gamma_def h_valuation_subring_6 u i adjugate_times_eval).1
        obtain ⟨ϖ, -, l, -⟩ := key O w d
        rw [z, Nat.sInf_empty, ceilDiv_zero, Nat.sub_zero, ValuationSubring.mem_comap, map_mul, map_pow]
        exact l
      · obtain ⟨e0, O, m, c, addition_is_invariant⟩ := (hS _ _).1 (Nat.sInf_mem z)
        obtain ⟨⟨n', u', i', d'⟩, -⟩ := hB O m
        obtain ⟨w, d⟩ := (zeta_norm_bounds k E K fg p r finrank_eigenspace_bound_and_ker_condition gamma_def h_valuation_subring_6 u i adjugate_times_eval).2 O n' u' i' d' c
        obtain ⟨ϖ, hϖ, -, l⟩ := key O w d
        subst c
        exact alg_indep_elim _ un hϖ e0 (addition_is_invariant _ _ un hϖ) (l m)
  · obtain ⟨⟨n', u', i', d'⟩, h⟩ := hB O m
    obtain ⟨e, e0, addition_is_invariant⟩ := abs_val (algebraMap E K) (o.valuation_extension_property_instance k K fg _ O u' i' d').1.1
    have membership_predicate_from_set_family := (hS _ e).2 ⟨e0, O, m, rfl, addition_is_invariant⟩
    have c : (if ∀ i, y i ∈ O.comap (algebraMap E K) then 1 else sInf (S (O.comap (algebraMap E K)))) = _ := if_neg h
    exact ⟨e, addition_is_invariant, ((hS _ _).1 (Nat.sInf_mem ⟨e, membership_predicate_from_set_family⟩)).1.trans_eq c.symm, c.trans_le (Nat.sInf_le membership_predicate_from_set_family)⟩

end ideal_saturation_main_theorems.K
