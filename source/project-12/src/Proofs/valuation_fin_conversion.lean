import Proofs.valuation_geometric_conditions_2
import Proofs.valuation_scaling_bilinear
import Proofs.valuation_sign_approximation

noncomputable section
namespace bounded_height_framework.valuation_geometric_conditions
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {v w : Valuation F Γ}
theorem is_finite_valuation_geometric_conditions : (def_set_F_generators D u).Finite := (finite_derivation_set u).union
  (((Set.finite_range fun q : Fin 4 × Fin 4 => derivative_ratio_valuation_dichotomy_main D (u q.1 / u q.2)).union
    (Set.toFinite {second_order_wronskian D u ^ 4, (∏ i, u i) ^ 3})).subset (by
      rintro g (⟨i, j, rfl⟩ | h)
      exacts [Or.inl ⟨(i, j), rfl⟩, Or.inr h]))
theorem equiv_preserves (e : v.IsEquiv w) {i : Fin 4} (h : v (u i) = norm_sup v u) : w (u i) = norm_sup w u :=
  valuation_min_char_fin4.2 fun j => (e _ _).1 (valuation_min_char_fin4.1 h j)
theorem eq_under_equiv (hu : ∀ i, u i ≠ 0) (boolean_component_weight : theory_with_continuous_lub K v) (hw : theory_with_continuous_lub K w) (e : v.IsEquiv w) {s t : F} (hs : valuation_int_part (v s) = 1)
    (ht : valuation_int_part (w t) = 1) (i : Fin 4) : to_fin_conversion v u i = to_fin_conversion w u i := by
  have s0 : s ≠ 0 := fun z => by simp [z, zero_valuation_int_part_algebraic_laws] at hs
  have key : ∀ g, g ≠ 0 → v g ≤ 1 → valuation_int_part (w g) = valuation_int_part (v g) * valuation_int_part (w s) := fun g permuted_u_nonzero h => by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((valuation_le_one_iff_log_nonneg_valuation_geometric_conditions boolean_component_weight).1 h)
    have a : valuation_int_part (v g) = valuation_int_part (v (s ^ n)) := by rw [map_pow, residue_pow (valuation_pos_nonzero v s0).ne', hs, hn, mul_one]
    rw [le_antisymm ((e _ _).1 ((bounded_by_norm_times boolean_component_weight permuted_u_nonzero (pow_ne_zero n s0)).2 a.ge))
      ((e _ _).1 ((bounded_by_norm_times boolean_component_weight (pow_ne_zero n s0) permuted_u_nonzero).2 a.le)), map_pow, residue_pow (valuation_pos_nonzero w s0).ne', hn]
  have a := key t (fun z => by simp [z, zero_valuation_int_part_algebraic_laws] at ht) (e.le_one_iff_le_one.2 ((valuation_le_one_iff_log_nonneg_valuation_geometric_conditions hw).2 (by omega)))
  have b : valuation_int_part (w s) = 1 := Int.eq_one_of_mul_eq_one_left
    ((valuation_le_one_iff_log_nonneg_valuation_geometric_conditions hw).1 (e.le_one_iff_le_one.1 ((valuation_le_one_iff_log_nonneg_valuation_geometric_conditions boolean_component_weight).2 (by omega)))) (a.symm.trans ht)
  obtain ⟨k, hk⟩ := valuation_min_exists_fin4 v u
  rw [to_fin_conversion, to_fin_conversion, ← equiv_preserves e hk, ← hk, ← valuation_div_ordered_group_valuation (hu i) (hu k), ← valuation_div_ordered_group_valuation (hu i) (hu k), key _ (div_ne_zero (hu i) (hu k))
    (by rw [map_div₀, div_le_one₀ (valuation_pos_nonzero v (hu k))]; exact valuation_min_char_fin4.1 hk i), b, mul_one]
theorem permutation (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : to_fin_conversion v (u ∘ σ) i = to_fin_conversion v u (σ i) := by
  rw [to_fin_conversion, perm_invariance_of]; rfl
end

theorem implication_chain_4_from_conditions (gamma_in_level3_implies : condition_valuation_geometric_conditions_2) (cross_block_apply : condition_valuation_geometric_conditions_3) : implication_chain_degree_transfer := by
  intro hG hQ hR hE hY K F _ _ _ _ _ D u s hD hC hA f
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  obtain ⟨v, boolean_component_weight, j, hj⟩ : ∃ v : Valuation F Γ, theory_with_continuous_lub K v ∧ ∃ j, v (u 0) < v (u j) := by
    by_contra c
    choose k hk using fun j => hD.const (u j / u 0) fun v boolean_component_weight => by
      rw [map_div₀, div_le_one₀ (valuation_pos_nonzero v (s.ne 0))]; exact le_of_not_gt fun z => c ⟨v, boolean_component_weight, j, z⟩
    obtain ⟨i, j, h⟩ := s.coprime_quadruple_derivative_nonzero
    exact h (by rw [← div_div_div_cancel_right₀ (s.ne 0), hk, hk, ← map_div₀, Derivation.map_algebraMap])
  have hk : ∀ i l, ∃ c : K, v (u i) = v (u l) → v (derivative_ratio_valuation_dichotomy_main D (u i / u l) - algebraMap K F c) < 1 := fun i l => by
    by_cases a : v (u i) = v (u l)
    · have b : v (u i / u l) = 1 := by rw [map_div₀, a, div_self (valuation_pos_nonzero v (s.ne l)).ne']
      exact (valuation_derivation_core.valuation_sign_and_approximation.modular_count_bound hC boolean_component_weight (div_ne_zero (s.ne 0) (s.ne j))
        (by rwa [map_div₀, div_lt_one₀ (valuation_pos_nonzero v (s.ne j))]) (y := derivative_ratio_valuation_dichotomy_main D (u i / u l))
        (by rw [derivative_ratio_valuation_dichotomy_main, map_div₀, b, div_one]; exact hD.reg v boolean_component_weight _ b.le)).imp fun _ z _ => z
    · exact ⟨0, fun z => (a z).elim⟩
  choose k hk using hk
  have partial_sum_mul_element : ∀ σ : Equiv.Perm (Fin 4), valuation_divisibility_property_valuation_dichotomy_main K (u ∘ σ) fun _ e => e = 0 ∨ 7 ≤ e := fun σ w a b i => by
    rw [permutation]; exact f w a b _
  choose T₀ param_power hT using fun σ : Equiv.Perm (Fin 4) => cross_block_apply hE K F D _ (s.bounded_equiv σ) hC (partial_sum_mul_element σ) (k (σ 2) (σ 3))
  obtain ⟨B, T, spec_inclusion_to_invertible_subalgebra, spec_property, g23_has_valuation_one, product_le_exponential, t1, t2⟩ : ∃ (B : Set F) (T : (F → F) → (F → F) → Set F), B.Finite ∧
      (∀ δ q, (T δ q).Finite) ∧ (∀ σ : Equiv.Perm (Fin 4), def_set_F_generators D (u ∘ σ) ⊆ B) ∧ (∀ m, cross_diff_1_2 ((k 1 3)⁻¹ • D) (permute_fin4 m u) ∈ B) ∧
      (∀ δ q, exceptional_set_union D u (k 1 3) (k 2 3) δ ⊆ T δ q) ∧ ∀ (σ : Equiv.Perm (Fin 4)) δ q, permuted_extended_span_set D δ q (u ∘ σ) ⊆ T δ q ∧
        def_set_F_extended D δ (u ∘ σ) ⊆ T δ q ∧ T₀ σ ⊆ T δ q :=
    ⟨(⋃ σ : Equiv.Perm (Fin 4), def_set_F_generators D (u ∘ σ)) ∪ Set.range fun m => cross_diff_1_2 ((k 1 3)⁻¹ • D) (permute_fin4 m u),
      fun δ q => exceptional_set_union D u (k 1 3) (k 2 3) δ ∪ ⋃ σ : Equiv.Perm (Fin 4), permuted_extended_span_set D δ q (u ∘ σ) ∪ (def_set_F_extended D δ (u ∘ σ) ∪ T₀ σ),
      (Set.finite_iUnion fun _ => is_finite_valuation_geometric_conditions).union (Set.finite_range _), fun δ _ => (exceptional_set_is_finite _ _ δ).union
        (Set.finite_iUnion fun σ => (finite_set_construction_valuation_residue_and_edge_descent _ _).union ((finite_set_construction_valuation_residue_and_edge_descent _ _).union (param_power σ))),
      fun σ _ h => Or.inl (Set.mem_iUnion.2 ⟨σ, h⟩), fun m => Or.inr ⟨m, rfl⟩, fun _ _ _ h => Or.inl h,
      fun σ _ _ => ⟨fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inl h⟩),
        fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inr (Or.inl h)⟩),
        fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inr (Or.inr h)⟩)⟩⟩
  obtain ⟨C, ⟨l, hl⟩, bounded_vanishing_extends⟩ := hA B T spec_inclusion_to_invertible_subalgebra spec_property
  have index_three : ∀ σ : Equiv.Perm (Fin 4), valuation_dichotomy_main.le_base (u ∘ σ) ⊆ B := fun σ _ h => g23_has_valuation_one σ (Or.inl h)
  have ub : ∀ i, u i ∈ B := fun i => index_three 1 (Or.inl ⟨i, rfl⟩)
  obtain ⟨x0, d0, v', e', hv'⟩ := bounded_vanishing_extends v boolean_component_weight (by_contra fun c => hj.not_ge ((bounded_by_norm_times boolean_component_weight (s.ne j) (s.ne 0)).2 (by
    rw [not_not.1 fun z => c ⟨_, ub 0, z⟩, not_not.1 fun z => c ⟨_, ub j, z⟩])))
  have e : v.IsEquiv v' := Valuation.isEquiv_iff_val_le_one.2 (e' _)
  have v0 : v' (u 0) < norm_sup v' u := (max_valuation_upper_bound _ _ _).lt_of_ne fun z => hj.not_ge (valuation_min_char_fin4.1 (equiv_preserves e.symm z) j)
  have hk' : ∀ i l, v' (u i) = v' (u l) → v' (derivative_ratio_valuation_dichotomy_main D (u i / u l) - algebraMap K F (k i l)) < 1 := fun i l a =>
    e.lt_one_iff_lt_one.1 (hk i l (le_antisymm ((e _ _).2 a.le) ((e _ _).2 a.ge)))
  have key : ∀ x d w, valuation_admissibility_condition (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d w → ∀ i, to_fin_conversion w u i = 0 ∨ to_fin_conversion w u i = 8 := by
    by_cases z : exists_small_pair D (C.S C.root).base_valuation u
    · obtain ⟨i, hi⟩ := z
      obtain ⟨σ, h_prime_order, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧
          valuation_dichotomy_main.cross_pair_norm D (C.S C.root).base_valuation (u ∘ σ) < valuation_dichotomy_main.pair_sup D (C.S C.root).base_valuation (u ∘ σ) :=
        ⟨Equiv.swap 1 i.succ, Equiv.swap_apply_of_ne_of_ne (by decide) i.succ_ne_zero.symm, hi.trans_eq (derivation_symmetric_fn_perm_invariant _ _ _).symm⟩
      obtain ⟨L, Θ, h⟩ := hR K F D _ (s.bounded_equiv σ) (partial_sum_mul_element σ) B (index_three σ) (C.mono fun δ q => (t2 σ δ q).1) C.root hσ
      replace h : ∀ y, def_property_L_Theta (u ∘ σ) (C.S y) L Θ ∧ seventh_power_bound (u ∘ σ) (C.S y) L Θ := h
      have := (hT σ B T C L Θ (g23_has_valuation_one σ) (fun δ q => (t2 σ δ q).2) h
        ⟨x0, d0, v', hv', by rwa [perm_invariance_of, Function.comp_apply, h_prime_order], hk' _ _⟩).resolve_right fun c =>
          hY K F D _ (s.bounded_equiv σ) (partial_sum_mul_element σ) B (g23_has_valuation_one σ) (C.mono fun δ q => (t2 σ δ q).2.1) L Θ fun x => ⟨(h x).1, c x⟩
      intro x d w hw i
      simpa only [permutation, Equiv.apply_symm_apply] using this x d w hw (σ.symm i)
    · have C1 : ∀ δ q, permuted_extended_span_set D δ q u ⊆ T δ q := fun δ q => (t2 1 δ q).1
      have bu : valuation_dichotomy_main.le_base u ⊆ B := index_three 1
      obtain ⟨implies_E, L, h_zero_smul, h_one_mem_l, hL⟩ := gamma_in_level3_implies hG hQ K F D u s f B bu (C.mono C1) ⟨C.root, z⟩
      obtain ⟨x, mv⟩ := (C.mono C1).coprime_quadruple_derivative_nonzero s bu
      obtain ⟨E, θ, η, t, h⟩ := logHeight_ratio_bound_quadruple s f (fun m => ⟨ub m, product_le_exponential m⟩) t1 hl ⟨⟨x, (C.star_nonempty_dirs s bu x).some⟩, mv⟩
        (fun e m a i => implies_E e.1 e.2 m i a) h_zero_smul h_one_mem_l hL (e0 := ⟨x0, d0⟩) hv' v0 (hk' 1 3) (hk' 2 3)
      exact fun x d w hw => h.valuation_component_zero_or_eight (e := ⟨x, d⟩) hw
  rintro w hw ⟨t, ht⟩ i
  by_cases c : ∃ g ∈ B, valuation_int_part (w g) ≠ 0
  · obtain ⟨x, d, w', a, b⟩ := bounded_vanishing_extends w hw c
    obtain ⟨t', ht'⟩ := b.2.1
    rw [eq_under_equiv s.ne hw b.1 (Valuation.isEquiv_iff_val_le_one.2 (a _)) ht ht']
    exact key x d w' b i
  · obtain ⟨n, hn⟩ := valuation_min_exists_fin4 w u
    left
    rw [to_fin_conversion, ← hn, not_not.1 fun z => c ⟨_, ub i, z⟩, not_not.1 fun z => c ⟨_, ub n, z⟩, sub_self]

end bounded_height_framework.valuation_geometric_conditions
