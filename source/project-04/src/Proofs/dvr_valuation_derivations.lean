import Proofs.valuation_ring_transcendence
import Proofs.valuation_power_bounds
import Proofs.derivation_valuation_dichotomy_3
set_option autoImplicit false

namespace transcendence_main_conjectures.valuation_span_transcendence.C
open derivation_approximation_framework Set IntermediateField Filter
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {O : ValuationSubring K} {π a : K}

theorem dvr_valuation_power_of_uniformizer (d : IsDiscreteValuationRing O) (m : a ∈ O) (a0 : a ≠ 0) : ∃ n : ℕ, ∀ π, uniform_random_variable O π → O.valuation a = O.valuation π ^ n := by
  obtain ⟨ϖ, i⟩ := IsDiscreteValuationRing.exists_irreducible O
  have e : ∀ c ∈ O, c ≠ 0 → ∃ n : ℕ, O.valuation c = O.valuation ϖ ^ n := fun c m c0 => by
    obtain ⟨n, u, q⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := ⟨c, m⟩) (fun z => c0 (congrArg Subtype.val z)) i
    exact ⟨n, by rw [show c = (u : O) * (ϖ : K) ^ n from congrArg Subtype.val q, map_mul, map_pow, O.valuation_unit, one_mul]⟩
  refine (e a m a0).imp fun n q π u => q.trans (congrArg (· ^ n) (le_antisymm (u.2.2 _ ((O.valuation_lt_one_iff ϖ).1 i.not_isUnit)) ?_))
  obtain ⟨r, w⟩ := e π ((O.valuation_le_one_iff π).1 u.2.1.le) u.1
  exact w.trans_le (pow_le_of_le_one zero_le (O.valuation_le_one ϖ) fun z => u.2.1.ne (by rw [w, z, pow_zero]))
theorem dvr_valuation_sSup_characterization (d : IsDiscreteValuationRing O) (u : uniform_random_variable O π) (m : a ∈ O) (a0 : a ≠ 0) (n : ℕ) :
    (O.valuation a ≤ O.valuation π ^ n → n ≤ sSup {e | ∀ π, uniform_random_variable O π → O.valuation a ≤ O.valuation π ^ e}) ∧
      (O.valuation π ^ n ≤ O.valuation a → sSup {e | ∀ π, uniform_random_variable O π → O.valuation a ≤ O.valuation π ^ e} ≤ n) := by
  obtain ⟨r, q⟩ := dvr_valuation_power_of_uniformizer d m a0
  rw [product_span_main_results.P.valuation_discrete_sup_equals_exponent u (q π u), q π u]
  exact ⟨(pow_le_pow_iff_right_of_lt_one₀ (O.valuation.pos_iff.2 u.1) u.2.1).1, (pow_le_pow_iff_right_of_lt_one₀ (O.valuation.pos_iff.2 u.1) u.2.1).1⟩
theorem nat_div_ceil_inequality {m μ w : ℕ} (h : 0 < μ) (l : μ ≤ w) (N : ℕ) : N * m ≤ m ⌈/⌉ μ * (N * w) := by
  rw [mul_left_comm, mul_comm _ w]
  exact Nat.mul_le_mul_left N ((le_smul_ceilDiv h).trans (Nat.mul_le_mul_right _ l))
theorem valuation_bound_from_integral_element {g c : K} {m r : ℕ} (l : r ≤ m) (p : π ≠ 0) (h : (g * π ^ (m - r) * c) ^ 1 / π ^ m ∈ O) : O.valuation (g * c) ≤ O.valuation π ^ r := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [← map_pow, ← valuation_integral_closure_2.W.monomial_weight (pow_ne_zero _ p)]
  convert h using 1
  rw [Nat.add_sub_cancel_left]
  field_simp
  ring
variable [CharZero k]
theorem finite_valuation_subrings_with_small_valuation (lifted_char_poly_eval : implies_full_data) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (exists_polynomial_extending_derivations : valuation_ring_special_element_existence) (fg : field_extension_finitely_generated k K) {W : Set K} (f : W.Finite) (a0 : a ≠ 0) :
    {O : ValuationSubring K | O.valuation a < 1 ∧ ∃ (u : σ → K) (i : σ), transcendence_basis_special_element k O u i ∧ ∀ j ≠ i, u j ∈ W}.Finite := by
  refine ((Finite.pi' fun _ : σ => f.insert a).biUnion fun y _ => finite_iUnion fun i : σ => (?_ : {O | transcendence_basis_special_element k O y i}.Finite)).subset ?_
  · refine (eq_empty_or_nonempty {O | transcendence_basis_special_element k O y i}).elim (fun e => finite_empty.subset e.le) fun ⟨O, d⟩ => ?_
    obtain ⟨D, teichmuller_rep_eval, -⟩ := (lifted_char_poly_eval k K fg σ y d.1).1
    have := teichmuller_rep_eval.fin
    exact finite_of_encard_le_coe (valuation_power_bounds_4.W.encard_cover_bound fun O d => (exists_polynomial_extending_derivations k K fg σ O y i d).1.imp fun _ h => h.2)
  · rintro O ⟨l, u, i, d, m⟩
    obtain ⟨height_data_distance, valuation_subring_from_family, -⟩ := valuation_extension_property_instance k K fg σ O u i d
    exact mem_biUnion (x := Function.update u i a) ((Function.forall_update_iff u fun _ c => c ∈ insert a W).2 ⟨.inl rfl, fun j n => .inr (m j n)⟩)
      (mem_iUnion.2 ⟨i, valuation_integral_closure_2.W.injective_update height_data_distance.2 d.1 valuation_subring_from_family d.2.2 a0 l⟩)
theorem word_map_in_power (lifted_char_poly_eval : implies_full_data) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (exists_polynomial_extending_derivations : valuation_ring_special_element_existence) (fg : field_extension_finitely_generated k K) {W : Set K} (f : W.Finite) : ∃ N ≠ 0, ∀ a ∈ W, a ≠ 0 → ∀ (O : ValuationSubring K) (u : σ → K) i π,
    transcendence_basis_special_element k O u i → (∀ j ≠ i, u j ∈ W) → uniform_random_variable O π → O.valuation π ^ N ≤ O.valuation a := by
  obtain ⟨N, n, h⟩ := ((eventually_ne_atTop 0).and ((eventually_all_finite (f.subset (sep_subset W (· ≠ 0)))).2 fun a m =>
    (eventually_all_finite (finite_valuation_subrings_with_small_valuation (σ := σ) lifted_char_poly_eval valuation_extension_property_instance exists_polynomial_extending_derivations fg f m.2)).2 fun O ⟨l, u, i, d, _⟩ => (dvr_valuation_power_of_uniformizer (valuation_extension_property_instance k K fg σ O u i d).1.1 ((O.valuation_le_one_iff a).1 l.le) m.2).elim
      fun r q => (eventually_ge_atTop r).mono fun N le π (u : uniform_random_variable O π) => (pow_le_pow_of_le_one zero_le u.2.1.le le).trans_eq (q π u).symm)).exists
  exact ⟨N, n, fun a m a0 O u i π d w un => (lt_or_ge (O.valuation a) 1).elim (fun l => h a ⟨m, a0⟩ O ⟨l, u, i, d, w⟩ π un) (pow_le_one₀ zero_le un.2.1.le).trans⟩
theorem exists_factor_nonzero_map {z : σ → K} {D : σ → Derivation k K K} (teichmuller_rep_eval : tangent_space_structure z D) : ∃ θ, adjoin k (insert θ (range z)) = ⊤ := by
  have := teichmuller_rep_eval.fin
  have := teichmuller_rep_eval.adjoin_separable
  refine (Field.exists_primitive_element (adjoin k (range z)) K).imp fun θ e => ?_
  rw [← union_singleton, ← adjoin_adjoin_left, e, restrictScalars_top]
omit [CharZero k] in
theorem derivations_reindex_by_equiv {τ : Type} [Fintype τ] [DecidableEq τ] {z : σ → K} {D : σ → Derivation k K K} (teichmuller_rep_eval : tangent_space_structure z D) (e : τ ≃ σ) : tangent_space_structure (z ∘ e) (D ∘ e) :=
  ⟨teichmuller_rep_eval.fg, teichmuller_rep_eval.tb.comp_equiv e, fun a b => (teichmuller_rep_eval.dual _ _).trans (if_congr e.apply_eq_iff_eq rfl rfl)⟩

end transcendence_main_conjectures.valuation_span_transcendence.C
