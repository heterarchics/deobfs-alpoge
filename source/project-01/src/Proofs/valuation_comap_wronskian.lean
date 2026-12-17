import Proofs.valuation_height_framework
import Proofs.adjoin_homomorphism_lift
import Proofs.transcendence_basis_transfer_3

set_option autoImplicit false
noncomputable section
namespace valuation_height_framework.valuation_comap_wronskian_bounds
open IntermediateField reduction_valuation_roth derivation_approximation_framework GT Set transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J
open Fintype (card)

section
variable {Ω R L ι : Type} [Field Ω] [Field R] [Field L]
theorem top_le_preimage_iff_mem (O : ValuationSubring L) {a b : L} (h : b ≠ 0) : O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.2 h)]

theorem swap_sum_components (f : R →+* L) (O : ValuationSubring L) (a b : R) :
    (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  by_cases h : b = 0
  · simp [h]
  · rw [top_le_preimage_iff_mem _ h, top_le_preimage_iff_mem _ ((map_ne_zero f).2 h), ValuationSubring.mem_comap, map_div₀]

theorem valuation_comap_unit_preserved (f : R →+* L) (O : ValuationSubring L) {a : R} (h : (O.comap f).valuation a = 1) : O.valuation (f a) = 1 := by
  have e := h.trans (map_one (O.comap f).valuation).symm
  have p := (swap_sum_components f O a 1).1 e.le
  have q := (swap_sum_components f O 1 a).1 e.ge
  rw [map_one, map_one] at p q
  exact le_antisymm p q

theorem valuation_comap_iff_composed (f : R →+* L) (O : ValuationSubring L) (J : Set ι) (x : ι → R) : exists_nonvanishing_homogeneous J (O.comap f).valuation x ↔ exists_nonvanishing_homogeneous J O.valuation (f ∘ x) := by
  simp only [exists_nonvanishing_homogeneous, swap_sum_components, Function.comp]

theorem sqrt_eight_lambda_eta [Algebra Ω R] [Algebra Ω L] (f : R →ₐ[Ω] L) (O : ValuationSubring L) {g a : R} {m : ℕ} {T : Finset Ω} {H : O.ValueGroup} (H1 : 1 ≤ H)
    (hc : ∀ c ∈ T, O.valuation (algebraMap Ω L c) ≤ H) (h : (O.comap (f : R →+* L)).valuation g ≤
      derivation_approximation_framework.ht (fun c : T => algebraMap Ω R c) (O.comap (f : R →+* L)) * (O.comap (f : R →+* L)).valuation a ^ m) :
    O.valuation (f g) ≤ H * O.valuation (f a) ^ m := by
  obtain ⟨β, hβ, -, e⟩ := height_attained (fun c : T => algebraMap Ω R c) (O.comap (f : R →+* L))
  rw [← e, ← map_pow, ← map_mul, swap_sum_components, map_mul, map_mul, map_pow, map_pow] at h
  refine h.trans (mul_le_mul' ?_ le_rfl)
  rcases hβ with rfl | ⟨c, rfl⟩
  · rw [map_one, map_one]
    exact H1
  · exact (congrArg O.valuation (f.commutes c)).trans_le (hc c c.2)

theorem det_valuation [Algebra Ω R] {n : ℕ} (D : Fin n → Derivation Ω R R) (u : Fin n → R) : normalized_jacobian_ratio D u = wronskian_2x2 D u / ∏ j, u j := by
  rw [div_eq_inv_mul, ← Finset.prod_inv_distrib, wronskian_2x2, ← Matrix.det_mul_row, normalized_jacobian_ratio]
  exact congrArg Matrix.det (by ext a b; simp [div_eq_inv_mul])
end

section
variable {k L σ : Type} [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] {z : σ → L} {D : σ → Derivation k L L}
  {O : ValuationSubring L} {π : L}

theorem valuation_log_sup [CharZero k] (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (div_valuation_eq_one : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (G_composition : tangent_space_structure z D) (o : derivation_on_ideal_derivation_extension_algebraic k O) (p : proper_analytic_action_data O π) (w : σ → L) :
    tale_point_data D O 1 (wronskian_2x2 D w / (∏ j, w j) * π) 1 := by
  rcases div_valuation_eq_one k L G_composition.fg σ z D G_composition O o with h | ⟨u, i, d, un⟩
  · exact h _
  obtain ⟨⟨E, jacobian_det_quotient_formula_quotient_eval_jacobian_determinant, -⟩, ch⟩ := main_result_6_2 k L G_composition.fg σ u d.1
  obtain ⟨-, m, -, -, b, -⟩ := valuation_extension_property_instance k L G_composition.fg σ O u i d
  refine ⟨u, m, ?_⟩
  rw [(ch z D G_composition).2 E jacobian_det_quotient_formula_quotient_eval_jacobian_determinant w, one_mul, pow_one]
  have c := (b E jacobian_det_quotient_formula_quotient_eval_jacobian_determinant w).1
  by_cases kronecker_delta_index : ∏ j, w j = 0
  · simp [kronecker_delta_index]
  rw [← map_prod, map_mul] at c
  rw [map_mul, map_div₀, map_mul, div_mul_eq_mul_div, div_le_iff₀ (O.valuation.pos_iff.2 kronecker_delta_index), mul_assoc]
  exact mul_le_mul' le_rfl ((mul_le_mul' le_rfl (un.2.2 π p.2.1)).trans c)

theorem computable_binary_composition_computable_function_closure_5 (p : proper_analytic_action_data O π) {β G : L} {H : O.ValueGroup} (hβ : O.valuation β = H) (H1 : 1 ≤ H) {m c : ℕ} {P : Prop} {_ : Decidable P}
    (a : tale_point_data D O m (G * π ^ m) (H ^ c)) (b : H = 1 → P → tale_point_data D O m G 1) :
    tale_point_data D O m (G * π ^ (m - m ⌈/⌉ (if P then 1 else 0 : ℕ))) (H ^ (c + m)) := by
  by_cases h : P
  · rw [if_pos h, ceilDiv_one, Nat.sub_self, pow_zero, mul_one]
    rcases H1.eq_or_lt with e | l
    · exact (b e.symm h).mono (one_le_pow_of_one_le' H1 _)
    have i : H⁻¹ ≤ O.valuation π := by
      rw [← hβ, ← map_inv₀]
      refine p.2.2 _ ?_
      rw [map_inv₀, hβ]
      exact inv_lt_one_of_one_lt₀ l
    have r := a.smul (g' := (π ^ m)⁻¹) (γ' := H ^ (c + m)) (by
      rw [map_inv₀, map_pow, ← inv_pow, pow_add, mul_comm]
      exact mul_le_mul' le_rfl (pow_le_pow_left' (inv_le_of_inv_le₀ (zero_lt_one.trans l) i) m))
    rwa [mul_comm G, inv_mul_cancel_left₀ (pow_ne_zero _ p.1)] at r
  · rw [if_neg h, ceilDiv_zero, Nat.sub_zero]
    exact a.mono (pow_le_pow_right' H1 (Nat.le_add_right _ _))
end

theorem index_type_constructor (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (div_valuation_eq_one : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) {k L τ κ I : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] {z : τ ⊕ I × κ → L} {D : τ ⊕ I × κ → Derivation k L L} {O : ValuationSubring L} {π : L}
    (G_composition : tangent_space_structure z D) (o : derivation_on_ideal_derivation_extension_algebraic k O) (p : proper_analytic_action_data O π) {m : ℕ} {H : O.ValueGroup} (s : τ → L) (u : I → κ → L) (j g : I → L)
    (e : wronskian_2x2 D (Sum.elim s fun p => u p.1 p.2) = ∏ i, j i) (hs : ∀ a, s a ≠ 0 ∧ O.valuation (s a) ≤ H)
    (hg : ∀ i, O.valuation (g i) ≤ H * O.valuation (j i / ∏ b, u i b) ^ m) :
    tale_point_data D O m ((∏ i, g i) * π ^ m) (H ^ (card I + card τ * m)) ∧ (H = 1 → (∀ i b, O.valuation (u i b) = 1) → tale_point_data D O m (∏ i, g i) 1) := by
  have G : O.valuation (∏ i, g i) ≤ H ^ card I * O.valuation (∏ i, j i / ∏ b, u i b) ^ m := by
    rw [map_prod, map_prod, ← Finset.prod_pow, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun i _ => hg i
  refine ⟨?_, fun h1 hu => ⟨Sum.elim s fun p => u p.1 p.2, ?_, ?_⟩⟩
  · obtain ⟨u', m', a⟩ := valuation_log_sup main_result_6_2 div_valuation_eq_one valuation_extension_property_instance G_composition o p (Sum.elim s fun p => u p.1 p.2)
    have S : O.valuation (∏ a, s a) ≤ H ^ card τ := by
      rw [map_prod, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod' fun a _ => (hs a).2
    have s0 : ∏ a, s a ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => (hs a).1
    rw [one_mul, pow_one, e, Fintype.prod_sum_type, Fintype.prod_prod_type] at a
    simp only [Sum.elim_inl, Sum.elim_inr] at a
    rw [Finset.prod_div_distrib] at G
    generalize (∏ i, ∏ b, u i b) = B, (∏ i, j i) = A, (∏ a, s a) = C at a G S s0
    have E : A / B * π = C * (A / (C * B) * π) := by rw [← mul_assoc, mul_div_assoc', mul_div_mul_left _ _ s0]
    refine ⟨u', m', ?_⟩
    calc O.valuation ((∏ i, g i) * π ^ m) ≤ H ^ card I * O.valuation (A / B) ^ m * O.valuation π ^ m := by
          rw [map_mul, map_pow]
          exact mul_le_mul' G le_rfl
      _ = H ^ card I * (O.valuation C * O.valuation (A / (C * B) * π)) ^ m := by rw [mul_assoc, ← mul_pow, ← map_mul, E, map_mul]
      _ ≤ H ^ card I * (H ^ card τ * O.valuation (wronskian_2x2 D u')) ^ m := mul_le_mul' le_rfl (pow_le_pow_left' (mul_le_mul' S a) m)
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add, mul_assoc]
  · rintro (a | a)
    exacts [(O.valuation_le_one_iff _).1 ((hs a).2.trans_eq h1), (O.valuation_le_one_iff _).1 (hu _ _).le]
  · rw [e]
    refine G.trans_eq ?_
    simp only [h1, one_pow, map_prod, map_div₀, hu, Finset.prod_const_one, div_one]
end valuation_height_framework.valuation_comap_wronskian_bounds
