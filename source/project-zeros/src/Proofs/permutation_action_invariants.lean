import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.cyclotomic_quotient_cardinality
import Proofs.galois_unit_homomorphism
import Proofs.product_quotient_nilpotency
import Proofs.neumann_series_quotients
import Proofs.shift_operator_fixed_points
import Proofs.identity_fugacity_ratio

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace galois_divisor_group

open NumberField NumberField.InfinitePlace shift_operator_exact_sequences

private lemma permutation_action_on_functions_pow {X : Type*} (π : Equiv.Perm X) (k : ℕ) (f : X → ℤ) :
    (permutation_action_on_functions π ^ k) f = f ∘ ⇑(π ^ k) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    show (permutation_action_on_functions π ^ k) (permutation_action_on_functions π f) = _
    rw [ih]
    funext x
    simp only [Function.comp_apply, pow_succ', Equiv.Perm.mul_apply]
    rfl

private lemma invariant_function_under_perm_power {X ι : Type*} (π : Equiv.Perm X) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (k : ℕ) (x : X) : c ((π ^ k) x) = c x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hc, ih]

private lemma conjugate_endomorphism_transfer {A B : Type*} [AddCommGroup A] [AddCommGroup B] (σA : AddMonoid.End A)
    (alg_equiv_2 : AddMonoid.End B) (n : ℕ) (e : A ≃+ B) (he : ∀ a, e (σA a) = alg_equiv_2 (e a)) :
    (finite_kernel_image_at_n alg_equiv_2 n → finite_kernel_image_at_n σA n) ∧ rational_cardinality_ratio σA n = rational_cardinality_ratio alg_equiv_2 n := by
  obtain ⟨⟨schwarz_lemma_monotonicity⟩, ⟨modular_form_fourier_parity⟩⟩ := invariant_function_structure.artin_l_frobenius.shift_operator_exact_sequences.equivariant_endo_quotient_iso σA alg_equiv_2 n e he
  refine ⟨fun h => ?_, ?_⟩
  · have := h.1
    have := h.2
    exact ⟨Finite.of_equiv _ schwarz_lemma_monotonicity.toEquiv.symm, Finite.of_equiv _ modular_form_fourier_parity.toEquiv.symm⟩
  · unfold rational_cardinality_ratio
    rw [Nat.card_congr schwarz_lemma_monotonicity.toEquiv, Nat.card_congr modular_form_fourier_parity.toEquiv]

private lemma scalar_mult_end_trace_formula (d n : ℕ) (hd : 0 < d) (hn : 0 < n) (hdn : d ∣ n) :
    finite_kernel_image_at_n (shift_end_with_twist (1 : AddMonoid.End ℤ) d) n ∧
      rational_cardinality_ratio (shift_end_with_twist (1 : AddMonoid.End ℤ) d) n = (n : ℚ) / d := by
  obtain ⟨e, rfl⟩ := hdn
  have he : 0 < e := Nat.pos_of_mul_pos_left hn
  obtain ⟨_, ⟨schwarz_lemma_monotonicity⟩, ⟨modular_form_fourier_parity⟩⟩ :=
    invariant_function_structure.artin_l_frobenius.shift_operator_exact_sequences.shift_order_and_kernel_isomorphisms (1 : AddMonoid.End ℤ) d e hd (one_pow e)
  obtain ⟨⟨pair_zero_eq_encode_decode_state, f1⟩, hq⟩ := invariant_function_structure.artin_l_frobenius.shift_operator_exact_sequences.identity_end_fugacity e he
  refine ⟨⟨Finite.of_equiv _ schwarz_lemma_monotonicity.toEquiv.symm, Finite.of_equiv _ modular_form_fourier_parity.toEquiv.symm⟩, ?_⟩
  unfold rational_cardinality_ratio
  rw [Nat.card_congr schwarz_lemma_monotonicity.toEquiv, Nat.card_congr modular_form_fourier_parity.toEquiv]
  rw [show ((Nat.card (quotient_ker_one_minus_sigma_mod_range (1 : AddMonoid.End ℤ) e) : ℚ) / Nat.card (quotient_ker_sum_mod_range_one_minus_sigma (1 : AddMonoid.End ℤ) e))
    = rational_cardinality_ratio (1 : AddMonoid.End ℤ) e from rfl, hq]
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

theorem permutation_determinant_formula {X ι : Type*} [Finite X] [Fintype ι] (π : Equiv.Perm X) (n : ℕ)
    (hn : 0 < n) (hπ : π ^ n = 1) (c : X → ι) (hc : ∀ x, c (π x) = c x)
    (hsurj : Function.Surjective c) (h_valuation_filtration : ∀ x y, c x = c y → ∃ i : ℕ, (π ^ i) x = y) :
    permutation_action_on_functions π ^ n = 1 ∧ finite_kernel_image_at_n (permutation_action_on_functions π) n ∧
      rational_cardinality_ratio (permutation_action_on_functions π) n = ∏ i : ι, ((n : ℚ) / Nat.card {x // c x = i}) := by
  have house_pow_le_pow_house : permutation_action_on_functions π ^ n = 1 := by
    ext f x
    rw [permutation_action_on_functions_pow, hπ]
    rfl
  refine ⟨house_pow_le_pow_house, ?_⟩
  set x₀ : ι → X := Function.surjInv hsurj with surj_inv
  have hx₀ : ∀ i, c (x₀ i) = i := Function.surjInv_eq hsurj
  set p : ι → ℕ := fun i => Function.minimalPeriod (⇑π) (x₀ i) with poly_map_exists
  have hper : ∀ i, Function.IsPeriodicPt (⇑π) n (x₀ i) := by
    intro i
    show (⇑π)^[n] (x₀ i) = x₀ i
    rw [Equiv.Perm.iterate_eq_pow, hπ]
    rfl
  have hp_pos : ∀ i, 0 < p i := fun i => (hper i).minimalPeriod_pos hn
  have h_period_dvd : ∀ i, p i ∣ n := fun i => (hper i).minimalPeriod_dvd
  have iterate_fixed_point : ∀ i, (π ^ p i) (x₀ i) = x₀ i := fun i => Function.iterate_minimalPeriod
  have infimum_related_value : ∀ i k, (π ^ (k % p i)) (x₀ i) = (π ^ k) (x₀ i) := fun i k =>
    Function.iterate_mod_minimalPeriod_eq
  have hinj : ∀ i (j j' : ℕ), j < p i → j' < p i → (π ^ j) (x₀ i) = (π ^ j') (x₀ i) → j = j' :=
    fun i j j' hj hj' h => Function.iterate_injOn_Iio_minimalPeriod hj hj' h
  have last_component_7 : ∀ i, Nat.card {x // c x = i} = p i := by
    intro i
    let g : Fin (p i) → {x // c x = i} := fun j =>
      ⟨(π ^ (j : ℕ)) (x₀ i), by rw [invariant_function_under_perm_power π c hc, hx₀]⟩
    have hg : Function.Bijective g := by
      constructor
      · intro j j' h
        exact Fin.ext (hinj i j j' j.2 j'.2 (congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        obtain ⟨k, hk⟩ := h_valuation_filtration (x₀ i) x (by rw [hx₀, hx])
        refine ⟨⟨k % p i, Nat.mod_lt _ (hp_pos i)⟩, ?_⟩
        apply Subtype.ext
        show (π ^ (k % p i)) (x₀ i) = x
        rw [infimum_related_value, hk]
    rw [← Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_fin]
  let ψ : (Σ i, Fin (p i)) → X := fun s => (π ^ (s.2 : ℕ)) (x₀ s.1)
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h
      have hii : i = i' := by
        have := congrArg c h
        simp only [ψ, invariant_function_under_perm_power π c hc, hx₀] at this
        exact this
      subst hii
      have := Fin.ext (hinj i j j' j.2 j'.2 h)
      subst this
      rfl
    · intro x
      obtain ⟨k, hk⟩ := h_valuation_filtration (x₀ (c x)) x (by rw [hx₀])
      exact ⟨⟨c x, ⟨k % p (c x), Nat.mod_lt _ (hp_pos _)⟩⟩, by
        show (π ^ (k % p (c x))) (x₀ (c x)) = x
        rw [infimum_related_value, hk]⟩
  let Ψ := Equiv.ofBijective ψ hψ
  let E : (X → ℤ) ≃+ (∀ i, Fin (p i) → ℤ) :=
    { toFun := fun f i j => f (ψ ⟨i, j⟩)
      invFun := fun g x => g (Ψ.symm x).1 (Ψ.symm x).2
      left_inv := fun f => by
        funext x
        show f (Ψ (Ψ.symm x)) = f x
        rw [Ψ.apply_symm_apply]
      right_inv := fun g => by
        funext i j
        show g (Ψ.symm (Ψ ⟨i, j⟩)).1 (Ψ.symm (Ψ ⟨i, j⟩)).2 = g i j
        rw [Ψ.symm_apply_apply]
      map_add' := fun f g => rfl }
  let τ : AddMonoid.End (∀ i, Fin (p i) → ℤ) :=
    { toFun := fun f i => shift_end_with_twist (1 : AddMonoid.End ℤ) (p i) (f i)
      map_zero' := by funext i; simp
      map_add' := fun f g => by funext i; simp }
  have hE : ∀ f, E (permutation_action_on_functions π f) = τ (E f) := by
    intro f
    funext i j
    show f (π ((π ^ (j : ℕ)) (x₀ i))) =
      shift_end_with_twist (1 : AddMonoid.End ℤ) (p i) (fun j => f ((π ^ (j : ℕ)) (x₀ i))) j
    show _ = if h : (j : ℕ) + 1 < p i then f ((π ^ ((j : ℕ) + 1)) (x₀ i))
      else (1 : AddMonoid.End ℤ) (f ((π ^ (0 : ℕ)) (x₀ i)))
    split_ifs with h
    · rw [← Equiv.Perm.mul_apply, ← pow_succ']
    · have hj : (j : ℕ) + 1 = p i := by have := j.2; omega
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hj, iterate_fixed_point]
      rfl
  obtain ⟨nilpotency_result, hτ⟩ := product_endomorphism_nilpotency (fun i => shift_end_with_twist (1 : AddMonoid.End ℤ) (p i)) τ
    (fun f i => rfl) n (fun i => (scalar_mult_end_trace_formula (p i) n (hp_pos i) hn (h_period_dvd i)).1)
  obtain ⟨h_rk_apply, heq⟩ := conjugate_endomorphism_transfer (permutation_action_on_functions π) τ n E hE
  refine ⟨h_rk_apply nilpotency_result, ?_⟩
  rw [heq, hτ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(scalar_mult_end_trace_formula (p i) n (hp_pos i) hn (h_period_dvd i)).2, last_component_7]

theorem permutation_preserves_mean_zero {X : Type*} [Fintype X] (π : Equiv.Perm X) :
    ∀ f ∈ degree_zero_divisors X, permutation_action_on_functions π f ∈ degree_zero_divisors X := by
  intro f hf
  rw [degree_zero_divisors, AddMonoidHom.mem_ker] at hf ⊢
  simp only [AddMonoidHom.mk'_apply] at hf ⊢
  show ∑ x, f (π x) = 0
  rw [Equiv.sum_comp π f]
  exact hf

end galois_divisor_group

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
