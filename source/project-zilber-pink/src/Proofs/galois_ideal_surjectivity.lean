import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.hecke_frobenius_abelian
import Proofs.frobenius_generates_galois
import Proofs.prime_ideal_frobenius
import Proofs.abelian_galois_frobenius

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem coprime_ideal_power_surjective {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)}
    (hpos : 0 < equiv_class_count K L m) {q : Ideal (𝓞 K)} (hq : q ≠ ⊥ ∧ IsCoprime q m) {k : ℕ}
    (hk : equiv_class_count K L m ∣ k) : equiv_ideal_relation K L m (q ^ k) ⊤ := by
  have hfin : Finite (sign_maps_zeta_bounds.coprime_ideal_quotient_type K L m) :=
    Nat.finite_of_card_ne_zero (by rw [sign_maps_zeta_bounds.card_coprime_ideal_quotient]; omega)
  have := sign_maps_zeta_bounds.coprime_ideal_quotient_cancel_mul K L m
  let s : sign_maps_zeta_bounds.coprime_nonzero_ideal_submonoid K m := ⟨q, hq⟩
  have hfo : ∀ y : sign_maps_zeta_bounds.coprime_ideal_quotient_type K L m, IsOfFinOrder y := by
    intro y
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => y ^ n)
    rw [isOfFinOrder_iff_pow_eq_one]
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨j - i, by omega, ?_⟩
      apply mul_left_cancel (a := y ^ i)
      rw [← pow_add, mul_one, Nat.add_sub_cancel' h.le]
      exact heq.symm
    · refine ⟨i - j, by omega, ?_⟩
      apply mul_left_cancel (a := y ^ j)
      rw [← pow_add, mul_one, Nat.add_sub_cancel' h.le]
      exact heq
  have h_card_eq_7 : Nat.card (sign_maps_zeta_bounds.coprime_ideal_quotient_type K L m)ˣ = equiv_class_count K L m := by
    rw [← sign_maps_zeta_bounds.card_coprime_ideal_quotient K L m]
    exact Nat.card_congr (Equiv.ofBijective (fun u => (u : sign_maps_zeta_bounds.coprime_ideal_quotient_type K L m))
      ⟨fun u v h => Units.ext h, fun y => ⟨(hfo y).unit, rfl⟩⟩)
  have hx1 : ((sign_maps_zeta_bounds.coprime_ideal_congruence K L m).mk' s) ^ k = 1 := by
    obtain ⟨c, rfl⟩ := hk
    have hu : (hfo ((sign_maps_zeta_bounds.coprime_ideal_congruence K L m).mk' s)).unit ^ equiv_class_count K L m = 1 := by
      rw [← h_card_eq_7]
      exact pow_card_eq_one'
    have h2 : ((sign_maps_zeta_bounds.coprime_ideal_congruence K L m).mk' s) ^ equiv_class_count K L m = 1 := by
      have := congrArg Units.val hu
      rw [Units.val_pow_eq_pow_val, Units.val_one] at this
      exact this
    rw [pow_mul, h2, one_pow]
  have h3 : (sign_maps_zeta_bounds.coprime_ideal_congruence K L m).mk' (s ^ k) = (sign_maps_zeta_bounds.coprime_ideal_congruence K L m).mk' 1 := by
    rw [map_pow, map_one]
    exact hx1
  have h4 : equiv_ideal_relation K L m (s ^ k).1 (1 : sign_maps_zeta_bounds.coprime_nonzero_ideal_submonoid K m).1 :=
    (Con.eq (sign_maps_zeta_bounds.coprime_ideal_congruence K L m)).mp h3
  rwa [SubmonoidClass.coe_pow, OneMemClass.coe_one, Ideal.one_eq_top] at h4

theorem existence_of_special_ideal (hH : Hecke_functional_equation_and_growth) (h₁ : conductor_degree_bound_exists)
    (h₂ : class_count_degree_bound) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ has_ramification_above K L p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
        (L_function_partial_product K L ψ I = 1 ↔ equiv_ideal_relation K L m I ⊤) := by
  classical
  have hc : IsCyclic Gal(L/K) := injective_char_implies_cyclic ψ hψ
  obtain ⟨m₀, hm₀, hsupp, hle⟩ := h₁ K L hc
  refine ⟨m₀, hm₀, hsupp, ?_⟩
  intro m hm find_min_le
  have hidx : equiv_class_count K L m = Module.finrank K L :=
    le_antisymm (h₂ K L m hm) (hle m hm find_min_le)
  have h_max_ideal_bound : ∀ p : Ideal (𝓞 K), p.IsMaximal → has_ramification_above K L p → m ≤ p :=
    fun p hp hr => find_min_le.trans ((hsupp p hp).2 hr)
  have hsurj := frobenius_elements_generate_galois_group h₁ hc m hm
  refine hecke_trivial_iff_split_backward ψ hψ hm h_max_ideal_bound hidx hsurj ?_
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    let := IsCyclic.commGroup (α := Gal(L/K))
    exact fun a b => mul_comm a b
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  have hcard : Nat.card Gal(L/K) = Module.finrank K L :=
    IsGalois.card_aut_eq_finrank (F := K) (E := L)
  have equiv_left_ne_zero : orderOf g = Module.finrank K L := by
    rw [← hcard]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨q₀, hq₀, h_coprime, -, u, hu, hfq⟩ := existence_coprime_ideal_frobenius hab g hm
  have hgen : orderOf (main_conclusion_under_induction K L q₀) = Module.finrank K L := by
    rw [hfq, hu.symm.orderOf_pow, equiv_left_ne_zero]
  have kernel_nonzero : ∀ p : Ideal (𝓞 K), p.IsMaximal → p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField hp (NumberField.RingOfIntegers.not_isField K)
  have htop : ∀ x : Gal(L/K), ∃ a : ℕ, main_conclusion_under_induction K L q₀ ^ a = x := by
    have hz : Subgroup.zpowers (main_conclusion_under_induction K L q₀) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hgen, hcard])
    intro x
    have hx : x ∈ Subgroup.zpowers (main_conclusion_under_induction K L q₀) := by
      rw [hz]
      exact Subgroup.mem_top x
    obtain ⟨a, ha⟩ := mem_powers_iff_mem_zpowers.mpr hx
    exact ⟨a, ha⟩
  have reduce_polynomial_identity_to_S : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      ∃ k : ℕ, equiv_ideal_relation K L m I (q₀ ^ k) ∧
        L_function_partial_product K L ψ I = ((ψ (main_conclusion_under_induction K L q₀) : ℂˣ) : ℂ) ^ k := by
    intro I
    refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
    · intro h
      exact (h Ideal.zero_eq_bot).elim
    · intro x hx _ _
      rw [Ideal.isUnit_iff] at hx
      subst hx
      refine ⟨0, ?_, ?_⟩
      · rw [pow_zero, Ideal.one_eq_top]
        exact sign_maps_zeta_bounds.ideal_congruent_refl _
      · rw [artin_l_trivial_ideal, pow_zero]
    · intro a p ha hp ih _ hcop
      have hp0 : p ≠ ⊥ := hp.ne_zero
      have ha0 : a ≠ ⊥ := ha
      obtain ⟨pm_intertwining, ham⟩ := IsCoprime.mul_left_iff.mp hcop
      obtain ⟨k, from_membership, transfer_prop_a⟩ := ih ha0 ham
      have p_is_maximal : p.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp0
      obtain ⟨b, hb⟩ := htop (main_conclusion_under_induction K L p)
      refine ⟨b + k, ?_, ?_⟩
      · rw [pow_add]
        exact sign_maps_zeta_bounds.ideal_congruent_mul (coprime_ideal_power_conjugacy hH h₁ h₂ ψ hψ m hm h_max_ideal_bound hidx
          p_is_maximal hq₀ pm_intertwining h_coprime hgen b hb.symm) from_membership
      · rw [artin_l_multiplicative ψ hp0 ha0, frobenius_artin_reciprolog_compatibility ψ p_is_maximal hp0, transfer_prop_a, ← hb, map_pow,
          Units.val_pow_eq_pow_val, pow_add]
  intro I hI hIm h1
  obtain ⟨k, from_membership, transfer_prop_a⟩ := reduce_polynomial_identity_to_S I hI hIm
  have hdvd : Module.finrank K L ∣ k := by
    rw [← hgen, ← orderOf_injective ψ hψ (main_conclusion_under_induction K L q₀)]
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ← transfer_prop_a, h1, Units.val_one]
  have hpos : 0 < equiv_class_count K L m := by
    rw [hidx]
    exact Module.finrank_pos
  exact sign_maps_zeta_bounds.ideal_congruent_trans from_membership (coprime_ideal_power_surjective hpos ⟨kernel_nonzero q₀ hq₀, h_coprime⟩ (hidx ▸ hdvd))

end

end artin_l_frobenius

end invariant_function_structure
