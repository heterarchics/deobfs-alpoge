import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.cyclotomic_quotient_cardinality
import Proofs.exact_sequence_invariants
import Proofs.identity_fugacity_ratio
import Proofs.galois_unit_homomorphism
import Proofs.permutation_action_invariants

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace galois_divisor_group

open NumberField NumberField.InfinitePlace shift_operator_exact_sequences

private theorem restrict_endo_iterate_coeq {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A)
    (H : AddSubgroup A) (h : ∀ x ∈ H, φ x ∈ H) (k : ℕ) (x : H) :
    (((restrict_endomorphism_to_subgroup_galois_divisor_group φ H h) ^ k) x : A) = (φ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih (restrict_endomorphism_to_subgroup_galois_divisor_group φ H h x)

private theorem galois_action_on_infinite_place_power (K M : Type) [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (σ : Gal(M/K)) (k : ℕ) (w : InfinitePlace M) :
    ((galois_perm_of_infinite_places K M σ) ^ k) w = (σ⁻¹ ^ k) • w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_smul]
    rfl

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem galois_zpowers_conductor_degree_relation (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    finite_kernel_image_at_n (restrict_endomorphism_to_subgroup_galois_divisor_group (permutation_action_on_functions (galois_perm_of_infinite_places K M σ)) (degree_zero_divisors (InfinitePlace M))
        (permutation_preserves_mean_zero _)) (Module.finrank K M) ∧
      rational_cardinality_ratio (restrict_endomorphism_to_subgroup_galois_divisor_group (permutation_action_on_functions (galois_perm_of_infinite_places K M σ)) (degree_zero_divisors (InfinitePlace M))
        (permutation_preserves_mean_zero _)) (Module.finrank K M) =
        (2 ^ (complex_places_filter K M).card : ℚ) / Module.finrank K M := by
  classical
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  have hcard : Nat.card Gal(M/K) = Module.finrank K M := IsGalois.card_aut_eq_finrank K M
  have h_pi_pow_ne_zero : galois_perm_of_infinite_places K M σ ^ Module.finrank K M = 1 := by
    ext w
    rw [galois_action_on_infinite_place_power, ← hcard, pow_card_eq_one', one_smul]
    rfl
  have hc : ∀ w : InfinitePlace M, (galois_perm_of_infinite_places K M σ w).comap (algebraMap K M) =
      w.comap (algebraMap K M) := fun w =>
    ((mem_orbit_iff (k := K)).mp (MulAction.mem_orbit w σ⁻¹)).symm
  have hsurj : Function.Surjective fun w : InfinitePlace M => w.comap (algebraMap K M) :=
    comap_surjective
  have h_valuation_filtration : ∀ x y : InfinitePlace M, x.comap (algebraMap K M) = y.comap (algebraMap K M) →
      ∃ i : ℕ, (galois_perm_of_infinite_places K M σ ^ i) x = y := by
    intro x y hxy
    obtain ⟨g, hg⟩ := exists_smul_eq_of_comap_eq (k := K) hxy
    have hg' : g ∈ Submonoid.powers σ⁻¹ := by
      rw [mem_powers_iff_mem_zpowers, Subgroup.zpowers_inv]
      exact hσ g
    obtain ⟨i, hi⟩ := hg'
    subst hi
    exact ⟨i, by rw [galois_action_on_infinite_place_power]; exact hg⟩
  obtain ⟨pow_monotone_x, h_b_finite, h_b_ne_zero⟩ := permutation_determinant_formula (galois_perm_of_infinite_places K M σ) (Module.finrank K M) hn h_pi_pow_ne_zero
    (fun w => w.comap (algebraMap K M)) hc hsurj h_valuation_filtration
  have h_cardinality_ratio_eq : rational_cardinality_ratio (permutation_action_on_functions (galois_perm_of_infinite_places K M σ)) (Module.finrank K M) =
      ∏ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
        Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} := h_b_ne_zero
  have hmem : ∀ b : InfinitePlace M → ℤ, b ∈ degree_zero_divisors (InfinitePlace M) ↔ ∑ x, b x = 0 :=
    fun b => Iff.rfl
  let eq_sum_co : (InfinitePlace M → ℤ) →+ ℤ :=
    AddMonoidHom.mk' (fun f => ∑ x, f x) fun a b => by simp [Finset.sum_add_distrib]
  have linear_dep_witness : ∀ b, eq_sum_co b = ∑ x, b x := fun b => rfl
  have hex := short_exact_sequence_invariant_product
    (restrict_endomorphism_to_subgroup_galois_divisor_group (permutation_action_on_functions (galois_perm_of_infinite_places K M σ)) (degree_zero_divisors (InfinitePlace M))
      (permutation_preserves_mean_zero _)) (permutation_action_on_functions (galois_perm_of_infinite_places K M σ)) (1 : AddMonoid.End ℤ)
    (Module.finrank K M) (degree_zero_divisors (InfinitePlace M)).subtype eq_sum_co Subtype.val_injective
    (by
      intro k
      obtain ⟨w₀⟩ : Nonempty (InfinitePlace M) := inferInstance
      exact ⟨Pi.single w₀ k, by simp [linear_dep_witness]⟩)
    (by
      intro b
      rw [linear_dep_witness]
      constructor
      · intro hb
        exact ⟨⟨b, (hmem b).mpr hb⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact (hmem a).mp a.2)
    (fun a => rfl)
    (fun b => by
      show ∑ x, b (galois_perm_of_infinite_places K M σ x) = ∑ x, b x
      exact Equiv.sum_comp _ b)
    (by
      refine AddMonoidHom.ext fun a => Subtype.ext ?_
      have h := restrict_endo_iterate_coeq (permutation_action_on_functions (galois_perm_of_infinite_places K M σ)) (degree_zero_divisors (InfinitePlace M))
        (permutation_preserves_mean_zero _) (Module.finrank K M) a
      rw [pow_monotone_x] at h
      exact h)
    pow_monotone_x (one_pow _)
  obtain ⟨support_finite, hq⟩ := hex.2.2 h_b_finite (identity_end_fugacity _ hn).1
  refine ⟨support_finite, ?_⟩
  rw [(identity_end_fugacity _ hn).2, h_cardinality_ratio_eq] at hq
  have key : ∀ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
      Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} =
      if (v.IsReal ∧ ∃ w : InfinitePlace M, w.comap (algebraMap K M) = v ∧ w.IsComplex)
      then 2 else 1 := by
    intro v
    obtain ⟨w, hw⟩ := hsurj v
    subst hw
    have last_component_7 : Nat.card {w' : InfinitePlace M //
        w'.comap (algebraMap K M) = w.comap (algebraMap K M)} =
        Nat.card (MulAction.orbit Gal(M/K) w) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun w' => by rw [mem_orbit_iff (k := K), eq_comm])
    have maximal_ideal_to_height_one_spectrum : Nat.card (MulAction.stabilizer Gal(M/K) w) *
        Nat.card (MulAction.orbit Gal(M/K) w) = Module.finrank K M := by
      rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, Subgroup.card_mul_index, hcard]
    have hst := card_stabilizer (k := K) (w := w)
    have hiff : (IsReal (w.comap (algebraMap K M)) ∧ ∃ w' : InfinitePlace M,
        w'.comap (algebraMap K M) = w.comap (algebraMap K M) ∧ w'.IsComplex) ↔
        IsRamified K w := by
      rw [isRamified_iff]
      constructor
      · rintro ⟨hr, w', hw', hc'⟩
        obtain ⟨g, rfl⟩ := exists_smul_eq_of_comap_eq (k := K) hw'.symm
        exact ⟨isComplex_smul_iff.mp hc', hr⟩
      · rintro ⟨hc', hr⟩
        exact ⟨hr, w, rfl, hc'⟩
    show ((Module.finrank K M : ℕ) : ℚ) / Nat.card {w' : InfinitePlace M //
        w'.comap (algebraMap K M) = w.comap (algebraMap K M)} = _
    rw [last_component_7]
    by_cases hu : IsUnramified K w
    · have h1 : ¬ (IsReal (w.comap (algebraMap K M)) ∧ ∃ w' : InfinitePlace M,
          w'.comap (algebraMap K M) = w.comap (algebraMap K M) ∧ w'.IsComplex) :=
        fun h => (hiff.mp h) hu
      simp only [h1, reduceIte]
      simp only [hst, hu, reduceIte, one_mul] at maximal_ideal_to_height_one_spectrum
      rw [maximal_ideal_to_height_one_spectrum, div_self (Nat.cast_ne_zero.mpr hn.ne')]
    · simp only [hiff.mpr hu, and_self, reduceIte]
      simp only [hst, hu, reduceIte] at maximal_ideal_to_height_one_spectrum
      have h0 : (Nat.card (MulAction.orbit Gal(M/K) w) : ℚ) ≠ 0 := by
        rw [Nat.cast_ne_zero]
        intro h0
        rw [h0] at maximal_ideal_to_height_one_spectrum
        omega
      have h2 : ((Module.finrank K M : ℕ) : ℚ) = 2 * (Nat.card (MulAction.orbit Gal(M/K) w) : ℚ) := by
        exact_mod_cast maximal_ideal_to_height_one_spectrum.symm
      rw [h2, mul_div_assoc, div_self h0, mul_one]
  have H_product_rule : ∏ v : InfinitePlace K, ((Module.finrank K M : ℕ) : ℚ) /
      Nat.card {w : InfinitePlace M // w.comap (algebraMap K M) = v} =
      2 ^ (complex_places_filter K M).card := by
    rw [Finset.prod_congr rfl fun v _ => key v, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one]
    congr 1
    rw [← Finset.card_map (Function.Embedding.subtype fun v : InfinitePlace K => v.IsReal)]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hr, hw⟩
      refine ⟨⟨v, hr⟩, ?_, rfl⟩
      simp only [complex_places_filter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hw
    · rintro ⟨v', hv', rfl⟩
      simp only [complex_places_filter, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
      exact ⟨v'.2, hv'⟩
  rw [H_product_rule] at hq
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'), hq]

end galois_divisor_group

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
