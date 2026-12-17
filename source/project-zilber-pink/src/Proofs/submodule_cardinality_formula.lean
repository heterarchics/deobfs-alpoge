module
public import Proofs.scalar_submodule_action
public import Proofs.subobject_valuation_galois
public import Proofs.submodule_relation_lattice
public import Proofs.det_smul_norm_power
public import Proofs.padic_val_norm_prime

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem sub_module_card_formula [IsDedekindDomain O] {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.scalar_map_padic_val_property P) {ε : ℕ → O} (hε : telescoping_sequence P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (complex_sign_to_zmod2 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal O), h_prime_ideal_2.IsPrime → ((P : ℕ) : O) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ 𝔓 → ε N ∈ h_prime_ideal_2 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : coherent_subobject_family T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (differentiability_of_matrix_determinant : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ))
    (κ : Type) [Fintype κ] : T.rank_in_subset (u κ) = f * Fintype.card κ := by
  classical
  haveI := Module.Free.of_basis ω
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hε' : telescoping_sequence P (fun N => 1 - ε N) := by
    intro N
    obtain ⟨h1, h2⟩ := hε N
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]; exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]; exact (Ideal.neg_mem_iff _).2 h2
  obtain ⟨u', hu'⟩ := exists_sub_with_property T ω hT hε'
  have hP0 : ((P : ℕ) : O) ≠ 0 := by
    have e : ((P : ℕ) : O) = ((P : ℕ) : ℤ) • (1 : O) := by rw [zsmul_eq_mul, mul_one]; norm_cast
    rw [e]
    exact smul_ne_zero (by exact_mod_cast P.2.ne_zero) one_ne_zero
  have hP1 : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := (complex_sign_to_zmod2 _ hP0 1).2 (by rw [hP])
    rwa [pow_one] at h
  have hP2 : ((P : ℕ) : O) ∉ 𝔓 ^ 2 := fun h => by
    have := (complex_sign_to_zmod2 _ hP0 2).1 h
    omega
  set a : O := ε 2 * ((P : ℕ) : O) + (1 - ε 2) with a_norm_sq
  have hε2 : ε 2 - 1 ∈ 𝔓 := Ideal.pow_le_self two_ne_zero (epsilon_minus_one_mem 2)
  have imaginary_part_inequality : a ∈ 𝔓 := by
    have e : a = ε 2 * ((P : ℕ) : O) - (ε 2 - 1) := by rw [a_norm_sq]; ring
    rw [e]
    exact 𝔓.sub_mem (𝔓.mul_mem_left _ hP1) hε2
  have main_implication_one_holds_number_theoretic_transfer : a ∉ 𝔓 ^ 2 := fun h => by
    have e : ((P : ℕ) : O) = a - (ε 2 - 1) * (((P : ℕ) : O) - 1) := by rw [a_norm_sq]; ring
    exact hP2 (e ▸ (𝔓 ^ 2).sub_mem h ((𝔓 ^ 2).mul_mem_right _ (epsilon_minus_one_mem 2)))
  have ha' : ∀ h_prime_ideal_2 : Ideal O, h_prime_ideal_2.IsPrime → ((P : ℕ) : O) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ 𝔓 → a ∉ h_prime_ideal_2 := by
    intro h_prime_ideal_2 w_hypothesis hP' kernel_nonzero h
    have h2 : ε 2 ∈ h_prime_ideal_2 := Ideal.pow_le_self two_ne_zero (hε0 2 h_prime_ideal_2 w_hypothesis hP' kernel_nonzero)
    have e : (1 : O) = a - ε 2 * (((P : ℕ) : O) - 1) := by rw [a_norm_sq]; ring
    exact w_hypothesis.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ h_prime_ideal_2.sub_mem h (h_prime_ideal_2.mul_mem_right _ h2)))
  have ha0 : a ≠ 0 := fun h => main_implication_one_holds_number_theoretic_transfer (h ▸ (𝔓 ^ 2).zero_mem)
  have hva : val a = 1 := by
    have h1 : 1 ≤ val a := (complex_sign_to_zmod2 a ha0 1).1 (by rwa [pow_one])
    have h2 : ¬ 2 ≤ val a := fun h => main_implication_one_holds_number_theoretic_transfer ((complex_sign_to_zmod2 a ha0 2).2 h)
    omega
  have hmem : u κ ∈ T.C (κ × D) := (hu κ).1
  have tau_maps_into_o : u' κ ∈ T.C (κ × D) := (hu' κ).1
  have hpu := sub_satisfies_two_properties T ω hT hε hu (κ := κ)
  have sub_two_properties := sub_satisfies_two_properties T ω hT hε' hu' (κ := κ)
  have hA : scalar_matrix_subobject_map T ω a (u κ) = T.nat_poly_bound_growth_bound_predicates 1 (u κ) := by
    have h := valuation_identity_at_prime T ω hT hε 𝔓 val complex_sign_to_zmod2 hP epsilon_minus_one_mem hε0 hu (u κ) hmem hpu.2 0
      (le_of_eq (by rw [neg_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hmem])) a ha0
    rw [h, hva, Nat.cast_one]
  have hB : scalar_matrix_subobject_map T ω a (u' κ) = u' κ :=
    valuation_identity_unit_at_prime T ω hT hε 𝔓 epsilon_minus_one_mem hε0 hu' (u' κ) tau_maps_into_o sub_two_properties.2 0
      (le_of_eq (by rw [neg_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity tau_maps_into_o])) a ha'
  obtain ⟨hsup, hinf⟩ := sup_inf_complement_decomposition T ω hT hε hu hu' (κ := κ)
  have padic_val_bound : T.nat_poly_bound_growth_bound_predicates 1 (u κ) ≤ u κ := T.infl_bound_via 1 zero_le_one _ hmem
  have hao : (T.o.pow (κ × D)).map (at_4 ω (a • (1 : Matrix κ κ O))) = T.nat_poly_bound_growth_bound_predicates 1 (u κ) ⊔ u' κ := by
    rw [← hsup, matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity]
    exact congrArg₂ (· ⊔ ·) hA hB
  have h_k_g_snd : u κ ⊓ (T.nat_poly_bound_growth_bound_predicates 1 (u κ) ⊔ u' κ) = T.nat_poly_bound_growth_bound_predicates 1 (u κ) := by
    rw [inf_comm, sup_inf_assoc_of_le _ padic_val_bound, inf_comm, hinf, sup_bot_eq]
  have homogeneous_eval : T.rel (u κ) (T.nat_poly_bound_growth_bound_predicates 1 (T.o.pow (κ × D))) = T.rel (u κ) (T.nat_poly_bound_growth_bound_predicates 1 (u κ) ⊔ u' κ) :=
    ultrafilter_limit_completeness.rel_meet_congr _ ((hpu.1.2.2 1 zero_le_one).trans h_k_g_snd.symm)
  have h_relfinrank_eq : T.rel (T.o.pow (κ × D)) (T.nat_poly_bound_growth_bound_predicates 1 (u κ) ⊔ u' κ) = T.rel (u κ) (T.nat_poly_bound_growth_bound_predicates 1 (u κ) ⊔ u' κ) := by
    have e : T.o.pow (κ × D) = u κ ⊔ (T.nat_poly_bound_growth_bound_predicates 1 (u κ) ⊔ u' κ) := by
      rw [← sup_assoc, sup_eq_left.2 padic_val_bound, hsup]
    rw [e, ultrafilter_limit_completeness.rel_sup_right_eq_submodule_relation_properties]
  have boolean_component_weight := padic_norm_det.padic_val_norm_in_prime ω P 𝔓 f hcard a imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer ha'
  have hN : Algebra.norm ℤ a ≠ 0 := fun h => by rw [h, padicValInt.zero] at boolean_component_weight; omega
  have hd := padic_norm_det.det_smul_one_eq_norm_pow ω (κ := κ) a
  have moller_character_formula : (at_4 ω (a • (1 : Matrix κ κ O))).det ≠ 0 := by rw [hd]; exact pow_ne_zero _ hN
  have h_val_lt_one_6 : padicValInt P (at_4 ω (a • (1 : Matrix κ κ O))).det = Fintype.card κ * f := by
    rw [hd, padicValInt, Int.natAbs_pow, padicValNat.pow]
    rw [padicValInt] at boolean_component_weight
    rw [boolean_component_weight]
  have key := differentiability_of_matrix_determinant (at_4 ω (a • (1 : Matrix κ κ O))) moller_character_formula
  rw [hao, h_relfinrank_eq, h_val_lt_one_6] at key
  unfold ring_like_structure_on_relation.rank_in_subset
  rw [homogeneous_eval, key, ENNReal.toReal_natCast]
  push_cast
  ring

end additive_combinatorics_sieve.Field
