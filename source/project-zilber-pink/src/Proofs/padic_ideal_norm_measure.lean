module
public import Proofs.good_submodule_lattice
public import Proofs.field_reduction_structure
public import Proofs.scalar_matrix_subobject_map
public import Proofs.galois_filtration_valuation_ext
public import Proofs.padic_norm_matrix_identity
public import Proofs.submodule_relation_lattice

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field.padic_valuation_norm_relation
open entropy_decomposition_determinant

section Norm
variable {L : Type} [Field L] [NumberField L]

theorem exists_element_in_P_not_P2 {P : Nat.Primes} (𝔓 : Ideal (𝓞 L)) (val : 𝓞 L → ℕ)
    (complex_sign_to_zmod2 : ∀ a : 𝓞 L, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : 𝓞 L) = 1)
    (ε : ℕ → 𝓞 L) (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal (𝓞 L)), h_prime_ideal_2.IsPrime → ((P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ 𝔓 → ε N ∈ h_prime_ideal_2 ^ N) :
    ∃ a : 𝓞 L, a ≠ 0 ∧ val a = 1 ∧ a ∈ 𝔓 ∧ a ∉ 𝔓 ^ 2 ∧
      ∀ h_prime_ideal_2 : Ideal (𝓞 L), h_prime_ideal_2.IsPrime → ((P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ 𝔓 → a ∉ h_prime_ideal_2 := by
  have hp0 : ((P : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 P.2.ne_zero
  have hp1 : ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    have := (complex_sign_to_zmod2 _ hp0 1).2 (by rw [hP])
    rwa [pow_one] at this
  have hp2 : ((P : ℕ) : 𝓞 L) ∉ 𝔓 ^ 2 := fun h2 => by
    have := (complex_sign_to_zmod2 _ hp0 2).1 h2
    rw [hP] at this
    omega
  have hdiff : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) ∈ 𝔓 ^ 2 := by
    have e : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) = (((P : ℕ) : 𝓞 L) - 1) * (ε 2 - 1) := by ring
    rw [e]
    exact Ideal.mul_mem_left _ _ (epsilon_minus_one_mem 2)
  have main_implication_one_holds_number_theoretic_transfer : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ∉ 𝔓 ^ 2 := fun h2 => by
    have := (𝔓 ^ 2).sub_mem h2 hdiff
    rw [sub_sub_cancel] at this
    exact hp2 this
  have imaginary_part_inequality : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ∈ 𝔓 := by
    have h1 := 𝔓.add_mem (Ideal.pow_le_self two_ne_zero hdiff) hp1
    rwa [sub_add_cancel] at h1
  have ha0 : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) ≠ 0 := fun h0 => main_implication_one_holds_number_theoretic_transfer (by rw [h0]; exact Submodule.zero_mem _)
  refine ⟨_, ha0, ?_, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer, ?_⟩
  · have h1 := (complex_sign_to_zmod2 _ ha0 1).1 (by rwa [pow_one])
    have h2 : ¬ 2 ≤ val (((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2)) := fun h => main_implication_one_holds_number_theoretic_transfer ((complex_sign_to_zmod2 _ ha0 2).2 h)
    omega
  · intro h_prime_ideal_2 w_hypothesis hp' _hne hmem
    have he : ε 2 ∈ h_prime_ideal_2 := Ideal.pow_le_self two_ne_zero (hε0 2 h_prime_ideal_2 w_hypothesis hp' _hne)
    have h1 : (1 : 𝓞 L) ∈ h_prime_ideal_2 := by
      have e : ((P : ℕ) : 𝓞 L) * ε 2 + (1 - ε 2) - ((P : ℕ) : 𝓞 L) * ε 2 + ε 2 = 1 := by ring
      rw [← e]
      exact h_prime_ideal_2.add_mem (h_prime_ideal_2.sub_mem hmem (h_prime_ideal_2.mul_mem_left _ he)) he
    exact w_hypothesis.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem padic_val_norm_eq_f {P : Nat.Primes} (𝔓 : Ideal (𝓞 L)) {f : ℕ}
    (hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ f) (a : 𝓞 L) (ha0 : a ≠ 0) (imaginary_part_inequality : a ∈ 𝔓) (main_implication_one_holds_number_theoretic_transfer : a ∉ 𝔓 ^ 2)
    (deriv_at_zero_hyp : ∀ h_prime_ideal_2 : Ideal (𝓞 L), h_prime_ideal_2.IsPrime → ((P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ 𝔓 → a ∉ h_prime_ideal_2) :
    padicValInt P (Algebra.norm ℤ a) = f := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨I, hI⟩ : 𝔓 ∣ Ideal.span {a} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 imaginary_part_inequality)
  have haI : a ∈ 𝔓 * I := hI ▸ Ideal.mem_span_singleton_self a
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hI
    exact ha0 hI
  have hcop : I ⊔ Ideal.span {((P : ℕ) : 𝓞 L)} = ⊤ := by
    by_contra kernel_nonzero
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
    have hIm : I ≤ m := le_sup_left.trans hle
    have p_eq_maximal_ideal : ((P : ℕ) : 𝓞 L) ∈ m := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have h_choose_witness_3 : 𝔓 * I ≤ I := Ideal.mul_le_right
    have ham : a ∈ m := hIm (h_choose_witness_3 haI)
    by_cases m_eq_p : m = 𝔓
    · rw [m_eq_p] at hIm
      exact main_implication_one_holds_number_theoretic_transfer (by rw [pow_two]; exact Ideal.mul_mono_right hIm haI)
    · exact deriv_at_zero_hyp m hm.isPrime p_eq_maximal_ideal m_eq_p ham
  have h_card_bound_11 : Ideal.absNorm I ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 hI0
  haveI : Finite (𝓞 L ⧸ I) := (Ideal.absNorm_ne_zero_iff I).1 h_card_bound_11
  have hnd : ¬ (P : ℕ) ∣ Ideal.absNorm I := by
    intro hd
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 L ⧸ I) (P : ℕ) hd
    have h1 : (1 : 𝓞 L) ∈ I ⊔ Ideal.span {((P : ℕ) : 𝓞 L)} := hcop ▸ Submodule.mem_top
    obtain ⟨i, hi, z, hz, stalk_map_specialization⟩ := Submodule.mem_sup.1 h1
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hu : Ideal.Quotient.mk I y * ((P : ℕ) : 𝓞 L ⧸ I) = 1 := by
      have e : Ideal.Quotient.mk I (i + y * ((P : ℕ) : 𝓞 L)) = 1 := by rw [stalk_map_specialization, map_one]
      rwa [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hi, zero_add, map_mul, map_natCast] at e
    have hPx : ((P : ℕ) : 𝓞 L ⧸ I) * x = 0 := by
      rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
    have hx0 : x = 0 := by
      calc x = (Ideal.Quotient.mk I y * ((P : ℕ) : 𝓞 L ⧸ I)) * x := by rw [hu, one_mul]
        _ = 0 := by rw [mul_assoc, hPx, mul_zero]
    rw [hx0, addOrderOf_zero] at hx
    exact P.2.one_lt.ne hx
  have hnorm : (Algebra.norm ℤ a).natAbs = (P : ℕ) ^ f * Ideal.absNorm I := by
    rw [← Ideal.absNorm_span_singleton, hI, map_mul, Ideal.absNorm_apply 𝔓, Submodule.cardQuot_apply, hcard]
  rw [padicValInt, hnorm, padicValNat.mul (pow_ne_zero _ P.2.ne_zero) h_card_bound_11, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnd, add_zero]

end Norm

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : transcendental_witness L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (reduction_data : field_reduction_structure (h.A.pl p.1.P).T h.ω p.1.P p.1.ker_2 u f)

include reduction_data in
theorem measure_relation_f_times_m (ε : ℕ → 𝓞 L) (hε : telescoping_sequence p.1.P ε) (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ p.1.ker_2 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal (𝓞 L)), h_prime_ideal_2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ p.1.ker_2 →
      ε N ∈ h_prime_ideal_2 ^ N)
    (hu : coherent_subobject_family (h.A.pl p.1.P).T h.ω ε u) (hu' : coherent_subobject_family (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.ker_2) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    (h.A.pl p.1.P).T.rel (h.A.conjugate_tau p.1.P (h.e κ S) ⊓ u κ) ((h.A.pl p.1.P).T.nat_poly_bound_growth_bound_predicates 1 (u κ)) =
      ENNReal.ofReal ((f : ℝ) * finite_strict_complete_distance.theta_log_map S) := by
  classical
  haveI : p.1.ker_2.IsPrime := RingHom.ker_isPrime p.1.ι
  have hT : (h.A.pl p.1.P).T.scalar_map_padic_val_property p.1.P := h.pl_prime_property p.1.P
  have hε' : telescoping_sequence (p.1.P : ℕ) (fun N => 1 - ε N) := fun N => by
    obtain ⟨h1, h2⟩ := hε N
    beta_reduce
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]
      exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]
      exact neg_mem h2
  obtain ⟨a, ha0, hva, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer, deriv_at_zero_hyp⟩ :=
    exists_element_in_P_not_P2 (P := p.1.P) p.1.ker_2 reduction_data.val reduction_data.val_residue_exists reduction_data.val_eq_one_4 ε epsilon_minus_one_mem hε0
  have hnorm := padic_val_norm_eq_f (P := p.1.P) p.1.ker_2 hcard a ha0 imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer deriv_at_zero_hyp
  have h_a_le_l : (a : L) ≠ 0 := fun h0 => ha0 (by exact_mod_cast h0)
  have h_measure_bound_3 := h.padic_val_norm_matrix_identity p.1.P S a ha0
  rw [hnorm] at h_measure_bound_3
  unfold matroid_structure_entropy_decomposition_determinant_3.local_relation_at_prime at h_measure_bound_3
  rw [← h.e_commutes_with_matrix_map, Ext.toF_scalar_identity_matrix, h.scalar_matrix_map_eq_submodule S h_a_le_l] at h_measure_bound_3
  have d_pow_d_pos := (h.A.approx_dual_basis p.1.P (h.e κ S)).1
  have hBs := h.localized_e_is_good p.1.P S
  have bound_monotone_exponent := sub_satisfies_two_properties (h.A.pl p.1.P).T h.ω hT hε hu (κ := κ)
  have h_upper_bound_10 := sub_satisfies_two_properties (h.A.pl p.1.P).T h.ω hT hε' hu' (κ := κ)
  have hcompl := sup_inf_complement_decomposition (h.A.pl p.1.P).T h.ω hT hε hu hu' (κ := κ)
  generalize h.A.conjugate_tau p.1.P (h.e κ S) = B at h_measure_bound_3 d_pow_d_pos hBs ⊢
  have rel_scalar_subobject : (h.A.pl p.1.P).T.rel B (scalar_matrix_subobject_map (h.A.pl p.1.P).T h.ω a B) =
      (f : ℝ≥0∞) * ENNReal.ofReal (finite_strict_complete_distance.theta_log_map S) := h_measure_bound_3
  have h_inf_mem_3 : B ⊓ u κ ∈ (h.A.pl p.1.P).T.C (κ × h.D) := Sublattice.inf_mem d_pow_d_pos.1 bound_monotone_exponent.1.1
  have h_inf_mem : B ⊓ u' κ ∈ (h.A.pl p.1.P).T.C (κ × h.D) := Sublattice.inf_mem d_pow_d_pos.1 h_upper_bound_10.1.1
  have dual_basis_combined : (h.A.pl p.1.P).T.is_admissible_sub (B ⊓ u κ) := d_pow_d_pos.good_map_inter bound_monotone_exponent.1
  have hX : scalar_matrix_subobject_map (h.A.pl p.1.P).T h.ω a (B ⊓ u κ) = (h.A.pl p.1.P).T.nat_poly_bound_growth_bound_predicates 1 (B ⊓ u κ) := by
    have e := valuation_identity_at_prime (h.A.pl p.1.P).T h.ω hT hε p.1.ker_2 reduction_data.val reduction_data.val_residue_exists reduction_data.val_eq_one_4 epsilon_minus_one_mem hε0 hu
      (B ⊓ u κ) h_inf_mem_3 (is_good_submodule_inf hBs bound_monotone_exponent.2) 0
      (by rw [neg_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity bound_monotone_exponent.1.1]; exact inf_le_right) a ha0
    rw [e, hva, Nat.cast_one]
  have hY : scalar_matrix_subobject_map (h.A.pl p.1.P).T h.ω a (B ⊓ u' κ) = B ⊓ u' κ :=
    valuation_identity_unit_at_prime (h.A.pl p.1.P).T h.ω hT hε p.1.ker_2 epsilon_minus_one_mem hε0 hu' (B ⊓ u' κ) h_inf_mem
      (is_good_submodule_inf hBs h_upper_bound_10.2) 0 (by rw [neg_zero, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_upper_bound_10.1.1]; exact inf_le_right) a deriv_at_zero_hyp
  have hsplit := decomposition_via_complementary (h.A.pl p.1.P).T h.ω hT hε hu hu' B d_pow_d_pos.1 hBs d_pow_d_pos.2.1
  have is_unit_preserved_under_ring_map : scalar_matrix_subobject_map (h.A.pl p.1.P).T h.ω a B = (h.A.pl p.1.P).T.nat_poly_bound_growth_bound_predicates 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) := by
    have e : scalar_matrix_subobject_map (h.A.pl p.1.P).T h.ω a ((B ⊓ u κ) ⊔ (B ⊓ u' κ)) =
        scalar_matrix_subobject_map (h.A.pl p.1.P).T h.ω a (B ⊓ u κ) ⊔ scalar_matrix_subobject_map (h.A.pl p.1.P).T h.ω a (B ⊓ u' κ) :=
      matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity _ _ _
    rw [← hsplit, hX, hY] at e
    exact e
  rw [is_unit_preserved_under_ring_map] at rel_scalar_subobject
  have poly_bound_4 : (h.A.pl p.1.P).T.nat_poly_bound_growth_bound_predicates 1 (B ⊓ u κ) ≤ B ⊓ u κ :=
    (h.A.pl p.1.P).T.infl_bound_via 1 zero_le_one _ h_inf_mem_3
  have h_mem_span_pair : (h.A.pl p.1.P).T.nat_poly_bound_growth_bound_predicates 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) ∈ (h.A.pl p.1.P).T.C (κ × h.D) :=
    Sublattice.sup_mem ((h.A.pl p.1.P).T.power_in_span 1 _ h_inf_mem_3) h_inf_mem
  have scalar_stability : stable_under_scalars (h.A.pl p.1.P).T h.ω ((h.A.pl p.1.P).T.nat_poly_bound_growth_bound_predicates 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) := by
    rw [← is_unit_preserved_under_ring_map]
    exact is_good_submodule_matrix_map _ hBs
  have power_bound_4 : (h.A.pl p.1.P).T.nat_poly_bound_growth_bound_predicates 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ) ≤ (h.A.pl p.1.P).T.o.pow (κ × h.D) :=
    (sup_le (poly_bound_4.trans inf_le_left) inf_le_left).trans d_pow_d_pos.2.1
  have hrel := rel_additive_decomposition_field_valuation_galois (h.A.pl p.1.P).T h.ω hT hε hu hu' B _ d_pow_d_pos.1 hBs d_pow_d_pos.2.1 h_mem_span_pair scalar_stability power_bound_4
  have hm1 : ((h.A.pl p.1.P).T.nat_poly_bound_growth_bound_predicates 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) ⊓ u κ = (h.A.pl p.1.P).T.nat_poly_bound_growth_bound_predicates 1 (B ⊓ u κ) := by
    rw [sup_inf_assoc_of_le _ (poly_bound_4.trans inf_le_right)]
    have e : B ⊓ u' κ ⊓ u κ = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
    rw [e, sup_bot_eq]
  have exponential_inverse_for_level_two : ((h.A.pl p.1.P).T.nat_poly_bound_growth_bound_predicates 1 (B ⊓ u κ) ⊔ (B ⊓ u' κ)) ⊓ u' κ = B ⊓ u' κ := by
    rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right]
    have e : (h.A.pl p.1.P).T.nat_poly_bound_growth_bound_predicates 1 (B ⊓ u κ) ⊓ u' κ = ⊥ := by
      rw [eq_bot_iff, ← hcompl.2]
      exact le_inf (inf_le_left.trans (poly_bound_4.trans inf_le_right)) inf_le_right
    rw [e, sup_bot_eq]
  rw [hm1, exponential_inverse_for_level_two, ultrafilter_limit_completeness.rel_self_zero_ultrafilter_limit_completeness, add_zero] at hrel
  have hcong : (h.A.pl p.1.P).T.rel (B ⊓ u κ) ((h.A.pl p.1.P).T.nat_poly_bound_growth_bound_predicates 1 (u κ)) =
      (h.A.pl p.1.P).T.rel (B ⊓ u κ) ((h.A.pl p.1.P).T.nat_poly_bound_growth_bound_predicates 1 (B ⊓ u κ)) := by
    apply ultrafilter_limit_completeness.rel_meet_congr
    rw [inf_eq_right.2 poly_bound_4]
    apply le_antisymm
    · rw [← dual_basis_combined.2.2 1 zero_le_one]
      exact inf_le_inf_left _ ((ring_like_structure_on_relation.strict_mono_iff 1 bound_monotone_exponent.1.1 ring_like_structure_on_relation.pow_in_class).2 bound_monotone_exponent.1.2.1)
    · exact le_inf poly_bound_4 ((ring_like_structure_on_relation.strict_mono_iff 1 h_inf_mem_3 bound_monotone_exponent.1.1).2 inf_le_right)
  rw [hcong, ← hrel, rel_scalar_subobject, ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast]

end additive_combinatorics_sieve.Field.padic_valuation_norm_relation
