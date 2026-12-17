module
public import Proofs.torsion_subgroup_construction
public import Proofs.scalar_matrix_trace_identities
public import Proofs.lattice_map_properties
public import Proofs.embeddings_frobenius_kernel
public import Proofs.lattice_sublattice_norm
public import Proofs.kernel_fiber_multiplicity
public import Proofs.padic_subobject_congruence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field.field_map_iso_compat_2
open entropy_decomposition_determinant additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : transcendental_witness L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (reduction_data : field_reduction_structure (h.A.pl p.1.P).T h.ω p.1.P p.1.ker_2 u f)

theorem field_map_iso_compat (ε : ℕ → 𝓞 L) (hε : telescoping_sequence p.1.P ε) (epsilon_minus_one_mem : ∀ N : ℕ, ε N - 1 ∈ p.1.ker_2 ^ N)
    (hε0 : ∀ (N : ℕ) (h_prime_ideal_2 : Ideal (𝓞 L)), h_prime_ideal_2.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_prime_ideal_2 → h_prime_ideal_2 ≠ p.1.ker_2 →
      ε N ∈ h_prime_ideal_2 ^ N)
    (hu : coherent_subobject_family (h.A.pl p.1.P).T h.ω ε u) (hu' : coherent_subobject_family (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.ker_2) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    finite_strict_complete_distance.theta_log_map (M := (h.A.res p.1.P).M) ((h.reduce_submodule_mod_p_field_valuation_galois p.1.ι S).map (t.map p.1.ι)) =
      reduction_data.T'.rank_in_subset (reduction_data.iso κ' (((reduction_data.iso κ).symm (h.def_torsion_subgroup p reduction_data S)).map t)) := by
  classical
  have hfin : Finite (𝓞 L →+* algebraic_closure_zmod p.1.P) := by
    apply Nat.finite_of_card_ne_zero
    rw [card_all_embeddings_equals_degree (L := L) (p.1.P : ℕ) p.2]
    exact Module.finrank_pos.ne'
  letI : Fintype (𝓞 L →+* algebraic_closure_zmod p.1.P) := Fintype.ofFinite _
  have hsum := h.sum_trace_reduction_identity p.2 Finset.univ (fun ι => Finset.mem_univ ι) (ε 1 • t) S
  have hres := additive_combinatorics_sieve.red_eq_pl (A := h.A) p.1.P (at_4 h.ω (ε 1 • t)) (h.e κ S)
  have scaled_eval_bound := additive_combinatorics_sieve.Field.scalar_matrix_subobject_padic.volume_scaling_by_degree h p reduction_data ε hε epsilon_minus_one_mem hε0 hu hu' hcard t S
  have log_height_bound_2 : ∀ ι : 𝓞 L →+* algebraic_closure_zmod p.1.P,
      finite_strict_complete_distance.theta_log_map (M := (h.A.res p.1.P).M) ((h.reduce_submodule_mod_p_field_valuation_galois ι S).map ((ε 1 • t).map ι)) =
        if RingHom.ker ι = RingHom.ker p.1.ι then
          finite_strict_complete_distance.theta_log_map (M := (h.A.res p.1.P).M) ((h.reduce_submodule_mod_p_field_valuation_galois ι S).map (t.map ι)) else 0 := by
    intro ι
    split_ifs with hk
    · have house_one_le_one_house_function_and_theta_polynomials : ι (ε 1) = 1 := by
        have h1 : ε 1 - 1 ∈ RingHom.ker ι := by
          rw [hk]
          have h2 := epsilon_minus_one_mem 1
          rw [pow_one] at h2
          exact h2
        rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h1
      have hm : (ε 1 • t).map ι = t.map ι := by
        ext i j
        simp [Matrix.map_apply, Matrix.smul_apply, house_one_le_one_house_function_and_theta_polynomials]
      rw [hm]
    · have house_zero_eq_zero_house_function_and_theta_polynomials : ι (ε 1) = 0 := by
        have h0 := hε0 1 (RingHom.ker ι) (RingHom.ker_isPrime ι) (prime_in_ker ι) hk
        rwa [pow_one, RingHom.mem_ker] at h0
      have hm : (ε 1 • t).map ι = 0 := by
        ext i j
        simp [Matrix.map_apply, Matrix.smul_apply, house_zero_eq_zero_house_function_and_theta_polynomials]
      rw [hm, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_zero_eq_bot]
      exact finite_strict_complete_distance.rank_bot_zero
  have h_stability := additive_combinatorics_sieve.Field.kernel_fiber_multiplicity.kernel_fiber_sum_equals_multiplicity Finset.univ (fun ι => Finset.mem_univ ι) p.1.ι hcard
    (fun ι => finite_strict_complete_distance.theta_log_map (M := (h.A.res p.1.P).M) ((h.reduce_submodule_mod_p_field_valuation_galois ι S).map (t.map ι)))
    (fun ι₁ ι₂ h12 => h.frobenius_trace_invariance ι₁ ι₂ h12 t S)
  rw [Finset.sum_filter] at h_stability
  simp_rw [← log_height_bound_2] at h_stability
  have v_le_bound_expr : (f : ℝ) * finite_strict_complete_distance.theta_log_map (M := (h.A.res p.1.P).M) ((h.reduce_submodule_mod_p_field_valuation_galois p.1.ι S).map (t.map p.1.ι)) =
      (f : ℝ) * reduction_data.T'.rank_in_subset (reduction_data.iso κ' (((reduction_data.iso κ).symm (h.def_torsion_subgroup p reduction_data S)).map t)) := by
    rw [← h_stability, hsum, ← scaled_eval_bound]
    exact hres
  have hf : (f : ℝ) ≠ 0 := by
    intro rational_in_zmultiples_implies_zero
    have h_equiv_eq : f = 0 := by exact_mod_cast rational_in_zmultiples_implies_zero
    rw [h_equiv_eq, pow_zero] at hcard
    have hsub := (Nat.card_eq_one_iff_unique.mp hcard).1
    rw [Ideal.Quotient.subsingleton_iff] at hsub
    have h1 : (1 : 𝓞 L) ∈ p.1.ker_2 := hsub ▸ Submodule.mem_top
    simp [Pair.ker_2, RingHom.mem_ker] at h1
  exact mul_left_cancel₀ hf v_le_bound_expr

end additive_combinatorics_sieve.Field.field_map_iso_compat_2
