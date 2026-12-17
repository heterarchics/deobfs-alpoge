module

public import Proofs.independent_bilinear_bounds
public import Proofs.additive_combination_sieve
public import Proofs.probabilistic_independence_bounds_5

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

variable (w : main_construction_data_additive_combinatorics_sieve)

def mk_support_from_family (Ps : Finset Nat.Primes) (x : Nat.Primes → w.A.M.F) : matroid_structure_entropy_decomposition_determinant_3.geometric_data w.A :=
  ⟨Ps, fun P => (w.A.pl P).base_point (x P), fun P => ((w.A.pl P).g_lipschitz_and_bilinear_bound (x P) 0).2.1⟩

theorem support_approximation_bound {N : ℕ} (hN : 1 ≤ N) (Ps : Finset Nat.Primes) (ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data w.A) (hν : ν.supp = Ps)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (γ ϱ : Nat.Primes → ℝ) (rho_pos_3 : ∀ P ∈ Ps, 0 ≤ ϱ P)
    (b y : Fin N → w.A.M.F) (hy : ∀ i, IsRat w.d (y i) R D)
    (hyb : dist (span_of_finset_pairwise Finset.univ y) (span_of_finset_pairwise Finset.univ b) ≤ √N * ε')
    (hb : norm_from_origin (span_of_finset_pairwise Finset.univ b) ≤ √N * ζ)
    (x : Nat.Primes → w.A.M.F) (hx0 : ∀ P, (x P).step_mean = 0)
    (hxb : ∀ P ∈ Ps, ∀ i, γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).base_point (x P)))
    (hxn : ∀ P ∈ Ps, norm_from_origin (x P) ≤ 3 * N * ϱ P)
    (scale_step_eq : ∀ P ∈ Ps, dist ((w.A.pl P).base_point (x P)) (ν.n P) ≤ ϱ P) :
    let S : ℝ := N * (R + 2)
    let error_term_def : ℝ := N * 2000 * S * Real.log (2 * S / δ)
    ∃ v : w.A.M.F, IsRat w.d v (2 * S) (N * D + error_term_def) ∧
      dist v (span_of_finset_pairwise Finset.univ b) ≤ √N * ε' + 4 * N * δ ∧
      w.d.corrected_integral_def ν v ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) + error_term_def := by
  intro S error_term_def
  obtain ⟨v, eval_eq_value, h_val_lt_one_6, h_denominator_one⟩ := rational_approximation_finset_field_galois_approximation w (s := (Finset.univ : Finset (Fin N))) (N := N) (by simp) y
    (fun i _ => (hy i).mean) (R := R) (δ := δ) (S := S) (E := 4 * N * δ) (fun _ => D) (fun _ => 0)
    (fun i _ => ⟨y i, hy i, by simp⟩) hδ hδ1 hR rfl (by simp)
  have h_sum_eq_9 : ∑ _i ∈ (Finset.univ : Finset (Fin N)), D = N * D := by simp
  refine ⟨v, ?_, ?_, ?_⟩
  · simpa [h_sum_eq_9] using eval_eq_value
  · calc dist v (span_of_finset_pairwise Finset.univ b)
        ≤ dist v (span_of_finset_pairwise Finset.univ y) + dist (span_of_finset_pairwise Finset.univ y) (span_of_finset_pairwise Finset.univ b) := dist_triangle _ _ _
      _ ≤ 4 * N * δ + √N * ε' := add_le_add h_val_lt_one_6 hyb
      _ = √N * ε' + 4 * N * δ := by ring
  · have v_none_eq_x : norm_from_origin v ≤ √N * ε' + 4 * N * δ + √N * ζ := by
      have h1 : dist v 0 ≤ dist v (span_of_finset_pairwise Finset.univ b) + dist (span_of_finset_pairwise Finset.univ b) 0 := dist_triangle _ _ _
      have h2 : dist v (span_of_finset_pairwise Finset.univ b) ≤ dist v (span_of_finset_pairwise Finset.univ y) + dist (span_of_finset_pairwise Finset.univ y) (span_of_finset_pairwise Finset.univ b) :=
        dist_triangle _ _ _
      show dist v 0 ≤ _
      have hb' : dist (span_of_finset_pairwise Finset.univ b) 0 ≤ √N * ζ := hb
      linarith
    have h1 := h_denominator_one (mk_support_from_family w Ps x)
    have cons_le_sum_pairs : v.step_mean = 0 := eval_eq_value.mean
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h_delta_nonneg_3 : 0 ≤ δ := hδ.le
    have hP : ∀ P ∈ Ps,
        Real.log P * (w.A.pl P).b v ((w.A.pl P).base_point (x P)) - Real.log P * (w.A.pl P).b v (ν.n P)
          - ∑ i, Real.log P * (w.A.pl P).b (y i) ((w.A.pl P).base_point (x P))
          + 4 * N * δ * (Real.log P * norm_from_origin (x P))
        ≤ -(Real.log P * (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P)) := by
      intro P hPs
      have hl : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast (P.2.one_lt).le)
      have hlip := b_lipschitz_in_n_additive_combinatorics_sieve (w.A.pl P) cons_le_sum_pairs ((w.A.pl P).g_lipschitz_and_bilinear_bound (x P) 0).2.1 (ν.lub_value P)
      have h_kernel_cond := rho_pos_3 P hPs
      have hac : (w.A.pl P).b v ((w.A.pl P).base_point (x P)) - (w.A.pl P).b v (ν.n P)
          ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P := by
        have := (abs_le.mp hlip).2
        have h3 : norm_from_origin v * dist ((w.A.pl P).base_point (x P)) (ν.n P) ≤ (√N * ε' + 4 * N * δ + √N * ζ) * ϱ P :=
          mul_le_mul v_none_eq_x (scale_step_eq P hPs) dist_nonneg (le_trans (norm_nonneg_normed_cone_structure_3 v) v_none_eq_x)
        linarith
      have unique_derivation_implies_homogeneous_irreducibility : (N : ℝ) * (γ P - ε' * ϱ P) ≤ ∑ i, (w.A.pl P).b (y i) ((w.A.pl P).base_point (x P)) := by
        have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => hxb P hPs i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
        linarith
      have hxs : 4 * N * δ * norm_from_origin (x P) ≤ 4 * N * δ * (3 * N * ϱ P) :=
        mul_le_mul_of_nonneg_left (hxn P hPs) (by positivity)
      have hsq : √N * (ε' + ζ) = √N * ε' + √N * ζ := by ring
      have hNN : (N : ℝ) * δ * ϱ P ≤ N ^ 2 * δ * ϱ P := by
        have : (N : ℝ) ≤ N ^ 2 := by nlinarith
        have h0 : 0 ≤ δ * ϱ P := mul_nonneg h_delta_nonneg_3 h_kernel_cond
        nlinarith
      have commutator_in_r : (w.A.pl P).b v ((w.A.pl P).base_point (x P)) - (w.A.pl P).b v (ν.n P)
          - ∑ i, (w.A.pl P).b (y i) ((w.A.pl P).base_point (x P)) + 4 * N * δ * norm_from_origin (x P)
          + (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) ≤ 0 := by
        nlinarith
      have := mul_nonpos_of_nonneg_of_nonpos hl commutator_in_r
      rw [← Finset.mul_sum]
      linarith [this]
    have hsum := Finset.sum_le_sum hP
    simp only [entropy_structure.corrected_integral_def, field_element_sum, weighted_log_distance, mk_support_from_family] at h1
    rw [entropy_structure.corrected_integral_def, hν]
    have le_mul_of_one : ∀ P, dist ((w.A.pl P).base_point (x P)) filtration_data_field_galois_approximation.o = norm_from_origin (x P) := fun P => by
      rw [(w.A.pl P).dist_projection_to_origin_eq_norm (x P), zero_component_implies_identity_additive_combinatorics_sieve (hx0 P)]
    simp only [le_mul_of_one] at h1
    have hswap : ∑ i : Fin N, (D - ∑ P ∈ Ps, Real.log P * (w.A.pl P).b (y i) ((w.A.pl P).base_point (x P)))
        = N * D - ∑ P ∈ Ps, ∑ i, Real.log P * (w.A.pl P).b (y i) ((w.A.pl P).base_point (x P)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_comm]; simp
    rw [hswap] at h1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_neg_distrib] at hsum
    linarith

end additive_combinatorics_sieve
