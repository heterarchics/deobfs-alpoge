module
public import Proofs.substitution_finite_cover

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.bounded_model_framework MvPolynomial NumberField

namespace auxiliary_bounds_and_large_sieve

theorem log_abs_bound {x : ℤ} {X b : ℕ} (hX : 1 ≤ X) (h : x.natAbs ≤ X ^ b) : negation_vector x ≤ b * Real.log X := by
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (Nat.one_le_cast.2 hX)) ?_)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h

theorem large_sieve_main_theorem_auxiliary_bounds_and_large_sieve (hT : substitution_preserves_evaluation_algebraic_height_bounds_5_3) {γ Φ B : Type} {s : ℕ} {𝓖 : auxiliary_structure_system_frame γ s Φ B} {c : γ → ℤ}
    {𝓜 : auxiliary_structure_system_frame Empty s Φ B} (hs : structure_equivalence_under_substitution 𝓖 c 𝓜) {X b κ m J₀ Q N : ℕ} (hc : ∀ g, (c g).natAbs ≤ X ^ b) (hX : 2 ≤ X)
    (hV : minimal_polynomial_auxiliary_condition 𝓖 b κ m J₀ Q) (hN : 2 * (J₀ + Q * b ^ 2) ≤ N) {J : ℝ} (left_kernel_of_one_minus_eps : N * Real.log X ≤ J) {t : Fin s → ℚ}
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {ϑ : L} {w : Nat.Primes → well_typed_assignment L} {β : Nat.Primes → B}
    {τ : L →+* ℂ} {βi : B} (hat : good_polynomial_condition_algebraic_height_bounds_5 𝓜 b t L ϑ) (ht : ∀ i, Height.logHeight₁ (t i) ≤ b * J)
    (hw : ∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i, valuation_rigid_element_core_diophantine_approximation (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i))))
    (hsum : J / b ≤ (∑ᶠ q : Nat.Primes, (normalized_valuation_ratio_core_diophantine_approximation (w q) q (𝓜.val Empty.elim t ϑ (𝓜.lattice_elem_from_scalars (β q))) -
        𝓜.sqrt_expression_nr Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) - Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.lattice_elem_from_scalars βi))‖) :
    uniform_shift_bound_section_bundle_quotient κ m J t := by
  obtain ⟨hH, hP, complex_sign_to_zmod2⟩ := hT 𝓖 c 𝓜 hs
  obtain ⟨-, hfr, -, -, -, -, -, hph⟩ := hs.tree
  have q_times_H1_times_exp_le_H1_pi : 1 / 2 ≤ Real.log X :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (by exact_mod_cast hX))
  have relative_measure_of_cell_submodule : 0 ≤ Real.log X := by linarith
  have hN' : (2 * (J₀ + Q * b ^ 2) : ℝ) * Real.log X ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) relative_measure_of_cell_submodule).trans left_kernel_of_one_minus_eps
  have a1 : (J₀ : ℝ) * (1 / 2) ≤ J₀ * Real.log X := mul_le_mul_of_nonneg_left q_times_H1_times_exp_le_H1_pi (Nat.cast_nonneg _)
  have a2 : (Q * b ^ 2 : ℝ) * (1 / 2) ≤ Q * b ^ 2 * Real.log X := mul_le_mul_of_nonneg_left q_times_H1_times_exp_le_H1_pi (by positivity)
  have a3 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have a_le_t_minus_invR_times_J_with_Q : (0 : ℝ) ≤ Q * b ^ 2 := by positivity
  have vandermonde_and_nonvanishing : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have tower_function_growth_tower_construction : (b : ℝ) ≤ b ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero b
  have root : eval_mod_p c (fun i => (t i : L)) ϑ 𝓖.W = 0 := by
    have := hat.root
    rwa [eval_mod_p, Polynomial.eval₂_eq_eval_map, ← (hP L _).2.1, ← Polynomial.eval₂_eq_eval_map] at this
  refine hV J c t b.factorial (by linarith) (fun g => ?_) (hH hat.main_gen_properties) ht ((hP ℚ t).1 ▸ hat.ne)
    (fun f => (hP ℚ t).2.2 f ▸ hat.sep f) (Int.natCast_ne_zero.2 b.factorial_ne_zero) ?_ L ϑ w β τ βi hat.card
    ((hP L _).2.1 ▸ hat.split.1) (fun f => (hP L _).2.2 f ▸ hat.split.2 f) root (fun q => ⟨(hw q).1, fun h i => ?_⟩) ?_
  · have := mul_le_mul_of_nonneg_left ((log_abs_bound (by omega) (hc g)).trans (mul_le_mul_of_nonneg_right tower_function_growth_tower_construction relative_measure_of_cell_submodule)) vandermonde_and_nonvanishing
    linarith
  · have h₁ : negation_vector (b.factorial : ℤ) ≤ b * Real.log (b + 1 : ℕ) :=
      log_abs_bound (Nat.succ_pos b) (b.factorial_le_pow.trans (Nat.pow_le_pow_left b.le_succ b))
    have h₂ : Real.log (b + 1 : ℕ) ≤ b := by
      simpa using Real.log_le_sub_one_of_pos (x := (b + 1 : ℕ)) (by positivity)
    have := mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg b))) vandermonde_and_nonvanishing
    linarith
  · rw [complex_sign_to_zmod2, hfr]
    exact (hw q).2 (not_le.1 fun hq => h (Int.natCast_dvd_natCast.2 (q.2.dvd_factorial.2 hq))) i
  · simpa only [auxiliary_structure_system_frame.sqrt_expression_nr, complex_sign_to_zmod2, hfr, hph] using hsum

theorem inverse_bounded {I : Type} [Finite I] (f : I → ℕ) : ∃ N, ∀ i, f i ≤ N :=
  (Set.finite_range f).bddAbove.imp fun _ h i => h ⟨i, rfl⟩

end auxiliary_bounds_and_large_sieve
open auxiliary_bounds_and_large_sieve

theorem main_consequence_proposition_alias : main_consequence_proposition := by
  intro hT hG hV d
  choose 𝒢 fin _ cover using fun (b s : ℕ) (S : Finset (Frame d s)) => hG (frame_index_type_algebraic_height_bounds_5 d s S) S s b
  have : ∀ b s S, Finite (𝒢 b s S) := fun b s S => (fin b s S).to_subtype
  choose κ J₀ Q hQ using fun (b : ℕ) (i : Σ (s : Fin d) (S : Finset (Frame d (s + 1))), 𝒢 (b + 1) (s + 1) S) =>
    hV _ _ _ _ i.2.2.1 (b + 1) (Nat.succ_pos _) b.succ_pos
  choose sum_lo_sq_times h_comp_cond using fun b => inverse_bounded (κ b)
  choose geometric_bound_sequence h_height_error_eq using fun b m => inverse_bounded fun i => 2 * (J₀ b i m + Q b i m * (b + 1) ^ 2)
  refine ⟨fun b => sum_lo_sq_times (b - 1), fun b => geometric_bound_sequence (b - 1), fun G h_alg_map_mem s S 𝓜 X b m J t L _ _ _ ϑ w β τ βi hs theorem_aux hdb hX aeval_homogeneous_scaling_span_integrality_transcendence left_kernel_of_one_minus_eps hat
    ht hw hsum => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨𝓖, h_cover_5, c, homogeneous_submodule_as_span, hc⟩ := cover _ _ S X 𝓜 aeval_homogeneous_scaling_span_integrality_transcendence
  obtain ⟨H, H0, lattice_reindexing_linear_maps, matrix_degree_bounds_and_growth⟩ := large_sieve_main_theorem_auxiliary_bounds_and_large_sieve hT homogeneous_submodule_as_span hc hX (hQ b ⟨⟨s, theorem_aux⟩, S, 𝓖, h_cover_5⟩ m)
    (h_height_error_eq b m ⟨⟨s, theorem_aux⟩, S, 𝓖, h_cover_5⟩) left_kernel_of_one_minus_eps hat ht hw hsum
  exact ⟨H, H0, ⟨lattice_reindexing_linear_maps.1.trans ((h_comp_cond b _).trans (h_alg_map_mem (b + 1))), lattice_reindexing_linear_maps.2⟩, matrix_degree_bounds_and_growth⟩

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
