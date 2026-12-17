import Mathlib
import Proofs.germ_transcendence_foundation
import Proofs.alg_indep_transcendence
import Proofs.zero_set_factorization
import Proofs.sl2_matrix_divisibility

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.Z.fraction_ring_meromorphic

open abc_analytic_foundation (j_related_by_hecke j_invariant_of_algebraic_tau)

noncomputable section


theorem ev_invariant_under_A (h2f : finite_type_eventually_constant_prop) {β : Type} [Finite β] [Nonempty β] {Q : ℕ → β → Prop}
    (h : ∀ᶠ m in hyp, ∃ d, Q m d) : ∃ d, ∀ᶠ m in hyp, Q m d := by
  classical
  obtain ⟨b, hb⟩ := h2f β (fun m => if hm : ∃ d, Q m d then hm.choose else Classical.arbitrary β)
  refine ⟨b, (h.and hb).mono fun m hm => ?_⟩
  obtain ⟨hm1, exponential_inverse_for_level_two⟩ := hm
  rw [dif_pos hm1] at exponential_inverse_for_level_two
  exact exponential_inverse_for_level_two ▸ hm1.choose_spec

theorem eventually_exists_choice_function {β : Type} [Nonempty β] {Q : ℕ → β → Prop}
    (h : ∀ᶠ m in hyp, ∃ d, Q m d) : ∃ d : ℕ → β, ∀ᶠ m in hyp, Q m (d m) := by
  classical
  refine ⟨fun m => if hm : ∃ d, Q m d then hm.choose else Classical.arbitrary β,
    h.mono fun m hm => ?_⟩
  simp only [dif_pos hm]
  exact hm.choose_spec

abbrev galois_analytic_division_framework : Type := FractionRing matrix_entrywise_analytic_complex_structure_analytic_matrices

open Classical in
def toM (f : unit_interval → ℂ) : galois_analytic_division_framework := if h : f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices then algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices galois_analytic_division_framework ⟨f, h⟩ else 0

theorem to_fraction_ring_eq_algebra_map {f : unit_interval → ℂ} (h : f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) : toM f = algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices galois_analytic_division_framework ⟨f, h⟩ := by
  rw [toM, dif_pos h]

theorem to_fraction_ring_injective {f g : unit_interval → ℂ} (hf : f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) (hg : g ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) : toM f = toM g ↔ f = g := by
  rw [to_fraction_ring_eq_algebra_map hf, to_fraction_ring_eq_algebra_map hg]
  constructor
  · intro h
    exact congrArg Subtype.val (IsFractionRing.injective matrix_entrywise_analytic_complex_structure_analytic_matrices galois_analytic_division_framework h)
  · intro h
    subst h
    rfl

theorem to_fraction_ring_eq_zero_iff {f : unit_interval → ℂ} (hf : f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) : toM f = 0 ↔ f = 0 := by
  rw [to_fraction_ring_eq_algebra_map hf]
  constructor
  · intro h
    exact congrArg Subtype.val (IsFractionRing.injective matrix_entrywise_analytic_complex_structure_analytic_matrices galois_analytic_division_framework (h.trans (map_zero _).symm))
  · intro h
    subst h
    exact map_zero (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices galois_analytic_division_framework)

theorem constant_function_in_meromorphic_class (c : ℂ) : (fun _ : unit_interval => c) ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices := matrix_entrywise_analytic_complex_structure_analytic_matrices.algebraMap_mem c

theorem toM_of_constant_is_algebra_map (c : ℂ) : toM (fun _ => c) = algebraMap ℂ galois_analytic_division_framework c := by
  rw [to_fraction_ring_eq_algebra_map (constant_function_in_meromorphic_class c), IsScalarTower.algebraMap_apply ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices galois_analytic_division_framework]
  rfl

theorem toM_mul_is_mul {f g : unit_interval → ℂ} (hf : f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) (hg : g ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) : toM (f * g) = toM f * toM g := by
  rw [to_fraction_ring_eq_algebra_map hf, to_fraction_ring_eq_algebra_map hg, to_fraction_ring_eq_algebra_map (matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem hf hg), ← map_mul]
  rfl

theorem toM_add_is_add {f g : unit_interval → ℂ} (hf : f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) (hg : g ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) : toM (f + g) = toM f + toM g := by
  rw [to_fraction_ring_eq_algebra_map hf, to_fraction_ring_eq_algebra_map hg, to_fraction_ring_eq_algebra_map (matrix_entrywise_analytic_complex_structure_analytic_matrices.add_mem hf hg), ← map_add]
  rfl

theorem toM_sub_is_sub {f g : unit_interval → ℂ} (hf : f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) (hg : g ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) : toM (f - g) = toM f - toM g := by
  rw [to_fraction_ring_eq_algebra_map hf, to_fraction_ring_eq_algebra_map hg, to_fraction_ring_eq_algebra_map (matrix_entrywise_analytic_complex_structure_analytic_matrices.sub_mem hf hg), ← map_sub]
  rfl

theorem toM_pow_is_pow {f : unit_interval → ℂ} (hf : f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) (k : ℕ) : toM (f ^ k) = toM f ^ k := by
  rw [to_fraction_ring_eq_algebra_map hf, to_fraction_ring_eq_algebra_map (matrix_entrywise_analytic_complex_structure_analytic_matrices.pow_mem hf k), ← map_pow]
  rfl

theorem toM_eval_mv_polynomial {σ : Type} (P : MvPolynomial σ ℂ) (f : σ → unit_interval → ℂ) (hf : ∀ j, f j ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) :
    (fun s => MvPolynomial.eval (fun j => f j s) P) ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧
      MvPolynomial.eval₂ (algebraMap ℂ galois_analytic_division_framework) (fun j => toM (f j)) P =
        toM (fun s => MvPolynomial.eval (fun j => f j s) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.eval₂_C]
    exact ⟨constant_function_in_meromorphic_class a, (toM_of_constant_is_algebra_map a).symm⟩
  | add p q hp hq =>
    have e : (fun s => MvPolynomial.eval (fun j => f j s) (p + q)) =
        (fun s => MvPolynomial.eval (fun j => f j s) p) +
          (fun s => MvPolynomial.eval (fun j => f j s) q) := by
      funext s
      simp
    rw [e, MvPolynomial.eval₂_add, hp.2, hq.2, toM_add_is_add hp.1 hq.1]
    exact ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.add_mem hp.1 hq.1, rfl⟩
  | mul_X p j hp =>
    have e : (fun s => MvPolynomial.eval (fun j => f j s) (p * MvPolynomial.X j)) =
        (fun s => MvPolynomial.eval (fun j => f j s) p) * f j := by
      funext s
      simp
    rw [e, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp.2, toM_mul_is_mul hp.1 (hf j)]
    exact ⟨matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem hp.1 (hf j), rfl⟩

theorem eval2_seq_commutes {β : Type} [CommRing β] {σ : Type} (P : MvPolynomial σ ℂ) (f : ℂ →+* β)
    (g : ℂ →+* ideal_geometry_conjectures.Z.germ_abbrev β) (hg : ∀ a, g a = ((fun _ => f a : ℕ → β) : ideal_geometry_conjectures.Z.germ_abbrev β)) (u : ℕ → σ → β) :
    MvPolynomial.eval₂ g (fun j => ((fun m => u m j : ℕ → β) : ideal_geometry_conjectures.Z.germ_abbrev β)) P =
      ((fun m => MvPolynomial.eval₂ f (u m) P : ℕ → β) : ideal_geometry_conjectures.Z.germ_abbrev β) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    exact hg a
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add, hp, hq]
    rfl
  | mul_X p j hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp]
    rfl

theorem seq_zero_iff_eventually_zero_fraction_ring_meromorphic {β : Type} [Zero β] (u : ℕ → β) :
    ((u : ℕ → β) : ideal_geometry_conjectures.Z.germ_abbrev β) = 0 ↔ ∀ᶠ m in hyp, u m = 0 := by
  rw [← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
  rfl

def eval_bivariate_to_mv {kappa_injective : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ kappa_injective) {n : ℕ} (i k : Fin n)
    (Ψ : Polynomial (Polynomial abc_analytic_foundation.algebraic_closure_Q_in_C)) : MvPolynomial (Fin n) kappa_injective :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom
    (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
    (MvPolynomial.X k) Ψ

theorem aeval_eval2_bivariate {kappa_injective : IntermediateField ℚ ℂ} (hQb : algebraicClosure ℚ ℂ ≤ kappa_injective) {n : ℕ}
    (i k : Fin n) (Ψ : Polynomial (Polynomial abc_analytic_foundation.algebraic_closure_Q_in_C)) (v : Fin n → ℂ) :
    MvPolynomial.aeval v (eval_bivariate_to_mv hQb i k Ψ) =
      Polynomial.evalEval (v i) (v k) (abc_analytic_foundation.C.double_polynomial_map abc_analytic_foundation.algebraic_closure_Q_in_C Ψ) := by
  have key : ((MvPolynomial.aeval v).toRingHom.comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
        (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
        (MvPolynomial.X k))) =
      (Polynomial.evalEvalRingHom (v i) (v k)).comp (abc_analytic_foundation.C.double_polynomial_map abc_analytic_foundation.algebraic_closure_Q_in_C) := by
    apply Polynomial.ringHom_ext
    · intro q
      have h2 : (((MvPolynomial.aeval v).toRingHom.comp
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom
            (MvPolynomial.C.comp (IntermediateField.inclusion hQb).toRingHom) (MvPolynomial.X i))
            (MvPolynomial.X k))).comp Polynomial.C) =
          (((Polynomial.evalEvalRingHom (v i) (v k)).comp (abc_analytic_foundation.C.double_polynomial_map abc_analytic_foundation.algebraic_closure_Q_in_C)).comp
            Polynomial.C) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [abc_analytic_foundation.C.double_polynomial_map]
        · simp [abc_analytic_foundation.C.double_polynomial_map]
      exact RingHom.congr_fun h2 q
    · simp [abc_analytic_foundation.C.double_polynomial_map]
  have := RingHom.congr_fun key Ψ
  simpa [eval_bivariate_to_mv, Polynomial.coe_evalEvalRingHom] using this

theorem relation_transfer_under_vanishing (valuation_bound_4 : abc_analytic_foundation.C.ring_hom_commutes) {kappa_injective : IntermediateField ℚ ℂ}
    (hQb : algebraicClosure ℚ ℂ ≤ kappa_injective) {n : ℕ} {ι : Type} [Nonempty ι] (p : ι → Fin n → ℂ)
    (q : Fin n → ℂ)
    (h : ∀ F : MvPolynomial (Fin n) kappa_injective, (∀ s, MvPolynomial.aeval (p s) F = 0) →
      MvPolynomial.aeval q F = 0)
    (N : ℕ) (i k : Fin n) (hN : ∀ s, j_related_by_hecke N (p s i) (p s k)) : j_related_by_hecke N (q i) (q k) := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd (hN (Classical.arbitrary ι)) (abc_analytic_foundation.no_hecke_zero _ _)
    · exact h0
  obtain ⟨r, Ψ, hΨ⟩ := valuation_bound_4 N hN1
  rw [hΨ]
  intro j
  have := h (eval_bivariate_to_mv hQb i k (Ψ j)) (fun s => by rw [aeval_eval2_bivariate]; exact (hΨ _ _).1 (hN s) j)
  rwa [aeval_eval2_bivariate] at this

theorem j_function_agreement {z : ℂ} (h : 0 < z.im) : ideal_geometry_conjectures.upper_half_part z = abc_analytic_foundation.upper_half_part z := by
  rw [ideal_geometry_conjectures.upper_half_part, dif_pos h, ← abc_analytic_foundation.j_invariant_coeq ⟨z, h⟩]

theorem index_type_uncountable_fraction_ring_meromorphic : ¬ (Set.univ : Set unit_interval).Countable := by
  rw [Set.countable_univ_iff]
  intro hc
  have h1 := Cardinal.mk_le_aleph0_iff.2 hc
  rw [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)] at h1
  exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)

theorem fractional_linear_relation_existence (b_norm_bound : zero_sets_countable) (left_kernel_of_one_minus_eps : abc_analytic_foundation.J.matrix_existence_from_relation) {f g : unit_interval → ℂ} (hf : f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) (hg : g ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices)
    (hfi : ∀ s, 0 < (f s).im) (hgi : ∀ s, 0 < (g s).im) (N : ℕ)
    (hN : ∀ s, j_related_by_hecke N (ideal_geometry_conjectures.upper_half_part (f s)) (ideal_geometry_conjectures.upper_half_part (g s))) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, 0 < M.det ∧
      ∀ s, (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) = g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ)) := by
  classical
  have hex : ∀ s, ∃ M : Matrix (Fin 2) (Fin 2) ℤ, abc_analytic_foundation.mobius_fixed_point M (f s) (g s) := fun s => by
    obtain ⟨M, -, -, hM⟩ := left_kernel_of_one_minus_eps N (f s) (g s) (hfi s) (hgi s)
      (by rw [← j_function_agreement (hfi s), ← j_function_agreement (hgi s)]; exact hN s)
    exact ⟨M, hM⟩
  choose Mf hMf using hex
  have last_component_5 : ∃ M, ¬ {s | Mf s = M}.Countable := by
    by_contra hcon
    push Not at hcon
    apply index_type_uncountable_fraction_ring_meromorphic
    have e : (Set.univ : Set unit_interval) = ⋃ M, {s | Mf s = M} := by
      ext s
      simp
    rw [e]
    have : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
      inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
    exact Set.countable_iUnion hcon
  obtain ⟨M, hM⟩ := last_component_5
  obtain ⟨s0, hs0⟩ : {s | Mf s = M}.Nonempty :=
    Set.nonempty_iff_ne_empty.2 (fun he => hM (he ▸ Set.countable_empty))
  refine ⟨M, ?_, ?_⟩
  · have h0 := (hMf s0).1
    rwa [show Mf s0 = M from hs0] at h0
  · let h : unit_interval → ℂ := fun s =>
      (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) - g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ))
    have hmem : h ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices :=
      matrix_entrywise_analytic_complex_structure_analytic_matrices.sub_mem (matrix_entrywise_analytic_complex_structure_analytic_matrices.add_mem (matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem (constant_function_in_meromorphic_class _) hf) (constant_function_in_meromorphic_class _))
        (matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem hg (matrix_entrywise_analytic_complex_structure_analytic_matrices.add_mem (matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem (constant_function_in_meromorphic_class _) hf) (constant_function_in_meromorphic_class _)))
    have hz : h = 0 := by
      by_contra kernel_nonzero
      refine hM (Set.Countable.mono (fun s hs => ?_) (b_norm_bound h hmem kernel_nonzero))
      have hs' : Mf s = M := hs
      have h1 := (hMf s).2
      rw [hs'] at h1
      show h s = 0
      simp only [h]
      rw [h1]
      ring
    intro s
    have h2 := congrFun hz s
    simp only [h, Pi.zero_apply] at h2
    exact sub_eq_zero.1 h2

theorem compose_preserves_meromorphic (h4 : asymptotic_height_bound) {f : unit_interval → ℂ} (hf : f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) (hfi : ∀ s, 0 < (f s).im) :
    (fun s => ideal_geometry_conjectures.upper_half_part (f s)) ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices := by
  obtain ⟨-, -, hQ, hR, existence_special_eigenvector, -⟩ := h4 f hf hfi
  have hQ' : (fun s => ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane)) ∈ analytic_functions_on_unit_interval := hQ
  have hR' : (fun s => ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane)) ∈ analytic_functions_on_unit_interval := hR
  obtain ⟨orbit_closure_filter, affine_theta_formula, hQe⟩ := hQ'
  obtain ⟨valuation_bound_condition_height_growth_bounds_2, h_ring, r_expression⟩ := hR'
  have kernel_nonzero : ∀ s : unit_interval, orbit_closure_filter s ^ 3 - valuation_bound_condition_height_growth_bounds_2 s ^ 2 ≠ 0 := fun s => by
    have hp := existence_special_eigenvector s
    simp only at hp
    have e1 : ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) = orbit_closure_filter s := hQe s
    have e2 : ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) = valuation_bound_condition_height_growth_bounds_2 s := r_expression s
    rw [← e1, ← e2]
    exact sub_ne_zero.2 hp.2.2.2.1
  change _ ∈ analytic_functions_on_unit_interval
  refine ⟨fun t => 1728 * orbit_closure_filter t ^ 3 / (orbit_closure_filter t ^ 3 - valuation_bound_condition_height_growth_bounds_2 t ^ 2), fun t ht => ?_, fun s => ?_⟩
  · have h1 : AnalyticAt ℝ (fun t => orbit_closure_filter t ^ 3) t := (affine_theta_formula t ht).pow 3
    have h2 : AnalyticAt ℝ (fun t => valuation_bound_condition_height_growth_bounds_2 t ^ 2) t := (h_ring t ht).pow 2
    exact (analyticAt_const.mul h1).div (h1.sub h2) (kernel_nonzero ⟨t, ht⟩)
  · have hp := existence_special_eigenvector s
    simp only [ideal_geometry_conjectures.append_five] at hp
    have e1 : ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) = orbit_closure_filter s := hQe s
    have e2 : ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) = valuation_bound_condition_height_growth_bounds_2 s := r_expression s
    show ideal_geometry_conjectures.upper_half_part (f s) = 1728 * orbit_closure_filter s ^ 3 / (orbit_closure_filter s ^ 3 - valuation_bound_condition_height_growth_bounds_2 s ^ 2)
    rw [← hp.2.2.2.2, e1, e2]

theorem trans_degree_bound_by_adjoin {C F : Type} [Field C] [Field F] [Algebra C F] (A B : Set F)
    (h : ∀ a ∈ A, a ∈ IntermediateField.adjoin C B) : ideal_geometry_conjectures.rank_in_subset C A ≤ B.encard := by
  have h1 := ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree.alg_indep_result_2_transcendence_degree_algebraic_union C F A B (fun a ha =>
    isAlgebraic_algebraMap (⟨a, h a ha⟩ : IntermediateField.adjoin C B))
  unfold ideal_geometry_conjectures.rank_in_subset at h1 ⊢
  calc (AlgebraicIndependent.matroid C F).eRk A
      ≤ (AlgebraicIndependent.matroid C F).eRk (A ∪ B) := Matroid.eRk_mono _ Set.subset_union_left
    _ = (AlgebraicIndependent.matroid C F).eRk B := h1
    _ ≤ B.encard := Matroid.eRk_le_encard _ _

theorem trans_degree_le_card {C F : Type} [Field C] [Field F] [Algebra C F] (A : Set F) :
    ideal_geometry_conjectures.rank_in_subset C A ≤ A.encard := Matroid.eRk_le_encard _ _


def q_parameter (f : unit_interval → ℂ) : unit_interval → ℂ := fun s => 2 * Real.pi * Complex.I * f s / 12

def lift_upper_half_plane (E : UpperHalfPlane → ℂ) (f : unit_interval → ℂ) : unit_interval → ℂ :=
  fun s => if h : 0 < (f s).im then E ⟨f s, h⟩ else 0

theorem lift_upper_half_plane_simplification (E : UpperHalfPlane → ℂ) {f : unit_interval → ℂ} (hfi : ∀ s, 0 < (f s).im) :
    lift_upper_half_plane E f = fun s => E ⟨f s, hfi s⟩ := by
  funext s
  simp only [lift_upper_half_plane, dif_pos (hfi s)]

theorem derivation_commutes_with_toM (zero_pos_def : Derivation ℂ galois_analytic_division_framework galois_analytic_division_framework)
    (algebra_map_prod : ∀ f : matrix_entrywise_analytic_complex_structure_analytic_matrices, ∃ g : matrix_entrywise_analytic_complex_structure_analytic_matrices, (g : unit_interval → ℂ) = dot_product_eval f ∧
      zero_pos_def (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices galois_analytic_division_framework f) = algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices galois_analytic_division_framework g) {f : unit_interval → ℂ} (hf : f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) :
    dot_product_eval f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧ zero_pos_def (toM f) = toM (dot_product_eval f) := by
  obtain ⟨g, hg1, hg2⟩ := algebra_map_prod ⟨f, hf⟩
  have hm : dot_product_eval f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices := hg1 ▸ g.2
  refine ⟨hm, ?_⟩
  rw [to_fraction_ring_eq_algebra_map hf, hg2, to_fraction_ring_eq_algebra_map hm]
  congr 1
  exact Subtype.ext hg1

theorem derivation_eisenstein_relations [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] (h4 : asymptotic_height_bound) (zero_pos_def : Derivation ℂ galois_analytic_division_framework galois_analytic_division_framework)
    (algebra_map_prod : ∀ f : matrix_entrywise_analytic_complex_structure_analytic_matrices, ∃ g : matrix_entrywise_analytic_complex_structure_analytic_matrices, (g : unit_interval → ℂ) = dot_product_eval f ∧
      zero_pos_def (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices galois_analytic_division_framework f) = algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices galois_analytic_division_framework g) {f : unit_interval → ℂ} (hf : f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices)
    (hfi : ∀ s, 0 < (f s).im) :
    q_parameter f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧
    zero_pos_def (toM (lift_upper_half_plane EisensteinSeries.E2 f)) = zero_pos_def (toM (q_parameter f)) *
      (toM (lift_upper_half_plane EisensteinSeries.E2 f) ^ 2 - toM (lift_upper_half_plane (⇑ModularForm.E₄) f)) ∧
    zero_pos_def (toM (lift_upper_half_plane (⇑ModularForm.E₄) f)) = zero_pos_def (toM (q_parameter f)) *
      (4 * (toM (lift_upper_half_plane EisensteinSeries.E2 f) * toM (lift_upper_half_plane (⇑ModularForm.E₄) f) -
        toM (lift_upper_half_plane (⇑ModularForm.E₆) f))) ∧
    zero_pos_def (toM (lift_upper_half_plane (⇑ModularForm.E₆) f)) = zero_pos_def (toM (q_parameter f)) *
      (6 * (toM (lift_upper_half_plane EisensteinSeries.E2 f) * toM (lift_upper_half_plane (⇑ModularForm.E₆) f) -
        toM (lift_upper_half_plane (⇑ModularForm.E₄) f) ^ 2)) ∧
    toM (lift_upper_half_plane (⇑ModularForm.E₄) f) ^ 3 - toM (lift_upper_half_plane (⇑ModularForm.E₆) f) ^ 2 ≠ 0 ∧
    toM (fun s => ideal_geometry_conjectures.upper_half_part (f s)) = 1728 * toM (lift_upper_half_plane (⇑ModularForm.E₄) f) ^ 3 /
      (toM (lift_upper_half_plane (⇑ModularForm.E₄) f) ^ 3 - toM (lift_upper_half_plane (⇑ModularForm.E₆) f) ^ 2) := by
  obtain ⟨ht, hP, hQ, hR, existence_special_eigenvector, -⟩ := h4 f hf hfi
  simp only [lift_upper_half_plane_simplification _ hfi]
  have ht' : q_parameter f ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices := ht
  set t0 : unit_interval → ℂ := q_parameter f with height_of_finite_family_nonneg
  set P0 : unit_interval → ℂ := fun s => EisensteinSeries.E2 ⟨f s, hfi s⟩ with hP0
  set Q_nonneg_diagonal : unit_interval → ℂ := fun s => ModularForm.E₄ (⟨f s, hfi s⟩ : UpperHalfPlane) with h_log_height_nonneg_2
  set pair_relation_def : unit_interval → ℂ := fun s => ModularForm.E₆ (⟨f s, hfi s⟩ : UpperHalfPlane) with r_nonneg
  have h_witt_cond : ∀ s, dot_product_eval P0 s = dot_product_eval t0 s * (P0 s ^ 2 - Q_nonneg_diagonal s) ∧
      dot_product_eval Q_nonneg_diagonal s = dot_product_eval t0 s * (4 * (P0 s * Q_nonneg_diagonal s - pair_relation_def s)) ∧
      dot_product_eval pair_relation_def s = dot_product_eval t0 s * (6 * (P0 s * pair_relation_def s - Q_nonneg_diagonal s ^ 2)) ∧ Q_nonneg_diagonal s ^ 3 ≠ pair_relation_def s ^ 2 ∧
      1728 * Q_nonneg_diagonal s ^ 3 / (Q_nonneg_diagonal s ^ 3 - pair_relation_def s ^ 2) = ideal_geometry_conjectures.upper_half_part (f s) := fun s => by
    have h := existence_special_eigenvector s
    simp only [ideal_geometry_conjectures.append_five] at h
    exact h
  obtain ⟨hdt, h_diff_det⟩ := derivation_commutes_with_toM zero_pos_def algebra_map_prod ht'
  obtain ⟨hdP, h_divisor⟩ := derivation_commutes_with_toM zero_pos_def algebra_map_prod hP
  obtain ⟨const_in_ideal, h_diff_on_aeval⟩ := derivation_commutes_with_toM zero_pos_def algebra_map_prod hQ
  obtain ⟨hdR, coproduct_pair_prop⟩ := derivation_commutes_with_toM zero_pos_def algebra_map_prod hR
  have eisenstein_e2 : dot_product_eval P0 = dot_product_eval t0 * (P0 ^ 2 - Q_nonneg_diagonal) := funext fun s => (h_witt_cond s).1
  have modular_e4 : dot_product_eval Q_nonneg_diagonal = dot_product_eval t0 * ((fun _ => (4 : ℂ)) * (P0 * Q_nonneg_diagonal - pair_relation_def)) :=
    funext fun s => (h_witt_cond s).2.1
  have modular_e6 : dot_product_eval pair_relation_def = dot_product_eval t0 * ((fun _ => (6 : ℂ)) * (P0 * pair_relation_def - Q_nonneg_diagonal ^ 2)) :=
    funext fun s => (h_witt_cond s).2.2.1
  have kernel_nonzero : Q_nonneg_diagonal ^ 3 - pair_relation_def ^ 2 ≠ 0 := by
    intro h
    have h1 := congrFun h ⟨1 / 2, by norm_num, by norm_num⟩
    exact (h_witt_cond _).2.2.2.1 (sub_eq_zero.1 h1)
  have hj := compose_preserves_meromorphic h4 hf hfi
  have hQR : Q_nonneg_diagonal ^ 3 - pair_relation_def ^ 2 ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices := matrix_entrywise_analytic_complex_structure_analytic_matrices.sub_mem (matrix_entrywise_analytic_complex_structure_analytic_matrices.pow_mem hQ 3) (matrix_entrywise_analytic_complex_structure_analytic_matrices.pow_mem hR 2)
  refine ⟨ht', ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_divisor, eisenstein_e2, toM_mul_is_mul hdt (matrix_entrywise_analytic_complex_structure_analytic_matrices.sub_mem (matrix_entrywise_analytic_complex_structure_analytic_matrices.pow_mem hP 2) hQ), toM_sub_is_sub (matrix_entrywise_analytic_complex_structure_analytic_matrices.pow_mem hP 2) hQ,
      toM_pow_is_pow hP, h_diff_det]
  · rw [h_diff_on_aeval, modular_e4, toM_mul_is_mul hdt (matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem (constant_function_in_meromorphic_class 4) (matrix_entrywise_analytic_complex_structure_analytic_matrices.sub_mem (matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem hP hQ) hR)),
      toM_mul_is_mul (constant_function_in_meromorphic_class 4) (matrix_entrywise_analytic_complex_structure_analytic_matrices.sub_mem (matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem hP hQ) hR), toM_of_constant_is_algebra_map,
      toM_sub_is_sub (matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem hP hQ) hR, toM_mul_is_mul hP hQ, h_diff_det, map_ofNat]
  · rw [coproduct_pair_prop, modular_e6, toM_mul_is_mul hdt (matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem (constant_function_in_meromorphic_class 6) (matrix_entrywise_analytic_complex_structure_analytic_matrices.sub_mem (matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem hP hR)
      (matrix_entrywise_analytic_complex_structure_analytic_matrices.pow_mem hQ 2))), toM_mul_is_mul (constant_function_in_meromorphic_class 6) (matrix_entrywise_analytic_complex_structure_analytic_matrices.sub_mem (matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem hP hR) (matrix_entrywise_analytic_complex_structure_analytic_matrices.pow_mem hQ 2)),
      toM_of_constant_is_algebra_map, toM_sub_is_sub (matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem hP hR) (matrix_entrywise_analytic_complex_structure_analytic_matrices.pow_mem hQ 2), toM_mul_is_mul hP hR, toM_pow_is_pow hQ, h_diff_det,
      map_ofNat]
  · rw [← toM_pow_is_pow hQ, ← toM_pow_is_pow hR, ← toM_sub_is_sub (matrix_entrywise_analytic_complex_structure_analytic_matrices.pow_mem hQ 3) (matrix_entrywise_analytic_complex_structure_analytic_matrices.pow_mem hR 2)]
    intro h
    exact kernel_nonzero ((to_fraction_ring_eq_zero_iff hQR).1 h)
  · have hne' : toM (Q_nonneg_diagonal ^ 3 - pair_relation_def ^ 2) ≠ 0 := fun h => kernel_nonzero ((to_fraction_ring_eq_zero_iff hQR).1 h)
    rw [← toM_pow_is_pow hQ, ← toM_pow_is_pow hR, ← toM_sub_is_sub (matrix_entrywise_analytic_complex_structure_analytic_matrices.pow_mem hQ 3) (matrix_entrywise_analytic_complex_structure_analytic_matrices.pow_mem hR 2), eq_div_iff hne',
      ← toM_mul_is_mul hj hQR, show (1728 : galois_analytic_division_framework) = algebraMap ℂ galois_analytic_division_framework 1728 from (map_ofNat _ _).symm,
      ← toM_of_constant_is_algebra_map, ← toM_mul_is_mul (constant_function_in_meromorphic_class _) (matrix_entrywise_analytic_complex_structure_analytic_matrices.pow_mem hQ 3),
      to_fraction_ring_injective (matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem hj hQR) (matrix_entrywise_analytic_complex_structure_analytic_matrices.mul_mem (constant_function_in_meromorphic_class _) (matrix_entrywise_analytic_complex_structure_analytic_matrices.pow_mem hQ 3))]
    funext s
    have h1 := (h_witt_cond s).2.2.2.2
    have h2 : Q_nonneg_diagonal s ^ 3 - pair_relation_def s ^ 2 ≠ 0 := sub_ne_zero.2 (h_witt_cond s).2.2.2.1
    show ideal_geometry_conjectures.upper_half_part (f s) * (Q_nonneg_diagonal s ^ 3 - pair_relation_def s ^ 2) = 1728 * Q_nonneg_diagonal s ^ 3
    rw [← h1, div_mul_cancel₀ _ h2]

section local_ring_existence

variable {n : ℕ}

def seq_toM (ζ : ℕ → Fin n → unit_interval → ℂ) (i : Fin n) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework :=
  ((fun m => toM (ζ m i) : ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework)
def seq_q_param_toM (ζ : ℕ → Fin n → unit_interval → ℂ) (i : Fin n) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework :=
  ((fun m => toM (q_parameter (ζ m i)) : ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework)
def seq_E2_toM (ζ : ℕ → Fin n → unit_interval → ℂ) (i : Fin n) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework :=
  ((fun m => toM (lift_upper_half_plane EisensteinSeries.E2 (ζ m i)) : ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework)
def seq_E4_toM (ζ : ℕ → Fin n → unit_interval → ℂ) (i : Fin n) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework :=
  ((fun m => toM (lift_upper_half_plane (⇑ModularForm.E₄) (ζ m i)) : ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework)
def seq_E6_toM (ζ : ℕ → Fin n → unit_interval → ℂ) (i : Fin n) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework :=
  ((fun m => toM (lift_upper_half_plane (⇑ModularForm.E₆) (ζ m i)) : ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework)
def shifted_power_bound (ζ : ℕ → Fin n → unit_interval → ℂ) (i : Fin n) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework :=
  ((fun m => toM (fun s => ideal_geometry_conjectures.upper_half_part (ζ m i s)) : ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework)

end local_ring_existence

theorem two_elements_not_algebraically_independent_fraction_ring_meromorphic {C F : Type} [Field C] [Field F] [Algebra C F] (u v : F)
    (h : ideal_geometry_conjectures.rank_in_subset C {u, v} ≤ 1) : ¬ AlgebraicIndependent C ![u, v] := by
  intro hind
  have huv : u ≠ v := by
    intro e
    have height_zero_one_bound_2 := hind.injective (show ![u, v] 0 = ![u, v] 1 by simp [e])
    exact absurd height_zero_one_bound_2 (by decide)
  have h1 : AlgebraicIndependent C (fun i : (Set.univ : Set (Fin 2)) => ![u, v] i) :=
    hind.comp (fun i : (Set.univ : Set (Fin 2)) => i.1) Subtype.val_injective
  have h2 := (ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree.alg_indep_matroid_comap_indep_iff (C := C) ![u, v] Set.univ).2 h1
  rw [Matroid.comap_indep_iff] at h2
  have e : ![u, v] '' Set.univ = {u, v} := by
    ext y
    simp [eq_comm]
    tauto
  rw [e] at h2
  have h3 := h2.1.eRk_eq_encard
  rw [Set.encard_pair huv] at h3
  unfold ideal_geometry_conjectures.rank_in_subset at h
  rw [h3] at h
  norm_num at h

theorem scalar_mul_preserves_algebraic_independence {C F : Type} [Field C] [Field F] [Algebra C F] (c : C) (hc : c ≠ 0) (u v : F)
    (h : AlgebraicIndependent C ![u, v]) :
    AlgebraicIndependent C ![algebraMap C F c * u, algebraMap C F c * v] := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  have key : MvPolynomial.aeval ![u, v]
      (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) p) = 0 := by
    rw [MvPolynomial.aeval_bind₁]
    have e : (fun i => MvPolynomial.aeval ![u, v] (MvPolynomial.C c * MvPolynomial.X i)) =
        ![algebraMap C F c * u, algebraMap C F c * v] := by
      funext j
      fin_cases j <;> simp
    rw [e]
    exact hp
  have h0 := h _ key
  have e : (fun j : Fin 2 => MvPolynomial.bind₁ (fun j => MvPolynomial.C c⁻¹ * MvPolynomial.X j)
      (MvPolynomial.C c * MvPolynomial.X j)) = MvPolynomial.X := by
    funext j
    rw [map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right, ← mul_assoc,
      ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
  have hp' : p = MvPolynomial.bind₁ (fun j => MvPolynomial.C c⁻¹ * MvPolynomial.X j)
      (MvPolynomial.bind₁ (fun j => MvPolynomial.C c * MvPolynomial.X j) p) := by
    rw [MvPolynomial.bind₁_bind₁, e, MvPolynomial.bind₁_X_left, AlgHom.id_apply]
  rw [hp', h0, map_zero]

theorem mv_polynomial_degree_of_le_sup (S : Finset (Fin 2 →₀ ℕ)) (c : (Fin 2 →₀ ℕ) → ℂ) (j : Fin 2) :
    (∑ s ∈ S, MvPolynomial.monomial s (c s)).degreeOf j ≤ S.sup (fun s => s j) := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro t ht
  have h1 := MvPolynomial.support_sum ht
  rw [Finset.mem_biUnion] at h1
  obtain ⟨s, hs, height_one_spectrum_of_maximal⟩ := h1
  have h2 := MvPolynomial.support_monomial_subset height_one_spectrum_of_maximal
  rw [Finset.mem_singleton] at h2
  subst h2
  exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s j) hs

theorem nonvanishing_monomial_approximation [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] (h2_applied : germ_polynomial_eventually_nonzero_prop) (w : ℕ → Fin 2 → galois_analytic_division_framework)
    (G : MvPolynomial (Fin 2) (ideal_geometry_conjectures.Z.germ_abbrev ℂ)) (hG : G ≠ 0)
    (h0 : MvPolynomial.eval₂ (germ_ring_hom_map (algebraMap ℂ galois_analytic_division_framework))
      (fun j => ((fun m => w m j : ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework)) G = 0) :
    ∃ c : (Fin 2 →₀ ℕ) → ℕ → ℂ, ∀ᶠ m in hyp,
      (∑ s ∈ G.support, MvPolynomial.monomial s (c s m)) ≠ 0 ∧
      MvPolynomial.eval₂ (algebraMap ℂ galois_analytic_division_framework) (w m)
        (∑ s ∈ G.support, MvPolynomial.monomial s (c s m)) = 0 := by
  have hrep : ∀ g : ideal_geometry_conjectures.Z.germ_abbrev ℂ, ∃ f : ℕ → ℂ, ((f : ℕ → ℂ) : ideal_geometry_conjectures.Z.germ_abbrev ℂ) = g := fun g =>
    Filter.Germ.inductionOn g (fun f => ⟨f, rfl⟩)
  choose c hc using fun s => hrep (G.coeff s)
  have h_q_2 : (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : ideal_geometry_conjectures.Z.germ_abbrev ℂ)) = G := by
    simp only [hc]
    exact (MvPolynomial.as_sum G).symm
  obtain ⟨e1, e2⟩ := h2_applied ℂ galois_analytic_division_framework (Fin 2) G.support c w
  have hG' : (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : ideal_geometry_conjectures.Z.germ_abbrev ℂ)) ≠ 0 := by
    rw [h_q_2]; exact hG
  have k_nonneg : MvPolynomial.eval₂ (germ_ring_hom_map (algebraMap ℂ galois_analytic_division_framework))
      (fun j => ((fun m => w m j : ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework))
      (∑ s ∈ G.support, MvPolynomial.monomial s ((c s : ℕ → ℂ) : ideal_geometry_conjectures.Z.germ_abbrev ℂ)) = 0 := by
    rw [h_q_2]; exact h0
  exact ⟨c, ((e1.1 hG').and (e2.1 k_nonneg)).mono fun m hm => hm⟩

theorem eval2_implies_pointwise_eval {fa fb : unit_interval → ℂ} (ha : fa ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) (hb : fb ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices)
    (P : MvPolynomial (Fin 2) ℂ)
    (h : MvPolynomial.eval₂ (algebraMap ℂ galois_analytic_division_framework) ![toM fa, toM fb] P = 0) :
    ∀ s, MvPolynomial.eval ![fa s, fb s] P = 0 := by
  have hf : ∀ j, (![fa, fb] : Fin 2 → unit_interval → ℂ) j ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices := by
    intro j
    fin_cases j
    exacts [ha, hb]
  obtain ⟨hm, he⟩ := toM_eval_mv_polynomial P ![fa, fb] hf
  have e1 : (fun j => toM ((![fa, fb] : Fin 2 → unit_interval → ℂ) j)) = ![toM fa, toM fb] := by
    funext j
    fin_cases j <;> rfl
  rw [e1, h] at he
  have h0 := (to_fraction_ring_eq_zero_iff hm).1 he.symm
  intro s
  have h2 : MvPolynomial.eval (fun j => (![fa, fb] : Fin 2 → unit_interval → ℂ) j s) P = 0 := congrFun h0 s
  have e2 : (fun j => (![fa, fb] : Fin 2 → unit_interval → ℂ) j s) = ![fa s, fb s] := by
    funext j
    fin_cases j <;> rfl
  rwa [e2] at h2

theorem algebra_instance_from_upper_half_plane [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] (h_deriv_bound_5 : ideal_geometry_conjectures.derivation_algebraic_independence_bound) (h2b : germ_alg_closed_prop) (c_lt_two_pow : germ_derivation_kernel_prop) (h2_applied : germ_polynomial_eventually_nonzero_prop)
    (h2f : finite_type_eventually_constant_prop) (norm_bound_4 : derivation_closure_property_germ_foundation) (h4 : asymptotic_height_bound) (analytic_approx_3 : analytic_diophantine_approximation) {n : ℕ} (U : Finset (Fin n)) (hU : U.Nonempty)
    (ζ : ℕ → Fin n → unit_interval → ℂ)
    (hg : ∀ᶠ m in hyp, ∀ i ∈ U, ζ m i ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧ (∀ s, 0 < (ζ m i s).im) ∧
      ∃ s s', ζ m i s ≠ ζ m i s') :
    letI : Algebra (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) := (germ_ring_hom_map (algebraMap ℂ galois_analytic_division_framework)).toAlgebra
    ((U.card : ℕ∞) + 1 ≤ ideal_geometry_conjectures.rank_in_subset (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (seq_q_param_toM ζ '' ↑U) + ideal_geometry_conjectures.rank_in_subset (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (shifted_power_bound ζ '' ↑U)) ∨
      ∃ i ∈ U, ∃ k ∈ U, i ≠ k ∧ ∃ N : ℕ, ∀ᶠ m in hyp, ∀ s,
        j_related_by_hecke N (ideal_geometry_conjectures.upper_half_part (ζ m i s)) (ideal_geometry_conjectures.upper_half_part (ζ m k s)) := by
  letI : Algebra (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) := (germ_ring_hom_map (algebraMap ℂ galois_analytic_division_framework)).toAlgebra
  have h_deriv_existence : ∃ D : Derivation ℂ galois_analytic_division_framework galois_analytic_division_framework, (∀ f : matrix_entrywise_analytic_complex_structure_analytic_matrices, ∃ g : matrix_entrywise_analytic_complex_structure_analytic_matrices, (g : unit_interval → ℂ) = dot_product_eval f ∧
      D (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices galois_analytic_division_framework f) = algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices galois_analytic_division_framework g) ∧
      ∀ u : galois_analytic_division_framework, D u = 0 → ∃ c : ℂ, algebraMap ℂ galois_analytic_division_framework c = u := by
    unfold derivation_closure_property_germ_foundation at norm_bound_4
    exact norm_bound_4
  obtain ⟨zero_pos_def, algebra_map_prod, mul_ineq⟩ := h_deriv_existence
  have existence_of_differentiable_determinant_function : ∀ f : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework, Filter.Germ.map zero_pos_def f = 0 → ∃ c : ideal_geometry_conjectures.Z.germ_abbrev ℂ, algebraMap (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) c = f :=
    fun f hf => c_lt_two_pow ℂ galois_analytic_division_framework zero_pos_def mul_ineq f hf
  haveI : IsAlgClosed (ideal_geometry_conjectures.Z.germ_abbrev ℂ) := h2b ℂ
  haveI : CharZero (ideal_geometry_conjectures.Z.germ_abbrev ℂ) := by
    letI : Algebra ℂ (ideal_geometry_conjectures.Z.germ_abbrev ℂ) := complex_germ_coe.toAlgebra
    exact charZero_of_injective_algebraMap complex_germ_coe.injective
  have hκ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h_diff_det : ∀ i : U, Filter.Germ.map zero_pos_def (seq_q_param_toM ζ i.1) ≠ 0 := by
    intro i h0
    rw [seq_q_param_toM, Filter.Germ.map_coe, seq_zero_iff_eventually_zero_fraction_ring_meromorphic] at h0
    obtain ⟨m, hm0, filter_eval_clear_denominator⟩ := (h0.and hg).exists
    obtain ⟨hmem, hasFDeriv_im_of_hasDerivAt, s, s', hss⟩ := filter_eval_clear_denominator i.1 i.2
    have ht := (derivation_eisenstein_relations h4 zero_pos_def algebra_map_prod hmem hasFDeriv_im_of_hasDerivAt).1
    have h_q_ne_zero_3 : zero_pos_def (toM (q_parameter (ζ m i.1))) = 0 := hm0
    obtain ⟨c, hc⟩ := mul_ineq _ h_q_ne_zero_3
    rw [← toM_of_constant_is_algebra_map, to_fraction_ring_injective (constant_function_in_meromorphic_class c) ht] at hc
    apply hss
    have e1 := congrFun hc s
    have e2 := congrFun hc s'
    simp only [q_parameter] at e1 e2
    have g_inverse_lipschitz : 2 * (Real.pi : ℂ) * Complex.I * ζ m i.1 s / 12 =
        2 * (Real.pi : ℂ) * Complex.I * ζ m i.1 s' / 12 := e1.symm.trans e2
    rw [div_left_inj' (by norm_num : (12 : ℂ) ≠ 0)] at g_inverse_lipschitz
    exact mul_left_cancel₀ hκ g_inverse_lipschitz
  have hQR : ∀ i : U, seq_E4_toM ζ i.1 ^ 3 ≠ seq_E6_toM ζ i.1 ^ 2 := by
    intro i h0
    rw [seq_E4_toM, seq_E6_toM, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_pow, Filter.Germ.coe_eq] at h0
    obtain ⟨m, hm0, filter_eval_clear_denominator⟩ := (h0.and hg).exists
    obtain ⟨hmem, hasFDeriv_im_of_hasDerivAt, -⟩ := filter_eval_clear_denominator i.1 i.2
    have h1 := (derivation_eisenstein_relations h4 zero_pos_def algebra_map_prod hmem hasFDeriv_im_of_hasDerivAt).2.2.2.2.1
    exact h1 (sub_eq_zero.2 hm0)
  have h_a4_ne_zero : (4 : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) = ((fun _ => (4 : galois_analytic_division_framework) : ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) := rfl
  have a6_ne_zero : (6 : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) = ((fun _ => (6 : galois_analytic_division_framework) : ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) := rfl
  have h_1728_ne_zero : (1728 : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) = ((fun _ => (1728 : galois_analytic_division_framework) : ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) := rfl
  have heqs : ∀ i : U, Filter.Germ.map zero_pos_def (seq_E2_toM ζ i.1) =
        Filter.Germ.map zero_pos_def (seq_q_param_toM ζ i.1) * (seq_E2_toM ζ i.1 ^ 2 - seq_E4_toM ζ i.1) ∧
      Filter.Germ.map zero_pos_def (seq_E4_toM ζ i.1) =
        Filter.Germ.map zero_pos_def (seq_q_param_toM ζ i.1) * (4 * (seq_E2_toM ζ i.1 * seq_E4_toM ζ i.1 - seq_E6_toM ζ i.1)) ∧
      Filter.Germ.map zero_pos_def (seq_E6_toM ζ i.1) =
        Filter.Germ.map zero_pos_def (seq_q_param_toM ζ i.1) * (6 * (seq_E2_toM ζ i.1 * seq_E6_toM ζ i.1 - seq_E4_toM ζ i.1 ^ 2)) := by
    intro i
    simp only [seq_E2_toM, seq_q_param_toM, seq_E4_toM, seq_E6_toM, Filter.Germ.map_coe, h_a4_ne_zero, a6_ne_zero, ← Filter.Germ.coe_pow,
      ← Filter.Germ.coe_sub, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
    refine ⟨hg.mono fun m hm => ?_, hg.mono fun m hm => ?_, hg.mono fun m hm => ?_⟩
    · exact (derivation_eisenstein_relations h4 zero_pos_def algebra_map_prod (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.1
    · exact (derivation_eisenstein_relations h4 zero_pos_def algebra_map_prod (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.1
    · exact (derivation_eisenstein_relations h4 zero_pos_def algebra_map_prod (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.2.1
  have h_eval_nonzero_3 : ∀ i : U, ideal_geometry_conjectures.append_five (fun i : U => seq_E4_toM ζ i.1) (fun i : U => seq_E6_toM ζ i.1) i = shifted_power_bound ζ i.1 := by
    intro i
    simp only [ideal_geometry_conjectures.append_five, seq_E4_toM, seq_E6_toM, shifted_power_bound, h_1728_ne_zero, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_sub,
      ← Filter.Germ.coe_mul, ← Filter.Germ.coe_div, Filter.Germ.coe_eq]
    exact hg.mono fun m hm =>
      ((derivation_eisenstein_relations h4 zero_pos_def algebra_map_prod (hm i.1 i.2).1 (hm i.1 i.2).2.1).2.2.2.2.2).symm
  haveI : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  letI : Module (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) := Algebra.toModule
  rcases h_deriv_bound_5 (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework)
      { toFun := Filter.Germ.map zero_pos_def
        map_add' := fun x y => Filter.Germ.inductionOn₂ x y fun f g =>
          congrArg Filter.Germ.ofFun (funext fun m => zero_pos_def.map_add (f m) (g m))
        map_smul' := fun c x => Filter.Germ.inductionOn₂ c x fun c f =>
          congrArg Filter.Germ.ofFun (funext fun m => by
            show zero_pos_def (algebraMap ℂ galois_analytic_division_framework (c m) * f m) = algebraMap ℂ galois_analytic_division_framework (c m) * zero_pos_def (f m)
            rw [← Algebra.smul_def, zero_pos_def.map_smul, Algebra.smul_def])
        map_one_eq_zero' := congrArg Filter.Germ.ofFun (funext fun _ => zero_pos_def.map_one_eq_zero)
        leibniz' := fun a b => Filter.Germ.inductionOn₂ a b fun f g =>
          congrArg Filter.Germ.ofFun (funext fun m => zero_pos_def.leibniz (f m) (g m)) } existence_of_differentiable_determinant_function U (fun i => seq_q_param_toM ζ i.1) (fun i => seq_E2_toM ζ i.1)
      (fun i => seq_E4_toM ζ i.1) (fun i => seq_E6_toM ζ i.1) h_diff_det hQR heqs with h1 | ⟨i, k, hik, two_r_t_eq_rho, hrX⟩
  · left
    have e1 : Set.range (fun i : U => seq_q_param_toM ζ i.1) = seq_q_param_toM ζ '' ↑U := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    have e2 : Set.range (ideal_geometry_conjectures.append_five (fun i : U => seq_E4_toM ζ i.1) (fun i : U => seq_E6_toM ζ i.1)) =
        shifted_power_bound ζ '' ↑U := by
      rw [show ideal_geometry_conjectures.append_five (fun i : U => seq_E4_toM ζ i.1) (fun i : U => seq_E6_toM ζ i.1) =
        fun i : U => shifted_power_bound ζ i.1 from funext h_eval_nonzero_3]
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.1, i.2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [e1, e2, Fintype.card_coe] at h1
    exact h1
  · right
    refine ⟨i.1, i.2, k.1, k.2, fun h => hik (Subtype.ext h), ?_⟩
    rw [h_eval_nonzero_3, h_eval_nonzero_3] at hrX
    have hY := two_elements_not_algebraically_independent_fraction_ring_meromorphic _ _ hrX
    have w_matrix_bound := two_elements_not_algebraically_independent_fraction_ring_meromorphic _ _ two_r_t_eq_rho
    have hκ' : (complex_germ_coe (2 * Real.pi * Complex.I / 12) : ideal_geometry_conjectures.Z.germ_abbrev ℂ) ≠ 0 := by
      rw [map_ne_zero]
      exact div_ne_zero hκ (by norm_num)
    have h_torus : ∀ j : Fin n, (∀ᶠ m in hyp, ζ m j ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) →
        seq_q_param_toM ζ j = algebraMap (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) (complex_germ_coe (2 * Real.pi * Complex.I / 12)) * seq_toM ζ j := by
      intro j hj
      have e : algebraMap (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) (complex_germ_coe (2 * Real.pi * Complex.I / 12)) =
          ((fun _ => algebraMap ℂ galois_analytic_division_framework (2 * Real.pi * Complex.I / 12) : ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) := rfl
      rw [e, seq_q_param_toM, seq_toM, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
      refine hj.mono fun m hm => ?_
      show toM (q_parameter (ζ m j)) = algebraMap ℂ galois_analytic_division_framework (2 * Real.pi * Complex.I / 12) * toM (ζ m j)
      rw [← toM_of_constant_is_algebra_map, ← toM_mul_is_mul (constant_function_in_meromorphic_class _) hm]
      congr 1
      funext s
      simp only [q_parameter, Pi.mul_apply]
      ring
    have hi : ∀ᶠ m in hyp, ζ m i.1 ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices := hg.mono fun m hm => (hm i.1 i.2).1
    have hk : ∀ᶠ m in hyp, ζ m k.1 ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices := hg.mono fun m hm => (hm k.1 k.2).1
    have one_point_weighted_sum_probabilistic_independence_bounds : ¬ AlgebraicIndependent (ideal_geometry_conjectures.Z.germ_abbrev ℂ) ![seq_toM ζ i.1, seq_toM ζ k.1] := by
      intro hind
      apply w_matrix_bound
      have h5 := scalar_mul_preserves_algebraic_independence _ hκ' _ _ hind
      rwa [← h_torus i.1 hi, ← h_torus k.1 hk] at h5
    rw [algebraicIndependent_iff] at hY one_point_weighted_sum_probabilistic_independence_bounds
    push Not at hY one_point_weighted_sum_probabilistic_independence_bounds
    obtain ⟨G, h_min_spec, gz_nonzero⟩ := hY
    obtain ⟨H, h_alg_indep_apply, h_eval_bound_4⟩ := one_point_weighted_sum_probabilistic_independence_bounds
    rw [MvPolynomial.aeval_def] at h_min_spec h_alg_indep_apply
    obtain ⟨cG, power_series_homogenized_eval⟩ := nonvanishing_monomial_approximation h2_applied (fun m => ![toM (fun s => ideal_geometry_conjectures.upper_half_part (ζ m i.1 s)),
      toM (fun s => ideal_geometry_conjectures.upper_half_part (ζ m k.1 s))]) G gz_nonzero (by
        have e : (fun j : Fin 2 => ((fun m => (![toM (fun s => ideal_geometry_conjectures.upper_half_part (ζ m i.1 s)),
            toM (fun s => ideal_geometry_conjectures.upper_half_part (ζ m k.1 s))] : Fin 2 → galois_analytic_division_framework) j : ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework)) =
            ![shifted_power_bound ζ i.1, shifted_power_bound ζ k.1] := by
          funext j
          fin_cases j <;> rfl
        rw [e]
        exact h_min_spec)
    obtain ⟨cH, h_card_mul_le⟩ := nonvanishing_monomial_approximation h2_applied (fun m => ![toM (ζ m i.1), toM (ζ m k.1)]) H h_eval_bound_4 (by
        have e : (fun j : Fin 2 => ((fun m => (![toM (ζ m i.1), toM (ζ m k.1)] : Fin 2 → galois_analytic_division_framework) j :
            ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework)) = ![seq_toM ζ i.1, seq_toM ζ k.1] := by
          funext j
          fin_cases j <;> rfl
        rw [e]
        exact h_alg_indep_apply)
    have hfin : ∀ᶠ m in hyp, ∃ N : Fin (G.support.sup (fun s => s 1) + 1),
        ∀ s, j_related_by_hecke N.1 (ideal_geometry_conjectures.upper_half_part (ζ m i.1 s)) (ideal_geometry_conjectures.upper_half_part (ζ m k.1 s)) := by
      refine (power_series_homogenized_eval.and (h_card_mul_le.and hg)).mono fun m hm => ?_
      obtain ⟨⟨h_first_component_6, measurable_g⟩, ⟨map_ev_ne_zero, h_log_height_bound_5⟩, hm⟩ := hm
      obtain ⟨hmi, h_bound_i, h_third_component_12⟩ := hm i.1 i.2
      obtain ⟨main_conjunction_third_group_holds, h_second_component_8, h_main⟩ := hm k.1 k.2
      obtain ⟨N, h_factorial_bound, hN⟩ := analytic_approx_3 (ζ m i.1) (ζ m k.1) hmi main_conjunction_third_group_holds h_bound_i h_second_component_8 h_third_component_12 h_main _ _ map_ev_ne_zero h_first_component_6
        (eval2_implies_pointwise_eval hmi main_conjunction_third_group_holds _ h_log_height_bound_5)
        (eval2_implies_pointwise_eval (compose_preserves_meromorphic h4 hmi h_bound_i) (compose_preserves_meromorphic h4 main_conjunction_third_group_holds h_second_component_8) _ measurable_g)
      exact ⟨⟨N, Nat.lt_succ_of_le (h_factorial_bound.trans (mv_polynomial_degree_of_le_sup _ _ 1))⟩, hN⟩
    obtain ⟨N, hN⟩ := ev_invariant_under_A h2f hfin
    exact ⟨N.1, hN⟩

theorem linear_form_nonvanishing_upper_half_plane {p q : ℤ} {z : ℂ} (hz : 0 < z.im) (h : p ≠ 0 ∨ q ≠ 0) : (p : ℂ) * z + q ≠ 0 := by
  intro h0
  have hasFDeriv_im_of_hasDerivAt : (p : ℝ) * z.im = 0 := by
    have h1 := congrArg Complex.im h0
    simpa using h1
  have hp : p = 0 := by
    rcases mul_eq_zero.1 hasFDeriv_im_of_hasDerivAt with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  rcases h with h | h
  · exact h hp
  · subst hp
    simp at h0
    exact h h0

theorem det_positive_second_row_nonzero {M : Matrix (Fin 2) (Fin 2) ℤ} (differentiability_of_matrix_determinant : 0 < M.det) : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
  by_contra h
  push Not at h
  rw [Matrix.det_fin_two, h.1, h.2] at differentiability_of_matrix_determinant
  simp at differentiability_of_matrix_determinant

theorem det_positive_first_row_nonzero {M : Matrix (Fin 2) (Fin 2) ℤ} (differentiability_of_matrix_determinant : 0 < M.det) : -(M 1 0) ≠ 0 ∨ M 0 0 ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : M 1 0 = 0 := neg_eq_zero.1 h.1
  rw [Matrix.det_fin_two, h1, h.2] at differentiability_of_matrix_determinant
  simp at differentiability_of_matrix_determinant

theorem constant_fiber_equivalence_mobius {f g : unit_interval → ℂ} (hfi : ∀ s, 0 < (f s).im) (hgi : ∀ s, 0 < (g s).im)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (differentiability_of_matrix_determinant : 0 < M.det)
    (hrel : ∀ s, (M 0 0 : ℂ) * f s + (M 0 1 : ℂ) = g s * ((M 1 0 : ℂ) * f s + (M 1 1 : ℂ))) :
    (∀ s s', f s = f s') ↔ (∀ s s', g s = g s') := by
  have hg : ∀ s, g s = ((M 0 0 : ℂ) * f s + M 0 1) / ((M 1 0 : ℂ) * f s + M 1 1) := fun s =>
    (eq_div_iff (linear_form_nonvanishing_upper_half_plane (hfi s) (det_positive_second_row_nonzero differentiability_of_matrix_determinant))).2 (hrel s).symm
  have hf : ∀ s, f s = ((M 1 1 : ℂ) * g s - M 0 1) / (((-(M 1 0) : ℤ) : ℂ) * g s + M 0 0) :=
    fun s => by
      rw [eq_div_iff (linear_form_nonvanishing_upper_half_plane (hgi s) (det_positive_first_row_nonzero differentiability_of_matrix_determinant))]
      push_cast
      linear_combination hrel s
  constructor
  · intro h s s'
    rw [hg s, hg s', h s s']
  · intro h s s'
    rw [hf s, hf s', h s s']

theorem limit_function_identity {n : ℕ} (ζ : ℕ → Fin n → unit_interval → ℂ) (j : Fin n) (hj : ∀ᶠ m in hyp, ζ m j ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) :
    seq_q_param_toM ζ j = germ_ring_hom_map (algebraMap ℂ galois_analytic_division_framework) (complex_germ_coe (2 * Real.pi * Complex.I / 12)) * seq_toM ζ j := by
  have e : germ_ring_hom_map (algebraMap ℂ galois_analytic_division_framework) (complex_germ_coe (2 * Real.pi * Complex.I / 12)) =
      ((fun _ => algebraMap ℂ galois_analytic_division_framework (2 * Real.pi * Complex.I / 12) : ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) := rfl
  rw [e, seq_q_param_toM, seq_toM, ← Filter.Germ.coe_mul, Filter.Germ.coe_eq]
  refine hj.mono fun m hm => ?_
  show toM (q_parameter (ζ m j)) = algebraMap ℂ galois_analytic_division_framework (2 * Real.pi * Complex.I / 12) * toM (ζ m j)
  rw [← toM_of_constant_is_algebra_map, ← toM_mul_is_mul (constant_function_in_meromorphic_class _) hm]
  congr 1
  funext s
  simp only [q_parameter, Pi.mul_apply]
  ring

theorem constant_difference_algebra_instance [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] {n : ℕ} (ζ : ℕ → Fin n → unit_interval → ℂ) (i i0 : Fin n)
    (h : ∀ᶠ m in hyp, ζ m i ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧ ζ m i0 ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧ ∃ c : ℂ, ∀ s, ζ m i s - ζ m i0 s = c) :
    letI : Algebra (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) := (germ_ring_hom_map (algebraMap ℂ galois_analytic_division_framework)).toAlgebra
    ∀ K : IntermediateField (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework), seq_toM ζ i0 ∈ K → seq_toM ζ i ∈ K := by
  letI : Algebra (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) := (germ_ring_hom_map (algebraMap ℂ galois_analytic_division_framework)).toAlgebra
  intro K h0
  obtain ⟨cm, preservation⟩ := eventually_exists_choice_function (Q := fun m (c : ℂ) => ζ m i ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧ ζ m i0 ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧
    ∀ s, ζ m i s - ζ m i0 s = c) (h.mono fun m ⟨h1, h2, c, hc⟩ => ⟨c, h1, h2, hc⟩)
  have e : seq_toM ζ i = seq_toM ζ i0 + algebraMap (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) ((cm : ℕ → ℂ) : ideal_geometry_conjectures.Z.germ_abbrev ℂ) := by
    show _ = _ + ((fun m => algebraMap ℂ galois_analytic_division_framework (cm m) : ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework)
    rw [seq_toM, seq_toM, ← Filter.Germ.coe_add, Filter.Germ.coe_eq]
    refine preservation.mono fun m ⟨h1, h2, hc⟩ => ?_
    show toM (ζ m i) = toM (ζ m i0) + algebraMap ℂ galois_analytic_division_framework (cm m)
    rw [← toM_of_constant_is_algebra_map, ← toM_add_is_add h2 (constant_function_in_meromorphic_class _), to_fraction_ring_injective h1 (matrix_entrywise_analytic_complex_structure_analytic_matrices.add_mem h2 (constant_function_in_meromorphic_class _))]
    funext s
    simp only [Pi.add_apply]
    linear_combination hc s
  rw [e]
  exact K.add_mem h0 (K.algebraMap_mem _)

theorem mobius_relation_algebra_instance [IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices] {n : ℕ} (ζ : ℕ → Fin n → unit_interval → ℂ) (i k : Fin n)
    (h : ∀ᶠ m in hyp, ζ m i ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧ ζ m k ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧ (∀ s, 0 < (ζ m k s).im) ∧
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, 0 < g.det ∧
        ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) = ζ m k s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ))) :
    letI : Algebra (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) := (germ_ring_hom_map (algebraMap ℂ galois_analytic_division_framework)).toAlgebra
    ∀ K : IntermediateField (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework), seq_toM ζ k ∈ K → seq_toM ζ i ∈ K := by
  letI : Algebra (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) := (germ_ring_hom_map (algebraMap ℂ galois_analytic_division_framework)).toAlgebra
  intro K hk
  obtain ⟨gl_int_to_matrix_R, hgm⟩ := eventually_exists_choice_function (Q := fun m (g : Matrix (Fin 2) (Fin 2) ℤ) => ζ m i ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧
    ζ m k ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧ (∀ s, 0 < (ζ m k s).im) ∧ 0 < g.det ∧
      ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) = ζ m k s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ)))
    (h.mono fun m ⟨h1, h2, h3, g, h4, h5⟩ => ⟨g, h1, h2, h3, h4, h5⟩)
  have hcst : ∀ u : ℕ → ℂ, algebraMap (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) ((u : ℕ → ℂ) : ideal_geometry_conjectures.Z.germ_abbrev ℂ) =
      ((fun m => algebraMap ℂ galois_analytic_division_framework (u m) : ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) := fun u => rfl
  have hden : algebraMap (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) ((fun m => (gl_int_to_matrix_R m 0 0 : ℂ) : ℕ → ℂ) : ideal_geometry_conjectures.Z.germ_abbrev ℂ) -
      algebraMap (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) ((fun m => (gl_int_to_matrix_R m 1 0 : ℂ) : ℕ → ℂ) : ideal_geometry_conjectures.Z.germ_abbrev ℂ) * seq_toM ζ k ≠ 0 := by
    rw [hcst, hcst, seq_toM, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub]
    intro h0
    rw [seq_zero_iff_eventually_zero_fraction_ring_meromorphic] at h0
    obtain ⟨m, hm0, hm⟩ := (h0.and hgm).exists
    obtain ⟨-, hk', hasFDeriv_im_of_hasDerivAt, differentiability_of_matrix_determinant, -⟩ := hm
    have hw : algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (gl_int_to_matrix_R m 0 0 : ℂ) - algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (gl_int_to_matrix_R m 1 0 : ℂ) *
        (⟨ζ m k, hk'⟩ : matrix_entrywise_analytic_complex_structure_analytic_matrices) ≠ 0 := by
      intro hw0
      have h1 := congrArg (fun w : matrix_entrywise_analytic_complex_structure_analytic_matrices => (w : unit_interval → ℂ) ⟨1 / 2, by norm_num, by norm_num⟩) hw0
      have h2 : (gl_int_to_matrix_R m 0 0 : ℂ) - (gl_int_to_matrix_R m 1 0 : ℂ) * ζ m k ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := h1
      exact linear_form_nonvanishing_upper_half_plane (hasFDeriv_im_of_hasDerivAt _) (det_positive_first_row_nonzero differentiability_of_matrix_determinant) (by push_cast; linear_combination h2)
    apply hw
    apply IsFractionRing.injective matrix_entrywise_analytic_complex_structure_analytic_matrices galois_analytic_division_framework
    rw [map_zero, map_sub, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← to_fraction_ring_eq_algebra_map hk']
    exact hm0
  have hnum : seq_toM ζ i * (algebraMap (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) ((fun m => (gl_int_to_matrix_R m 0 0 : ℂ) : ℕ → ℂ) : ideal_geometry_conjectures.Z.germ_abbrev ℂ) -
      algebraMap (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) ((fun m => (gl_int_to_matrix_R m 1 0 : ℂ) : ℕ → ℂ) : ideal_geometry_conjectures.Z.germ_abbrev ℂ) * seq_toM ζ k) =
      algebraMap (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) ((fun m => (gl_int_to_matrix_R m 1 1 : ℂ) : ℕ → ℂ) : ideal_geometry_conjectures.Z.germ_abbrev ℂ) * seq_toM ζ k -
      algebraMap (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) ((fun m => (gl_int_to_matrix_R m 0 1 : ℂ) : ℕ → ℂ) : ideal_geometry_conjectures.Z.germ_abbrev ℂ) := by
    rw [hcst, hcst, hcst, hcst, seq_toM, seq_toM, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub,
      ← Filter.Germ.coe_mul, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_sub, Filter.Germ.coe_eq]
    refine hgm.mono fun m hm => ?_
    obtain ⟨hi, hk', -, -, hrel⟩ := hm
    have hA : (⟨ζ m i, hi⟩ : matrix_entrywise_analytic_complex_structure_analytic_matrices) * (algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (gl_int_to_matrix_R m 0 0 : ℂ) -
        algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (gl_int_to_matrix_R m 1 0 : ℂ) * (⟨ζ m k, hk'⟩ : matrix_entrywise_analytic_complex_structure_analytic_matrices)) =
        algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (gl_int_to_matrix_R m 1 1 : ℂ) * (⟨ζ m k, hk'⟩ : matrix_entrywise_analytic_complex_structure_analytic_matrices) - algebraMap ℂ matrix_entrywise_analytic_complex_structure_analytic_matrices (gl_int_to_matrix_R m 0 1 : ℂ) := by
      apply Subtype.ext
      funext s
      show ζ m i s * ((gl_int_to_matrix_R m 0 0 : ℂ) - (gl_int_to_matrix_R m 1 0 : ℂ) * ζ m k s) =
        (gl_int_to_matrix_R m 1 1 : ℂ) * ζ m k s - (gl_int_to_matrix_R m 0 1 : ℂ)
      linear_combination hrel s
    have hB := congrArg (algebraMap matrix_entrywise_analytic_complex_structure_analytic_matrices galois_analytic_division_framework) hA
    simp only [map_mul, map_sub, ← IsScalarTower.algebraMap_apply] at hB
    show toM (ζ m i) * (algebraMap ℂ galois_analytic_division_framework _ - algebraMap ℂ galois_analytic_division_framework _ * toM (ζ m k)) =
      algebraMap ℂ galois_analytic_division_framework _ * toM (ζ m k) - algebraMap ℂ galois_analytic_division_framework _
    rw [to_fraction_ring_eq_algebra_map hi, to_fraction_ring_eq_algebra_map hk']
    exact hB
  rw [(eq_div_iff hden).2 hnum]
  exact K.div_mem (K.sub_mem (K.mul_mem (K.algebraMap_mem _) hk) (K.algebraMap_mem _))
    (K.sub_mem (K.algebraMap_mem _) (K.mul_mem (K.algebraMap_mem _) hk))

def minimal_idempotent_structure {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T main_structure_valuation_subgroup_factorization : Finset (Fin n)) (a : Fin n → Fin n)
    (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) K0)) (witt_index_inl : Fin n → ℂ)
    (J T1 I : Finset (Fin n)) (b : Fin n → Fin n) (J' : Finset (Fin n)) (x0 : Fin n → ℂ)
    (ζ : Fin n → unit_interval → ℂ) : Prop :=
  CoefficientData T main_structure_valuation_subgroup_factorization a witt_index_inl ∧
  Disjoint T1 J ∧ I ⊆ T1 ∧ I.Nonempty ∧ T1.card + ((J \ main_structure_valuation_subgroup_factorization).image a).card ≤ I.card + T.card ∧
  (∀ i, i ∉ J → b i ∈ T1 ∧ ∃ N : ℕ, j_related_by_hecke N (x0 i) (x0 (b i))) ∧
  (∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval x0 G = 0 → MvPolynomial.aeval witt_index_inl G = 0) ∧
  x0 ∈ ideal_geometry_conjectures.variety_of_polynomial_system (extend_polynomials_to_complex quadratic_form_bound_span) ∧
  (∀ (N : ℕ) (i k : Fin n), j_related_by_hecke N (x0 i) (x0 k) → j_related_by_hecke N (witt_index_inl i) (witt_index_inl k)) ∧
  (∀ i, ζ i ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) ∧ (∀ i s, 0 < (ζ i s).im) ∧
  (∀ G : MvPolynomial (Fin n) K0,
    (∀ s, MvPolynomial.aeval (fun i => ideal_geometry_conjectures.upper_half_part (ζ i s)) G = 0) ↔ MvPolynomial.aeval x0 G = 0) ∧
  (∀ i ∈ I, ∃ s s' : unit_interval, ζ i s ≠ ζ i s') ∧
  (∀ i ∈ I, ∀ i' ∈ I, ∃ c : ℂ, ∀ s, ζ i s - ζ i' s = c) ∧
  (∀ (N : ℕ) (i k : Fin n), j_related_by_hecke N (x0 i) (x0 k) →
    ∀ s, j_related_by_hecke N (ideal_geometry_conjectures.upper_half_part (ζ i s)) (ideal_geometry_conjectures.upper_half_part (ζ k s))) ∧
  (∀ (N : ℕ) (i k : Fin n), (∀ s, j_related_by_hecke N (ideal_geometry_conjectures.upper_half_part (ζ i s)) (ideal_geometry_conjectures.upper_half_part (ζ k s))) →
    j_related_by_hecke N (x0 i) (x0 k)) ∧
  (∀ i ∈ J, ∀ s, ideal_geometry_conjectures.upper_half_part (ζ i s) = witt_index_inl i) ∧
  (∀ i, i ∈ J' ↔ i ∈ J ∨ ∀ s s' : unit_interval, ζ i s = ζ i s')


theorem existence_of_main_configuration (iterated_tower_bounds_3 : iterated_tower_bounds) {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T main_structure_valuation_subgroup_factorization : Finset (Fin n))
    (a : Fin n → Fin n) (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) K0)) (witt_index_inl : Fin n → ℂ)
    (z : ℝ → Fin n → ℂ) (hS : CoefficientData T main_structure_valuation_subgroup_factorization a witt_index_inl) (h3 : key_existence_condition K0 T main_structure_valuation_subgroup_factorization a (extend_polynomials_to_complex quadratic_form_bound_span) z witt_index_inl) :
    ∃ (J T1 I : Finset (Fin n)) (b : Fin n → Fin n) (J' : Finset (Fin n)) (x0 : Fin n → ℂ)
      (ζ : Fin n → unit_interval → ℂ), minimal_idempotent_structure K0 T main_structure_valuation_subgroup_factorization a quadratic_form_bound_span witt_index_inl J T1 I b J' x0 ζ := by
  classical
  haveI : Nonempty unit_interval := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨J, T1, I, x0, -, -, term_efzqdl, hrel, -, h_subset_2, h_card_bound_11, hcard, hbound_2, cardinality_bound_7, hind, halg, hF⟩ := h3
  have hsub : ∀ y, y ∈ ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪ (K0 : Set ℂ) ∪
      witt_index_inl '' (J : Set (Fin n)) → y ∈ adjoin_algebraic_closure_with_constants K0 witt_index_inl J :=
    fun y hy => IntermediateField.subset_adjoin ℚ _ hy
  have hQb : algebraicClosure ℚ ℂ ≤ adjoin_algebraic_closure_with_constants K0 witt_index_inl J := fun y hy => hsub y (Or.inl (Or.inl hy))
  have hK0 : K0 ≤ adjoin_algebraic_closure_with_constants K0 witt_index_inl J := fun y hy => hsub y (Or.inl (Or.inr hy))
  have hxJ : ∀ i ∈ J, witt_index_inl i ∈ adjoin_algebraic_closure_with_constants K0 witt_index_inl J := fun i hi => hsub _ (Or.inr ⟨i, hi, rfl⟩)
  obtain ⟨ζ, root_in_integral_closure, h_root_of_unity_2, h_zeta_ne_zero, alg_closure_result, h_remainder_10⟩ := iterated_tower_bounds_3 (↥(adjoin_algebraic_closure_with_constants K0 witt_index_inl J)) n x0 I h_card_bound_11 hind halg
  let h_coeff_5 : K0 →+* adjoin_algebraic_closure_with_constants K0 witt_index_inl J := (IntermediateField.inclusion hK0).toRingHom
  have is_unit_preserved_under_ring_map : ∀ (v : Fin n → ℂ) (G : MvPolynomial (Fin n) K0),
      MvPolynomial.aeval v (MvPolynomial.map h_coeff_5 G) = MvPolynomial.aeval v G := by
    intro v G
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  choose b hb using hrel
  let b' : Fin n → Fin n := fun i => if h : i ∉ J then b i h else i
  refine ⟨J, T1, I, b', J ∪ Finset.univ.filter (fun i => ∀ s s' : unit_interval, ζ i s = ζ i s'), x0, ζ,
    hS, term_efzqdl, h_subset_2, h_card_bound_11, hcard, ?_, ?_, hbound_2, ?_, root_in_integral_closure, h_root_of_unity_2, ?_, alg_closure_result, h_remainder_10, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨main_hypothesis_chain_two_unconditional, N, -, hN⟩ := hb i hi
    have e : b' i = b i hi := dif_pos hi
    rw [e]
    exact ⟨main_hypothesis_chain_two_unconditional, N, hN⟩
  · intro G hG
    rw [← is_unit_preserved_under_ring_map witt_index_inl G]
    exact hF _ (by rw [is_unit_preserved_under_ring_map]; exact hG)
  · intro N i k hN
    exact relation_transfer_under_vanishing abc_analytic_foundation.C.C_holds hQb (ι := Unit) (fun _ => x0) witt_index_inl
      (fun F hF0 => hF F (hF0 ())) N i k (fun _ => hN)
  · intro G
    rw [← is_unit_preserved_under_ring_map x0 G]
    simp only [← is_unit_preserved_under_ring_map _ G]
    exact h_zeta_ne_zero _
  · intro N i k hN s
    exact relation_transfer_under_vanishing abc_analytic_foundation.C.C_holds hQb (ι := Unit) (fun _ => x0)
      (fun i => ideal_geometry_conjectures.upper_half_part (ζ i s)) (fun F hF0 => (h_zeta_ne_zero F).2 (hF0 ()) s) N i k (fun _ => hN)
  · intro N i k hN
    exact relation_transfer_under_vanishing abc_analytic_foundation.C.C_holds hQb (ι := unit_interval) (fun s i => ideal_geometry_conjectures.upper_half_part (ζ i s)) x0
      (fun F hF0 => (h_zeta_ne_zero F).1 hF0) N i k hN
  · intro i hi s
    let F : MvPolynomial (Fin n) (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) :=
      MvPolynomial.X i - MvPolynomial.C (⟨witt_index_inl i, hxJ i hi⟩ : adjoin_algebraic_closure_with_constants K0 witt_index_inl J)
    have hc : algebraMap (adjoin_algebraic_closure_with_constants K0 witt_index_inl J) ℂ ⟨witt_index_inl i, hxJ i hi⟩ = witt_index_inl i := rfl
    have h0 : MvPolynomial.aeval x0 F = 0 := by
      simp only [F, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc, cardinality_bound_7 i hi, sub_self]
    have h1 := (h_zeta_ne_zero F).2 h0 s
    simp only [F, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hc] at h1
    exact sub_eq_zero.1 h1
  · intro i
    simp

theorem common_zero_of_ideal_span {n : ℕ} {K0 : IntermediateField ℚ ℂ}
    (quadratic_form_bound_span : Finset (MvPolynomial (Fin n) K0)) (y : Fin n → ℂ) (hy : y ∈ ideal_geometry_conjectures.variety_of_polynomial_system (extend_polynomials_to_complex quadratic_form_bound_span))
    (G : MvPolynomial (Fin n) K0) (hG : G ∈ Ideal.span (quadratic_form_bound_span : Set (MvPolynomial (Fin n) K0))) :
    MvPolynomial.aeval y G = 0 := by
  have hle : Ideal.span (quadratic_form_bound_span : Set (MvPolynomial (Fin n) K0)) ≤
      RingHom.ker (MvPolynomial.aeval y).toRingHom := by
    rw [Ideal.span_le]
    intro G' hG'
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hmem : MvPolynomial.map (algebraMap K0 ℂ) G' ∈ extend_polynomials_to_complex quadratic_form_bound_span := by
      unfold extend_polynomials_to_complex
      convert Finset.mem_image_of_mem (MvPolynomial.map (algebraMap K0 ℂ)) hG'
    have h1 := hy _ hmem
    rw [MvPolynomial.eval_map] at h1
    exact h1
  exact hle hG

theorem transcendence_degree_subadditivity_fraction_ring_meromorphic {K C F : Type} [Field K] [Field C] [Field F] [Algebra K C] [Algebra C F]
    [Algebra K F] [IsScalarTower K C F] (A B : Set F) (hB : B ⊆ Set.range (algebraMap C F)) :
    ideal_geometry_conjectures.rank_in_subset C A + ideal_geometry_conjectures.rank_in_subset K B ≤ ideal_geometry_conjectures.rank_in_subset K (A ∪ B) := by
  rw [ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree.alg_indep_result_3_transcendence_degree_addition_formula K F A B, add_comm]
  gcongr
  let f : C →+* F := algebraMap C F
  let S : IntermediateField K F :=
    { f.fieldRange with
      algebraMap_mem' := fun k => (RingHom.mem_fieldRange).2
        ⟨algebraMap K C k, (IsScalarTower.algebraMap_apply K C F k).symm⟩ }
  have hle : IntermediateField.adjoin K B ≤ S := IntermediateField.adjoin_le_iff.2 (fun y hy => by
    obtain ⟨c, rfl⟩ := hB hy
    exact (RingHom.mem_fieldRange).2 ⟨c, rfl⟩)
  let e : C ≃+* f.fieldRange := f.rangeRestrictFieldEquiv
  let combined_map_first_component : IntermediateField.adjoin K B →+* f.fieldRange :=
    { toFun := fun l => ⟨(l : F), hle l.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (IntermediateField.adjoin K B) C := (e.symm.toRingHom.comp combined_map_first_component).toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin K B) C F :=
    IsScalarTower.of_algebraMap_eq (fun l => by
      show (l : F) = f (e.symm ⟨(l : F), hle l.2⟩)
      have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨(l : F), hle l.2⟩)
      exact h1.symm)
  exact ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree.alg_indep_result_4_transcendence_degree_scalar_tower_le (IntermediateField.adjoin K B) C F A

theorem eval2_iff_aeval_upper_half_plane (h4 : asymptotic_height_bound) {n : ℕ} {K0 : IntermediateField ℚ ℂ} (ζ : Fin n → unit_interval → ℂ)
    (hA : ∀ i, ζ i ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) (hIm : ∀ i s, 0 < (ζ i s).im) (G : MvPolynomial (Fin n) K0) :
    MvPolynomial.eval₂ (algebraMap ℂ galois_analytic_division_framework) (fun i => toM (fun s => ideal_geometry_conjectures.upper_half_part (ζ i s)))
        (MvPolynomial.map (algebraMap K0 ℂ) G) = 0 ↔
      ∀ s, MvPolynomial.aeval (fun i => ideal_geometry_conjectures.upper_half_part (ζ i s)) G = 0 := by
  obtain ⟨hmem, heq⟩ : (fun s => MvPolynomial.eval (fun j => ideal_geometry_conjectures.upper_half_part (ζ j s))
      (MvPolynomial.map (algebraMap K0 ℂ) G)) ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧
      MvPolynomial.eval₂ (algebraMap ℂ galois_analytic_division_framework) (fun i => toM (fun s => ideal_geometry_conjectures.upper_half_part (ζ i s)))
        (MvPolynomial.map (algebraMap K0 ℂ) G) =
        toM (fun s => MvPolynomial.eval (fun j => ideal_geometry_conjectures.upper_half_part (ζ j s))
          (MvPolynomial.map (algebraMap K0 ℂ) G)) :=
    toM_eval_mv_polynomial _ (fun i s => ideal_geometry_conjectures.upper_half_part (ζ i s)) (fun i => compose_preserves_meromorphic h4 (hA i) (hIm i))
  rw [heq, to_fraction_ring_eq_zero_iff hmem]
  constructor
  · intro h s
    have h1 := congrFun h s
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h1
  · intro h
    funext s
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h s

theorem transcendence_degree_finite_set_bound {C F : Type} [Field C] [Field F] [Algebra C F] {n : ℕ} (f : Fin n → F)
    (S : Finset (Fin n)) : ideal_geometry_conjectures.rank_in_subset C (f '' ↑S) ≤ S.card :=
  (trans_degree_le_card _).trans ((Set.encard_image_le _ _).trans (Set.encard_coe_eq_coe_finsetCard S).le)

theorem inductive_dimension_bound_fraction_ring_meromorphic (h2b : germ_alg_closed_prop) (c_lt_two_pow : germ_derivation_kernel_prop) (h2_applied : germ_polynomial_eventually_nonzero_prop) (h2f : finite_type_eventually_constant_prop) (h3a : is_integral_domain_germ_foundation) (b_norm_bound : zero_sets_countable)
    (norm_bound_4 : derivation_closure_property_germ_foundation) (h4 : asymptotic_height_bound) (analytic_approx_3 : analytic_diophantine_approximation) (iterated_tower_bounds_3 : iterated_tower_bounds) : residue_ring_homomorphism := by
  classical
  intro h_deriv_bound_5 n construction_bound K0 hK0 x r hx T main_structure_valuation_subgroup_factorization a quadratic_form_bound_span h_symplectic_invariance h_q_2 h_condition_3
  haveI : IsDomain matrix_entrywise_analytic_complex_structure_analytic_matrices := h3a
  letI iC : Algebra (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) := (germ_ring_hom_map (algebraMap ℂ galois_analytic_division_framework)).toAlgebra
  letI iK : Algebra K0 (ideal_geometry_conjectures.Z.germ_abbrev ℂ) := (complex_germ_coe.comp (algebraMap K0 ℂ)).toAlgebra
  letI inst_algebra : Algebra K0 (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) :=
    ((germ_ring_hom_map (algebraMap ℂ galois_analytic_division_framework)).comp (complex_germ_coe.comp (algebraMap K0 ℂ))).toAlgebra
  haveI t_injective : @IsScalarTower K0 (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ m in hyp, ∃ d : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) ×
      (Fin n → Fin n) × Finset (Fin n), ∃ (x0 : Fin n → ℂ) (ζ : Fin n → unit_interval → ℂ),
        minimal_idempotent_structure K0 T main_structure_valuation_subgroup_factorization a quadratic_form_bound_span (x m) d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2 x0 ζ := by
    refine h_condition_3.mono fun m hm => ?_
    obtain ⟨hS, g, z, -, -, h3⟩ := hm
    obtain ⟨J, T1, I, b, J', x0, ζ, h⟩ := existence_of_main_configuration iterated_tower_bounds_3 K0 T main_structure_valuation_subgroup_factorization a quadratic_form_bound_span (x m) z hS h3
    exact ⟨(J, T1, I, b, J'), x0, ζ, h⟩
  haveI : Nonempty (Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n) ×
      Finset (Fin n)) := ⟨(∅, ∅, ∅, id, ∅)⟩
  obtain ⟨⟨J, T1, I, b, J'⟩, h_eventually_in_u⟩ := ev_invariant_under_A h2f homogeneous_form_eval_diophantine_approximation_main_2
  obtain ⟨xz, hxz⟩ := eventually_exists_choice_function (β := (Fin n → ℂ) × (Fin n → unit_interval → ℂ))
    (Q := fun m p => minimal_idempotent_structure K0 T main_structure_valuation_subgroup_factorization a quadratic_form_bound_span (x m) J T1 I b J' p.1 p.2)
    (h_eventually_in_u.mono fun m ⟨x0, ζ, h⟩ => ⟨(x0, ζ), h⟩)
  let x0 : ℕ → Fin n → ℂ := fun m => (xz m).1
  let ζ : ℕ → Fin n → unit_interval → ℂ := fun m => (xz m).2
  have hP : ∀ᶠ m in hyp, minimal_idempotent_structure K0 T main_structure_valuation_subgroup_factorization a quadratic_form_bound_span (x m) J T1 I b J' (x0 m) (ζ m) := hxz
  obtain ⟨m0, hm0⟩ := hP.exists
  obtain ⟨-, term_efzqdl, h_subset_2, h_card_bound_11, hcard, main_result_assembled_ultrametric_germ_davenport, -, -, -, -, -, -, h_not_j_invariant_2, -, -, -, -, h_extra_64⟩ := hm0
  have h_b_in_t1 : ∀ i, i ∉ J → b i ∈ T1 := fun i hi => (main_result_assembled_ultrametric_germ_davenport i hi).1
  have j_plus_one_le : ∀ i ∈ J, i ∈ J' := fun i hi => (h_extra_64 i).2 (Or.inl hi)
  have hIJ' : ∀ i ∈ I, i ∉ J' := by
    intro i hi left_kernel_of_one_minus_eps
    rcases (h_extra_64 i).1 left_kernel_of_one_minus_eps with h | h
    · exact Finset.disjoint_left.1 term_efzqdl (h_subset_2 hi) h
    · obtain ⟨s, s', hss⟩ := h_not_j_invariant_2 i hi
      exact hss (h s s')
  have symplectic_eta_identity : ∀ i, i ∉ J → ∀ᶠ m in hyp, ζ m i ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧ ζ m (b i) ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧
      (∀ s, 0 < (ζ m i s).im) ∧ (∀ s, 0 < (ζ m (b i) s).im) ∧
      ∃ g : Matrix (Fin 2) (Fin 2) ℤ, 0 < g.det ∧ ∀ s, (g 0 0 : ℂ) * ζ m i s + (g 0 1 : ℂ) =
        ζ m (b i) s * ((g 1 0 : ℂ) * ζ m i s + (g 1 1 : ℂ)) := by
    intro i hi
    refine hP.mono fun m hm => ?_
    obtain ⟨-, -, -, -, -, h_last_component_21, -, -, -, hA, hIm, -, -, -, h_remaining_cond, -, -, -⟩ := hm
    obtain ⟨-, N, hN⟩ := h_last_component_21 i hi
    exact ⟨hA i, hA (b i), hIm i, hIm (b i), fractional_linear_relation_existence b_norm_bound abc_analytic_foundation.J.smith_normal_form_main_result_c (hA i) (hA (b i))
      (hIm i) (hIm (b i)) N (h_remaining_cond N i (b i) hN)⟩
  have h_equiv_outside : ∀ i, i ∉ J → (i ∈ J' ↔ b i ∈ J') := by
    intro i hi
    obtain ⟨m, hm, hmb⟩ := (hP.and (symplectic_eta_identity i hi)).exists
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJ'⟩ := hm
    obtain ⟨-, -, alg_indep_c, algebraic_indep_on, g, differentiability_of_matrix_determinant, hrel⟩ := hmb
    have main_hypothesis_chain_two_unconditional : b i ∉ J := Finset.disjoint_left.1 term_efzqdl (h_b_in_t1 i hi)
    rw [hJ', hJ']
    simp only [hi, main_hypothesis_chain_two_unconditional, false_or]
    exact constant_fiber_equivalence_mobius alg_indep_c algebraic_indep_on g differentiability_of_matrix_determinant hrel
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_existence⟩ := h_card_bound_11
  let U : Finset (Fin n) := J'ᶜ
  have hU : ∀ i, i ∈ U ↔ i ∉ J' := fun i => Finset.mem_compl
  have hUne : U.Nonempty := ⟨i0, (hU i0).2 (hIJ' i0 kernel_preservation_bounded_height_polynomials_and_eigenform_existence)⟩
  have hgU : ∀ᶠ m in hyp, ∀ i ∈ U, ζ m i ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices ∧ (∀ s, 0 < (ζ m i s).im) ∧
      ∃ s s', ζ m i s ≠ ζ m i s' := by
    refine hP.mono fun m hm i hi => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, -, -, -, -, -, -, hJ'⟩ := hm
    refine ⟨hA i, hIm i, ?_⟩
    by_contra hc
    push Not at hc
    exact (hU i).1 hi ((hJ' i).2 (Or.inr hc))
  rcases algebra_instance_from_upper_half_plane h_deriv_bound_5 h2b c_lt_two_pow h2_applied h2f norm_bound_4 h4 analytic_approx_3 U hUne ζ hgU with h1 | ⟨i, -, k, -, hik, N, hN⟩
  swap
  · exfalso
    obtain ⟨m, ⟨hm, mem_adjoin_inverse_eval⟩, hnot⟩ := ((hP.and hN).and (hx.2 N i k (Or.inl hik))).exists
    obtain ⟨-, -, -, -, -, -, -, -, h5, -, -, -, -, -, -, h_rk_apply, -, -⟩ := hm
    exact hnot (h5 N i k (h_rk_apply N i k mem_adjoin_inverse_eval))

  let B : Finset (Fin n) := insert i0 (T1 \ (J' ∪ I))
  have index_not_in_jprime : ∀ i ∈ T1, i ∉ J' →
      seq_toM ζ i ∈ IntermediateField.adjoin (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (seq_toM ζ '' ↑B) := by
    intro i hi h_index_bound_4
    by_cases h_upper_bound_12 : i ∈ I
    · refine constant_difference_algebra_instance ζ i i0 (hP.mono fun m hm => ?_) _
        (IntermediateField.subset_adjoin _ _ ⟨i0, Finset.mem_insert_self _ _, rfl⟩)
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, -, -, -, hdiff, -, -, -, -⟩ := hm
      exact ⟨hA i, hA i0, hdiff i h_upper_bound_12 i0 kernel_preservation_bounded_height_polynomials_and_eigenform_existence⟩
    · exact IntermediateField.subset_adjoin _ _
        ⟨i, Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hi, by simp [h_index_bound_4, h_upper_bound_12]⟩), rfl⟩
  have z_in_weight_le_submodule : ∀ i ∈ U, seq_toM ζ i ∈ IntermediateField.adjoin (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (seq_toM ζ '' ↑B) := by
    intro i hiU
    have h_index_bound_4 := (hU i).1 hiU
    by_cases h_mem_subring : i ∈ T1
    · exact index_not_in_jprime i h_mem_subring h_index_bound_4
    · have h_not_mem : i ∉ J := fun h => h_index_bound_4 (j_plus_one_le i h)
      have hk := index_not_in_jprime (b i) (h_b_in_t1 i h_not_mem) (fun h => h_index_bound_4 ((h_equiv_outside i h_not_mem).2 h))
      exact mobius_relation_algebra_instance ζ i (b i) ((symplectic_eta_identity i h_not_mem).mono fun m hm =>
        ⟨hm.1, hm.2.1, hm.2.2.2.1, hm.2.2.2.2⟩) _ hk
  have rank_subset_bound : ideal_geometry_conjectures.rank_in_subset (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (seq_q_param_toM ζ '' ↑U) ≤ B.card := by
    refine (trans_degree_bound_by_adjoin (seq_q_param_toM ζ '' ↑U) (seq_toM ζ '' ↑B) ?_).trans
      ((Set.encard_image_le (seq_toM ζ) (↑B : Set (Fin n))).trans
        (Set.encard_coe_eq_coe_finsetCard B).le)
    rintro y ⟨i, hi, rfl⟩
    rw [limit_function_identity ζ i (hP.mono fun m hm => hm.2.2.2.2.2.2.2.2.2.1 i)]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (z_in_weight_le_submodule i hi)
  have h_log_height_nonneg_3 : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (sequence_to_germ_tuple x) G = 0 ↔
      ∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0 := by
    intro G
    rw [MvPolynomial.aeval_def, show algebraMap K0 (ideal_geometry_conjectures.Z.germ_abbrev ℂ) = complex_germ_coe.comp (algebraMap K0 ℂ) from rfl,
      ← MvPolynomial.eval₂_map, show sequence_to_germ_tuple x = fun j => ((fun m => x m j : ℕ → ℂ) : ideal_geometry_conjectures.Z.germ_abbrev ℂ) from rfl,
      eval2_seq_commutes _ (RingHom.id ℂ) complex_germ_coe (fun _ => rfl) x, seq_zero_iff_eventually_zero_fraction_ring_meromorphic]
    simp only [MvPolynomial.eval₂_map, RingHom.id_comp, MvPolynomial.aeval_def]
  have log_height_nonneg_2 : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (shifted_power_bound ζ) G = 0 ↔
      ∀ᶠ m in hyp, MvPolynomial.aeval (x0 m) G = 0 := by
    intro G
    rw [MvPolynomial.aeval_def, show algebraMap K0 (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) =
        ((germ_ring_hom_map (algebraMap ℂ galois_analytic_division_framework)).comp complex_germ_coe).comp (algebraMap K0 ℂ) from rfl,
      ← MvPolynomial.eval₂_map, show shifted_power_bound ζ = fun i =>
        ((fun m => toM (fun s => ideal_geometry_conjectures.upper_half_part (ζ m i s)) : ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) from rfl,
      eval2_seq_commutes _ (algebraMap ℂ galois_analytic_division_framework) ((germ_ring_hom_map (algebraMap ℂ galois_analytic_division_framework)).comp complex_germ_coe) (fun _ => rfl),
      seq_zero_iff_eventually_zero_fraction_ring_meromorphic]
    constructor
    · intro h
      refine (h.and hP).mono fun m hm => ?_
      obtain ⟨hm, p_eq_maximal_ideal⟩ := hm
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, h_group_prop, -, -, -, -, -, -⟩ := p_eq_maximal_ideal
      exact (h_group_prop G).1 ((eval2_iff_aeval_upper_half_plane h4 (ζ m) hA hIm G).1 hm)
    · intro h
      refine (h.and hP).mono fun m hm => ?_
      obtain ⟨hm, p_eq_maximal_ideal⟩ := hm
      obtain ⟨-, -, -, -, -, -, -, -, -, hA, hIm, h_group_prop, -, -, -, -, -, -⟩ := p_eq_maximal_ideal
      exact (eval2_iff_aeval_upper_half_plane h4 (ζ m) hA hIm G).2 ((h_group_prop G).2 hm)
  have fiber_product_construction : ∀ G : MvPolynomial (Fin n) K0, MvPolynomial.aeval (shifted_power_bound ζ) G = 0 ↔
      MvPolynomial.aeval (sequence_to_germ_tuple x) G = 0 := by
    intro G
    rw [log_height_nonneg_2, h_log_height_nonneg_3]
    constructor
    · intro h
      exact (h.and hP).mono fun m hm => hm.2.2.2.2.2.2.2.1 G hm.1
    · intro h
      have hG : G ∈ Ideal.span (quadratic_form_bound_span : Set (MvPolynomial (Fin n) K0)) := (h_q_2 G).1 h
      exact hP.mono fun m hm => common_zero_of_ideal_span quadratic_form_bound_span (x0 m) hm.2.2.2.2.2.2.2.1 G hG
  have h_aeval_invariance_3 := ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree.alg_indep_result_5_transcendence_degree_aeval_invariance K0 (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (Fin n) (shifted_power_bound ζ) (sequence_to_germ_tuple x) fiber_product_construction
  have hB : shifted_power_bound ζ '' ↑J' ⊆ Set.range (algebraMap (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework)) := by
    rintro y ⟨i, hi, rfl⟩
    refine ⟨((fun m => ideal_geometry_conjectures.upper_half_part (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩) : ℕ → ℂ) : ideal_geometry_conjectures.Z.germ_abbrev ℂ), ?_⟩
    show ((fun m => algebraMap ℂ galois_analytic_division_framework (ideal_geometry_conjectures.upper_half_part (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩)) :
      ℕ → galois_analytic_division_framework) : ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) = shifted_power_bound ζ i
    rw [shifted_power_bound, Filter.Germ.coe_eq]
    refine hP.mono fun m hm => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJx, hJ'⟩ := hm
    have hconst : (fun s => ideal_geometry_conjectures.upper_half_part (ζ m i s)) =
        fun _ => ideal_geometry_conjectures.upper_half_part (ζ m i ⟨1 / 2, by norm_num, by norm_num⟩) := by
      funext s
      rcases (hJ' i).1 hi with left_kernel_of_one_minus_eps | hc
      · rw [hJx i left_kernel_of_one_minus_eps s, hJx i left_kernel_of_one_minus_eps]
      · rw [hc s]
    show algebraMap ℂ galois_analytic_division_framework _ = toM _
    rw [hconst, toM_of_constant_is_algebra_map]
  have hunion : shifted_power_bound ζ '' ↑U ∪ shifted_power_bound ζ '' ↑J' = shifted_power_bound ζ '' Set.univ := by
    rw [← Set.image_union]
    congr 1
    ext i
    by_cases h : i ∈ J' <;> simp [U]
  have trans_deg_subadd := transcendence_degree_subadditivity_fraction_ring_meromorphic (K := K0) (C := ideal_geometry_conjectures.Z.germ_abbrev ℂ) (F := ideal_geometry_conjectures.Z.germ_abbrev galois_analytic_division_framework) (shifted_power_bound ζ '' ↑U) (shifted_power_bound ζ '' ↑J') hB
  rw [hunion] at trans_deg_subadd

  let e := J'.orderEmbOfFin rfl
  let x' : ℕ → Fin J'.card → ℂ := fun m i => x m (e i)
  have hlt : J'.card < n := by
    have h1 : J' ≠ Finset.univ := fun h => hIJ' i0 kernel_preservation_bounded_height_polynomials_and_eigenform_existence (h ▸ Finset.mem_univ i0)
    simpa using (Finset.card_lt_iff_ne_univ J').2 h1
  have hpre : ∀ j ∈ J', ∃ j' : Fin J'.card, e j' = j := fun j hj => by
    have h1 : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hj
    exact h1
  have h_charpoly_eval : asymptotic_independence_condition K0 x' (((J \ main_structure_valuation_subgroup_factorization).image a).card + (T1 ∩ J').card) 0 := by
    unfold asymptotic_independence_condition
    refine ⟨hP.mono fun m hm => ⟨?_, by simp⟩, fun N i' k' h => hx.2 N (e i') (e k') ?_⟩
    · obtain ⟨hS, -, -, -, -, h_last_component_21, -, -, h5, -, -, -, -, -, -, -, -, -⟩ := hm
      let divisibility_data : Finset (Fin n) := ((J \ main_structure_valuation_subgroup_factorization).image a).image
        (fun k => if h : ∃ i ∈ J \ main_structure_valuation_subgroup_factorization, a i = k then h.choose else k) ∪ (T1 ∩ J')
      show ∃ T'' : Finset (Fin J'.card), T''.card ≤ _ ∧ ∀ i, _
      refine ⟨Finset.univ.filter (fun i' => e i' ∈ divisibility_data), ?_, fun i' => ?_⟩
      · calc (Finset.univ.filter (fun i' => e i' ∈ divisibility_data)).card ≤ divisibility_data.card :=
              Finset.card_le_card_of_injOn e (by intro i' hi'; exact (Finset.mem_filter.1 hi').2)
                e.injective.injOn
          _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
      · have h_index_bound_4 : e i' ∈ J' := Finset.orderEmbOfFin_mem J' rfl i'
        by_cases h_not_mem : e i' ∈ J
        · by_cases upper_bound_complexity_degree_bounds : e i' ∈ main_structure_valuation_subgroup_factorization
          · left
            exact ⟨x m (e i'), (hS.1 (e i')).1 upper_bound_complexity_degree_bounds, fun y hy => by
              rw [Set.mem_singleton_iff] at hy
              subst hy
              rfl⟩
          · right
            have hex : ∃ i ∈ J \ main_structure_valuation_subgroup_factorization, a i = a (e i') := ⟨e i', Finset.mem_sdiff.2 ⟨h_not_mem, upper_bound_complexity_degree_bounds⟩, rfl⟩
            obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := hex.choose_spec
            obtain ⟨j'', h_coeff_congr⟩ := hpre _ (j_plus_one_le _ (Finset.mem_sdiff.1 hc1).1)
            refine ⟨j'', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [h_coeff_congr]
              apply Finset.mem_union_left
              rw [Finset.mem_image]
              exact ⟨a (e i'), Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨h_not_mem, upper_bound_complexity_degree_bounds⟩), dif_pos hex⟩
            · obtain ⟨-, -, height_bound_implications, hN1⟩ := hS.2.2.2 (e i') upper_bound_complexity_degree_bounds
              obtain ⟨-, -, N2, hN2⟩ := hS.2.2.2 _ (Finset.mem_sdiff.1 hc1).2
              rw [norm_inv_two_complex_le_one] at hN2
              obtain ⟨K, hK⟩ := abc_analytic_foundation.J.hecke_relation_transitivity N2 height_bound_implications _ _ _ (abc_analytic_foundation.J.smith_normal_form_main_result_e _ _ _ hN2) hN1
              refine ⟨K, fun y hy => ?_⟩
              rw [Set.mem_singleton_iff] at hy
              subst hy
              show j_related_by_hecke K (x m (e j'')) (x m (e i'))
              rw [h_coeff_congr]
              exact hK
        · right
          have main_hypothesis_chain_two_unconditional := (h_equiv_outside (e i') h_not_mem).1 h_index_bound_4
          obtain ⟨j'', h_coeff_congr⟩ := hpre _ main_hypothesis_chain_two_unconditional
          refine ⟨j'', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [h_coeff_congr]
            exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨h_b_in_t1 _ h_not_mem, main_hypothesis_chain_two_unconditional⟩)
          · obtain ⟨-, N, hN⟩ := h_last_component_21 (e i') h_not_mem
            refine ⟨N, fun y hy => ?_⟩
            rw [Set.mem_singleton_iff] at hy
            subst hy
            show j_related_by_hecke N (x m (e j'')) (x m (e i'))
            rw [h_coeff_congr]
            exact abc_analytic_foundation.J.smith_normal_form_main_result_e _ _ _ (h5 N _ _ hN)
    · rcases h with h | h
      · exact Or.inl (e.injective.ne h)
      · exact Or.inr h
  have cardinality_bound_10 := construction_bound J'.card hlt K0 hK0 x' _ 0 h_charpoly_eval
  have hrange : Set.range (sequence_to_germ_tuple x') = sequence_to_germ_tuple x '' ↑J' := by
    rw [show sequence_to_germ_tuple x' = sequence_to_germ_tuple x ∘ e from rfl, Set.range_comp, Finset.range_orderEmbOfFin]
  have hv' : germ_transcendence_degree_germ_foundation K0 (Set.range (sequence_to_germ_tuple x')) = ideal_geometry_conjectures.rank_in_subset K0 (shifted_power_bound ζ '' ↑J') := by
    rw [hrange, h_aeval_invariance_3]
    rfl
  have boolean_component_weight : germ_transcendence_degree_germ_foundation K0 (Set.range (sequence_to_germ_tuple x)) = ideal_geometry_conjectures.rank_in_subset K0 (shifted_power_bound ζ '' Set.univ) := by
    rw [← Set.image_univ, h_aeval_invariance_3]
    rfl
  rw [boolean_component_weight]
  rw [hv'] at cardinality_bound_10
  have h_r_bound_le_qy : ideal_geometry_conjectures.rank_in_subset (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (shifted_power_bound ζ '' ↑U) ≤ U.card := transcendence_degree_finite_set_bound _ _
  have h_bound_plus_kappa : ideal_geometry_conjectures.rank_in_subset K0 (shifted_power_bound ζ '' ↑J') ≤ J'.card := transcendence_degree_finite_set_bound _ _
  have h_pow_le_pow_three : ideal_geometry_conjectures.rank_in_subset K0 (shifted_power_bound ζ '' Set.univ) ≤ n := by
    rw [← Finset.coe_univ]
    exact (transcendence_degree_finite_set_bound _ _).trans (by simp)
  have hUc : U.card = n - J'.card := by simp [U, Finset.card_compl]
  have h_j_le_integral : J'.card ≤ n := by simpa using Finset.card_le_univ J'
  have hBc : B.card ≤ (T1 \ (J' ∪ I)).card + 1 := Finset.card_insert_le _ _
  have hsplit : (T1 \ (J' ∪ I)).card + (T1 ∩ (J' ∪ I)).card = T1.card :=
    Finset.card_sdiff_add_card_inter _ _
  have hdisj : Disjoint (T1 ∩ J') I :=
    Finset.disjoint_left.2 (fun i hi h_upper_bound_12 => hIJ' i h_upper_bound_12 (Finset.mem_inter.1 hi).2)
  have hsub : (T1 ∩ J') ∪ I ⊆ T1 ∩ (J' ∪ I) := by
    intro i hi
    rcases Finset.mem_union.1 hi with h | h
    · exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h).1,
        Finset.mem_union_left _ (Finset.mem_inter.1 h).2⟩
    · exact Finset.mem_inter.2 ⟨h_subset_2 h, Finset.mem_union_right _ h⟩
  have h_alpha_eq_pr : (T1 ∩ J').card + I.card ≤ (T1 ∩ (J' ∪ I)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  generalize ideal_geometry_conjectures.rank_in_subset (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (seq_q_param_toM ζ '' ↑U) = int_to_real_matrix at h1 rank_subset_bound
  generalize ideal_geometry_conjectures.rank_in_subset (ideal_geometry_conjectures.Z.germ_abbrev ℂ) (shifted_power_bound ζ '' ↑U) = yR at h1 trans_deg_subadd h_r_bound_le_qy
  generalize ideal_geometry_conjectures.rank_in_subset K0 (shifted_power_bound ζ '' ↑J') = h_rank at trans_deg_subadd cardinality_bound_10 h_bound_plus_kappa
  generalize ideal_geometry_conjectures.rank_in_subset K0 (shifted_power_bound ζ '' Set.univ) = mk_ring_element_from_cd at trans_deg_subadd h_pow_le_pow_three ⊢
  lift int_to_real_matrix to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) rank_subset_bound
  lift yR to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) h_r_bound_le_qy
  lift h_rank to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) h_bound_plus_kappa
  lift mk_ring_element_from_cd to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top _) h_pow_le_pow_three
  norm_cast at h1 rank_subset_bound trans_deg_subadd cardinality_bound_10 ⊢
  omega

end

end ideal_geometry_conjectures.Z.fraction_ring_meromorphic
