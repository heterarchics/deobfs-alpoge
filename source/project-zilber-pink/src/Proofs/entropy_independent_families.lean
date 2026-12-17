module

public import Proofs.cone_construction_error_bound
public import Proofs.cone_decomposition_slices
public import Proofs.gaussian_factor_summation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone

section section_name_108
variable {σ Γ : Type} [Fintype σ] [DecidableEq σ]

theorem entropy_subadditivity_additive_combinatorics_sieve (F : saturation_set → σ → Γ) (hF : ∀ α, Loc fun ω => F ω α) : H F ≤ ∑ α, H fun ω => F ω α := by
  have key : ∀ s : Finset σ, H (fun ω (x : s) => F ω x) ≤ ∑ α ∈ s, H fun ω => F ω α := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hc : Loc fun _ : saturation_set => () := ⟨∅, fun _ _ _ => rfl⟩
      have h0 := entropy_bound_by_cardinality hc ()
      have hpr : probability_x (fun _ : saturation_set => () ≠ ()) = 0 := by simp [probability_x]
      rw [hpr] at h0
      simp only [Real.binEntropy_zero, zero_mul, add_zero] at h0
      have h1 : H (fun ω (x : (∅ : Finset σ)) => F ω x) ≤ H fun _ : saturation_set => () :=
        entropy_deterministic_map hc fun ω ω' _ => funext fun x => absurd x.2 (Finset.notMem_empty _)
      simpa using h1.trans h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hs : Loc fun ω (x : s) => F ω x := Loc.iInf_mem_x (Z := fun (x : s) ω => F ω x) fun x => hF x
      have h_sum_elim_eq : measurable_wrt (fun ω (x : (insert a s : Finset σ)) => F ω x)
          (pair_height_add (fun ω => F ω a) fun ω (x : s) => F ω x) := by
        intro ω ω' h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
        funext ⟨x, hx⟩
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact h1
        · exact congrFun h2 ⟨x, hx'⟩
      calc H (fun ω (x : (insert a s : Finset σ)) => F ω x)
          ≤ H (pair_height_add (fun ω => F ω a) fun ω (x : s) => F ω x) := entropy_deterministic_map ((hF a).pair_height_add hs) h_sum_elim_eq
        _ ≤ H (fun ω => F ω a) + H (fun ω (x : s) => F ω x) := entropy_pair_subadditivity (hF a) hs
        _ ≤ _ := by linarith
  calc H F ≤ H (fun ω (x : (Finset.univ : Finset σ)) => F ω x) :=
        entropy_deterministic_map (Loc.iInf_mem_x (Z := fun (x : (Finset.univ : Finset σ)) ω => F ω x) fun x => hF x)
          fun ω ω' h => funext fun α => congrFun h ⟨α, Finset.mem_univ α⟩
    _ ≤ _ := key _

theorem shifted_family_is_smooth {m : ℕ} [NeZero m] {i j : σ} (hij : i ≠ j) {E : σ → saturation_set → ZMod m}
    (hE : proper_analytic_action_data fun ω α => E α ω) (s : ZMod m) : proper_analytic_action_data fun ω α => update_add_multiple_additive_combinatorics_sieve E i j s α ω := by
  let e : (σ → ZMod m) ≃ (σ → ZMod m) :=
    { toFun := fun x => Function.update x i (x i + s * x j)
      invFun := fun x => Function.update x i (x i - s * x j)
      left_inv := fun x => by
        funext α
        by_cases h : α = i
        · subst h; simp [Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne h]
      right_inv := fun x => by
        funext α
        by_cases h : α = i
        · subst h; simp [Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne h] }
  have h := equiv_preserves_valid_config hE e
  convert h using 1
  funext ω α
  by_cases h : α = i
  · subst h; simp [e, update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne hij.symm]
  · simp [e, update_add_multiple_additive_combinatorics_sieve, Function.update_of_ne h]

end section_name_108

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem distance_bound_independent_families {n : ℕ} (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) {ϱ : ℝ≥0}
    (h_kernel_cond : ∀ α, ∀ μ ∈ support_interval p, b α 0 μ ≤ ϱ) {i j : σ} (hij : i ≠ j) {E E'' : σ → saturation_set → ZMod (p ^ n)}
    (hE : proper_analytic_action_data fun ω α => E α ω) (h_inclusion_matrix : proper_analytic_action_data fun ω α => E'' α ω) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (h : ∀ (s : ZMod (p ^ n)) α, probability_x (fun ω => update_add_multiple_additive_combinatorics_sieve E i j s α ω ≠ update_add_multiple_additive_combinatorics_sieve E'' i j s α ω) ≤ ε)
    (s : ℤ) :
    dist (cone_construction_additive_combinatorics_sieve S n b E i j s) (cone_construction_additive_combinatorics_sieve S n b E'' i j s) ≤
      4 * ϱ * (√(Fintype.card σ) * mutual_info_fano_fintype ε (n * Real.log p)) := by
  have h₁ := shifted_family_is_smooth hij hE (s : ZMod (p ^ n))
  have h₂ := shifted_family_is_smooth hij h_inclusion_matrix (s : ZMod (p ^ n))
  refine (cone_lipschitz_in_F S hb h_kernel_cond h₁ h₂).trans ?_
  gcongr
  rw [mutual_info_fano_fintype, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hloc : ∀ α, Loc fun ω => update_add_multiple_additive_combinatorics_sieve E i j (s : ZMod (p ^ n)) α ω -
      update_add_multiple_additive_combinatorics_sieve E'' i j (s : ZMod (p ^ n)) α ω := fun α =>
    (h₁.1.pair_height_add h₂.1).comp fun x : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) => x.1 α - x.2 α
  refine (entropy_subadditivity_additive_combinatorics_sieve _ hloc).trans ?_
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) = n * Real.log p := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have nonvanishing_log_representation : 0 ≤ (n : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  calc ∑ α, H (fun ω => update_add_multiple_additive_combinatorics_sieve E i j (s : ZMod (p ^ n)) α ω - update_add_multiple_additive_combinatorics_sieve E'' i j (s : ZMod (p ^ n)) α ω)
      ≤ ∑ _α : σ, (Real.binEntropy ε + ε * (n * Real.log p)) := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine (entropy_bound_by_cardinality (hloc α) 0).trans ?_
        have hq : probability_x (fun ω => update_add_multiple_additive_combinatorics_sieve E i j (s : ZMod (p ^ n)) α ω -
            update_add_multiple_additive_combinatorics_sieve E'' i j (s : ZMod (p ^ n)) α ω ≠ 0) ≤ ε := by
          simpa only [ne_eq, sub_eq_zero] using h (s : ZMod (p ^ n)) α
        have zero_character_bounded_denominator : 0 ≤ probability_x (fun ω => update_add_multiple_additive_combinatorics_sieve E i j (s : ZMod (p ^ n)) α ω -
            update_add_multiple_additive_combinatorics_sieve E'' i j (s : ZMod (p ^ n)) α ω ≠ 0) := by
          unfold probability_x; exact MeasureTheory.measureReal_nonneg
        rw [hcard]
        gcongr
        exact Real.binEntropy_strictMonoOn.monotoneOn ⟨zero_character_bounded_denominator, by linarith⟩ ⟨hε, by linarith⟩ hq
    _ = Fintype.card σ * (Real.binEntropy ε + ε * (n * Real.log p)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem norm_difference_bound_additive_combinatorics_sieve {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) :
    p_adic_norm_formula (fibonacci_map_zmod_p p N z r) ^ 2 - p_adic_norm_formula (fibonacci_map_zmod_p p N z' r) ^ 2 ≤
      (∑ v ∈ N, dist (z v) (z' v)) * ∑ v ∈ N, (p_adic_norm_formula (z v) + p_adic_norm_formula (z' v)) := by
  have hd := lipschitz_homomorphism_fiber_function.lipschitz_orthogonal_lift_decomposition N r (z := z) (z' := z')
  have hn : ∀ y : OnePoint (ZMod p) → M.F, p_adic_norm_formula (fibonacci_map_zmod_p p N y r) ≤ ∑ v ∈ N, p_adic_norm_formula (y v) := fun y => by
    have h := lipschitz_homomorphism_fiber_function.lipschitz_orthogonal_lift_decomposition N r (z := y) (z' := fun _ => 0)
    rw [lipschitz_homomorphism_fiber_function.vanishing_of_constant_function] at h
    exact h
  have ha := hn z
  have hb := hn z'
  have h0 : 0 ≤ p_adic_norm_formula (fibonacci_map_zmod_p p N z' r) := dist_nonneg
  have k_nonneg : 0 ≤ p_adic_norm_formula (fibonacci_map_zmod_p p N z r) := dist_nonneg
  have distance_triangle_ineq : p_adic_norm_formula (fibonacci_map_zmod_p p N z r) - p_adic_norm_formula (fibonacci_map_zmod_p p N z' r) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
    have := dist_triangle (fibonacci_map_zmod_p p N z r) (fibonacci_map_zmod_p p N z' r) 0
    unfold p_adic_norm_formula
    linarith
  rw [Finset.sum_add_distrib]
  have hD : 0 ≤ ∑ v ∈ N, dist (z v) (z' v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  nlinarith [mul_le_mul_of_nonneg_right distance_triangle_ineq (add_nonneg k_nonneg h0), mul_le_mul_of_nonneg_left (add_le_add ha hb) hD]

end additive_combinatorics_sieve
