module
public import Proofs.geometric_height_statements

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements.lift_implies_pair_of_implications
open NumberField Module TopologicalSpace bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness proper_integral_group_object_etale_derivations_galois_spectrum

theorem evaluation_divisibility_monotone {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem divisibility_at_zero_divisibility_degree_wronskian_bound {τ R : Type} [CommRing R] {g : ℕ} (y : τ → R) (hg : 1 ≤ g) : bounded_dependence_with_constant g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using Nat.one_le_two_pow

theorem exists_upper_bound_finite_nat {ι : Type} [Fintype ι] (b : ι → ℕ) : ∃ g, ∀ i, b i ≤ g :=
  ⟨Finset.univ.sup b, fun i ↦ Finset.le_sup (Finset.mem_univ i)⟩

theorem log_bound_monotone_in_divisor (hL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F) {N₁ N₂ : ℕ+}
    (h : N₁ ∣ N₂) : Real.log (w.bound N₁) ≤ Real.log (w.bound N₂) := by
  obtain ⟨c, rfl⟩ := h
  have h₁ := (hL F).2.1 w N₁ c
  have h₂ := ((hL F).2.1 w c N₁).1
  rw [h₁.2.1]
  exact Real.log_le_log (by linarith [h₁.1]) (le_mul_of_one_le_right (by linarith [h₁.1]) h₂)

theorem log_bound_pow (hL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F) (N : ℕ+) (M : ℕ) :
    Real.log (w.bound (N ^ M)) = M * Real.log (w.bound N) := by
  have hpos : ∀ N' : ℕ+, 0 < w.bound N' := fun N' ↦ lt_of_lt_of_le one_pos ((hL F).2.1 w N' 1).1
  induction M with
  | zero =>
    have h := ((hL F).2.1 w 1 1).2.1
    rw [mul_one] at h
    have h1 : w.bound 1 = 1 := by
      have := hpos 1
      nlinarith
    simp [h1]
  | succ M ih =>
    rw [pow_succ, ((hL F).2.1 w _ _).2.1, Real.log_mul (hpos _).ne' (hpos _).ne', ih]
    push_cast
    ring

theorem weight_bound_le_product (hL : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] (w : valuation_subring_data_reduced_basis_valuation F) {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : ι → ℕ+) (i : ι) : w.bound (M i) ≤ w.bound (∏ j, M j) := by
  have hB := (hL F).2.1 w
  rw [← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i), (hB _ _).2.1]
  have h1 := (hB (M i) 1).1
  have h2 := (hB (∏ j ∈ Finset.univ.erase i, M j) 1).1
  nlinarith

theorem uniform_log_bound_for_sheaf_data (hL : main_hypotheses_bundle_main_approximation_theorem) (hW : log_bounded_on_divisor_complement) {k : Type} [Field k] [NumberField k]
    {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {q s : ℕ} (𝒜 : V.extended_polynomial_valuation_conditions q s) (Y : V.X.IdealSheafData) (l : V.real_valued_invariant) {n : ℕ}
    (h : Fin (q + 1) → Fin n → V.K) (hl : bounded_height_function Y l) (hh : ∀ i, generates_ideal_on_affine_open Y (𝒜.U i) (h i))
    (N : ℕ+) : ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : valuation_subring_data_reduced_basis_valuation F)
      (i : Fin (q + 1)), P.pt ∈ (𝒜.U i).1 → P.pt ∉ Y.support → (∀ j, w.norm (P.gen_element_of_index_schanuel_main_existence (𝒜.t i j)) ≤ w.bound N) →
        |l F P w + Real.log (⨆ j, w.norm (P.gen_element_of_index_schanuel_main_existence (h i j)))| ≤ Real.log (w.bound N') := by
  classical
  choose M hM using fun i ↦ hW k V Y l (𝒜.U i) n (h i) s (𝒜.t i) hl (hh i) (𝒜.psi_eval_dense_set_cover_map i) N
  refine ⟨∏ i, M i, fun F _ _ _ P w i hU hY hb ↦ ?_⟩
  refine (hM i F P w hU hY hb).trans (Real.log_le_log ?_ (weight_bound_le_product hL w M i))
  exact lt_of_lt_of_le one_pos ((hL F).2.1 w (M i) 1).1

theorem bounded_basis_existence (hG : ideal_sheaf_finite_support_statement) {k : Type} [Field k] [NumberField k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {q s : ℕ} (𝒜 : V.extended_polynomial_valuation_conditions q s)
    (Y : V.X.IdealSheafData) : ∃ (n : ℕ) (h : Fin (q + 1) → ℕ → V.K), (∀ a, ∀ i ≥ n, h a i = 0) ∧
      ∀ a, ∀ m ≥ n, generates_ideal_on_affine_open Y (𝒜.U a) fun i : Fin m ↦ h a i := by
  choose n h h0 hgen using fun a ↦ (hG k V Y).2 (𝒜.U a)
  obtain ⟨n₀, hn₀⟩ := exists_upper_bound_finite_nat n
  exact ⟨n₀, h, fun a i hi ↦ h0 a i ((hn₀ a).trans hi), fun a m hm ↦ hgen a m ((hn₀ a).trans hm)⟩

end bounded_height_framework.distance_completeness.geometric_height_bound_statements.lift_implies_pair_of_implications
