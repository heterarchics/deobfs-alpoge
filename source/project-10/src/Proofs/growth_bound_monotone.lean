module
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open MvPolynomial Module
open Fintype (card)

private lemma poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma monotone_in_degree_parameter_height_bound_implication_chain {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

private lemma monotone_growth_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (monotone_growth_bound hG) hij b).trans (hG.1.iterate j hb)

private lemma linear_bound_by_monotone_function {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : (b + 1) * (b + 2) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc (b + 1) * (b + 2) ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma sum_bound_via_growth {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {a b d M : ℕ} (ha : a ≤ b * M) (hb : b ≤ M)
    (hd : d ≤ M) : a + b + b + d + 2 ≤ G M := by
  have := linear_bound_by_monotone_function hG M
  have : b * M ≤ M * M := Nat.mul_le_mul_right _ hb
  nlinarith

private lemma wronskian_equivalence {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) :
    wronskian_determinant_diophantine_approximation_framework_2_2 d u = derivation_logarithmic_matrix.determinant_ratio d u :=
  (Matrix.det_transpose _).symm

private lemma transcendence_basis_decomposition {K ι ι' : Type} [Field K] [CharZero K] {x : ι → K}
    {t : ι' → K} (h : IsTranscendenceBasis ℚ (Sum.elim x t)) : IsTranscendenceBasis (gen x) t := by
  rw [IntermediateField.isTranscendenceBasis_adjoin_iff]
  have hswap : Sum.elim x t ∘ Sum.swap = Sum.elim t x := by ext (_ | _) <;> rfl
  have hind : AlgebraicIndependent ℚ (Sum.elim t x) :=
    hswap ▸ h.1.comp _ Sum.swap_leftInverse.injective
  refine (AlgebraicIndependent.sumElim_iff.mp hind).2.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  have := h.isAlgebraic
  rw [show Algebra.adjoin ℚ (Set.range (Sum.elim x t)) =
    (Algebra.adjoin (Algebra.adjoin ℚ (Set.range x)) (Set.range t)).restrictScalars ℚ by
      rw [Set.Sum.elim_range, Algebra.adjoin_union_eq_adjoin_adjoin]] at this
  exact this

private lemma top_is_finitely_generated_over_intermediate {K ι : Type} [Field K] [CharZero K] [Finite ι]
    (L : IntermediateField ℚ K) (v : ι → K) (boolean_component_weight : gen v = ⊤) :
    (⊤ : IntermediateField L K).FG := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨Finset.univ.image v, eq_top_iff.mpr fun x _ => ?_⟩
  have hx : x ∈ gen v := boolean_component_weight ▸ IntermediateField.mem_top
  have hle : gen v ≤
      (IntermediateField.adjoin L (↑(Finset.univ.image v) : Set K)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ =>
      IntermediateField.subset_adjoin L _ (by simp [← hi])
  exact hle hx

private lemma derivation_in_span_of_basis_derivations (ext : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (X : transcendence_data_diophantine_approximation_framework_2)
    (E : Derivation ℚ X.K X.K) (hE : derivation_logarithmic_matrix.derivation_annihilated_by_dual X.κ E) :
    E ∈ Submodule.span X.K (Set.range X.D) := by
  have hsum : E = ∑ i, E (X.T i) • X.D i := by
    refine sub_eq_zero.mp (ext X.K X.κ X.K (Fin X.s) X.T X.basis _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => X.vertical i x hx]
    · intro i
      simp [X.dual]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

section Point
variable {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F)

private lemma val_eq_phi_on_sub {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ :=
  dite_eq_left hx

private lemma valuation_multiplicative_height_bound_algebraic_independence {x x' : K} (hx : x ∈ z.A) (hx' : x' ∈ z.A) :
    z.val (x * x') = z.val x * z.val x' := by
  rw [val_eq_phi_on_sub z hx, val_eq_phi_on_sub z hx', val_eq_phi_on_sub z (z.A.mul_mem hx hx'), ← map_mul]
  rfl

private lemma valuation_one_height_bound_algebraic_independence : z.val 1 = 1 := by
  rw [val_eq_phi_on_sub z z.A.one_mem]
  exact map_one z.φ

private lemma valuation_zero_height_bound_algebraic_independence : z.val 0 = 0 := by
  rw [val_eq_phi_on_sub z z.A.zero_mem]
  exact map_zero z.φ

private lemma val_inv_mul_2 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x⁻¹ * z.val x = 1 := by
  rw [← valuation_multiplicative_height_bound_algebraic_independence z hx' hx, inv_mul_cancel₀ h0, valuation_one_height_bound_algebraic_independence]

private lemma exists_normalizing_element {β : Type} [Finite β] (v : AbsoluteValue F ℝ) (M : β → K)
    (hM : ∀ b, M b ∈ z.A ∧ (M b)⁻¹ ∈ z.A) {b₁ : β} (h₁ : M b₁ ≠ 0) :
    ∃ b₀, M b₀ ≠ 0 ∧ z.val (M b₀) ≠ 0 ∧ ∀ b, v (z.val (M b / M b₀)) ≤ 1 := by
  classical
  have := Fintype.ofFinite β
  obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun b => M b ≠ 0)
    (fun b => v (z.val (M b))) ⟨b₁, by simpa using h₁⟩
  have h₀ : M b₀ ≠ 0 := (Finset.mem_filter.mp hb₀).2
  have hinv := val_inv_mul_2 z (hM b₀).1 (hM b₀).2 h₀
  have boolean_component_weight : z.val (M b₀) ≠ 0 := right_ne_zero_of_mul_eq_one hinv
  refine ⟨b₀, h₀, boolean_component_weight, fun b => ?_⟩
  by_cases hb : M b = 0
  · simp [hb, valuation_zero_height_bound_algebraic_independence]
  rw [div_eq_mul_inv, valuation_multiplicative_height_bound_algebraic_independence z (hM b).1 (hM b₀).2, map_mul]
  have hle : v (z.val (M b)) ≤ v (z.val (M b₀)) := hmax b (by simpa using hb)
  have house_one_le_one_house_function_and_theta_polynomials : v (z.val (M b₀)⁻¹) * v (z.val (M b₀)) = 1 := by rw [← map_mul, hinv, map_one]
  nlinarith [v.nonneg (z.val (M b₀)⁻¹)]

end Point

private lemma bounded_integral_element_estimate_field_extension_transfer {G : ℕ → ℕ} (hR : field_integral_bound G) (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ)
    {γ ι : Type} [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K) (ρ : E.K) (P : Prop)
    (hc : E.good_tuple_structure_truncated_gauge_approximation g c) (hy : E.good_tuple_structure_truncated_gauge_approximation g y) (hρ : bounded_dependence_with_constant g E.y ρ)
    (h : P → IsIntegral (Algebra.adjoin (gen c) (Set.range y)) ρ) :
    ∃ S : Finset E.K, bounded_family_operations (G g) E.y S ∧ (∀ a ∈ S, a ∈ gen c) ∧ ∀ (F : Type) [Field F]
      (z : valuation_data_diophantine_approximation_framework_2 E.K F), (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) → ρ ∈ z.A →
      ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ a ∈ S, w (z.val a) ≤ μ) →
      (∀ i, w (z.val (y i)) ≤ 1) → P →
        w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ) := by
  by_cases hP : P
  · obtain ⟨S, hS, hSc, hb⟩ := hR E g γ ι c y ρ hc hy hρ (h hP)
    exact ⟨S, hS, hSc, fun F _ z hS hy hρ w μ hμ hw hy' _ => hb F z hS hy hρ w μ hμ hw hy'⟩
  · exact ⟨∅, ⟨by simp, by simp⟩, by simp, fun _ _ _ _ _ _ _ _ _ _ _ hp => absurd hp hP⟩

private lemma absolute_value_bound_via_normalization {K F β : Type} [Field K] [Field F] [Finite β] (z : valuation_data_diophantine_approximation_framework_2 K F)
    (v : AbsoluteValue F ℝ) (N r : ℝ) (f : K) (M : β → K) (hM : ∀ b, M b ∈ z.A ∧ (M b)⁻¹ ∈ z.A)
    (hf : f ∈ z.A) {b₁ : β} (h₁ : M b₁ ≠ 0)
    (bounded_integral_power_and_root : ∀ b₀, M b₀ ≠ 0 → (∀ b, v (z.val (M b / M b₀)) ≤ 1) →
      v (z.val (f / M b₀)) ≤ N * r ∧ (IsNonarchimedean v → v (z.val (f / M b₀)) ≤ r)) :
    ∃ b₀, z.val (M b₀) ≠ 0 ∧ v (z.val f) ≤ N * r * v (z.val (M b₀)) ∧
      (IsNonarchimedean v → v (z.val f) ≤ r * v (z.val (M b₀))) := by
  obtain ⟨b₀, h0, cons_le_sum_pairs, hle⟩ := exists_normalizing_element z v M hM h₁
  obtain ⟨hb, hb'⟩ := bounded_integral_power_and_root b₀ h0 hle
  have hq : f / M b₀ ∈ z.A := by rw [div_eq_mul_inv]; exact z.A.mul_mem hf (hM b₀).2
  have complex_sign_to_zmod2 : v (z.val f) = v (z.val (f / M b₀)) * v (z.val (M b₀)) := by
    rw [← map_mul, ← valuation_multiplicative_height_bound_algebraic_independence z hq (hM b₀).1, div_mul_cancel₀ _ h0]
  refine ⟨b₀, cons_le_sum_pairs, ?_, fun hna => ?_⟩
  · rw [complex_sign_to_zmod2]; exact mul_le_mul_of_nonneg_right hb (v.nonneg _)
  · rw [complex_sign_to_zmod2]; exact mul_le_mul_of_nonneg_right (hb' hna) (v.nonneg _)

private lemma derivation_preserves_relation_field_extension_transfer {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hS : size_bound_class.entropy_admissibility G) (h_theta_transform : field_derivation_closure G)
    {g : ℕ} {X : transcendence_data_diophantine_approximation_framework_2} {τ γ μ : Type} [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K}
    {c : γ → X.K} {w : μ → X.K} (hX : field_extension_data g X y c w) {m : ℕ} (j : Fin m → γ)
    (hbasis : IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T)) {x₀ : X.K} (hx₀ : bounded_dependence_with_constant g y x₀)
    (d : Derivation ℚ X.K X.K) (hc : ∀ b, d (c (j b)) = 0 ∨ d (c (j b)) = 1)
    (h_poly_ideal : ∀ i, d (X.T i) = 0 ∨ d (X.T i) = 1) {x : X.K} (hx : bounded_dependence_with_constant g y x) :
    bounded_dependence_with_constant (G^[4] (2 * g)) y (d x / x) := by
  classical
  let E : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have hg : ∀ i, g ≤ G^[i] (2 * g) := fun i =>
    (by omega : g ≤ 2 * g).trans (iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le i) le_rfl)
  have height_zero_one_bound : ∀ v : X.K, v = 0 ∨ v = 1 → bounded_dependence_with_constant (G (2 * g)) y v := by
    have h₀ : bounded_dependence_with_constant (2 * g) y x₀ := monotone_in_degree_parameter_height_bound_implication_chain (hg 0) hx₀
    have hq := (hS.1 E (2 * g) _ _ h₀ h₀).2.2.2.2.2
    rintro v (rfl | rfl)
    · simpa using hq 0 (by simp)
    · simpa using hq 1 (by simpa using Nat.one_le_two_pow)
  have h_ring_hom_inj : Function.Injective j := fun a b h =>
    Sum.inl_injective (hbasis.1.injective (by simp [h]))
  have hm : m ≤ card γ := by simpa using Fintype.card_le_of_injective j h_ring_hom_inj
  have hsub : gen (c ∘ j) ≤ X.κ := hX.base ▸
    IntermediateField.adjoin.mono ℚ _ _ (Set.range_comp_subset_range j c)
  let X' : transcendence_data_diophantine_approximation_framework_2 :=
    { K := X.K, κ := gen (c ∘ j), fg_condition := ⟨Finset.univ.image (c ∘ j), by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩,
      fg := top_is_finitely_generated_over_intermediate _ _ hX.top, s := X.s, T := X.T,
      basis := transcendence_basis_decomposition hbasis, D := X.D,
      vertical := fun i x hx => X.vertical i x (hsub hx), dual := X.dual }
  have h_card_le := hX.card_le
  have bound_monotone_exponent : ∀ {x : X.K}, bounded_dependence_with_constant g y x → bounded_dependence_with_constant (G (2 * g)) y x := fun h =>
    monotone_in_degree_parameter_height_bound_implication_chain (hg 1) h
  have hX' : field_extension_data (G (2 * g)) X' y (c ∘ j) (Sum.elim c w) :=
    { indep := hX.indep, base := rfl
      top := by
        rw [eq_top_iff, ← hX.top]
        exact IntermediateField.adjoin.mono ℚ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨.inr l, rfl⟩)
      card_le := by
        have : 2 * g ≤ G^[1] (2 * g) := monotone_growth_bound hG _
        simp only [Fintype.card_sum, Fintype.card_fin]
        change card τ + m + (card γ + card μ) + X.s ≤ G^[1] (2 * g)
        omega
      size := ⟨fun b => bound_monotone_exponent (hX.size.1 (j b)), fun l => by
        cases l with
        | inl b => exact bound_monotone_exponent (hX.size.1 b)
        | inr b => exact bound_monotone_exponent (hX.size.2.1 b), fun i => bound_monotone_exponent (hX.size.2.2 i)⟩ }
  have hd : bounded_dependence_with_constant (G^[2] (2 * g)) y (d x) :=
    h_theta_transform (G (2 * g)) X' τ (Fin m) (γ ⊕ μ) y (c ∘ j) (Sum.elim c w) d hX'
      (fun b => height_zero_one_bound _ (hc b)) (fun i => height_zero_one_bound _ (h_poly_ideal i)) x (bound_monotone_exponent hx)
  have hi : bounded_dependence_with_constant (G^[3] (2 * g)) y x⁻¹ :=
    (hS.1 E (G^[2] (2 * g)) x x (monotone_in_degree_parameter_height_bound_implication_chain (hg 2) hx) (monotone_in_degree_parameter_height_bound_implication_chain (hg 2) hx)).2.2.2.1
  rw [div_eq_mul_inv]
  exact (hS.1 E (G^[3] (2 * g)) _ _ (monotone_in_degree_parameter_height_bound_implication_chain (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) le_rfl)
    hd) hi).2.1

theorem main_theorem_combined_lift_preservation : field_prop_combined_lift_preservation_2 := by
  classical
  intro term_bxchzb h_intro_9 h_hyp_2 h_intro_14 G G' hL hS h_theta_transform hR g X τ γ μ _ _ _ y c w hX K₀ _ _ h_kernel_3 ι n shift_deriv
    T₀ hT B _ u hcard hu left_kernel_of_one_minus_eps
  rcases isEmpty_or_nonempty B with hB | ⟨⟨a₀⟩⟩
  · exact ⟨1, ∅, ∅, ⟨by simp, by simp⟩, by simp, subset_rfl, fun F _ z _ =>
      ⟨by rw [valuation_one_height_bound_algebraic_independence]; exact one_ne_zero, fun _ _ _ _ a => isEmptyElim a⟩⟩
  obtain ⟨k, m, e, δ, ψ, j, hψ, hbasis, hδ, hcon⟩ := term_bxchzb X γ c hX.base K₀ h_kernel_3 ι n shift_deriv T₀ hT
  have hG := hL.1
  set tag_of : ℕ → ℕ := fun i => G^[i] (2 * g)
  have tail_sum_recursion : ∀ i, G (tag_of i) = tag_of (i + 1) := fun i =>
    (Function.iterate_succ_apply' G i _).symm
  have support_set_monotone_in_j : ∀ {i i'}, i ≤ i' → tag_of i ≤ tag_of i' := fun h => iterate_monotone_teichmuller_lift_construction_3 hG h le_rfl
  have two_le : 2 * g ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have to_stepFunction_zero : tag_of 0 = 2 * g := rfl
  have pow_le : (g + 2) ^ (g + 2) ≤ tag_of 1 :=
    (hG.2 g).trans ((hG.1 (by omega : g ≤ 2 * g)).trans_eq (Function.iterate_one G ▸ rfl))
  have even_floor_le_weight : ∀ i ≤ 98, tag_of i ≤ G' g := fun i hi =>
    calc tag_of i = G^[i] (2 * g) := rfl
      _ ≤ G^[i] (G g) := hG.1.iterate i two_le
      _ = G^[i + 1] g := (Function.iterate_succ_apply G i g).symm
      _ ≤ G^[99] g := iterate_monotone_teichmuller_lift_construction_3 hG (by omega) le_rfl
      _ ≤ G' g := hL.2 g
  have h_card_le := hX.card_le
  have hs : X.s ≤ g := by omega
  have hng : n ≤ g := by omega
  have hgl : ∀ i, g ≤ tag_of i := fun i => (show g ≤ tag_of 0 by omega).trans (support_set_monotone_in_j (Nat.zero_le i))
  let E : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have bound_monotone_exponent : ∀ {i i' : ℕ} {x : X.K}, i ≤ i' → bounded_dependence_with_constant (tag_of i) y x → bounded_dependence_with_constant (tag_of i') y x :=
    fun h => monotone_in_degree_parameter_height_bound_implication_chain (support_set_monotone_in_j h)
  have hg : ∀ i {x : X.K}, bounded_dependence_with_constant g y x → bounded_dependence_with_constant (tag_of i) y x := fun i =>
    monotone_in_degree_parameter_height_bound_implication_chain (hgl i)
  have hmul : ∀ i {x x' : X.K}, bounded_dependence_with_constant (tag_of i) y x → bounded_dependence_with_constant (tag_of i) y x' →
      bounded_dependence_with_constant (tag_of (i + 1)) y (x * x') := fun i {x x'} hx hx' => by
    rw [← tail_sum_recursion]; exact (hS.1 E (tag_of i) x x' hx hx').2.1
  have hinv : ∀ i {x : X.K}, bounded_dependence_with_constant (tag_of i) y x → bounded_dependence_with_constant (tag_of (i + 1)) y x⁻¹ :=
    fun i {x} hx => by rw [← tail_sum_recursion]; exact (hS.1 E (tag_of i) x x hx hx).2.2.2.1
  have det_bound_divisibility : ∀ i {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι X.K), card ι ≤ tag_of i →
      (∀ a b, bounded_dependence_with_constant (tag_of i) y (M a b)) → bounded_dependence_with_constant (tag_of (i + 1)) y M.det :=
    fun i ι _ _ M hc hM => by rw [← tail_sum_recursion]; exact (hS.2.1 E (tag_of i) ι).2 M hc hM
  have hdx : ∀ d : Derivation ℚ X.K X.K, (∀ b, d (c (j b)) = 0 ∨ d (c (j b)) = 1) →
      (∀ i, d (X.T i) = 0 ∨ d (X.T i) = 1) → ∀ x, bounded_dependence_with_constant g y x →
        bounded_dependence_with_constant (tag_of 4) y (d x / x) := fun d hc h_poly_ideal x hx =>
    derivation_preserves_relation_field_extension_transfer hG hS h_theta_transform hX j hbasis (left_kernel_of_one_minus_eps a₀).2 d hc h_poly_ideal hx
  have cubic_diophantine_bound_for_helper_fn : ∀ l : Fin k ⊕ Fin X.s,
      (∀ b, Sum.elim δ X.D l (c (j b)) = 0 ∨ Sum.elim δ X.D l (c (j b)) = 1) ∧
      ∀ i, Sum.elim δ X.D l (X.T i) = 0 ∨ Sum.elim δ X.D l (X.T i) = 1 := by
    rintro (a | i)
    · exact ⟨(hδ a).2.2, fun i => .inl ((hδ a).2.1 i)⟩
    · refine ⟨fun b => .inl (X.vertical i _ ?_), fun i' => ?_⟩
      · exact hX.base ▸ IntermediateField.subset_adjoin ℚ _ ⟨j b, rfl⟩
      · simp only [Sum.elim_inr, X.dual]
        split_ifs <;> simp
  let ξ : B → Fin k ⊕ Fin X.s → X.K := fun a => ι ∘ u a ∘ e
  let full : B → X.K := fun a => derivation_logarithmic_matrix.determinant_ratio (Sum.elim δ X.D) (ξ a)
  let β := Fin X.s → Fin k ⊕ Fin X.s
  let linear_independence_gives_single_in_span : B → β → X.K := fun a b => derivation_logarithmic_matrix.determinant_ratio X.D (ξ a ∘ b)
  have main_result_q_submodule_and_formal_series : card (Fin k ⊕ Fin X.s) = n := by simpa using Fintype.card_congr e
  have term_hoewre : ∀ a, bounded_dependence_with_constant (tag_of 5) y (full a) := fun a =>
    det_bound_divisibility 4 _ (by rw [main_result_q_submodule_and_formal_series]; exact hng.trans (hgl 4))
      fun i l => hdx _ (cubic_diophantine_bound_for_helper_fn l).1 (cubic_diophantine_bound_for_helper_fn l).2 _ (hu a (e i))
  have h_bounded_dep_3 : ∀ a b, bounded_dependence_with_constant (tag_of 5) y (linear_independence_gives_single_in_span a b) := fun a b =>
    det_bound_divisibility 4 _ (by simpa using hs.trans (hgl 4))
      fun i l => hdx _ (cubic_diophantine_bound_for_helper_fn (.inr l)).1 (cubic_diophantine_bound_for_helper_fn (.inr l)).2 _ (hu a (e (b i)))
  have l_nonzero_on_ball : ∀ a, ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)) ≠ 0 := fun a => (map_ne_zero ι).mpr (left_kernel_of_one_minus_eps a).1
  have full_eq_psi : ∀ a, full a = ψ * ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)) := fun a => by
    rw [wronskian_equivalence]; exact hcon (u a)
  have hψs : bounded_dependence_with_constant (tag_of 6) y ψ := by
    have : ψ = full a₀ * (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a₀)))⁻¹ := by
      rw [full_eq_psi, mul_inv_cancel_right₀ (l_nonzero_on_ball a₀)]
    rw [this]
    exact hmul 5 (term_hoewre a₀) (hinv 4 (hg 4 (left_kernel_of_one_minus_eps a₀).2))
  have h_psi_injective_2 : bounded_dependence_with_constant (tag_of 7) y ψ⁻¹ := hinv 6 hψs
  have hquot : ∀ {x x' : X.K}, bounded_dependence_with_constant (tag_of 5) y x → bounded_dependence_with_constant (tag_of 5) y x' →
      bounded_dependence_with_constant (tag_of 7) y (x / x') := fun hx hx' => by
    rw [div_eq_mul_inv]; exact hmul 6 (bound_monotone_exponent (by norm_num) hx) (hinv 5 hx')
  have hβ : card β = n ^ X.s := by simp only [β, Fintype.card_fun, main_result_q_submodule_and_formal_series, Fintype.card_fin]
  have hP : card (B × β) ≤ (g + 2) ^ (g + 2) := by
    rw [Fintype.card_prod, hβ]
    calc card B * n ^ X.s ≤ (g + 2) * (g + 2) ^ X.s :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = (g + 2) ^ (X.s + 1) := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_card_bound_2 : card (B × β) ≤ tag_of 7 := hP.trans (pow_le.trans (support_set_monotone_in_j (by norm_num)))
  have h_card_le_tag : card β ≤ tag_of 7 := (Fintype.card_le_of_surjective Prod.snd
    fun b => ⟨(a₀, b), rfl⟩).trans h_card_bound_2
  have hcF : E.good_tuple_structure_truncated_gauge_approximation (tag_of 7) c := ⟨(by omega : card τ ≤ g).trans (hgl 7),
    (by omega : card γ ≤ g).trans (hgl 7), fun l => hg 7 (hX.size.1 l)⟩
  choose Sf h_finite h_subset h_exists_bound using fun p : B × β =>
    bounded_integral_element_estimate_field_extension_transfer hR E (tag_of 7) c (fun b => linear_independence_gives_single_in_span p.1 b / linear_independence_gives_single_in_span p.1 p.2) (full p.1 / linear_independence_gives_single_in_span p.1 p.2)
      (linear_independence_gives_single_in_span p.1 p.2 ≠ 0) hcF ⟨(by omega : card τ ≤ g).trans (hgl 7), h_card_le_tag,
        fun b => hquot (h_bounded_dep_3 p.1 b) (h_bounded_dep_3 p.1 p.2)⟩ (hquot (term_hoewre p.1) (h_bounded_dep_3 p.1 p.2))
      fun h => hX.base ▸ h_intro_9 X.K X.κ X.fg k X.s δ X.D (fun a => (hδ a).1)
        (derivation_in_span_of_basis_derivations h_intro_14 X) (ξ p.1) p.2 h
  let finset_union : Finset X.K := Finset.univ.biUnion Sf
  let i₁ : Finset X.K := Finset.univ.image fun p : B × β => linear_independence_gives_single_in_span p.1 p.2
  let i₂ : Finset X.K := Finset.univ.image fun p : B × β => (linear_independence_gives_single_in_span p.1 p.2)⁻¹
  let i₃ : Finset X.K := Finset.univ.image fun a => ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a))
  let 𝒢 : Finset X.K := finset_union ∪ i₁ ∪ i₂ ∪ i₃ ∪ {ψ, ψ⁻¹}
  have element_in_generators : ∀ x, x ∈ finset_union ∨ x ∈ i₁ ∨ x ∈ i₂ ∨ x ∈ i₃ ∨ x = ψ ∨ x = ψ⁻¹ → x ∈ 𝒢 := by
    intro x hx
    simp only [𝒢, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨ψ, finset_union, 𝒢, ⟨?_, ?_⟩, ?_, fun x hx => element_in_generators x (.inl hx), ?_⟩
  · have h_extra_prop : finset_union.card ≤ card (B × β) * tag_of 8 := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ p, (Sf p).card ≤ ∑ _p : B × β, tag_of 8 :=
            Finset.sum_le_sum fun p _ => (tail_sum_recursion 7) ▸ (h_finite p).1
        _ = card (B × β) * tag_of 8 := by simp
    have e₁ : 𝒢.card ≤ (finset_union ∪ i₁ ∪ i₂ ∪ i₃).card + ({ψ, ψ⁻¹} : Finset X.K).card :=
      Finset.card_union_le _ _
    have e₂ := Finset.card_union_le (finset_union ∪ i₁ ∪ i₂) i₃
    have e₃ := Finset.card_union_le (finset_union ∪ i₁) i₂
    have e₄ := Finset.card_union_le finset_union i₁
    have f₁ : i₁.card ≤ card (B × β) := Finset.card_image_le.trans (by simp)
    have f₂ : i₂.card ≤ card (B × β) := Finset.card_image_le.trans (by simp)
    have f₃ : i₃.card ≤ card B := Finset.card_image_le.trans (by simp)
    have f₄ : ({ψ, ψ⁻¹} : Finset X.K).card ≤ 2 := Finset.card_le_two
    have := sum_bound_via_growth hG h_extra_prop (h_card_bound_2.trans (support_set_monotone_in_j (by norm_num)))
      ((by omega : card B ≤ g).trans (hgl 8))
    rw [tail_sum_recursion] at this
    exact (by omega : 𝒢.card ≤ tag_of (8 + 1)).trans (even_floor_le_weight 9 (by norm_num))
  · intro x hx
    have z_sub_x_ne_zero : ∀ {x : X.K}, bounded_dependence_with_constant (tag_of 8) y x → bounded_dependence_with_constant (G' g) y x :=
      monotone_in_degree_parameter_height_bound_implication_chain (even_floor_le_weight 8 (by norm_num))
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact z_sub_x_ne_zero (bound_monotone_exponent (by norm_num) hψs)
      · rw [Finset.mem_singleton.mp hx]; exact z_sub_x_ne_zero (bound_monotone_exponent (by norm_num) h_psi_injective_2)
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      exact z_sub_x_ne_zero (hg 8 (left_kernel_of_one_minus_eps a).2)
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact z_sub_x_ne_zero (bound_monotone_exponent (by norm_num) (hinv 5 (h_bounded_dep_3 p.1 p.2)))
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
      exact z_sub_x_ne_zero (by rw [← tail_sum_recursion]; exact (h_finite p).2 x hp)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact z_sub_x_ne_zero (bound_monotone_exponent (by norm_num) (h_bounded_dep_3 p.1 p.2))
  · intro x hx
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact hX.base ▸ h_subset p x hp
  intro F _ z h𝒢
  have hA : ∀ {x}, x ∈ finset_union ∨ x ∈ i₁ ∨ x ∈ i₂ ∨ x ∈ i₃ ∨ x = ψ ∨ x = ψ⁻¹ → x ∈ z.A :=
    fun h => h𝒢 _ (element_in_generators _ h)
  have h_psi_eq_phi : ψ ∈ z.A := hA (.inr (.inr (.inr (.inr (.inl rfl)))))
  have psi_inverse_in_z : ψ⁻¹ ∈ z.A := hA (.inr (.inr (.inr (.inr (.inr rfl)))))
  have monomial_in_a : ∀ a b, linear_independence_gives_single_in_span a b ∈ z.A ∧ (linear_independence_gives_single_in_span a b)⁻¹ ∈ z.A := fun a b =>
    ⟨hA (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))))),
      hA (.inr (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))))))⟩
  have h_witness_31 : ∀ a, ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)) ∈ z.A := fun a =>
    hA (.inr (.inr (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))
  refine ⟨right_ne_zero_of_mul_eq_one (val_inv_mul_2 z h_psi_eq_phi psi_inverse_in_z hψ), fun v r hr map_r_eq_s a => ?_⟩
  have kernel_nonzero : full a ≠ 0 := by rw [full_eq_psi]; exact mul_ne_zero hψ (l_nonzero_on_ball a)
  obtain ⟨b₁, hb₁⟩ := h_hyp_2 X.K k X.s δ X.D (ξ a) kernel_nonzero
  have hfA : full a ∈ z.A := by rw [full_eq_psi]; exact z.A.mul_mem h_psi_eq_phi (h_witness_31 a)
  obtain ⟨b₀, cons_le_sum_pairs, hb, hb'⟩ := absolute_value_bound_via_normalization z v (G (tag_of 7)) r (full a) (linear_independence_gives_single_in_span a) (monomial_in_a a) hfA hb₁
    fun b₀ h0 hle => h_exists_bound (a, b₀) F z
      (fun x hx => hA (.inl (Finset.mem_biUnion.mpr ⟨(a, b₀), Finset.mem_univ _, hx⟩)))
      (fun b => by rw [div_eq_mul_inv]; exact z.A.mul_mem (monomial_in_a a b).1 (monomial_in_a a b₀).2)
      (by rw [div_eq_mul_inv]; exact z.A.mul_mem hfA (monomial_in_a a b₀).2) v r hr
      (fun x hx => map_r_eq_s x (Finset.mem_biUnion.mpr ⟨(a, b₀), Finset.mem_univ _, hx⟩)) hle h0
  have complex_sign_to_zmod2 : z.val ψ * z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a))) = z.val (full a) := by
    rw [← valuation_multiplicative_height_bound_algebraic_independence z h_psi_eq_phi (h_witness_31 a), full_eq_psi]
  have hlj : wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ι ∘ u a ∘ (e ∘ b₀)) = linear_independence_gives_single_in_span a b₀ := wronskian_equivalence _ _
  have h_quadratic_form_lattice_bounds : (G (tag_of 7) : ℝ) ≤ G' g := by
    exact_mod_cast (tail_sum_recursion 7).trans_le (even_floor_le_weight 8 (by norm_num))
  refine ⟨e ∘ b₀, by rw [hlj]; exact cons_le_sum_pairs, ?_, fun hna => ?_⟩
  · rw [hlj, complex_sign_to_zmod2]
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_quadratic_form_lattice_bounds (by linarith))
      (v.nonneg _))
  · rw [hlj, complex_sign_to_zmod2]
    exact hb' hna

end bounded_height_framework.V.algebraic_independence_bounding.Field
