module
public import Proofs.approximation_predicate_transfer
public import Proofs.iterated_function_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.adelic_transcendence_setup

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

private theorem degree_bound_from_condition_valuation_approximation_bounds_3 (hP : pair_good_condition g P T) : P.n ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b h => hP.2.1.injective (congrArg P.x h)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := hP.1
  have h3 := j.pos
  omega

theorem approximation_with_iterated_bound (hG : good_function_structure_probabilistic_independence_bounds G) (hS : bounded_complexity_framework.entropy_admissibility G) (hD : height_bound_implication_chain.pair_orthogonality_condition P T) {m k N : ℕ}
    {f : Fin N → P.K} (hf : good_index_and_degree_bound g P T m k f) :
    (∀ i, bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) (f i) ∧ bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) (f i)⁻¹) ∧
    ∀ J : P.K, bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) J → ∀ i b,
      bounded_dependence_with_constant (G^[8] g) (P.x ∘ T) (P.x b ^ k * J ^ m / f i) := by
  classical
  obtain ⟨h_extra_24, h_intro_var_28, -⟩ := hS
  obtain ⟨hP, main_conjunction_third_group_holds, hq⟩ := hf
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun hij => hG.lift_iterate_monotone hij le_rfl
  have hs : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hind : AlgebraicIndependent ℚ (P.x ∘ T) := hP.2.1
  let E := alg_indep_from_pair P T hind
  have hx : ∀ b, bounded_dependence_with_constant g (P.x ∘ T) (P.x b) := hP.2.2.1
  have up : ∀ {i j : ℕ} {a : P.K}, bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) a → i ≤ j →
      bounded_dependence_with_constant (G^[j] g) (P.x ∘ T) a :=
    fun h hij => evaluation_divisibility_monotone h (hmono hij)
  have mul : ∀ {i} {a b : P.K}, bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) a → bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) b →
      bounded_dependence_with_constant (G^[i + 1] g) (P.x ∘ T) (a * b) := fun ha hb => by
    rw [← hs]; exact (h_extra_24 E _ _ _ ha hb).2.1
  have inv : ∀ {i} {a : P.K}, bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) a →
      bounded_dependence_with_constant (G^[i + 1] g) (P.x ∘ T) a⁻¹ :=
    fun ha => by rw [← hs]; exact (h_extra_24 E _ _ _ ha ha).2.2.2.1
  have hxi : ∀ i b, bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) (P.x b) := fun i b =>
    up (i := 0) (hx b) (Nat.zero_le i)
  have zero : ∀ i, bounded_dependence_with_constant (G^[i + 1] g) (P.x ∘ T) (0 : P.K) := fun i => by
    have h := (h_extra_24 E _ _ _ (hxi i 0) (hxi i 0)).2.2.2.2.2 0 (by simp)
    rw [hs, Int.cast_zero] at h
    exact h
  have det : ∀ {i} {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι P.K),
      Fintype.card ι ≤ G^[i] g → (∀ a b, bounded_dependence_with_constant (G^[i] g) (P.x ∘ T) (A a b)) →
      bounded_dependence_with_constant (G^[i + 1] g) (P.x ∘ T) A.det := fun A hc hA => by
    rw [← hs]; exact (h_intro_var_28 E _ _).2 A hc hA
  have diag : ∀ (i : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → P.K),
      Fintype.card ι ≤ G^[i + 1] g →
      (∀ a, bounded_dependence_with_constant (G^[i + 1] g) (P.x ∘ T) (v a)) →
      bounded_dependence_with_constant (G^[i + 2] g) (P.x ∘ T) (Matrix.diagonal v).det := fun i _ _ _ v hc boolean_component_weight => by
    refine det (i := i + 1) _ hc fun a b => ?_
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact boolean_component_weight a
    · exact zero i
  have left_kernel_of_one_minus_eps : P.determinant_ratio (P.x ∘ T) = (∏ i, P.x (T i))⁻¹ := denominator_product_formula hD
  have j_squared_eq_neg_one : P.determinant_ratio (P.x ∘ T) ^ m ≠ 0 := by
    rw [left_kernel_of_one_minus_eps]
    exact pow_ne_zero _ (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => P.x_ne _))
  have h_in_restrict_support : P.determinant_ratio (P.x ∘ T) ^ m =
      (Matrix.diagonal fun p : Fin P.n × Fin m => (P.x (T p.1))⁻¹).det := by
    rw [Matrix.det_diagonal, Fintype.prod_prod_type, left_kernel_of_one_minus_eps]
    simp [Finset.prod_pow, Finset.prod_inv_distrib]
  have hJs : bounded_dependence_with_constant (G^[2] g) (P.x ∘ T) (P.determinant_ratio (P.x ∘ T) ^ m) := by
    rw [h_in_restrict_support]
    refine diag 0 _ ?_ fun p => ?_
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact hG.entropy_subadditive (i := 0) (degree_bound_from_condition_valuation_approximation_bounds_3 hP) (by simp; omega)
    · exact inv (i := 0) (hx _)
  have hf1 : ∀ i, bounded_dependence_with_constant (G^[3] g) (P.x ∘ T) (f i) := fun i => by
    have h_inv_ge_one : bounded_dependence_with_constant (G^[1] g) (P.x ∘ T) (f i / P.determinant_ratio (P.x ∘ T) ^ m) := by
      rw [Function.iterate_one]; exact (h_intro_var_28 E g _).1 P.x _ hx (hq i)
    have h := mul (up h_inv_ge_one (by norm_num)) hJs
    rwa [div_mul_cancel₀ _ j_squared_eq_neg_one] at h
  have hf : ∀ i, bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) (f i) ∧ bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) (f i)⁻¹ :=
    fun i => ⟨up (hf1 i) (by norm_num), up (inv (hf1 i)) (by norm_num)⟩
  refine ⟨hf, fun J h_j_bound_2 i b => ?_⟩
  have H_product_rule : P.x b ^ k * J ^ m / f i = (Matrix.diagonal (Sum.elim (fun _ : Fin k => P.x b)
      (Sum.elim (fun _ : Fin m => J) fun _ : Unit => (f i)⁻¹))).det := by
    rw [Matrix.det_diagonal, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp [div_eq_mul_inv, mul_assoc]
  rw [H_product_rule]
  refine up (diag 5 _ ?_ fun a => ?_) (by norm_num)
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have := hG.iterate_g_sum_bound (5 + 1) g
    omega
  · rcases a with a | a | a
    · exact hxi _ b
    · exact h_j_bound_2
    · exact (hf i).2

theorem main_approximation_conclusion_valuation_approximation_bounds_3 (hG : good_function_structure_probabilistic_independence_bounds G) (hS : bounded_complexity_framework.entropy_admissibility G) (hD : height_bound_implication_chain.pair_orthogonality_condition P T) {m k N t : ℕ}
    {f : Fin N → P.K} (hf : good_index_and_degree_bound g P T m k f) (ht : t ≤ g) {u : Fin t → P.K}
    (hu : ∀ l, bounded_rational_expression g P.x (u l)) :
    field_extension_data P T (G^[8] g) m k u f := by
  obtain ⟨hc, hr, hu', hj, group_convolution_form⟩ := iterated_map_valuation_membership hG hS hf.1 hD u hu
  obtain ⟨cone_witt_cond, hquot⟩ := approximation_with_iterated_bound hG hS hD hf
  have up : ∀ {a : P.K}, bounded_dependence_with_constant (G^[6] g) (P.x ∘ T) a → bounded_dependence_with_constant (G^[8] g) (P.x ∘ T) a :=
    fun h => evaluation_divisibility_monotone h (hG.lift_iterate_monotone (by norm_num) le_rfl)
  have hM : P.M ≤ g := by have := hf.1.1; omega
  exact {
    card := iterated_function_lower_bound hG (degree_bound_from_condition_valuation_approximation_bounds_3 hf.1) hM ht
    coord := fun b => ⟨up (hc b).1, up (hc b).2⟩
    ratio := fun i b => up (hr i b)
    unit := fun l => ⟨up (hu' l).1, up (hu' l).2⟩
    jac := fun I I' => ⟨up (hj I I').1, up (hj I I').2.1, up (hj I I').2.2⟩
    form := fun j b => ⟨up (group_convolution_form j b).1, up (group_convolution_form j b).2⟩
    sec := fun i => ⟨up (cone_witt_cond i).1, up (cone_witt_cond i).2⟩
    quot := fun I b i => hquot _ (hj I I).1 i b }

end bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound
