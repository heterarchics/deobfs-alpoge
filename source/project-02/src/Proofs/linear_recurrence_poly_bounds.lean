module
public import Proofs.bounded_place_transfer
public import Proofs.bounded_subring_height

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField diophantine_approximation_height_bounds MvPolynomial

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]

private theorem theta_factorization_diagonal {α : Type} {m : ℕ} (μ : α →₀ ℕ) (hμ : Finsupp.weight 1 μ = m) :
    ∃ τ : Fin m → α, ∀ (L : Type) [CommMonoid L] (f : α → L), ∏ i, f (τ i) = μ.prod fun a n => f a ^ n := by
  classical
  obtain ⟨l, l_eq_to_list⟩ : ∃ l, l = μ.toMultiset.toList := ⟨_, rfl⟩
  have hl : l.length = m := by
    rw [l_eq_to_list, Multiset.length_toList, Finsupp.card_toMultiset, ← hμ, Finsupp.weight_apply]
    exact Finsupp.sum_congr fun _ _ => by simp
  subst hl
  refine ⟨fun i => l[i.1], fun L _ f => ?_⟩
  rw [Fin.prod_univ_fun_getElem, l_eq_to_list, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
  simp [Finsupp.prod, Finsupp.count_toMultiset]

private theorem sum_smul_swap {F V : Type} [Field F] [AddCommGroup V] [Module F V] {m r : Type} [Fintype m]
    [Fintype r] (A : Matrix m r F) (g : r → F) (b : m → V) :
    ∑ l, g l • ∑ j, A j l • b j = ∑ j, (A.mulVec g) j • b j := by
  simp only [Matrix.mulVec, dotProduct, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

private theorem linear_independent_coefficient_uniqueness {F V : Type} [Field F] [AddCommGroup V] [Module F V] {m : Type} [Fintype m]
    {b : m → V} (hb : LinearIndependent F b) {u v : m → F} (h : ∑ j, u j • b j = ∑ j, v j • b j) : u = v := by
  have := Fintype.linearIndependent_iff.mp hb (u - v) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  exact funext fun j => sub_eq_zero.mp (this j)

private theorem flat_data_existence {α : Type} [Finite α] {m : ℕ} (e : ∀ o, α → K o) (M : Ω → ℕ)
    (b : ∀ o, Fin (M o) → K o) (T : ∀ o, (Fin m → α) → Fin (M o) → F o) (hT : ∀ o τ j, ht (T o τ j) ≤ H o)
    (h_one_le_t_pow : ∀ o τ, ∏ i, e o (τ i) = ∑ j, T o τ j • b o j) (P : MvPolynomial α (bounded_subring_linear_recurrence_and_polynomial_bounds F H))
    (hP : P.IsHomogeneous m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ o, ∃ y : Fin (M o) → F o, (∀ j, ht (y j) ≤ C * max 1 (H o)) ∧
      aeval (e o) (P.map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)) = ∑ j, y j • b o j := by
  classical
  obtain ⟨C, valuation_compat_4, hC⟩ := bounded_subring_linear_recurrence_and_polynomial_bounds.mvpolynomial_coefficient_height_bound P
  choose τ hτ using fun μ : P.support => theta_factorization_diagonal μ.1 (hP (mem_support_iff.mp μ.2))
  set S := P.support.attach
  refine ⟨Real.log S.card + S.card * (C + 1), by positivity, fun o =>
    ⟨fun j => ∑ μ ∈ S, (P.coeff μ.1).1 o * T o (τ μ) j, fun j => ?_, ?_⟩⟩
  · have hX : 1 ≤ max 1 (H o) := le_max_left _ _
    refine (height_sum_bound_height_bounds_and_ax_schwarz_zilber _ _).trans ?_
    have hs : ∑ μ ∈ S, ht ((P.coeff μ.1).1 o * T o (τ μ) j) ≤ ∑ μ ∈ S, (C + 1) * max 1 (H o) :=
      Finset.sum_le_sum fun μ _ => (height_mul_le_add_height_bound_algebraic_independence _ _).trans <| by
        have h1 : ht ((P.coeff μ.1).1 o) ≤ C * max 1 (H o) := by simpa [MvPolynomial.coeff_map] using hC μ.1 o
        linarith [hT o (τ μ) j, le_max_right 1 (H o)]
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hl := Real.log_natCast_nonneg S.card
    nlinarith
  · conv_lhs => rw [P.as_sum, ← Finset.sum_attach]
    simp only [map_sum, MvPolynomial.map_monomial, MvPolynomial.aeval_monomial, bounded_subring_linear_recurrence_and_polynomial_bounds.eval_at_apply,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← hτ μ, h_one_le_t_pow, ← Algebra.smul_def, Finset.smul_sum]
    simp only [smul_smul]

theorem bounded_subring_linear_recurrence_and_polynomial_bounds.span_coefficient_lift {α ι : Type} [Finite α] [Fintype ι] {m : ℕ} (e : ∀ o, α → K o)
    (he : ∀ o, bounded_generation_property (F o) m (e o) (H o)) (Φ : ι → MvPolynomial α (bounded_subring_linear_recurrence_and_polynomial_bounds F H))
    (Ψ : MvPolynomial α (bounded_subring_linear_recurrence_and_polynomial_bounds F H)) (hΦ : ∀ i, (Φ i).IsHomogeneous m) (hΨ : Ψ.IsHomogeneous m)
    (h : ∀ o, aeval (e o) (Ψ.map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)) ∈
      Submodule.span (F o) (Set.range fun i => aeval (e o) ((Φ i).map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)))) :
    ∃ c : ι → bounded_subring_linear_recurrence_and_polynomial_bounds F H, ∀ o, aeval (e o) (Ψ.map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)) =
      ∑ i, (c i).1 o • aeval (e o) ((Φ i).map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)) := by
  classical
  have coroot_commutes_with_other_e : ∀ o, ∃ (M : ℕ) (b : Fin M → K o), LinearIndependent (F o) b ∧ ∀ τ : Fin m → α,
      ∃ T : Fin M → F o, (∀ j, ht (T j) ≤ H o) ∧ ∏ i, e o (τ i) = ∑ j, T j • b j := he
  choose M b hb hT using coroot_commutes_with_other_e
  choose T h_t_upper_bound h_t_filter_eq using hT
  obtain ⟨fibonacci_coeff, fibonacci_coeff_2, hψ⟩ := flat_data_existence e M b T h_t_upper_bound h_t_filter_eq Ψ hΨ
  choose h_witness_77 choose_witness_7 eventually_eq_at_zero using hψ
  choose h_nonzero_coeff h_fib_coeff forall_degree_cond using fun i => flat_data_existence e M b T h_t_upper_bound h_t_filter_eq (Φ i) (hΦ i)
  choose h_choose_17 hyΦ h_isometric_emb using forall_degree_cond
  choose analytic_stratification_jets h_max_nonneg cramer_rule_det using fun k : ℕ => uniform_solution_height_bound (Fin k)
  set D := ∑ k ∈ Finset.range (Fintype.card ι + 1), analytic_stratification_jets k
  set centralizer_extension := fibonacci_coeff + ∑ i, h_nonzero_coeff i
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun k _ => h_max_nonneg k
  have h_weight_nonneg_2 : 0 ≤ centralizer_extension := add_nonneg fibonacci_coeff_2 (Finset.sum_nonneg fun i _ => h_fib_coeff i)
  have h_solution_exists : ∀ o, ∃ c : ι → F o, (∀ i, ht (c i) ≤ D * (centralizer_extension * max 1 (H o) + 1)) ∧
      aeval (e o) (Ψ.map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)) =
        ∑ i, c i • aeval (e o) ((Φ i).map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)) := by
    intro o
    set φ : ι → K o := fun i => aeval (e o) ((Φ i).map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o))
    obtain ⟨κ, a, ha, h_deformation, hli⟩ : ∃ (κ : Type) (a : κ → ι), Function.Injective a ∧
        Submodule.span (F o) (Set.range (φ ∘ a)) = Submodule.span (F o) (Set.range φ) ∧
        LinearIndependent (F o) (φ ∘ a) := exists_linearIndependent' (F o) φ
    have : Finite κ := Finite.of_injective a ha
    set k := Nat.card κ
    set matrix_property := Finite.equivFin κ
    set a' : Fin k → ι := a ∘ matrix_property.symm
    have ha' : Function.Injective a' := ha.comp matrix_property.symm.injective
    have h_ring_extension : LinearIndependent (F o) (φ ∘ a') := hli.comp _ matrix_property.symm.injective
    have h_b_prime : Submodule.span (F o) (Set.range (φ ∘ a')) = Submodule.span (F o) (Set.range φ) := by
      rw [← h_deformation]
      exact congrArg _ (matrix_property.symm.surjective.range_comp (φ ∘ a))
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun (F o)).mp (by rw [h_b_prime]; exact h o)
    set A : Matrix (Fin (M o)) (Fin k) (F o) := Matrix.of fun j l => h_choose_17 (a' l) o j
    have hφA : ∀ l, φ (a' l) = ∑ j, A j l • b o j := fun l => h_isometric_emb (a' l) o
    have hA : LinearIndependent (F o) A.col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have g_analytic_at : A.mulVec g = 0 := by
        funext j
        have := congrFun hg j
        simpa [Matrix.mulVec, dotProduct, Matrix.col, Finset.sum_apply, mul_comm] using this
      refine Fintype.linearIndependent_iff.mp h_ring_extension g ?_
      simp only [Function.comp_apply, hφA]
      rw [sum_smul_swap A g (b o), g_analytic_at]
      simp
    have normalized_cross_term : A.mulVec d = h_witness_77 o := linear_independent_coefficient_uniqueness (hb o) (by
      rw [← sum_smul_swap, ← eventually_eq_at_zero o, ← hd]
      simp only [Function.comp_apply, hφA])
    have hX : 1 ≤ max 1 (H o) := le_max_left _ _
    have hB0 : 0 ≤ centralizer_extension * max 1 (H o) := mul_nonneg h_weight_nonneg_2 (by linarith)
    have h_single_le_sum : ∀ j l, ht (A j l) ≤ centralizer_extension * max 1 (H o) := fun j l => (hyΦ (a' l) o j).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le fibonacci_coeff_2
        (Finset.single_le_sum (fun i _ => h_fib_coeff i) (Finset.mem_univ _))) (by linarith))
    have h_place_attained : ∀ j, ht (h_witness_77 o j) ≤ centralizer_extension * max 1 (H o) := fun j => (choose_witness_7 o j).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h_fib_coeff i)) (by linarith))
    have h_moller_cond := cramer_rule_det k (F o) (Fin (M o)) A (h_witness_77 o) d _ hB0 hA h_single_le_sum h_place_attained normalized_cross_term
    have hk : k ≤ Fintype.card ι := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective a ha
    have h_degree_eq_4 : analytic_stratification_jets k ≤ D :=
      Finset.single_le_sum (fun k _ => h_max_nonneg k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    refine ⟨Function.extend a' d 0, fun i => ?_, ?_⟩
    · by_cases hi : ∃ l, a' l = i
      · obtain ⟨l, rfl⟩ := hi
        rw [ha'.extend_apply]
        exact (h_moller_cond l).trans (mul_le_mul_of_nonneg_right h_degree_eq_4 (by linarith))
      · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, height_zero_height_bound_algebraic_independence]
        exact mul_nonneg hD0 (by linarith)
    · rw [← hd]
      refine Fintype.sum_of_injective a' ha' _ _ (fun i hi => ?_) fun l => ?_
      · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, zero_smul]
      · rw [ha'.extend_apply]
        rfl
  choose c hc nu_sum_eq_m using h_solution_exists
  refine ⟨fun i => ⟨fun o => c o i, bounded_subring_linear_recurrence_and_polynomial_bounds.mem_R_iff_zero.mpr ⟨D * (centralizer_extension + 1), fun o => (hc o i).trans ?_⟩⟩, nu_sum_eq_m⟩
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left 1 (H o)) hD0, mul_nonneg hD0 h_weight_nonneg_2]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
