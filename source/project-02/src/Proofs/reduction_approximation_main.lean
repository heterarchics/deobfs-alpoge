import Proofs.nonarchimedean_seminorm_submodule

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.nonarchimedean_seminorm_submodule

open bounded_height_framework.reduced_basis_valuation
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem automorphism_fixes_norm_field {N : finite_intermediate_fields L t} (σ : Ω ≃ₐ[N.1] Ω) {a : Ω} (ha : a ∈ N.1) : σ a = a :=
  σ.commutes ⟨a, ha⟩

theorem linear_combination_regroup {k r : ℕ} (e : Fin r → V) (g : Fin k → Fin r → Ω) (p : Fin r → Ω) (a : Fin k → Ω) :
    ∑ j, p j • e j - ∑ i, a i • ∑ j, g i j • e j = ∑ j, (p j - ∑ i, a i * g i j) • e j := by
  simp only [Finset.smul_sum, smul_smul, sub_smul, Finset.sum_smul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

theorem sup_fin_succ_decompose_nonarchimedean_seminorm_submodule {k : ℕ} (f : Fin (k + 1) → ℝ≥0) :
    Finset.univ.sup f = max (Finset.univ.sup fun i => f (Fin.castSucc i)) (f (Fin.last k)) := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (max_le ?_ (Finset.le_sup (Finset.mem_univ _)))
  · refine Fin.lastCases (le_max_right _ _) (fun i => ?_) i
    exact le_max_of_le_left (Finset.le_sup (f := fun i => f (Fin.castSucc i)) (Finset.mem_univ i))
  · exact Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _)

theorem exists_basis_from_det (N : finite_intermediate_fields L t) (b : ring_hom_data L t) (μ : V → ℝ≥0) {r : ℕ} (e : Fin r → V)
    (hU : nonarchimedean_seminorm_on_submodule b.1 μ (Submodule.span Ω (Set.range e)))
    (h_w_lt_one : ∀ U : Submodule Ω V, U ≤ Submodule.span Ω (Set.range e) →
      ∀ y ∈ Submodule.span Ω (Set.range e), ∃ u ∈ U, ∀ u' ∈ U, μ (y - u) ≤ μ (y - u'))
    (hli : LinearIndependent Ω e)
    (hinv : ∀ γ : Ω ≃ₐ[N.1] Ω, b.row_op_closed_property γ b → ∀ a : Fin r → Ω, μ (∑ i, a i • e i) = μ (∑ i, γ (a i) • e i))
    (house_one_le_one_house_function_and_theta_polynomials : ∀ n : ℕ, n ≠ 0 → b.1 (n : Ω) = 1)
    (happ : ∀ s : Finset Ω, ∃ (K : Subfield Ω) (n : ℕ) (γ : Ω ≃ₐ[N.1] Ω), 0 < n ∧ (∀ a ∈ s, a ∈ K) ∧
      b.row_op_closed_property γ b ∧ (∀ a ∈ K, γ a ∈ K) ∧ (∀ a ∈ K, (γ ^ n) a = a) ∧
      ∀ a ∈ K, γ a = a → ∀ ε : ℝ≥0, 0 < ε → ∃ a' ∈ N.1, b.1 (a - a') < ε) :
    ∀ k ≤ r, ∃ g : Fin k → Fin r → Ω, (∀ i j, g i j ∈ N.1) ∧ (∀ i (j : Fin r), k ≤ j.1 → g i j = 0) ∧
      (∀ i, ∑ j, g i j • e j ≠ 0) ∧
      ∀ a : Fin k → Ω, μ (∑ i, a i • ∑ j, g i j • e j) =
        Finset.univ.sup fun i => b.1 (a i) * μ (∑ j, g i j • e j) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun a => ?_⟩
    simp [hU.witt_map_zero]
  | succ k ih =>
    intro hk
    obtain ⟨g, h_g_le_n, hg0, hgne, h_gen_bound⟩ := ih (Nat.le_of_succ_le hk)
    set W := Submodule.span Ω (Set.range e)
    have euler_eval_in_span : ∀ c : Fin r → Ω, ∑ j, c j • e j ∈ W := fun c =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    set x : Fin k → V := fun i => ∑ j, g i j • e j
    set U := Submodule.span Ω (Set.range x)
    have hUW : U ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact euler_eval_in_span _)
    have h_min_image_4 : ∀ a : Fin k → Ω, ∑ i, a i • x i ∈ U := fun a =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    set ceil_t_pow : Fin r := ⟨k, hk⟩
    set p : Fin r → Ω := Pi.single ceil_t_pow 1
    have h_prime_contains : ∀ j, p j ∈ N.1 := by
      intro j
      by_cases h : j = ceil_t_pow
      · subst h; simp [p]
      · simp [p, h]
    have hD : ∀ a : Fin k → Ω, ∑ j, p j • e j - ∑ i, a i • x i = ∑ j, (p j - ∑ i, a i * g i j) • e j :=
      fun a => linear_combination_regroup e g p a
    obtain ⟨u, hu, hbu⟩ := h_w_lt_one U hUW _ (euler_eval_in_span p)
    obtain ⟨a0, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hu
    set d := μ (∑ j, p j • e j - ∑ i, a0 i • x i) with hd
    have finrank_pos_3 : 0 < d := by
      refine pos_iff_ne_zero.mpr fun h0 => ?_
      have hz := hU.eq_zero _ (W.sub_mem (euler_eval_in_span p) (hUW (h_min_image_4 a0))) h0
      rw [hD] at hz
      have := Fintype.linearIndependent_iff.mp hli _ hz ceil_t_pow
      simp [p, hg0 _ ceil_t_pow le_rfl] at this
    obtain ⟨K, n, γ, hn, hsK, alg_hom_result, h_intro_5, w_embedding, h_conv_3⟩ := happ (Finset.univ.image a0)
    have a0_spec : ∀ i, a0 i ∈ K := fun i => hsK _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have gamma_pow_mem : ∀ m : ℕ, ∀ a ∈ K, (γ ^ m) a ∈ K := by
      intro m
      induction m with
      | zero => intro a ha; simpa using ha
      | succ m ih => intro a ha; rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (h_intro_5 a ha)
    have h_row_op_closed_2 : ∀ m : ℕ, b.row_op_closed_property (⇑(γ ^ m)) b := by
      intro m
      induction m with
      | zero => intro a; simp
      | succ m ih => intro a; rw [pow_succ, AlgEquiv.mul_apply, ← ih (γ a)]; exact alg_hom_result a
    have hdm : ∀ m : ℕ, μ (∑ j, p j • e j - ∑ i, (γ ^ m) (a0 i) • x i) = d := by
      intro m
      rw [hd, hD, hD, hinv (γ ^ m) (h_row_op_closed_2 m) (fun j => p j - ∑ i, a0 i * g i j)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [map_sub, map_sum, automorphism_fixes_norm_field _ (h_prime_contains j)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, automorphism_fixes_norm_field _ (h_g_le_n i j)]
    have quadratic_form_real_part_nonnegativity : (n : Ω) ≠ 0 := by
      intro h
      have h1 := house_one_le_one_house_function_and_theta_polynomials n hn.ne'
      rw [h, map_zero] at h1
      exact zero_ne_one h1
    set averaged_element : Fin k → Ω := fun i => (n : Ω)⁻¹ * ∑ m ∈ Finset.range n, (γ ^ m) (a0 i)
    have elem_in_k : ∀ i, averaged_element i ∈ K := fun i =>
      mul_mem (inv_mem (natCast_mem K n)) (sum_mem fun m _ => gamma_pow_mem m _ (a0_spec i))
    have gamma_fixes : ∀ i, γ (averaged_element i) = averaged_element i := by
      intro i
      simp only [averaged_element, map_mul, map_inv₀, map_natCast, map_sum]
      congr 1
      have h1 : ∀ m : ℕ, γ ((γ ^ m) (a0 i)) = (γ ^ (m + 1)) (a0 i) := by
        intro m; rw [pow_succ', AlgEquiv.mul_apply]
      simp_rw [h1]
      have e1 := Finset.sum_range_succ' (fun m => (γ ^ m) (a0 i)) n
      have e2 := Finset.sum_range_succ (fun m => (γ ^ m) (a0 i)) n
      simp only [pow_zero, AlgEquiv.one_apply, w_embedding _ (a0_spec i)] at e1 e2
      linear_combination e2 - e1
    have h_measure_bound_3 : μ (∑ j, p j • e j - ∑ i, averaged_element i • x i) ≤ d := by
      have morphism_evaluation_at_points : ∀ j, p j - ∑ i, averaged_element i * g i j =
          (n : Ω)⁻¹ * ∑ m ∈ Finset.range n, (p j - ∑ i, (γ ^ m) (a0 i) * g i j) := by
        intro j
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ quadratic_form_real_part_nonnegativity, one_mul, Finset.sum_comm, Finset.mul_sum]
        simp only [averaged_element, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      have hsum : ∑ j, p j • e j - ∑ i, averaged_element i • x i =
          (n : Ω)⁻¹ • ∑ m ∈ Finset.range n, (∑ j, p j • e j - ∑ i, (γ ^ m) (a0 i) • x i) := by
        simp only [hD, morphism_evaluation_at_points, mul_smul, Finset.sum_smul, Finset.smul_sum]
        rw [Finset.sum_comm]
      rw [hsum, hU.smul _ _ (Submodule.sum_mem _ fun m _ => W.sub_mem (euler_eval_in_span p) (hUW (h_min_image_4 _))),
        map_inv₀, house_one_le_one_house_function_and_theta_polynomials n hn.ne', inv_one, one_mul]
      refine (hU.norm_sum_le_sup _ _ fun m => W.sub_mem (euler_eval_in_span p) (hUW (h_min_image_4 _))).trans (Finset.sup_le fun m _ => ?_)
      rw [hdm m]
    set C := Finset.univ.sup fun i => μ (x i)
    set ε := d / (C + 1) with hε
    have h_eps_pos_3 : 0 < ε := div_pos finrank_pos_3 (by positivity)
    choose a' a_exists h_approximation_5 using fun i => h_conv_3 (averaged_element i) (elem_in_k i) (gamma_fixes i) ε h_eps_pos_3
    set gauss_valuation_poly : Fin r → Ω := fun j => p j - ∑ i, a' i * g i j
    have h_val_group_in_n : ∀ j, gauss_valuation_poly j ∈ N.1 := fun j =>
      sub_mem (h_prime_contains j) (sum_mem fun i _ => mul_mem (a_exists i) (h_g_le_n i j))
    have h_value_group_zero : ∀ j : Fin r, k + 1 ≤ j.1 → gauss_valuation_poly j = 0 := by
      intro j hj
      have hjk : j ≠ ceil_t_pow := fun h => by rw [h] at hj; simp [ceil_t_pow] at hj
      simp [gauss_valuation_poly, p, hjk, fun i => hg0 i j (by omega)]
    set symplectic_block_embed := ∑ j, gauss_valuation_poly j • e j
    have h_symplectic_block_eq : symplectic_block_embed = ∑ j, p j • e j - ∑ i, a' i • x i := (hD a').symm
    have h_block_embed : symplectic_block_embed ∈ W := euler_eval_in_span gauss_valuation_poly
    have h_dim_bound_7 : ∀ u ∈ U, d ≤ μ (symplectic_block_embed + u) := by
      intro u hu
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hu
      have h1 := hbu (∑ i, (a' i - c i) • x i) (h_min_image_4 _)
      have h2 : ∑ j, p j • e j - ∑ i, (a' i - c i) • x i = symplectic_block_embed + ∑ i, c i • x i := by
        rw [h_symplectic_block_eq]; simp only [sub_smul, Finset.sum_sub_distrib]; abel
      rw [h2] at h1
      exact h1
    have symplectic_dim_bound : μ symplectic_block_embed ≤ d := by
      have h1 : symplectic_block_embed = (∑ j, p j • e j - ∑ i, averaged_element i • x i) + ∑ i, (averaged_element i - a' i) • x i := by
        rw [h_symplectic_block_eq]; simp only [sub_smul, Finset.sum_sub_distrib]; abel
      rw [h1]
      refine (hU.add_le _ (W.sub_mem (euler_eval_in_span p) (hUW (h_min_image_4 _))) _ (hUW (h_min_image_4 _))).trans (max_le h_measure_bound_3 ?_)
      rw [h_gen_bound]
      refine Finset.sup_le fun i _ => ?_
      calc b.1 (averaged_element i - a' i) * μ (∑ j, g i j • e j) ≤ ε * C :=
            mul_le_mul' (h_approximation_5 i).le (Finset.le_sup (f := fun i => μ (x i)) (Finset.mem_univ i))
        _ ≤ d := by
          rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          exact mul_le_mul_right le_self_add d
    have mu_le_mu_add_u : ∀ u ∈ U, μ symplectic_block_embed ≤ μ (symplectic_block_embed + u) := fun u hu => symplectic_dim_bound.trans (h_dim_bound_7 u hu)
    have h_block_nonzero : symplectic_block_embed ≠ 0 := by
      intro h0
      have h1 := h_dim_bound_7 0 U.zero_mem
      rw [h0, add_zero, hU.witt_map_zero] at h1
      exact (not_le.mpr finrank_pos_3) h1
    refine ⟨Fin.snoc g gauss_valuation_poly, ?_, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using h_val_group_in_n j
      · simpa using h_g_le_n i j
    · intro i j hj
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using h_value_group_zero j hj
      · simpa using hg0 i j (by omega)
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using h_block_nonzero
      · simpa using hgne i
    · intro a
      rw [Fin.sum_univ_castSucc, sup_fin_succ_decompose_nonarchimedean_seminorm_submodule]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← h_gen_bound fun i => a (Fin.castSucc i)]
      set c := a (Fin.last k)
      change μ (∑ i, a (Fin.castSucc i) • x i + c • symplectic_block_embed) = max (μ (∑ i, a (Fin.castSucc i) • x i)) (b.1 c * μ symplectic_block_embed)
      by_cases hc0 : c = 0
      · rw [hc0, zero_smul, add_zero, map_zero, zero_mul, max_eq_left (by positivity)]
      have hcs : c • ∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i = ∑ i, a (Fin.castSucc i) • x i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      have hrw : ∑ i, a (Fin.castSucc i) • x i + c • symplectic_block_embed =
          c • (symplectic_block_embed + ∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i) := by
        rw [smul_add, hcs, add_comm]
      have h_rk_apply : b.1 c * μ (∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i) = μ (∑ i, a (Fin.castSucc i) • x i) := by
        rw [← hU.smul c _ (hUW (h_min_image_4 _)), hcs]
      rw [hrw, hU.smul c _ (W.add_mem h_block_embed (hUW (h_min_image_4 _))), hU.norm_add_eq_max_submodule hUW h_block_embed mu_le_mu_add_u (h_min_image_4 _),
        mul_max_of_nonneg _ _ (by positivity), h_rk_apply, max_comm]

end bounded_height_framework.reduced_basis_valuation.nonarchimedean_seminorm_submodule
