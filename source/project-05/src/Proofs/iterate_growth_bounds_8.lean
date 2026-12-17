module
public import Proofs.witt_vector_teichmuller_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds
open bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)

private theorem grow_fun_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem iterate_grow_fun_monotone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (grow_fun_lower_bound hG) m _

private theorem grow_fun_quadratic_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem iterate_growth_bound_growing_function_iteration_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  nlinarith [grow_fun_quadratic_lower_bound hG (G^[i] b)]

private theorem iterate_grow_fun_product_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  nlinarith [grow_fun_quadratic_lower_bound hG (G^[i] b), Nat.mul_le_mul hx hy]

private theorem iterate_apply_monotone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g P)
    (hg : g ≤ g') : bounded_height_number_field_structure g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem discriminant_log_bound_at_least_one_height_bound_monomial_system (F : Type) [Field F] [NumberField F] : 1 ≤ discr_log_bound_height_bound_monomial_system F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  simpa [discr_log_bound_height_bound_monomial_system] using Real.log_nonneg h

private theorem height_nonneg_height_bounds_and_polynomial_evaluation {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ log_house x :=
  Real.log_nonneg (le_max_left _ _)

private theorem witt_bound_monotone_in_k {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type}
    {k k' : ℕ} (h : k ≤ k') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 (k : ℝ) ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem witt_vector_index_monotone {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
    {k k' : ℕ} (r : tree_truncation_data p κ (computable_with_exp_bound K fun _ : ι => n)) (h : k ≤ k') :
    evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (witt_bound_monotone_in_k h))

private theorem witt_vector_condition_monotone_in_k {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {e : σ → α} {u : α} {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ}
    (h : submodule_approximation_condition_number_field_p_adic_transfer_2 p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    submodule_approximation_condition_number_field_p_adic_transfer_2 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_alg_indep_apply, h_extra_39, hH⟩ := h
  refine ⟨𝒳, h1.trans (witt_bound_monotone_in_k hk), h2, fun Q hQ => ?_, H, h_alg_indep_apply, h_extra_39,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (witt_vector_index_monotone _ hk) _) (witt_bound_monotone_in_k hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, witt_bound_monotone_in_k hk hB,
    SetLike.le_def.1 (mul_le_mul' (witt_vector_index_monotone _ hk) (witt_bound_monotone_in_k hk)) hB'⟩

private theorem monotonicity_in_degree_bound {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : ℤ}
    (h : number_field_data_structure_number_field_p_adic_transfer_2 den num k ρ J c z τ M) (hk : k ≤ k') (left_kernel_of_one_minus_eps : 0 ≤ J) :
    number_field_data_structure_number_field_p_adic_transfer_2 den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  positive_det_nonzero_entry := h.positive_det_nonzero_entry
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) left_kernel_of_one_minus_eps)⟩

theorem witt_vector_lift_preserves_property_teichmuller_lift_construction_3 : witt_vector_monotonicity := by
  intro G G' hGG' main_nonvanishing_estimate bound seq_elem γ α β σ _ _ _ _ den num e u n k d κ g r hn hk hg hden hnum
    hr
  classical
  have hG := hGG'.1
  obtain ⟨t, ht, h_forall_b_y⟩ := main_nonvanishing_estimate n g hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', desc_factor, hk'⟩ := h_forall_b_y k κ a
  set g₁ : ℕ := g + a + a + (E + k') with hg₁
  have h_g_leq : g ≤ g₁ := by omega
  have hsize : n + max k k' + d + a + a + κ + E + card γ + card α + card β + card σ ≤ g₁ := by
    have : max k k' ≤ k + k' := max_le (by omega) (by omega)
    omega
  have hr0 : 0 < r := pos_of_mul_pos_right (one_pos.trans_le hr) (Nat.cast_nonneg g)
  have hr₁ : 1 ≤ (g₁ : ℝ) * r :=
    hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_g_leq) hr0.le)
  obtain ⟨ρ, hρ, log_bound_2⟩ := seq_elem γ α β σ den num e u n (max k k') d a a κ E g₁ r hn hsize
    (poly_degree_monotone_algebraic_independence_bounding hden h_g_leq) (fun l => poly_degree_monotone_algebraic_independence_bounding (hnum l) h_g_leq) hr₁
  have h_delta_bound_4 : 0 < ρ := pos_of_mul_pos_right (one_pos.trans_le hρ) (Nat.cast_nonneg _)
  have hbound : G g₁ ≤ G' g := by
    have hgi : ∀ i, g ≤ G^[i] g := fun i => iterate_grow_fun_monotone hG (Nat.zero_le i) g
    have up : ∀ {x} i, x ≤ g → x ≤ G^[i] g := fun i hx => hx.trans (hgi i)
    have lift : ∀ {x i} j, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun _ hx hij =>
      hx.trans (iterate_grow_fun_monotone hG hij g)
    have height_of_pair_u_one : t ≤ G^[2] g :=
      ht.trans (iterate_apply_monotone hG (iterate_growth_bound_growing_function_iteration_bounds hG (up 0 (by omega)) (hgi 0)))
    have a6_coefficient_formula : a ≤ G^[6] g :=
      iterate_grow_fun_product_bound hG (up 5 (by omega)) (iterate_growth_bound_growing_function_iteration_bounds hG (iterate_grow_fun_product_bound hG
        (iterate_grow_fun_product_bound hG (up 2 (by omega)) (up 2 (by omega))) (lift 3 height_of_pair_u_one (by norm_num)))
        (up 4 (by omega)))
    have hs : n + g + k + κ + a ≤ G^[7] g :=
      (show n + g + k + κ + a ≤ (g + g) + a by omega).trans
        (iterate_growth_bound_growing_function_iteration_bounds hG (lift 6 (iterate_growth_bound_growing_function_iteration_bounds hG (hgi 0) (hgi 0)) (by norm_num)) a6_coefficient_formula)
    have h_g1_le_iterate : g₁ ≤ G^[9] g :=
      iterate_growth_bound_growing_function_iteration_bounds hG (iterate_growth_bound_growing_function_iteration_bounds hG (lift 7 (iterate_growth_bound_growing_function_iteration_bounds hG (hgi 6) a6_coefficient_formula) le_rfl)
        (lift 7 a6_coefficient_formula (by norm_num))) (desc_factor.trans (iterate_apply_monotone hG hs))
    exact (iterate_apply_monotone hG h_g1_le_iterate).trans ((iterate_grow_fun_monotone hG (by norm_num) g).trans
      (hGG'.2 g))
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hbound) h_delta_bound_4.le),
    fun F _ _ hd J γ' c z τ M hP hγ hnorm weighted_monomial_function => ?_⟩
  have left_kernel_of_one_minus_eps : 0 < J :=
    pos_of_mul_pos_right ((one_pos.trans_le (discriminant_log_bound_at_least_one_height_bound_monomial_system F)).trans_le hP.discr) h_delta_bound_4.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l =>
    ⟨(mul_nonneg_iff_of_pos_right left_kernel_of_one_minus_eps).1 ((height_nonneg_height_bounds_and_polynomial_evaluation _).trans (hP.size l).1), (hP.size l).2⟩
  refine log_bound_2 F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (monotonicity_in_degree_bound hP (le_max_left _ _) left_kernel_of_one_minus_eps.le) (by positivity) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      have transition_matrix_existence : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp h_mem_filter_snd s den_le_n
    exact witt_vector_condition_monotone_in_k (hk' p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) ((bound γ α den g hden).1 _ _)
      (fun l => (bound γ α (num l) g (hnum l)).1 _ _) den_le_n hτ
      (weighted_monomial_function p (lt_of_le_of_lt (le_max_left _ _) hp) h_mem_filter_snd s)) (le_max_right _ _)

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
