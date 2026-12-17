module
public import Proofs.bounded_degree_witness
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height
open Fintype (card)

section Eval
variable {γ σ : Type} {s : ℕ}

private def sum_elim_embedding_map (e : Fin s ↪ σ) : γ ⊕ Fin s → σ ⊕ γ ⊕ Bool :=
  Sum.elim (fun k => .inr (.inl k)) fun j => .inl (e j)

private def eval_rename_substitute_bounded_solvability_iteration (e : Fin s ↪ σ) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ :=
  q.eval₂ (rename (sum_elim_embedding_map e)).toRingHom (X (.inr (.inr true)))

private theorem aeval_eval2_commute_bounded_solvability_iteration {S : Type} [CommRing S] (e : Fin s ↪ σ) (x : σ → S) (c : γ → S) (ϑ y : S)
    (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (eval_rename_substitute_bounded_solvability_iteration e q) = poly_eval_via_split_hom c (x ∘ e) ϑ q := by
  unfold eval_rename_substitute_bounded_solvability_iteration poly_eval_via_split_hom
  refine (Polynomial.hom_eval₂ q (rename (sum_elim_embedding_map e)).toRingHom
    (aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y))).toRingHom (X (.inr (.inr true)))).trans ?_
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n
      simp [ring_hom_from_pq]
    · intro i
      cases i <;> simp [ring_hom_from_pq, sum_elim_embedding_map]
  · simp

private theorem degree_bound_after_substitution (e : Fin s ↪ σ) {b : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hq : bounded_univariate_poly_of_mv b q) : bounded_height_number_field_structure (3 * b + 1) (eval_rename_substitute_bounded_solvability_iteration e q) := by
  unfold eval_rename_substitute_bounded_solvability_iteration
  rw [Polynomial.eval₂_eq_sum_range]
  have h := height_finset_sum_number_field_approximation_and_witt_vectors (g := 2 * b) (Finset.range (q.natDegree + 1))
    (fun i => (rename (sum_elim_embedding_map e)).toRingHom (q.coeff i) * X (.inr (.inr true)) ^ i) fun i hi => by
      have hi' : i ≤ b := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq.1
      exact poly_degree_monotone_algebraic_independence_bounding (by omega) (valuation_mul_ball_containment_transcendence (height_rename_injective_number_field_approximation_and_witt_vectors (hq.2 i) (sum_elim_embedding_map e))
        (height_pow_number_field_approximation_and_witt_vectors (degree_of_variable (σ := σ ⊕ γ ⊕ Bool) (.inr (.inr true))) i))
  rw [Finset.card_range] at h
  exact poly_degree_monotone_algebraic_independence_bounding (by have := hq.1; omega) h

end Eval

private theorem poly_height_le_mono {τ : Type} {b b' : ℕ} {q : Polynomial (MvPolynomial τ ℤ)} (h : b ≤ b')
    (hq : bounded_univariate_poly_of_mv b q) : bounded_univariate_poly_of_mv b' q :=
  ⟨hq.1.trans h, fun k => poly_degree_monotone_algebraic_independence_bounding h (hq.2 k)⟩

private theorem poly_height_derivative {τ : Type} {b : ℕ} {q : Polynomial (MvPolynomial τ ℤ)}
    (hq : bounded_univariate_poly_of_mv b q) : bounded_univariate_poly_of_mv (2 * b) (Polynomial.derivative q) := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ b
  · have hn : ((k : ℤ) + 1).natAbs ≤ 2 ^ b := by
      have : ((k : ℤ) + 1).natAbs = k + 1 := by omega
      rw [this]
      exact hk.trans Nat.lt_two_pow_self.le
    have hC : ((k : MvPolynomial τ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
    rw [hC, two_mul]
    exact valuation_mul_ball_containment_transcendence (hq.2 (k + 1)) (height_constant_number_field_approximation_and_witt_vectors hn)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hq.1; omega), zero_mul]
    exact zero_polynomial_satisfies_property _

private theorem parameter_lower_bound {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  exact (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)

private theorem growth_function_bounded_below {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b n : ℕ) (hn : n ≤ 8 * (a + b + 2) ^ 2) :
    n ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold tower_growth_function_number_field_approximation_and_witt_vectors
  have z_sub_x_ne_zero : 8 ≤ (a + b + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc n ≤ 8 * (a + b + 2) ^ 2 := hn
    _ ≤ (a + b + 2) ^ 3 * (a + b + 2) ^ 2 := Nat.mul_le_mul_right _ z_sub_x_ne_zero
    _ = (a + b + 2) ^ 5 := by ring
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by omega : 5 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _))

private theorem growth_function_iterate_bound_bounded_solvability_iteration {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (b : ℕ) : G (G b) ≤ G^[9] b := by
  have fiber_product_construction : id ≤ G := fun x => parameter_lower_bound hG x
  have h7 : b ≤ G^[7] b := Function.id_le_iterate_of_id_le fiber_product_construction 7 b
  have h := (hG.1.iterate 2) h7
  rw [← Function.iterate_add_apply] at h
  simpa using h

section structure_submodule_embedding_data
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ}
  (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))

omit [Fintype γ] [DecidableEq σ] in
private theorem nondegeneracy_iff (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.analytic_extension_into_cone c t ϑ ↔ poly_eval_via_split_hom c t ϑ 𝒮.W = 0 ∧ poly_eval_via_split_hom c t ϑ (Polynomial.derivative 𝒮.W) *
      ∏ l, (poly_eval_via_split_hom c t ϑ (𝒮.A l) * poly_eval_via_split_hom c t ϑ 𝒮.B) ≠ 0 := by
  simp only [structure_submodule_embedding_data.analytic_extension_into_cone, structure_submodule_embedding_data.mv_polynomial_var_image, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_implies, div_ne_zero_iff]

private def embed_gamma_empty_to_sigma_gamma_bool : γ ⊕ Empty → σ ⊕ γ ⊕ Bool := Sum.elim (fun k => .inr (.inl k)) Empty.elim

private def build_system_polynomials (e : Fin s ↪ σ) {J : Type} {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) :
    (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ
  | .inl ⟨j, i⟩ => rename embed_gamma_empty_to_sigma_gamma_bool (Y j i)
  | .inr (.inl _) => eval_rename_substitute_bounded_solvability_iteration e 𝒮.W
  | .inr (.inr (.inl _)) => X (.inr (.inr false)) *
      (eval_rename_substitute_bounded_solvability_iteration e (Polynomial.derivative 𝒮.W) * ∏ l, (eval_rename_substitute_bounded_solvability_iteration e (𝒮.A l) * eval_rename_substitute_bounded_solvability_iteration e 𝒮.B)) - 1
  | .inr (.inr (.inr l)) => eval_rename_substitute_bounded_solvability_iteration e 𝒮.B * X (.inl l) - eval_rename_substitute_bounded_solvability_iteration e (𝒮.A (.inl l))

omit [Fintype γ] [DecidableEq σ] in
private theorem aeval_system_iff_constraints (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (x : σ → S) (c : γ → S) (ϑ y : S) :
    (∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (build_system_polynomials 𝒮 e Y i) = 0) ↔
      (∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0) ∧ poly_eval_via_split_hom c (x ∘ e) ϑ 𝒮.W = 0 ∧
        y * (poly_eval_via_split_hom c (x ∘ e) ϑ (Polynomial.derivative 𝒮.W) *
          ∏ l, (poly_eval_via_split_hom c (x ∘ e) ϑ (𝒮.A l) * poly_eval_via_split_hom c (x ∘ e) ϑ 𝒮.B)) = 1 ∧
        ∀ l, poly_eval_via_split_hom c (x ∘ e) ϑ 𝒮.B * x l = poly_eval_via_split_hom c (x ∘ e) ϑ (𝒮.A (.inl l)) := by
  have embed_extended_into_augmented : Sum.elim x (Sum.elim c fun b => cond b ϑ y) ∘ embed_gamma_empty_to_sigma_gamma_bool = Sum.elim c (Empty.elim : Empty → S) := by
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  simp only [Sum.forall, Sigma.forall, build_system_polynomials, aeval_rename, embed_extended_into_augmented, aeval_eval2_commute_bounded_solvability_iteration, map_sub, map_mul, map_prod,
    aeval_X, map_one, sub_eq_zero, Sum.elim_inl, Sum.elim_inr, Bool.cond_false, forall_const]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
private theorem transfer_solvability_via_Y (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ) {J : Type}
    {D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)}
    (hN : ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.analytic_extension_into_cone c t ϑ → (∀ i, aeval (𝒮.mv_polynomial_var_image c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.mv_polynomial_var_image c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, poly_eval_via_split_hom c t ϑ 𝒮.W = 0 → poly_eval_via_split_hom (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          poly_eval_via_split_hom (Sum.elim c Empty.elim) t ϑ (P j) = 0))
    {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ)
    (hY : ∀ j (S : Type) [Field S] (c : γ → S) (u : Empty → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        poly_eval_via_split_hom (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → poly_eval_via_split_hom (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
          poly_eval_via_split_hom (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y j i) = 0))
    (c : γ → S) :
    𝒮.good_hypotheses ρ c e ↔ ∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0 := by
  have hc : ∀ (S' : Type) [Field S'] [Algebra S S'],
      algebraMap S S' ∘ Sum.elim c (Empty.elim : Empty → S) = Sum.elim (algebraMap S S' ∘ c) Empty.elim := by
    intro S' _ _
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  constructor
  · intro hV j
    refine (hY j S c Empty.elim).mp fun S' _ _ t ϑ hW hD => ?_
    rw [hc] at hD ⊢
    exact (hN S' _ t ϑ).mp (hV S' t ϑ) j hW hD
  · intro h S' _ _ t ϑ
    refine (hN S' _ t ϑ).mpr fun j hW hD => ?_
    have := (hY j S c Empty.elim).mpr (h j) S' t ϑ hW
    rw [hc] at this
    exact this hD

private theorem sub_one_x {τ : Type} {n : ℕ} {F : MvPolynomial τ ℤ} (h : bounded_height_number_field_structure n F) :
    bounded_height_number_field_structure (n + 1) (F - 1) := by
  rw [sub_eq_add_neg, ← map_one C]
  exact height_bound_addition_bound_increases h (valuation_neg_ball_containment_transcendence (height_constant_number_field_approximation_and_witt_vectors (by simp [Nat.one_le_two_pow])))

omit [DecidableEq σ] in
private theorem degree_bound_of_built_system (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {a g : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G)
    (hσ : card σ + r ≤ a) (hsize : 𝒮.has_nat_size ρ g) (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (hY : ∀ j i, bounded_height_number_field_structure ((G g + 2) ^ 4) (Y j i))
    (i : (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ) : bounded_height_number_field_structure (G (G g)) (build_system_polynomials 𝒮 e Y i) := by
  have hW := degree_bound_after_substitution e hsize.2.1
  have hB := degree_bound_after_substitution e hsize.2.2.1
  have hA := fun l => degree_bound_after_substitution e (hsize.2.2.2.1 l)
  have h_iso := parameter_lower_bound hG (G g)
  have hm : (card σ + r) * (6 * g + 2) ≤ a * (6 * g + 2) := Nat.mul_le_mul_right _ hσ
  rcases i with ⟨j, i⟩ | _ | _ | l
  · refine poly_degree_monotone_algebraic_independence_bounding ?_ (height_rename_injective_number_field_approximation_and_witt_vectors (hY j i) embed_gamma_empty_to_sigma_gamma_bool)
    refine le_trans ?_ (hG.2 (G g))
    unfold tower_growth_function_number_field_approximation_and_witt_vectors
    exact (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega)
      ((by omega : 4 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _)))
  · exact poly_degree_monotone_algebraic_independence_bounding ((growth_function_bounded_below hG g _ (by nlinarith)).trans h_iso) hW
  · have H_product_rule := height_finset_prod_number_field_approximation_and_witt_vectors Finset.univ _ fun l _ => valuation_mul_ball_containment_transcendence (hA l) hB
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at H_product_rule
    have h := sub_one_x (valuation_mul_ball_containment_transcendence (degree_of_variable (.inr (.inr false)))
      (valuation_mul_ball_containment_transcendence (degree_bound_after_substitution e (poly_height_derivative hsize.2.1)) H_product_rule))
    exact poly_degree_monotone_algebraic_independence_bounding ((growth_function_bounded_below hG g _ (by nlinarith)).trans h_iso) h
  · have h := valuation_mul_ball_containment_transcendence hB (degree_of_variable (σ := σ ⊕ γ ⊕ Bool) (.inl l))
    rw [build_system_polynomials, sub_eq_add_neg]
    have h' := height_bound_addition_bound_increases h (valuation_neg_ball_containment_transcendence (poly_degree_monotone_algebraic_independence_bounding (Nat.le_succ _) (hA (.inl l))))
    exact poly_degree_monotone_algebraic_independence_bounding ((growth_function_bounded_below hG g _ (by nlinarith)).trans h_iso) h'

end structure_submodule_embedding_data

theorem main_result_bounded_solvability_iteration : effective_nullstellensatz_implication_bounded_solvability_iteration := by
  intro hRoot h_root_intro a G G' matrix_reduction γ σ _ _ _ s r g 𝒮 ρ e hσ hsize
  obtain ⟨hG, hG'⟩ := matrix_reduction
  obtain ⟨J, _, D, P, h_divisor_2, hN⟩ := h_root_intro a G hG γ σ s r g 𝒮 ρ e hσ hsize
  have hR : ∀ j, ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ Empty) ℤ),
      (∀ i, bounded_height_number_field_structure ((G g + 2) ^ 4) (Y i)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (u : Empty → S),
        ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
          poly_eval_via_split_hom (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → poly_eval_via_split_hom (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
            poly_eval_via_split_hom (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0) :=
    fun j => hRoot γ Empty s (G g) 𝒮.W (D j) (P j) 𝒮.monic
      (poly_height_le_mono (parameter_lower_bound hG g) hsize.2.1) (h_divisor_2 j).1 (h_divisor_2 j).2
  choose κ hκ Y h_kappa_prop hY using hR
  refine ⟨(Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ, inferInstance, build_system_polynomials 𝒮 e Y,
    fun i => poly_degree_monotone_algebraic_independence_bounding ((growth_function_iterate_bound_bounded_solvability_iteration hG g).trans (hG' g)) (degree_bound_of_built_system 𝒮 ρ hG hσ hsize e Y h_kappa_prop i),
    fun S _ _ x c ϑ => ?_⟩
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨h1, h2, h3, h4⟩ := (aeval_system_iff_constraints 𝒮 e Y x c ϑ y).mp h
    have hreg : 𝒮.analytic_extension_into_cone c (x ∘ e) ϑ := (nondegeneracy_iff 𝒮 c (x ∘ e) ϑ).mpr ⟨h2, right_ne_zero_of_mul_eq_one h3⟩
    refine ⟨(transfer_solvability_via_Y 𝒮 ρ e hN Y hY c).mpr h1, hreg, funext fun l => ?_⟩
    have hB : poly_eval_via_split_hom c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    simp only [Function.comp_apply, structure_submodule_embedding_data.mv_polynomial_var_image]
    rw [div_eq_iff hB, ← h4 l, mul_comm]
  · rintro ⟨hV, hreg, hx⟩
    obtain ⟨h2, hD⟩ := (nondegeneracy_iff 𝒮 c (x ∘ e) ϑ).mp hreg
    refine ⟨_, (aeval_system_iff_constraints 𝒮 e Y x c ϑ _).mpr
      ⟨(transfer_solvability_via_Y 𝒮 ρ e hN Y hY c).mp hV, h2, inv_mul_cancel₀ hD, fun l => ?_⟩⟩
    have hB : poly_eval_via_split_hom c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    rw [← congrFun hx l]
    simp only [Function.comp_apply, structure_submodule_embedding_data.mv_polynomial_var_image]
    field_simp

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
