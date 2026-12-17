import Proofs.generic_polynomial_subst
import Proofs.size_tower_growth_bounds

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (MainHypothesis)
open Fintype (card)

namespace generic_polynomial_substitution

theorem g_prime_lower_bound (a β : ℕ) : 2 * a + β + 2 ≤ (a + 11) ^ 163 * (β + 1) := by
  have h1 : (a + 11) ^ 2 ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e1 : 2 * a + 2 ≤ (a + 11) ^ 2 := by nlinarith
  have e2 : β ≤ (a + 11) ^ 2 * β := Nat.le_mul_of_pos_left β (pow_pos (by omega) 2)
  have eval_one_neg_three_sum_twelve : (a + 11) ^ 2 * (β + 1) = (a + 11) ^ 2 * β + (a + 11) ^ 2 := by ring
  have h2 : 2 * a + β + 2 ≤ (a + 11) ^ 2 * (β + 1) := by linarith
  exact h2.trans (Nat.mul_le_mul_right _ h1)

theorem power_two_leq_exponential_bound (a β : ℕ) : 2 ^ (a + β + 1) ≤ exponential_bound_height_bound_roth_theorem a β := by
  unfold exponential_bound_height_bound_roth_theorem
  have := g_prime_lower_bound a β
  exact Nat.pow_le_pow_right (by norm_num) (by linarith)

theorem linear_bilinear_leq {m r a β : ℕ} (hm : m ≤ a) (hr : r ≤ 2 ^ β) : m * a + m + r ≤ exponential_bound_height_bound_roth_theorem a β := by
  have h1 : a < 2 ^ a := Nat.lt_two_pow_self
  have h2 : 2 ^ a * 2 ^ a ≤ 2 ^ (2 * a + β) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ β ≤ 2 ^ (2 * a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ a ≤ 2 ^ (2 * a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : m * a ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul (by omega) (by omega)
  have reduction_coordinate_height_dichotomy : 2 ^ (2 * a + β + 2) = 2 ^ (2 * a + β) * 4 := by rw [pow_add]; norm_num
  have h7 : 2 ^ (2 * a + β + 2) ≤ exponential_bound_height_bound_roth_theorem a β := by
    unfold exponential_bound_height_bound_roth_theorem; exact Nat.pow_le_pow_right (by norm_num) (g_prime_lower_bound a β)
  linarith

theorem iterate_leq_generic_polynomial_substitution (hF : four_distinct_indices.growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (a β : ℕ) : (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors a)^[81] (2 ^ (a + β + 1)) ≤ exponential_bound_height_bound_roth_theorem a β := by
  have h1 := (hF a).2.1 81 (2 ^ (a + β + 1))
  have ha : a + 2 ≤ 2 ^ (a + β + 1) := by
    have h0 : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ (a + 1) ≤ 2 ^ (a + β + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (a + 1) = 2 ^ a * 2 := pow_succ 2 a
    linarith
  have h2 : a + 2 ^ (a + β + 1) + 2 ≤ 2 ^ (a + β + 2) := by rw [pow_succ 2 (a + β + 1)]; linarith
  have h3 : (a + β + 2) * (a + 11) ^ (2 * 81) ≤ (a + 11) ^ 163 * (β + 1) :=
    calc (a + β + 2) * (a + 11) ^ (2 * 81) ≤ (a + 11) * (β + 1) * (a + 11) ^ (2 * 81) :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = (a + 11) ^ 163 * (β + 1) := by ring
  calc (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors a)^[81] (2 ^ (a + β + 1)) ≤ (a + 2 ^ (a + β + 1) + 2) ^ (a + 11) ^ (2 * 81) := h1
    _ ≤ (2 ^ (a + β + 2)) ^ (a + 11) ^ (2 * 81) := Nat.pow_le_pow_left h2 _
    _ = 2 ^ ((a + β + 2) * (a + 11) ^ (2 * 81)) := (pow_mul _ _ _).symm
    _ ≤ exponential_bound_height_bound_roth_theorem a β := by unfold exponential_bound_height_bound_roth_theorem; exact Nat.pow_le_pow_right (by norm_num) h3

theorem multivariate_poly_bound_transfer {σ : Type} {X g N : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (hg : g ≤ N)
    (h : bounded_height_number_field_structure g P) : MainHypothesis X N P :=
  ⟨h.1.trans hg, h.2.trans ((Nat.pow_le_pow_left hX g).trans (Nat.pow_le_pow_right (by omega) hg))⟩

theorem aeval_nonzero_preservation {K F ι : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F) (y : ι → K)
    (hy : ∀ i, y i ∈ z.A) (Q : MvPolynomial ι ℤ) (h : aeval (z.val ∘ y) Q ≠ 0) : aeval y Q ≠ 0 := by
  intro h0
  apply h
  rw [← (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z y hy Q).2, h0, valuation_zero_at_zero_valuation_residue_field_approximation]

theorem aeval_sum_elim_eq {K σ τ τ' : Type} [CommRing K] (d n : ℕ) (s : σ) (p : σ × Fin d → K) {v : τ} {v' : τ'}
    (w : τ → K) (w' : τ' → K) (h : w v = w' v') :
    aeval (Sum.elim p w) (aux_polynomial_def d n s v) = aeval (Sum.elim p w') (aux_polynomial_def d n s v') := by
  simp [aux_polynomial_def, h]

theorem formal_degree_one_root_exists {σ F : Type} [Fintype σ] [DecidableEq σ] [Field F] {r : ℕ} {R : Fin r → MvPolynomial (Option σ) ℤ}
    {x : σ ⊕ Fin r → F} {V : σ → σ ⊕ Fin r → F} (hT : trivial_square_zero_spec (rename_option_to_sum R) x V) (l : Fin r) :
    aeval (fun o : Option σ => o.elim (x (.inr l)) (x ∘ .inl)) (R l) = 0 ∧
      aeval (fun o : Option σ => o.elim (x (.inr l)) (x ∘ .inl)) (pderiv none (R l)) ≠ 0 := by
  have hg : ∀ i : Fin r, Function.Injective (fun o : Option σ => o.elim (Sum.inr i) Sum.inl : Option σ → σ ⊕ Fin r) := by
    intro i o o' h
    cases o <;> cases o' <;> simp_all
  have hcomp : ∀ i : Fin r, x ∘ (fun o : Option σ => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (x (.inr i)) (x ∘ .inl) := by
    intro i; funext o; cases o <;> rfl
  have hM : (Matrix.of fun i j : Fin r => aeval x (pderiv (.inr j) (rename_option_to_sum R i))) =
      Matrix.diagonal fun i => aeval (fun o : Option σ => o.elim (x (.inr i)) (x ∘ .inl)) (pderiv none (R i)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have key : pderiv (Sum.inr i) (rename (fun o : Option σ => o.elim (Sum.inr i) Sum.inl) (R i)) =
          rename (fun o : Option σ => o.elim (Sum.inr i) Sum.inl) (pderiv none (R i)) := pderiv_rename (hg i) none (R i)
      rw [Matrix.of_apply, Matrix.diagonal_apply_eq, rename_option_to_sum, key, aeval_rename, hcomp]
    · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij, rename_option_to_sum, pderiv_eq_zero_of_notMem_vars, map_zero]
      intro frame_derivative_formula
      obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ frame_derivative_formula)
      cases o <;> simp_all
  refine ⟨?_, ?_⟩
  · have h := hT.1 l
    rwa [rename_option_to_sum, aeval_rename, hcomp] at h
  · have h := hT.2.1
    rw [hM, Matrix.det_diagonal] at h
    exact Finset.prod_ne_zero_iff.1 h l (Finset.mem_univ l)

end generic_polynomial_substitution

open generic_polynomial_substitution in
theorem main_theorem_implication_chain_module : generic_polynomial_substitution := by
  intro hF hB hE _ hG F σ _ _ _ _ a β a' X L r R x V 𝒢 c hT hsize hs h_a_le_l hX hc
  obtain ⟨hcard, hr, hRb, hx0, h_w_exists_3⟩ := hT
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  let n : σ → ℕ := fun s => (minpoly ℚ ((x ∘ Sum.inl) s)).natDegree
  have hn : ∀ s, n s ≤ finrank ℚ F := fun s => minpoly.natDegree_le (A := ℚ) _
  have h_bounded_height_all : ∀ l, bounded_height_number_field_structure (2 ^ (a + β + 1)) (R l) := fun l =>
    (hB _ Unit _ _ _ 0).1 (Nat.pow_le_pow_right (by norm_num) (by omega)) (hRb l)
  have h_form_cond : 2 * finrank ℚ F + 1 ≤ 2 ^ (a + β + 1) := by
    have h0 : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ (a + 1) ≤ 2 ^ (a + β + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (a + 1) = 2 ^ a * 2 := pow_succ 2 a
    have h4 : finrank ℚ F ≤ a := by omega
    linarith
  have h_fintype_map : ∀ {ν : Type} [Fintype ν] (f : ν → Fin r) (i : σ ⊕ ν),
      bounded_height_number_field_structure (2 ^ (a + β + 1)) (build_covering_data (finrank ℚ F) r R n f i) := fun f i =>
    combined_polynomials_are_generic _ _ R n f hB hn h_bounded_height_all h_form_cond i
  have h_pow_two_le_size : 2 ^ (a + β + 1) ≤ size L := ((power_two_leq_exponential_bound a β).trans (hsize.trans h_a_le_l)).trans (L_le_size_L L)
  let p0 : σ × Fin (finrank ℚ F) → F := fun k => algebraMap ℚ F ((minpoly ℚ ((x ∘ Sum.inl) k.1)).coeff k.2)
  have r_nonneg := formal_degree_one_root_exists h_w_exists_3
  have h_selector_def : (fun k => algebraMap ℚ F (𝒢.z.val (c k))) = p0 := funext fun k => by rw [(hc k).2]; rfl
  have het : jacobian_nondegeneracy_algebraic_independence_bounding ∅ (fun i => subst (fun k => algebraMap ℚ F (𝒢.z.val (c k))) (build_covering_data (finrank ℚ F) r R n id i)) x := by
    rw [h_selector_def]
    have hm0 : ∀ s, aeval (Sum.elim p0 x) (aux_polynomial_def (finrank ℚ F) (n s) s (.inl s)) = 0 := fun s =>
      aux_poly_eval_zero (x ∘ Sum.inl) s (Sum.inl s) x rfl
    have hm1 : ∀ s, aeval (Sum.elim p0 x) (pderiv (.inr (.inl s)) (aux_polynomial_def (finrank ℚ F) (n s) s (.inl s))) ≠ 0 :=
      fun s => aux_poly_deriv_eval_nonzero (x ∘ Sum.inl) s (Sum.inl s) x rfl
    exact combined_map_satisfies _ _ R n id p0 x hm0 hm1 (fun u => (r_nonneg u).1) (fun u => (r_nonneg u).2)
  have card_sum_bound_2 : card (σ × Fin (finrank ℚ F)) + card (σ ⊕ Fin r) ≤ 2 ^ a' := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have h1 := linear_bilinear_leq (m := card σ) (a := a) (β := β) (by omega) hr
    have h2 : card σ * finrank ℚ F ≤ card σ * a := Nat.mul_le_mul_left _ (by omega)
    have h3 : a' < 2 ^ a' := Nat.lt_two_pow_self
    linarith
  obtain ⟨𝒢', ε, ξ, e, hξ, he, -, heq⟩ := hG ℚ F 𝒢 a' X L (σ × Fin (finrank ℚ F)) (σ ⊕ Fin r) c ∅
    (build_covering_data (finrank ℚ F) r R n id) x hs h_a_le_l hX card_sum_bound_2 (fun k => (hc k).1)
    (fun i => multivariate_poly_bound_transfer hX h_pow_two_le_size (h_fintype_map id i)) het
  have hA : ∀ k, ε.j (c k) ∈ 𝒢'.z.A ∧ 𝒢'.z.val (ε.j (c k)) = p0 k := fun k => by
    obtain ⟨h1, h2⟩ := ε.val (c k) (hc k).1.1
    exact ⟨h1, by rw [h2, (hc k).2]; rfl⟩
  have key : ∀ {ν : Type} [Fintype ν] (f : ν → Fin r) (t : σ ⊕ ν), card ν ≤ 1 →
      ∃ P : MvPolynomial ((σ × Fin (finrank ℚ F)) ⊕ Option (Fin 0)) ℤ, bounded_height_number_field_structure (exponential_bound_height_bound_roth_theorem a β) P ∧
        subst (ε.j ∘ c) P ≠ 0 ∧
        aeval (Sum.elim (ε.j ∘ c) fun o : Option (Fin 0) => o.elim (Sum.elim (ξ ∘ .inl) (ξ ∘ .inr ∘ f) t) Fin.elim0) P = 0 := by
    intro ν _ f t hν
    have h_w_ne_zero : ∀ i, Sum.elim (ξ ∘ .inl) (ξ ∘ .inr ∘ f) i ∈ 𝒢'.z.A := by
      rintro (s | u) <;> exact (hξ _).1.1
    have hwv : 𝒢'.z.val ∘ Sum.elim (ε.j ∘ c) (Sum.elim (ξ ∘ .inl) (ξ ∘ .inr ∘ f)) =
        Sum.elim p0 (Sum.elim (x ∘ .inl) (x ∘ .inr ∘ f)) := by
      funext i
      rcases i with k | s | u
      exacts [(hA k).2, (hξ _).2, (hξ _).2]
    have h_lifted_bound : jacobian_nondegeneracy_algebraic_independence_bounding ∅ (fun i => subst (ε.j ∘ c) (build_covering_data (finrank ℚ F) r R n f i))
        (Sum.elim (ξ ∘ .inl) (ξ ∘ .inr ∘ f)) := by
      refine combined_map_satisfies _ _ R n f (ε.j ∘ c) _ (fun s => ?_) (fun s => ?_) (fun u => ?_) (fun u => ?_)
      · rw [aeval_sum_elim_eq (finrank ℚ F) (n s) s (ε.j ∘ c) (v := Sum.inl s) (v' := Sum.inl s)
          (Sum.elim (ξ ∘ Sum.inl) (ξ ∘ Sum.inr ∘ f)) ξ rfl]
        exact heq (.inl s) (Finset.notMem_empty _)
      · refine aeval_nonzero_preservation 𝒢'.z _ ?_ _ ?_
        · rintro (k | i)
          exacts [(hA k).1, h_w_ne_zero i]
        · rw [hwv]
          exact aux_poly_deriv_eval_nonzero (x ∘ Sum.inl) s (Sum.inl s) (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ f)) rfl
      · have h := heq (.inr (f u)) (Finset.notMem_empty _)
        have e : (Sum.elim (ε.j ∘ c) ξ ∘ Sum.inr) ∘ (fun o : Option σ => o.elim (Sum.inr (f u)) Sum.inl) =
            fun o : Option σ => o.elim (ξ (Sum.inr (f u))) (ξ ∘ Sum.inl) := by
          funext o; cases o <;> rfl
        rw [show build_covering_data (finrank ℚ F) r R n id (Sum.inr (f u)) = rename Sum.inr
          (rename (fun o : Option σ => o.elim (Sum.inr (f u)) Sum.inl) (R (f u))) from rfl, aeval_rename,
          aeval_rename, e] at h
        exact h
      · refine aeval_nonzero_preservation 𝒢'.z _ ?_ _ ?_
        · rintro (_ | s) <;> exact (hξ _).1.1
        · have e : 𝒢'.z.val ∘ (fun o : Option σ => o.elim (ξ (Sum.inr (f u))) (ξ ∘ Sum.inl)) =
              fun o : Option σ => o.elim (x (Sum.inr (f u))) (x ∘ Sum.inl) := by
            funext o; cases o <;> exact (hξ _).2
          show aeval (𝒢'.z.val ∘ fun o : Option σ => o.elim (ξ (Sum.inr (f u))) (ξ ∘ Sum.inl)) (pderiv none (R (f u))) ≠ 0
          rw [e]
          exact (r_nonneg (f u)).2
    obtain ⟨P, hPb, hP0, hPe⟩ := existence_of_vanishing_polynomial_generic_polynomial_substitution _ _ R n f (hE a) (ε.j ∘ c) _ (by omega) (h_fintype_map f)
      Nat.one_le_two_pow h_lifted_bound t
    exact ⟨P, (hB _ Unit _ _ _ 0).1 (iterate_leq_generic_polynomial_substitution hF a β) hPb, hP0, hPe⟩
  refine ⟨𝒢', ε, ξ, ?_, ⟨?_, fun l => ⟨(hξ l).1, by rw [(hξ l).2]; exact hx0 l⟩⟩, funext fun l => (hξ l).2,
    fun l => ?_, ?_⟩
  · intro k
    obtain ⟨i | ⟨t, ht⟩, hk⟩ := e.surjective k
    · exact ⟨i, by rw [← he i]; exact hk⟩
    · exact absurd ht (Finset.notMem_empty t)
  · rw [Fintype.card_sum, Fintype.card_fin]
    have h1 := linear_bilinear_leq (m := card σ) (a := a) (β := β) (by omega) hr
    have h2 := Nat.zero_le (card σ * a)
    linarith
  · have h := heq (.inr l) (Finset.notMem_empty _)
    simp only [build_covering_data, aeval_rename] at h
    rw [rename_option_to_sum, aeval_rename]
    exact h
  · rintro (s | j)
    · exact key (ν := Empty) Empty.elim (.inl s) (by simp)
    · exact key (ν := Unit) (fun _ => j) (.inr ()) (by simp)

end bounded_height_framework.V.height_bound_roth_theorem
