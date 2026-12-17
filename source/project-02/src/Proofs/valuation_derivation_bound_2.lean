import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val

open Polynomial IntermediateField
open scoped NNReal

namespace valuation_naturals_and_derivation_bound

variable {E : Type} [Field E]

theorem valuation_of_naturals_le_one_valuation_naturals_and_derivation_bound (w : Valuation E ℝ≥0) (n : ℕ) : w (n : E) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem derivation_bound_on_integral_element (hR : derivative_root_valuation_bound) (hI : nonarchimedean_coefficient_bounds) [IsAlgClosed E] [CharZero E]
    (w : Valuation E ℝ≥0) (D : Derivation ℤ E E) (k : Subfield E) (γ : ℝ≥0) (N : ℕ)
    (hk : ∀ a ∈ k, γ * w (D a) ≤ w a) (d : ℕ) : d ≤ N → ∀ α : E, IsIntegral k α →
      (minpoly k α).natDegree = d → γ * w (N.factorial : E) ^ d ^ 2 * w (D α) ≤ w α := by
  classical
  set l := w (N.factorial : E)
  have l_ne_one : l ≤ 1 := valuation_of_naturals_le_one_valuation_naturals_and_derivation_bound w _
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro term_kwanss α hα total_coeff_degree
  set p := minpoly k α
  set f := p.map (algebraMap k E) with hf
  have hfm : f.Monic := (minpoly.monic hα).map _
  have rational_in_zmultiples_implies_zero : f ≠ 0 := hfm.ne_zero
  have hfd : f.natDegree = d := by rw [hf, natDegree_map, total_coeff_degree]
  have bilinear_form_sub_left : f = (f.roots.map (X - C ·)).prod :=
    (IsAlgClosed.splits f).eq_prod_roots_of_monic hfm
  have hcard : f.roots.card = d := by rw [IsAlgClosed.card_roots_eq_natDegree, hfd]
  have bounded_integral_power_and_root : ∀ b, b ∈ f.roots ↔ aeval b p = 0 := by
    intro b
    rw [mem_roots rational_in_zmultiples_implies_zero, IsRoot.def, hf, eval_map, ← aeval_def]
  have h_witness_1 : α ∈ f.roots := (bounded_integral_power_and_root α).2 (minpoly.aeval _ _)
  have hnd : f.roots.Nodup := nodup_roots ((minpoly.irreducible hα).separable.map)
  have moller_column_decomposition : 1 ≤ d := total_coeff_degree ▸ minpoly.natDegree_pos hα
  by_cases p_j_eq_two_false : ∀ b ∈ f.roots.erase α, l * w α ≤ w (α - b)
  · by_cases hα0 : α = 0
    · simp [hα0]
    have hcons : α ::ₘ f.roots.erase α = f.roots := Multiset.cons_erase h_witness_1
    have key := hI E w D α (f.roots.erase α) l γ ?_ hα0 ?_
    · rw [Multiset.card_erase_of_mem h_witness_1, hcard] at key
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le) key
      exact pow_le_pow_of_le_one zero_le l_ne_one (by rw [Nat.pred_eq_sub_one]; exact (Nat.sub_le d 1).trans (Nat.le_self_pow two_ne_zero d))
    · intro b hb
      rcases le_or_gt (w b) (w α) with h | h
      · rw [max_eq_left h]
        exact p_j_eq_two_false b hb
      · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right _ h]
        exact mul_le_of_le_one_left zero_le l_ne_one
    · intro j
      rw [hcons, ← bilinear_form_sub_left, hf, coeff_map]
      exact hk _ (p.coeff j).2
  · push Not at p_j_eq_two_false
    obtain ⟨b₀, hb₀, hb0_witness⟩ := p_j_eq_two_false
    obtain ⟨α', min_image_root, exists_orthogonal_nilpotent_element⟩ := (f.roots.erase α).toFinset.exists_min_image (fun b => w (α - b))
      ⟨b₀, Multiset.mem_toFinset.2 hb₀⟩
    rw [Multiset.mem_toFinset] at min_image_root
    have h_neq_erase : α' ≠ α := ((Multiset.Nodup.mem_erase_iff hnd).1 min_image_root).1
    have alpha_mem_roots : α' ∈ f.roots := Multiset.mem_of_mem_erase min_image_root
    have h_lt_floor : w (α - α') < l * w α := (exists_orthogonal_nilpotent_element b₀ (Multiset.mem_toFinset.2 hb₀)).trans_lt hb0_witness
    obtain ⟨a, ha, implies_hecke_eigenvec_and_sl2_triple_3⟩ := hR E w f N α α' rational_in_zmultiples_implies_zero (hfd ▸ term_kwanss) ((mem_roots rational_in_zmultiples_implies_zero).1 h_witness_1)
      ((mem_roots rational_in_zmultiples_implies_zero).1 alpha_mem_roots) h_neq_erase.symm
    have h_eq_pair : derivative p ≠ 0 := by
      rw [Ne, derivative_eq_zero]
      omega
    have hpa : aeval a (derivative p) = 0 := by
      rw [aeval_def, ← eval_map, ← derivative_map, ← hf]
      exact ha
    have h_is_integral_20 : IsIntegral k a := IsAlgebraic.isIntegral ⟨_, h_eq_pair, hpa⟩
    have h_total_degree_le_s : (minpoly k a).natDegree ≤ d - 1 :=
      (natDegree_le_of_dvd (minpoly.dvd k a hpa) h_eq_pair).trans
        ((natDegree_derivative_le p).trans (by rw [total_coeff_degree]))
    have : FiniteDimensional k k⟮a⟯ := adjoin.finiteDimensional h_is_integral_20
    have : Module.Free k k⟮a⟯ := Module.Free.of_divisionRing _ _
    have hK : ∀ b : k⟮a⟯, γ * l ^ (d - 1) ^ 2 * w (D b) ≤ w b := by
      intro b
      have h_linear_comb_integral : IsIntegral k (b : E) :=
        (IsIntegral.of_finite k b).map (IsScalarTower.toAlgHom k k⟮a⟯ E)
      have hb_mem : (minpoly k (b : E)).natDegree ≤ d - 1 := by
        rw [← IntermediateField.minpoly_eq]
        exact (minpoly.natDegree_le b).trans ((adjoin.finrank h_is_integral_20).le.trans h_total_degree_le_s)
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le)
        (ih _ (by omega) (by omega) (b : E) h_linear_comb_integral rfl)
      exact pow_le_pow_of_le_one zero_le l_ne_one (Nat.pow_le_pow_left hb_mem 2)
    set g : (k⟮a⟯)[X] := (p.map (algebraMap k k⟮a⟯)).taylor (AdjoinSimple.gen k a) with hg
    have h_witt_in_filter : g.map (algebraMap k⟮a⟯ E) = ((f.roots.map (· - a)).map (X - C ·)).prod := by
      rw [hg, map_taylor, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
        AdjoinSimple.algebraMap_gen, ← hf]
      conv_lhs => rw [bilinear_form_sub_left]
      rw [taylor_apply, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro b _
      simp only [Function.comp, sub_comp, X_comp, C_comp, map_sub]
      ring
    set β := α - a with hβ
    have h_weighted_bound : γ * l ^ (d - 1) ^ 2 * l ^ (d - 1) * w (D β) ≤ w β := by
      by_cases beta_ne_zero : β = 0
      · simp [beta_ne_zero]
      have key := hI E w D β ((f.roots.erase α).map (· - a)) l (γ * l ^ (d - 1) ^ 2) ?_ beta_ne_zero ?_
      · rwa [Multiset.card_map, Multiset.card_erase_of_mem h_witness_1, hcard, Nat.pred_eq_sub_one] at key
      · intro x hx
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
        have h_le_minimal : w (α - α') ≤ w (α - b) := exists_orthogonal_nilpotent_element b (Multiset.mem_toFinset.2 hb)
        have h1 : β - (b - a) = α - b := by rw [hβ]; ring
        rw [h1, mul_max_of_nonneg _ _ zero_le]
        refine max_le (implies_hecke_eigenvec_and_sl2_triple_3.trans h_le_minimal) ?_
        have h2 : b - a = (b - α) + β := by rw [hβ]; ring
        rw [h2]
        calc l * w (b - α + β) ≤ l * max (w (b - α)) (w β) :=
              mul_le_mul_of_nonneg_left (w.map_add _ _) zero_le
          _ = max (l * w (b - α)) (l * w β) := mul_max_of_nonneg _ _ zero_le
          _ ≤ w (α - b) := max_le (by
                rw [Valuation.map_sub_swap]
                exact mul_le_of_le_one_left zero_le l_ne_one) (implies_hecke_eigenvec_and_sl2_triple_3.trans h_le_minimal)
      · intro j
        have H_product_rule : ((β ::ₘ (f.roots.erase α).map (· - a)).map (X - C ·)).prod =
            g.map (algebraMap k⟮a⟯ E) := by
          rw [h_witt_in_filter, hβ, ← Multiset.cons_erase h_witness_1, Multiset.map_cons, Multiset.erase_cons_head]
          simp only [Multiset.map_cons]
        rw [H_product_rule, coeff_map]
        exact hK _
    have beta_lt_pow : w β < w α := lt_of_mul_lt_mul_left (implies_hecke_eigenvec_and_sl2_triple_3.trans_lt h_lt_floor) zero_le
    have hwa : w a = w α := by
      have h3 : a = α - β := by rw [hβ]; ring
      rw [h3, Valuation.map_sub_eq_of_lt_left _ beta_lt_pow]
    have algebra_map_prod : γ * l ^ (d - 1) ^ 2 * w (D a) ≤ w a := hK ⟨a, mem_adjoin_simple_self k a⟩
    have adjoin_decomp_result : D α = D β + D a := by
      rw [← map_add]
      congr 1
      rw [hβ]
      ring
    have hsq : ∀ e : ℕ, e ^ 2 + e ≤ (e + 1) ^ 2 := fun e => by nlinarith
    have exp_nilpotent_intertiner : l ^ d ^ 2 ≤ l ^ (d - 1) ^ 2 * l ^ (d - 1) := by
      rw [← pow_add]
      refine pow_le_pow_of_le_one zero_le l_ne_one ?_
      have := hsq (d - 1)
      rwa [Nat.sub_add_cancel moller_column_decomposition] at this
    calc γ * l ^ d ^ 2 * w (D α)
        ≤ γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * max (w (D β)) (w (D a)) := by
          rw [adjoin_decomp_result]
          exact mul_le_mul (mul_le_mul_of_nonneg_left exp_nilpotent_intertiner zero_le) (w.map_add _ _) zero_le zero_le
      _ = max (γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * w (D β))
            (γ * (l ^ (d - 1) ^ 2 * l ^ (d - 1)) * w (D a)) := mul_max_of_nonneg _ _ zero_le
      _ ≤ max (w β) (w a) := by
          refine max_le_max (by rw [← mul_assoc]; exact h_weighted_bound) ?_
          rw [← mul_assoc]
          refine le_trans (mul_le_mul_of_nonneg_right ?_ zero_le) algebra_map_prod
          exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le l_ne_one)
      _ = w α := by rw [hwa]; exact max_eq_right beta_lt_pow.le

end valuation_naturals_and_derivation_bound

theorem valuation_condition_a : derivative_root_valuation_condition := by
  intro hR hI E _ _ _ w D k γ N hk α hα hN
  have l_ne_one : w (N.factorial : E) ≤ 1 := valuation_naturals_and_derivation_bound.valuation_of_naturals_le_one_valuation_naturals_and_derivation_bound w _
  calc γ * w (N.factorial : E) ^ N ^ 2 * w (D α)
      ≤ γ * w (N.factorial : E) ^ (minpoly k α).natDegree ^ 2 * w (D α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one zero_le l_ne_one (Nat.pow_le_pow_left hN 2)) zero_le) zero_le
    _ ≤ w α := valuation_naturals_and_derivation_bound.derivation_bound_on_integral_element hR hI w D k γ N hk _ hN α hα rfl

end bounded_height_framework.scheme_height_bounds.Val
