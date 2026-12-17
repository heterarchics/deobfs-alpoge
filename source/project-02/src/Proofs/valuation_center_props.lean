import Proofs.empty_module_5

namespace bounded_height_framework.scheme_height_bounds.Val.valuation_center_properties

open reduced_basis_valuation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem val_mono_valuation_algebraic_properties_3 (P : valuation_subring_data_reduced_basis_valuation k K) {m n : ℤ} {a : K} (h : P.upper_tail_sup n a) (hmn : m ≤ n) : P.upper_tail_sup m a := by
  unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hmn.trans h)

theorem not_in_image_implies_transcendental_valuation_ring_transcendence [alg_closed_char_zero_with_transcendental_ext k K] (x : K) (hx : ∀ c : k, x ≠ algebraMap k K c) : Transcendental k x := by
  have : IsAlgClosed k := alg_closed_char_zero_with_transcendental_ext.h_alg_closed (k := k) (F := K)
  intro halg
  have hi := halg.isIntegral
  have total_coeff_degree := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x total_coeff_degree
  exact hx c hc.symm

variable [alg_closed_char_zero_with_transcendental_ext k K] (L : conjecture_bundle_reduced_basis_valuation)
include L

theorem zero_algebraMap (P : valuation_subring_data_reduced_basis_valuation k K) (c : k) : P.upper_tail_sup 0 (algebraMap k K c) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · exact Or.inr (L.trivial_on_base k K P c hc).ge

theorem val_one_not (P : valuation_subring_data_reduced_basis_valuation k K) {c : k} (hc : c ≠ 0) : ¬P.upper_tail_sup 1 (algebraMap k K c) := by
  unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup
  rintro (h | h)
  · exact hc ((map_eq_zero_iff _ (algebraMap k K).injective).mp h)
  · rw [L.trivial_on_base k K P c hc] at h
    exact absurd h (by norm_num)

theorem val_neg_valuation_algebraic_properties_3 (P : valuation_subring_data_reduced_basis_valuation k K) {n : ℤ} {a : K} (h : P.upper_tail_sup n a) : P.upper_tail_sup n (-a) := by
  by_cases ha : a = 0
  · exact Or.inl (by simp [ha])
  rcases h with h | h
  · exact absurd h ha
  right
  have hm : -a = algebraMap k K (-1) * a := by simp
  have h1 : (-1 : k) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [hm, L.valuation_log_index_multiplicative_height_valuation_decompositio k K P _ _ ((map_ne_zero _).mpr h1) ha, L.trivial_on_base k K P _ h1, zero_add]
  exact h

theorem val_sub_valuation_algebraic_properties_3 (P : valuation_subring_data_reduced_basis_valuation k K) {n : ℤ} {a b : K} (ha : P.upper_tail_sup n a) (hb : P.upper_tail_sup n b) :
    P.upper_tail_sup n (a - b) := by
  rw [sub_eq_add_neg]
  exact L.multiplicative_to_additive_valuation k K P n a _ ha (val_neg_valuation_algebraic_properties_3 L P hb)

theorem valuation_center_unique_valuation_center_properties (P : valuation_subring_data_reduced_basis_valuation k K) (x : K) {c c' : k} (h : P.upper_tail_sup 1 (x - algebraMap k K c))
    (h' : P.upper_tail_sup 1 (x - algebraMap k K c')) : c' = c := by
  by_contra kernel_nonzero
  have hd := val_sub_valuation_algebraic_properties_3 L P h' h
  have he : x - algebraMap k K c' - (x - algebraMap k K c) = algebraMap k K (c - c') := by
    simp only [map_sub]; ring
  rw [he] at hd
  exact val_one_not L P (sub_ne_zero.mpr (Ne.symm kernel_nonzero)) hd

end bounded_height_framework.scheme_height_bounds.Val.valuation_center_properties

namespace bounded_height_framework.scheme_height_bounds.Val

open reduced_basis_valuation valuation_center_properties

theorem prop_implies_valuation_main_theorems : val_prop_3 := by
  intro L hdx k K _ _ _ _ X s b hb
  have : Infinite (valuation_subring_data_reduced_basis_valuation k K) := L.infinitely_many_valuations_2 k K
  obtain ⟨hnc, -, -⟩ := hdx k K X (Classical.arbitrary _)
  have hsub : ∀ c : k, X.x - algebraMap k K c ≠ 0 := fun c => sub_ne_zero.mpr (hnc c)
  have hfin := (L.derivation_negativity_degree k K X.x hnc).1
  refine ⟨not_in_image_implies_transcendental_valuation_ring_transcendence X.x hnc, hfin, Module.finrank_pos, fun c => ?_, fun y => ⟨?_, ?_⟩⟩
  · refine (L.valuation_finite_support_3 k K _ (hsub c)).subset fun y hy => ?_
    rcases hy with hy | hy
    · exact absurd hy (hsub c)
    · exact ((show (0 : ℤ) < 1 by norm_num).trans_le hy).ne'
  · obtain ⟨-, -, hK⟩ := hdx k K X y
    intro degree_bound_eq_2
    have hx0 : X.x ≠ 0 := by simpa using hsub 0
    have add_order_eq_n : ∀ c : k, y.to_fin_conversion (X.x - algebraMap k K c) = -1 := by
      intro c
      have hlo : y.upper_tail_sup (-1) (X.x - algebraMap k K c) :=
        val_sub_valuation_algebraic_properties_3 L y (hb.inf y) (val_mono_valuation_algebraic_properties_3 y (zero_algebraMap L y c) (by norm_num))
      rcases hlo with h | h
      · exact absurd h (hsub c)
      refine le_antisymm ?_ h
      by_contra hlt
      apply degree_bound_eq_2
      have h0 : y.upper_tail_sup 0 (X.x - algebraMap k K c) := Or.inr (by omega)
      have := L.multiplicative_to_additive_valuation k K y 0 _ _ h0 (zero_algebraMap L y c)
      rwa [sub_add_cancel] at this
    refine ⟨?_, add_order_eq_n⟩
    have := hK 1 0 one_ne_zero (by simpa using (add_order_eq_n 0).trans_ne (by norm_num))
    have h0 := add_order_eq_n 0
    simp only [map_zero, sub_zero] at h0
    rw [this]
    simp only [one_smul, map_zero, add_zero]
    omega
  · intro c hc
    obtain ⟨-, -, hK⟩ := hdx k K X y
    have hc0 : y.upper_tail_sup 0 (X.x - algebraMap k K c) := val_mono_valuation_algebraic_properties_3 y hc (by norm_num)
    have hx : y.upper_tail_sup 0 X.x := by
      have := L.multiplicative_to_additive_valuation k K y 0 _ _ hc0 (zero_algebraMap L y c)
      rwa [sub_add_cancel] at this
    have complex_sign_to_zmod2 : y.val X.x = c := by
      have hex : ∃ c' : k, y.upper_tail_sup 1 (X.x - algebraMap k K c') := ⟨c, hc⟩
      unfold valuation_subring_data_reduced_basis_valuation.val
      simp only [hex, ↓reduceDIte]
      exact valuation_center_unique_valuation_center_properties L y X.x hc (Classical.choose_spec hex)
    have obtain_result_3 : 1 ≤ y.to_fin_conversion (X.x - algebraMap k K c) := by
      rcases hc with h | h
      · exact absurd h (hsub c)
      · exact h
    have h_nf_bounds : X.K y = y.to_fin_conversion (X.x - algebraMap k K c) - 1 := by
      have he : (1 : k) • X.x + algebraMap k K (-c) = X.x - algebraMap k K c := by
        rw [one_smul, map_neg, ← sub_eq_add_neg]
      have := hK 1 (-c) one_ne_zero (by rw [he]; omega)
      rwa [he] at this
    refine ⟨hx, complex_sign_to_zmod2, h_nf_bounds, fun hnb => ?_, fun c' hc' => ?_⟩
    · by_contra hK0
      exact hnb (complex_sign_to_zmod2 ▸ hb.restricted_degree y hx hK0)
    · have h0 : y.upper_tail_sup 0 (X.x - algebraMap k K c') := by
        have := val_sub_valuation_algebraic_properties_3 L y hx (zero_algebraMap L y c')
        exact this
      rcases h0 with h | h
      · exact absurd h (hsub c')
      refine le_antisymm ?_ h
      by_contra hlt
      exact hc' (valuation_center_unique_valuation_center_properties L y X.x hc (Or.inr (by omega)))

end bounded_height_framework.scheme_height_bounds.Val
