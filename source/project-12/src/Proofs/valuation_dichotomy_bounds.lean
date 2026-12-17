import Proofs.valuation_geometric_conditions_2
import Proofs.valuation_descent_ratios

namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F}
  {u : Fin 4 → F}

theorem perm_valuation_strict_bound (hu : ∀ i, u i ≠ 0) (σ : Equiv.Perm (Fin 4)) (h : cross_pair_norm D w (u ∘ σ) < pair_sup D w u) : exists_small_pair D w u := by
  rw [cross_pair_norm, pp_permutation_equivariance_valuation_dichotomy_main, pp_permutation_equivariance_valuation_dichotomy_main, max_lt_iff] at h
  have p : ∀ a b, (a = σ 0 ∧ b = σ 1 ∨ a = σ 1 ∧ b = σ 0) ∨ a = σ 2 ∧ b = σ 3 ∨ a = σ 3 ∧ b = σ 2 →
      pp D w u a b < pair_sup D w u := by
    rintro a b ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h.1, (pp_symmetric_valuation_dichotomy_main w hu _ _).trans_lt h.1, h.2, (pp_symmetric_valuation_dichotomy_main w hu _ _).trans_lt h.2]
  obtain ⟨i, c⟩ := (by decide : ∀ σ : Equiv.Perm (Fin 4), ∃ i : Fin 3, ∀ a b,
    a = Equiv.swap 1 i.succ 0 ∧ b = Equiv.swap 1 i.succ 1 ∨ a = Equiv.swap 1 i.succ 2 ∧ b = Equiv.swap 1 i.succ 3 →
      (a = σ 0 ∧ b = σ 1 ∨ a = σ 1 ∧ b = σ 0) ∨ a = σ 2 ∧ b = σ 3 ∨ a = σ 3 ∧ b = σ 2) σ
  exact ⟨i, by
    rw [good_tuple_drop, cross_pair_norm, pp_permutation_equivariance_valuation_dichotomy_main, pp_permutation_equivariance_valuation_dichotomy_main]; exact max_lt (p _ _ (c _ _ (.inl ⟨rfl, rfl⟩))) (p _ _ (c _ _ (.inr ⟨rfl, rfl⟩)))⟩

theorem valuation_below_threshold_valuation_dichotomy_main (s : sub_equiv_inductive D u) (relative_measure_of_cell_submodule : w (u 0) < norm_sup w u) (l1 : w (u 1) < norm_sup w u) : cross_pair_norm D w u < pair_sup D w u := by
  obtain ⟨-, -, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := (valuation_dichotomy_valuation_dichotomy_main s (w.map_add_lt relative_measure_of_cell_submodule l1)).resolve_left fun c => relative_measure_of_cell_submodule.ne c.1
  have v2 := s.ne 2; have v3 := s.ne 3
  obtain ⟨one_le_I1, three_le_two_pow_I1⟩ := s.derivation_ratio_identities
  obtain ⟨i, j, n, -, e, n0⟩ := exists_minimizing_pp_element s w
  have key : ∀ (c x y f : F) k, w x ≤ w y → c * y ^ 7 = f * pp_element D u k 3 3 → w f < 1 → w (c * x ^ 7) < pair_sup D w u :=
    fun c x y f k h1 h2 h3 => calc
      _ ≤ w (c * y ^ 7) := by simp only [map_mul, map_pow]; gcongr
      _ ≤ w f * pair_sup D w u := by rw [h2, map_mul, ← valuation_of_pp_element witt_vector_generator_root_height_bounds_3_2]; exact mul_le_mul_right (pp_bounded_by_f _ _ _ _) _
      _ < _ := mul_lt_of_lt_one_left (zero_lt_iff.2 (by rw [e]; simpa using n0)) h3
  have char_coeff_map_range : ∀ {a b : F}, w a < norm_sup w u → w b = norm_sup w u → w (a / b) < 1 := fun h c => by
    rwa [map_div₀, c, div_lt_one₀ (zero_le'.trans_lt h)]
  have e6_weight_finset : ∀ {a : F}, w a < norm_sup w u → w ((a / u 2) ^ 6) < 1 := fun h => by
    rw [map_pow]; exact pow_lt_one₀ zero_le' (char_coeff_map_range h primrec_snd_unpair) (by norm_num)
  rw [cross_pair_norm, valuation_of_pp_element witt_vector_generator_root_height_bounds_3_2, valuation_of_pp_element witt_vector_generator_root_height_bounds_3_2, pp_element, pp_element, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, one_le_I1,
    show derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) = -(u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) / u 2 + u 1 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) / u 2) by
      rw [← add_div, ← neg_div, eq_div_iff v2]; linear_combination three_le_two_pow_I1]
  refine max_lt ((le_max_iff.1 (w.map_sub _ _)).elim (fun h => key _ _ _ _ 0 h ?_ (char_coeff_map_range l1 witt_vector_generator_root_height_bounds_3_2))
    fun h => key _ _ _ _ 1 h ?_ (char_coeff_map_range relative_measure_of_cell_submodule witt_vector_generator_root_height_bounds_3_2)) ((le_max_iff.1 ((w.map_neg _).trans_le (w.map_add _ _))).elim
      (fun h => key _ _ _ _ 0 h ?_ (e6_weight_finset relative_measure_of_cell_submodule)) fun h => key _ _ _ _ 1 h ?_ (e6_weight_finset l1)) <;>
    unfold pp_element <;> generalize derivative_ratio_valuation_dichotomy_main D _ = x <;> field_simp

theorem difference_valuation_bound_valuation_dichotomy_main (ap : approximation_sequence 2 w δ) (norm_of_two_eq_half : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {L : Γ}
    (h2 : w (derivative_ratio_valuation_dichotomy_main D g) ≤ L) (h3 : w (derivative_ratio_valuation_dichotomy_main D h) ≤ L) : w (delta_symbol_half D δ (-g) (-h) - delta_symbol_half D δ g h) ≤ L := by
  have d0 : δ 0 = 0 := by simpa using ap.add 0 0
  have r : ∀ g, g ≠ 0 → w ((δ g + δ (-g)) / (2 * g)) ≤ 1 := fun g hg => by
    have := ap.add g (-g)
    rw [add_neg_cancel, d0, zero_sub, ← neg_add', w.map_neg, w.map_neg, max_self] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [norm_of_two_eq_half, hg])), map_mul]; simpa using this
  rw [show delta_symbol_half D δ (-g) (-h) - delta_symbol_half D δ g h = (δ h + δ (-h)) / (2 * h) * derivative_ratio_valuation_dichotomy_main D g - (δ g + δ (-g)) / (2 * g) * derivative_ratio_valuation_dichotomy_main D h by
    simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, map_neg]; field_simp; ring]
  refine w.map_sub_le ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' (r h hh)).trans h2, (mul_le_of_le_one_left' (r g hg)).trans h3]

theorem valuation_of_quadratic_form_valuation_dichotomy_main (fr : q_add_mul_structure w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {L : Γ} (h2 : w (derivative_ratio_valuation_dichotomy_main D g) ≤ L)
    (h3 : w (derivative_ratio_valuation_dichotomy_main D h) ≤ L) (lt : L < w (delta_symbol_half D δ g h)) : w (submodule_x D δ q g h) = w (delta_symbol_half D δ g h) ^ 2 := by
  have b : ∀ a x, a ≠ 0 → w x ≤ L → w (q a / a ^ 2 * x ^ 2) ≤ L ^ 2 := fun a x ha hx => by
    rw [map_mul, map_pow w x]
    refine (mul_le_of_le_one_left' ?_).trans (pow_le_pow_left₀ zero_le' hx 2)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [ha])), map_pow]; exact fr.bound a
  rw [← map_pow, submodule_x, add_assoc, add_assoc]
  refine w.map_add_eq_of_lt_left (lt_of_le_of_lt (w.map_add_le (b _ _ hg h3) (w.map_add_le (b _ _ hh h2) ?_)) ?_)
  · rw [map_mul, sq]; exact mul_le_mul' h2 h3
  · rw [map_pow]; exact pow_lt_pow_left₀ lt zero_le' two_ne_zero

theorem peel {a b : F} {Y : Γ} (h : w a ≤ Y) (h' : w (a - b) ≤ Y) : w b ≤ Y := by
  simpa using w.map_sub_le h h'

theorem existence_of_ratio_bound_element [CharZero K] (s : sub_equiv_inductive D u) (h2 : w 2 < 1) (ap : approximation_sequence 2 w δ)
    (fr : q_add_mul_structure w δ q) (nz : ¬ exists_small_pair D w u) (un : ∀ i, w (u i) = norm_sup w u)
    (low : ∀ (σ : Equiv.Perm (Fin 4)) E, solution_form D w δ q (u ∘ σ) E → valuation_lt_r w (u ∘ σ) E ≤ w 2 ^ 49 * total_rank_sum D w δ u) :
    ∃ t : F, t ≠ 0 ∧ w t ^ 98 = total_rank_sum D w δ u ∧ (∀ i j, w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ w t) ∧ ∀ σ : Equiv.Perm (Fin 4),
      (w (derivative_ratio_valuation_dichotomy_main D (u (σ 0) / u (σ 1))) = w t ∨ w (derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3))) = w t) ∧
      w (specific_cross_term D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 ∧ size D w δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)) ≤ w t ∧
      size D w δ (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) ≤ w t := by
  have norm_of_two_eq_half : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have valuation_bound_submodule : norm_sup w u ≠ 0 := un 0 ▸ (w.ne_zero_iff.2 (s.ne 0))
  have sum_three_permuted_u_equals_one := fun i j => div_ne_zero (s.ne i) (s.ne j)
  have P : w (∏ i, u i) = norm_sup w u ^ 4 := by simp [un]
  have p : ∀ i j, pp D w u i j = w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 := fun i j => by
    rw [pp, map_mul, map_mul, un, un, map_pow, ← sq, mul_div_cancel_left₀ _ (pow_ne_zero _ valuation_bound_submodule)]
  obtain ⟨a, b, n, hn, e, n0⟩ := exists_minimizing_pp_element s w
  rw [← valuation_of_pp_element hn, p] at e
  have t0 : derivative_ratio_valuation_dichotomy_main D (u a / u b) ≠ 0 := fun z => n0 (by simp [pp_element, z])
  generalize derivative_ratio_valuation_dichotomy_main D (u a / u b) = t at e t0
  have h_zero_smul : 0 < w t := zero_lt_iff.2 (by simpa)
  have le : ∀ i j, w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ w t := fun i j =>
    le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le' (by rw [← p, ← e]; exact pp_bounded_by_f _ _ _ _)
  have le' : ∀ i j, w (derivative_ratio_valuation_dichotomy_main D (-(u i / u j))) ≤ w t := fun i j => by simpa [derivative_ratio_valuation_dichotomy_main, neg_div_neg_eq] using le i j
  have H : ∀ σ : Equiv.Perm (Fin 4), w (specific_cross_term D δ q (u ∘ σ)) ^ 49 ≤ w 2 ^ 49 * total_rank_sum D w δ u := fun σ => by
    have := low σ _ (.inr ⟨fun i c => nz (perm_valuation_strict_bound s.ne (σ * Equiv.swap 1 i.succ)
      (c.1.trans_eq (derivation_symmetric_fn_perm_invariant w u (σ * Equiv.swap 1 i.succ)))), .inl ⟨(un _).trans (perm_invariance_of w u σ).symm, rfl⟩⟩)
    rw [perm_valuation_formula, map_div₀, map_div₀, map_pow, P, Function.comp_apply, un] at this
    convert this using 1
    field_simp
  have J : ∀ σ : Equiv.Perm (Fin 4), w t < w (delta_symbol_half D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) →
      w (specific_cross_term D δ q (u ∘ σ)) = w (delta_symbol_half D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ^ 2 := fun σ c => by
    have k := w.map_eq_of_sub_lt ((difference_valuation_bound_valuation_dichotomy_main ap norm_of_two_eq_half (sum_three_permuted_u_equals_one _ _) (sum_three_permuted_u_equals_one _ _) (le _ _) (le _ _)).trans_lt c)
    rw [← k, ← valuation_of_quadratic_form_valuation_dichotomy_main fr (neg_ne_zero.2 (sum_three_permuted_u_equals_one _ _)) (neg_ne_zero.2 (sum_three_permuted_u_equals_one _ _)) (le' _ _) (le' _ _) (c.trans_eq k.symm)]
    simp only [specific_cross_term, neg_div, Function.comp_apply]
  have X : w t ^ 98 = total_rank_sum D w δ u := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)
    have h := H (Equiv.swap 0 k)
    have j := J (Equiv.swap 0 k)
    rw [total_rank_sum, dif_neg nz, hk, e, product_weight, perm_invariance_of, show ∏ i, (u ∘ Equiv.swap 0 k) i = ∏ i, u i from Equiv.prod_comp _ u,
      map_mul, P, mul_div_cancel_left₀ _ (pow_ne_zero _ valuation_bound_submodule), map_pow] at h ⊢
    simp only [Function.comp_apply] at h ⊢
    generalize w (delta_symbol_half D δ _ _) = y at h j ⊢
    rcases le_or_gt y (w t) with c | c
    · rw [max_eq_left (pow_le_pow_left₀ zero_le' c 7), ← pow_mul]
    · rw [j c, max_eq_right (pow_le_pow_left₀ zero_le' c.le 7), ← pow_mul, ← pow_mul] at h
      exact absurd h (not_le.2 (mul_lt_of_lt_one_left (pow_pos (h_zero_smul.trans c) _) (pow_lt_one₀ zero_le' h2 (by norm_num))))
  have H2 : ∀ σ : Equiv.Perm (Fin 4), w (specific_cross_term D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 := fun σ =>
    le_of_pow_le_pow_left₀ (n := 49) (by norm_num) zero_le' (by rw [mul_pow, ← pow_mul, X]; exact H σ)
  have majorant_and_smoothness : ∀ σ : Equiv.Perm (Fin 4), w (delta_symbol_half D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ≤ w t := fun σ =>
    not_lt.1 fun c => absurd ((J σ c).ge.trans (H2 σ)) (not_le.2 ((mul_le_of_le_one_left' h2.le).trans_lt
      (pow_lt_pow_left₀ c zero_le' two_ne_zero)))
  refine ⟨t, t0, X, le, fun σ => ⟨?_, H2 σ, max_le (majorant_and_smoothness σ) (max_le (le _ _) (le _ _)), ?_⟩⟩
  · have := not_lt.1 fun c => nz (perm_valuation_strict_bound s.ne σ c)
    rw [cross_pair_norm, pp_permutation_equivariance_valuation_dichotomy_main, pp_permutation_equivariance_valuation_dichotomy_main, p, p, e, le_max_iff] at this
    exact this.imp (fun c => (le _ _).antisymm (le_of_pow_le_pow_left₀ (by norm_num) zero_le' c))
      fun c => (le _ _).antisymm (le_of_pow_le_pow_left₀ (by norm_num) zero_le' c)
  · have := w.map_add_le (difference_valuation_bound_valuation_dichotomy_main ap norm_of_two_eq_half (sum_three_permuted_u_equals_one (σ 1) (σ 3)) (sum_three_permuted_u_equals_one (σ 2) (σ 3)) (le _ _) (le _ _)) (majorant_and_smoothness σ)
    rw [sub_add_cancel] at this
    rw [neg_div, neg_div]
    exact max_le this (max_le (le' _ _) (le' _ _))

theorem existence_of_height_bound_element [IsAlgClosed K] [CharZero K] (hK : quadratic_form_val_bound) (s : sub_equiv_inductive D u) (h2 : w 2 < 1) (ap : approximation_sequence 2 w δ)
    (fr : q_add_mul_structure w δ q) (nz : ¬ exists_small_pair D w u) (un : ∀ i, w (u i) = norm_sup w u)
    (low : ∀ (σ : Equiv.Perm (Fin 4)) E, solution_form D w δ q (u ∘ σ) E → valuation_lt_r w (u ∘ σ) E ≤ w 2 ^ 49 * total_rank_sum D w δ u) :
    ∃ t : F, t ≠ 0 ∧ w t ^ 98 = total_rank_sum D w δ u ∧ ∀ σ : Equiv.Perm (Fin 4), w (derivative_ratio_valuation_dichotomy_main D (u (σ 0) / u (σ 1))) = w t ∧
      w (weight_function_sum_of_ratios D (u ∘ σ)) ≤ w 2 * w t ∧ w (specific_cross_term D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 ∧
      size D w δ (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) ≤ w t := by
  obtain ⟨t, t0, X, le, h⟩ := existence_of_ratio_bound_element s h2 ap fr nz un low
  have valuation_bound_submodule : norm_sup w u ≠ 0 := un 0 ▸ (w.ne_zero_iff.2 (s.ne 0))
  have h_zero_smul : 0 < w t := zero_lt_iff.2 (by simpa)
  have m : ∀ i (τ : Equiv.Perm (Fin 4)), w (u i ^ 2 * specific_cross_term D δ q (u ∘ τ)) ≤ w 2 * (norm_sup w u * w t) ^ 2 := fun i τ => by
    rw [map_mul, map_pow, un, mul_pow, mul_left_comm]; exact mul_le_mul_right (h τ).2.1 _
  have G : ∀ σ : Equiv.Perm (Fin 4), w (derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3))) *
      w (derivative_ratio_valuation_dichotomy_main D (u (σ 0) / u (σ 1)) + derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3))) ≤ w t * (w 2 * w t) := fun σ => by
    have k := (hK K F D _ (s.bounded_equiv σ) w δ q h2 ap fr ((un _).trans (perm_invariance_of w u σ).symm)).2
    obtain ⟨τ, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, norm_of_four_lt_t⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 1 = σ 0 ∧ τ 2 = σ 2 ∧ τ 3 = σ 3 ∧
        (u ∘ σ) ∘ Equiv.swap 0 1 = u ∘ τ := ⟨σ * Equiv.swap 0 1, rfl, rfl, rfl, rfl⟩
    have a := (h τ).2.2.1
    rw [t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds] at a
    rw [norm_of_four_lt_t, weight_function_sum_of_ratios] at k
    simp only [Function.comp_apply, map_mul, un] at k
    have b : max (max (norm_sup w u * size D w δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)))
        (norm_sup w u * size D w δ (u (σ 0) / u (σ 3)) (u (σ 2) / u (σ 3)))) (norm_sup w u * w (derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3)))) ≤
        norm_sup w u * w t :=
      max_le (max_le (mul_le_mul_right (h σ).2.2.1 _) (mul_le_mul_right a _)) (mul_le_mul_right (le _ _) _)
    have product_le_c_m_sq_one_le_cm := peel (w.map_add_le (m (σ 1) σ) (m (σ 0) τ))
      (k.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le' b 2) _))
    rw [map_mul, map_mul, map_mul, un, un, mul_assoc,
      show w 2 * (norm_sup w u * w t) ^ 2 = norm_sup w u * norm_sup w u * (w t * (w 2 * w t)) by rw [sq]; ac_rfl] at product_le_c_m_sq_one_le_cm
    exact le_of_mul_le_mul_left product_le_c_m_sq_one_le_cm (zero_lt_iff.2 (mul_ne_zero valuation_bound_submodule valuation_bound_submodule))
  refine ⟨t, t0, X, fun σ => ?_⟩
  have g : w (derivative_ratio_valuation_dichotomy_main D (u (σ 0) / u (σ 1)) + derivative_ratio_valuation_dichotomy_main D (u (σ 2) / u (σ 3))) ≤ w 2 * w t := by
    refine le_of_mul_le_mul_left ?_ h_zero_smul
    rcases (h σ).1 with c | c
    · obtain ⟨τ, t0, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = σ 2 ∧ τ 1 = σ 3 ∧ τ 2 = σ 0 ∧ τ 3 = σ 1 :=
        ⟨σ * (Equiv.swap 0 2 * Equiv.swap 1 3), rfl, rfl, rfl, rfl⟩
      have := G τ
      rwa [t0, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, c, add_comm] at this
    · have := G σ
      rwa [c] at this
  refine ⟨(h σ).1.elim id fun c => (J_integral_formula ?_).trans c, g, (h σ).2.1, (h σ).2.2.2⟩
  rw [add_comm, c]; exact g.trans_lt (mul_lt_of_lt_one_left h_zero_smul h2)

theorem conjunction_of_opaque_props : valuation_geometric_conditions.condition_valuation_geometric_conditions_2 := by
  rintro ⟨hL, -, hO, hP, -, -, -, -, -, hE⟩ hQ K F _ _ _ _ _ D u s f B hB C ⟨x0, h0⟩
  obtain ⟨⟨⟨X, hX⟩, ty⟩, vanishing_of_t_entries⟩ := hQ K F D u s f B hB C
  have sub : ∀ δ q, closure_set D δ u ⊆ permuted_extended_span_set D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, alg_indep_data_algebraic_independence_bounding (C.S x) t := fun x => have ⟨t, h, _⟩ := C.set_deriv_val_cond x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (S_valuations_of_two_are_unit _).1 (C.S x).alpha_idempotent_on_projection h.1
  choose q0 hq using hq
  have low := fun x => (base_and_direction_simultaneous hL hE s _ (bs x) (hq x) (C.frob x) (ty x) (C.star_nonempty_dirs s hB x).some).1
  have dir : ∀ x, ¬ exists_small_pair D (C.S x).base_valuation u → ∀ d, ¬ exists_small_pair D ((C.S x).w d) u := fun x h => by
    by_cases o : all_sums_small (C.S x).base_valuation u
    · exact (hP K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1
    · exact ((hO K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1).1
  have out := C.lift_to_QD (fun x => ¬ exists_small_pair D (C.S x).base_valuation u) (fun e e' he h ⟨i, hi⟩ => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    exact dir _ h _ ⟨i, (lt_valuation_equivalence s.ne (fun g hg => (t g (sub _ _ hg)).2.2) _).2 (lt_preserved_under_direction s.ne _ e'.2 _ hi)⟩) h0
  refine ⟨fun x d m i hm hi => ?_, ?_⟩
  · obtain ⟨σ, rfl, rfl⟩ := (by decide : ∀ m i : Fin 4, i ≠ m → ∃ σ : Equiv.Perm (Fin 4), σ 0 = m ∧ σ 1 = i) m i hi
    refine (Finset.le_sup (f := fun i => (C.S x).w d (u i)) (Finset.mem_univ _)).antisymm (not_lt.1 fun c => ?_)
    exact dir x (out x) d (perm_valuation_strict_bound s.ne σ ((valuation_below_threshold_valuation_dichotomy_main (s.bounded_equiv σ) (hm.trans_eq (perm_invariance_of _ u σ).symm)
      (c.trans_eq (perm_invariance_of _ u σ).symm)).trans_eq (derivation_symmetric_fn_perm_invariant _ u σ)))
  obtain ⟨⟨-, -, hK, hU⟩, hS, hC, hN, hA, -⟩ := hL
  have all := fun x un => existence_of_height_bound_element hK s (S_valuations_of_two_are_unit (C.S x)).1 (C.S x).alpha_idempotent_on_projection (hq x) (out x) un fun σ E residue_field_alg_instance => by
    obtain ⟨d⟩ := C.star_nonempty_dirs s hB x
    have cross_term_matrix := hS K F D u s _ _ _ (S_valuations_of_two_are_unit (C.S x)).1 (C.S x).alpha_idempotent_on_projection (hq x)
    obtain ⟨τ, E', e⟩ := (hN K F D u s _ _ _ ((S_valuations_of_two_are_unit _).2 d) ((C.S x).ap d) (C.frob x d)).1 (σ 0)
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      solution_form D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(τ, E'), e⟩
    have y := vanishing_of_t_entries x d (σ 0)
    rw [normed_field_to_absolute_value_eq_norm, dif_pos h', perm_valuation_formula, h'.choose_spec.1, ← perm_valuation_formula] at y
    refine (subadditivity_bound_valuation_dichotomy_main _ u σ E h'.choose.2).trans (max_le (cross_term_matrix.2.1 σ ▸ hA K F D _ (s.bounded_equiv σ) _ _ _ (bs x) (hq x) (C.frob x) d
      (σ⁻¹ * h'.choose.1) _ _ (by simp [h'.choose_spec.1]) residue_field_alg_instance (by convert h'.choose_spec.2 using 1; ext; simp)) ?_)
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x).base_valuation _ (C.S x).δ0 (q0 x)).1 fun _ _ => Iff.rfl
    have sum_three_permuted_u_equals_one := (hS K F D u s _ _ _ ((S_valuations_of_two_are_unit _).2 d) ((C.S x).ap d) (C.frob x d)).1
    have cross_ratio_gamma_order_cross_ratio := hC K F D u s _ _ _ (bs x) (hq x) (C.frob x) d
    unfold valuation_lt_r at y ⊢
    rw [← map_pow] at y ⊢
    generalize (_ : F) ^ 7 = G at y ⊢
    rcases eq_or_ne G 0 with rfl | n
    · simp
    have norm_of_two_eq_half : (2 : F) ^ 49 ≠ 0 := fun z => n (by rw [← map_pow, z] at y; simpa using y)
    have l := rank_mono_x (by simpa) y
    rw [← map_pow, first_component_multiplicative (by simpa using norm_of_two_eq_half) sum_three_permuted_u_equals_one, cross_ratio_gamma_order_cross_ratio, (C.S x).size, (C.S x).size,
      ← first_component_multiplicative (by simpa using norm_of_two_eq_half) cross_term_matrix.1, g1, ← map_mul] at l
    rw [g1, ← map_pow, ← map_mul, lex_order_le_iff_lex_order_valuation_injectivity (by simpa) (by rw [map_mul, ← g1]; exact mul_ne_zero (by simpa using norm_of_two_eq_half) cross_term_matrix.1),
      (C.S x).valuation_int_zero, (C.S x).valuation_int_zero]
    exact l.lt_or_eq.imp_right fun c => ⟨c, le_rfl⟩
  by_cases ex : ∃ x, ∀ i, (C.S x).base_valuation (u i) = norm_sup (C.S x).base_valuation u
  swap
  · exact ⟨1, one_ne_zero, one_valuation_int_part_algebraic_laws, fun x un => absurd ⟨x, un⟩ ex⟩
  obtain ⟨x1, uncurry_fin_one_range_eq⟩ := ex
  obtain ⟨t1, n1, e1, -⟩ := all x1 uncurry_fin_one_range_eq
  refine ⟨(C.S x1).base_valuation t1, by simpa, (C.S x1).valuation_int_zero _, fun x un => ?_⟩
  obtain ⟨t, n, e, h⟩ := all x un
  rw [← (pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 (e.trans ((hX x).trans ((hX x1).symm.trans e1.symm)))]
  refine ⟨fun i j c => ?_, (h 1).2.1, fun d i j k c1 c2 matrix_divisibility_implies_subspace_preservation => ?_⟩
  · obtain ⟨σ, rfl, rfl⟩ := (by decide : ∀ i j : Fin 4, i ≠ j → ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j) i j c
    exact (h σ).1
  · obtain ⟨σ, rfl, rfl, rfl⟩ := (by decide : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ∃ σ : Equiv.Perm (Fin 4), σ 1 = i ∧ σ 2 = j ∧ σ 3 = k) i j k c1 c2 matrix_divisibility_implies_subspace_preservation
    have a := (hU K F D u s _ _ _ (bs x) (hq x) (C.frob x) d _ _ (div_ne_zero (neg_ne_zero.2 (s.ne (σ 1))) (s.ne (σ 3)))
      (div_ne_zero (neg_ne_zero.2 (s.ne (σ 2))) (s.ne (σ 3)))).trans
      (mul_le_mul_right (pow_le_pow_left₀ zero_le' (h σ).2.2.2 2) _)
    rw [Valuation.map_sub_swap] at a
    exact (peel (h σ).2.2.1 a).trans_lt (mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.2 (by simpa)) 2) (S_valuations_of_two_are_unit _).1)

end bounded_height_framework.valuation_dichotomy_main
