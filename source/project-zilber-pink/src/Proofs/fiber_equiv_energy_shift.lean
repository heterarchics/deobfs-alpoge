module

public import Proofs.sorted_enumeration_telescoping

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
variable {ρ κ Ω : Type} {E : Finset ℝ} {I : Finset Nat_index_type} {j : ℕ} {L : ℝ}

def fiber_equiv_of_constant_function (x : κ → path_x Nat_index_type) (I : Finset Nat_index_type) (E : Finset ℝ) (j : ℕ) : setoid_family_abbrev κ E (evaluation_continuity_factorization I j)
  | none => ⊥
  | some q => Setoid.ker (evaluation_continuity_factorization.scaled_ker_projection (x q.1 q.2))

def lift_map_to_product_space (R : setoid_family_abbrev κ E Ω) (x' : path_x Nat_index_type) (I : Finset Nat_index_type) (j : ℕ) :
    setoid_family_abbrev κ E (Ω × evaluation_continuity_factorization I j) := fun q =>
  (R q).prod (fiber_equiv_of_constant_function (fun _ => x') I E j q)

theorem cardinality_log_upper_bound_2 (hj : #I ≤ j) :
    transfer_structure_linear_algebra_transfer I j * log_ratio_expr j ^ 2 ≤ 2 * Real.log (Fintype.card (indexed_fin_tuple I)) := by
  have := evaluation_continuity_factorization.omega_S_nonempty hj
  have hc : Fintype.card (evaluation_continuity_factorization I j) ≤ Fintype.card (indexed_fin_tuple I) ^ 2 ^ j :=
    (Fintype.card_le_of_injective (fun ω : evaluation_continuity_factorization I j => ω.1) fun _ _ h => Subtype.ext h).trans_eq
      (by simp)
  have hL : transfer_structure_linear_algebra_transfer I j ≤ ((2 ^ j : ℕ) : ℝ) * Real.log (Fintype.card (indexed_fin_tuple I)) := by
    rw [transfer_structure_linear_algebra_transfer, ← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hc)
  rw [log_ratio_expr, Real.sq_sqrt (by positivity)]
  push_cast at hL
  calc transfer_structure_linear_algebra_transfer I j * (2 / 2 ^ j) ≤ 2 ^ j * Real.log (Fintype.card (indexed_fin_tuple I)) * (2 / 2 ^ j) := by gcongr
    _ = _ := by field_simp

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : path_x Nat_index_type}

theorem existence_naturals_with_log_growth (he : iterative_sequence_structure E n e) (hx : x'.chain_of_boxes) (hE : eventually_constant_on_set x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : evaluation_continuity_factorization I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', fiber_equiv_of_constant_function (fun _ => x') I E j q ω ω' ↔
        ∀ k, extract_energy_or_flag q ∈ leq_subset_of_sum_type E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * log_ratio_expr j / 2 * Real.log (N k) = weighted_integral x' I j := by
  obtain ⟨⟨I', hI⟩, h0⟩ := hx
  set Y : Fin (n + 2) → tree_node_tree_pullback_submodule Nat_index_type := Fin.snoc (fun k => x' (e k)) ⊤
  have eval_option_bound : Monotone Y := by
    intro a b hab
    induction b using Fin.lastCases with
    | last => simp [Y]
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
      | cast a =>
        simpa [Y] using hI.mono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, fr, hN, hfr⟩ := exists_extension_mod_p_pow hj Y eval_option_bound
    (by rw [show (0 : Fin (n + 2)) = Fin.castSucc 0 from rfl]; simp [Y, he.zero, h0 0 le_rfl])
    (by simp [Y])
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a⟩) ω ω'
    · change (⊥ : Setoid (evaluation_continuity_factorization I j)) ω ω' ↔ _
      simp only [Setoid.bot_def]
      rw [← fr.injective.eq_iff, funext_iff]
      simp [extract_energy_or_flag, inl_mem_leq_subset]
    · obtain ⟨α, -, hα⟩ := mem_image.1 (show (a : ℝ) ∈ univ.image fun α : Fin n => e α.succ by
        rw [he.image]; exact a.2)
      have h := hfr α.succ.castSucc ω ω'
      simp only [Y, Fin.snoc_castSucc] at h
      change evaluation_continuity_factorization.scaled_ker_projection (x' a) ω = evaluation_continuity_factorization.scaled_ker_projection (x' a) ω' ↔ _
      rw [← hα, h]
      simp only [extract_energy_or_flag, inr_mem_leq_subset_iff, ← hα, Fin.castSucc_le_castSucc_iff, he.mono.le_iff_le]
  · have h := he.abel (fun m => entropy_of_partition (Y m) I j) (by simp [Y, top_element_measure_zero])
    rw [partition_sum_formula ⟨I', hI⟩ e he.mono he.zero (by rw [he.image]; exact hE)]
    simp only [hN, Y, Fin.snoc_castSucc] at h ⊢
    rw [← h, mul_sum]; exact sum_congr rfl fun k _ => by ring

theorem growth_data_sorting_network_permutation_bounds.shift_invariance_of_energy_functional (C : growth_data_sorting_network_permutation_bounds ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω]
    (R : setoid_family_abbrev κ E Ω) (hC : g_function_property C.φ j L) (he : iterative_sequence_structure E n e) (hL : 0 < L) (hx : x'.chain_of_boxes)
    (hE : eventually_constant_on_set x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.evaluated_function (lift_map_to_product_space R x' I j) β = C.evaluated_function R fun i => β i + γ) ∧
      L * transfer_structure_linear_algebra_transfer I j + weighted_integral x' I j ≤ γ ∧
      γ ≤ L * transfer_structure_linear_algebra_transfer I j + weighted_integral x' I j +
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (indexed_fin_tuple I)) / L := by
  obtain ⟨N, fr, hfr, hsum⟩ := existence_naturals_with_log_growth (κ := κ) he hx hE hj
  have := evaluation_continuity_factorization.omega_S_nonempty hj
  have : Nonempty (∀ k, Fin (N k)) := ⟨fr (Classical.arbitrary _)⟩
  have hN (k) : 0 < N k := Fin.pos_iff_nonempty.2 ⟨fr (Classical.arbitrary _) k⟩
  have nonvanishing_log_representation (k) : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have transfer_eq : transfer_structure_linear_algebra_transfer I j = ∑ k, Real.log (N k) := by
    rw [transfer_structure_linear_algebra_transfer, Fintype.card_congr fr, Fintype.card_pi]
    push_cast [Fintype.card_fin]
    exact Real.log_prod fun k _ => Nat.cast_ne_zero.2 (hN k).ne'
  have hL' := hL.le
  refine ⟨∑ k, C.φ.g (leq_subset_of_sum_type E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · rw [← C.potential_invariant_under_equiv ((Equiv.refl Ω).prodCongr fr.symm)
      (R' := fun q => (lift_map_to_product_space R x' I j q).comap ((Equiv.refl Ω).prodCongr fr.symm))
      (fun _ _ _ => Iff.rfl)]
    refine C.potential_multi_product_formula R N hN _ (fun _ => inl_mem_leq_subset _) (fun p ⟨ω, u⟩ ⟨ω', u'⟩ => ?_) β
    change R p ω ω' ∧ fiber_equiv_of_constant_function (fun _ => x') I E j p (fr.symm u) (fr.symm u') ↔ _
    simp [hfr]
  · rw [transfer_eq, ← hsum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      have := mul_le_mul_of_nonneg_right (hC.g_bounded_subset_two_sided_bound he hL k).1 (nonvanishing_log_representation k); linarith
  · have h1 : ∑ k, C.φ.g (leq_subset_of_sum_type E (e k)) * Real.log (N k) ≤
        L * transfer_structure_linear_algebra_transfer I j + weighted_integral x' I j + (e (Fin.last n) * log_ratio_expr j) ^ 2 / (4 * L) * transfer_structure_linear_algebra_transfer I j := by
      rw [transfer_eq, ← hsum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        have := mul_le_mul_of_nonneg_right (hC.g_bounded_subset_two_sided_bound he hL k).2 (nonvanishing_log_representation k); linarith
    refine h1.trans ?_
    gcongr _ + ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hL]
    nlinarith [mul_le_mul_of_nonneg_left (cardinality_log_upper_bound_2 hj)
        (mul_nonneg (sq_nonneg (e (Fin.last n))) hL'),
      mul_nonneg (mul_nonneg (sq_nonneg (e (Fin.last n))) hL')
        (Real.log_natCast_nonneg (Fintype.card (indexed_fin_tuple I)))]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.embedding_scheme_construction
