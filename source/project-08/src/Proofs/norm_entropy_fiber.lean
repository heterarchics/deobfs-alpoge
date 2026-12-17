module

public import Proofs.coefficient_beta_corrections
public import Proofs.prime_log_sum_bound
import Proofs.entropy_kernel_transform_bound
import Proofs.coefficient_sum_exponential_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open entropy_determinant_bounds
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset Nat_index_type} {E : Finset ℝ}

set_option linter.unusedSectionVars false

omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem unfold_indexed_norm_entropy_fiber (s : zeta_function_structure Nat_index_type ρ κ) (j : ℕ) : beta_minus_scaled_x_function s I E j = fun v a => beta_correction_function s I E j v a.1 := by
  funext v ⟨a, _⟩
  rcases v with (_ | _) | _ <;> rcases a with _ | _ <;> rfl

theorem nonzero_indexed_norm_entropy_fiber [Nonempty ρ] {s : zeta_function_structure Nat_index_type ρ κ} {Q : path_x Nat_index_type → Prop} (hs : s.valid_basis_conditions Q) {j : ℕ} (hj : #I ≤ j) :
    pairing_map s I E j ≠ 0 := by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := evaluation_continuity_factorization.nonempty_when_card_le_j hj
  refine Function.ne_iff.2 ⟨encode_triple s I E j r i ω, ?_⟩
  simp [single_term_evaluation, hi]

theorem integral_indexed_norm_entropy_fiber (s : zeta_function_structure Nat_index_type ρ κ) (j : ℕ) : Integral (pairing_map s I E j) := single_term_is_integral

theorem nonzero_index_sums {s : zeta_function_structure Nat_index_type ρ κ} {j n : ℕ} {τ} (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    ∑ i, tau_at_kappa τ i = n ∧ ∑ r, tau_at_rho τ r = n := by
  obtain ⟨r, i, -, ho⟩ := nonzero_determinant_exists_decomposition h
  exact ⟨ho.Sub_scaled ▸ multiset_card_eq_n i, ho.row ▸ multiset_card_eq_n r⟩

private def sum_abs_finset (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem sum_abs_nonneg_indexed_norm_entropy_fiber (E : Finset ℝ) : 0 ≤ sum_abs_finset E := sum_nonneg fun _ _ => abs_nonneg _

private theorem element_le_sum_abs {e : ℝ} (he : e ∈ E) : e ≤ sum_abs_finset E :=
  (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)

theorem flat_approx_bound (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), 0 ≤ L →
    L ≤ Flat.eval_subst_valuation (test_vector E j L) ∧ Flat.eval_subst_valuation (test_vector E j L) ≤ L + K * eval_option_pl_u j := by
  refine ⟨Real.pi * sum_abs_finset E, fun j L hL => ?_⟩
  have hd : dist (0 : euclidean_plane) !₂[0, L] = L := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hL]
  have hb := (Set.finite_range (test_vector E j L)).isBounded
  have hδ : 0 ≤ sum_abs_finset E * eval_option_pl_u j := mul_nonneg (sum_abs_nonneg_indexed_norm_entropy_fiber E) (positivity_entropy_determinant_bounds j).le
  rw [schmidt_bound_equals_mean_width_of_range]
  refine ⟨hd.ge.trans (dist_le_diameter_indexed_norm_entropy_fiber_2 hb ⟨.inl false, rfl⟩ ⟨.inl true, rfl⟩), ?_⟩
  have h := diameter_approx_bound_indexed_norm_entropy_fiber_2 (K := Set.range (test_vector E j L)) (Set.finite_range ![(0 : euclidean_plane), !₂[0, L]]).isBounded hδ ?_
  · rwa [← schmidt_bound_equals_mean_width_of_range ![(0 : euclidean_plane), !₂[0, L]], length_two_points, hd, ← mul_assoc] at h
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨0, ⟨0, rfl⟩, by simpa [test_vector] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [test_vector] using hδ⟩
  · have he : 0 ≤ e * eval_option_pl_u j := mul_nonneg (hE e e.2).le (positivity_entropy_determinant_bounds j).le
    refine ⟨0, ⟨0, rfl⟩, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (element_le_sum_abs e.2) (positivity_entropy_determinant_bounds j).le)⟩
    simp [test_vector, EuclideanSpace.norm_eq, Real.sqrt_sq he]

section lift_growth_bounds_height_bound_implication_chain
variable {s : zeta_function_structure Nat_index_type ρ κ} {j n : ℕ} {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ}

private theorem bound_holds_indexed_norm_entropy_fiber (hs : s.valid_basis_conditions (modular_action_structure I E)) (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    symmetric_function_structure (coeff_sum_abbreviation s I E j n τ) (fun e : E => e * eval_option_pl_u j) (sum_abs_finset E * eval_option_pl_u j)
      (stabilizer_subgroup_entropy_determinant_bounds_2 (coeff_sum_abbreviation s I E j n τ)) (stabilizer_eval_hom_entropy_determinant_bounds_2 _) := by
  obtain ⟨-, ⟨i⟩, -⟩ := nonempty_types_from_nonzero_coefficient hn h
  exact main_bound_with_monotonicity (fun c => (hs.1 c).2.1.mono) (sum_abs_nonneg_indexed_norm_entropy_fiber E)
    (fun e he => ⟨((hs.1 i).2.2.1 e he).le, element_le_sum_abs he⟩) h

private theorem log_bound_indexed_norm_entropy_fiber (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) : log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl false) ≤
    log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl true) + n * Real.log (Fintype.card κ) :=
  (entropy_false_case_upper_bound hn h).trans (add_le_add_left (entropy_true_case_lower_bound h) _)

private def constant_K (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset Nat_index_type) (E : Finset ℝ) : ℝ :=
  sum_abs_finset E ^ 2 * (2 * (Real.log (Fintype.card (indexed_fin_tuple I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)))

private theorem constant_K_nonneg : 0 ≤ constant_K ρ κ I E := by
  unfold constant_K
  positivity

private theorem scaled_bound_indexed_norm_entropy_fiber (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) (b : Bool) :
    log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl b) * (sum_abs_finset E * eval_option_pl_u j) ^ 2 ≤ constant_K ρ κ I E * n := by
  have hρ : 0 ≤ Real.log (Fintype.card ρ) := Real.log_natCast_nonneg _
  have hκ : 0 ≤ Real.log (Fintype.card κ) := Real.log_natCast_nonneg _
  have h1 : log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl b) ≤
      n * (fiber_weighted_sum I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) := by
    rcases b with _ | _
    · linarith [entropy_false_case_upper_bound hn h, mul_nonneg n.cast_nonneg hρ]
    · linarith [entropy_true_case_log_card_bound hn h, mul_nonneg n.cast_nonneg hκ]
  have h2 : (fiber_weighted_sum I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) * eval_option_pl_u j ^ 2 ≤
      2 * (Real.log (Fintype.card (indexed_fin_tuple I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)) := by
    linarith [weighted_sq_le_log_card I j, mul_le_mul_of_nonneg_left (sq_le_two_entropy_determinant_bounds_2 j) (add_nonneg hρ hκ)]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg n.cast_nonneg (sq_nonneg (sum_abs_finset E)))
  rw [constant_K]
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (sum_abs_finset E * eval_option_pl_u j))]

private theorem entropy_bound_with_log_card_indexed_norm_entropy_fiber (hs : s.valid_basis_conditions (modular_action_structure I E)) (hn : 0 < n) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    integrated_entropy_bound (coeff_sum_abbreviation s I E j n τ) (fun e : E => e * eval_option_pl_u j) ≤
      ∑ c, tau_at_kappa τ c * scaled_entropy_integral (s.x c) I j + sum_abs_finset E * Real.log (Fintype.card κ) * n :=
  transform_bound_with_log_card (fun c => (hs.1 c).2.1) (sum_abs_nonneg_indexed_norm_entropy_fiber E) (fun _ => element_le_sum_abs) hn h

private theorem existence_of_constant_K (hs : s.valid_basis_conditions (modular_action_structure I E)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → coeff_sum_abbreviation s I E j n τ ≠ 0 →
    n * L * (fiber_weighted_sum I j + Real.log (Fintype.card ρ)) + ∑ i, tau_at_kappa τ i * scaled_entropy_integral (s.x i) I j - D ≤ f →
    section_data (coeff_sum_abbreviation s I E j n τ) (test_vector E j L) (f - 1)
      (log_fiber_cardinality (coeff_sum_abbreviation s I E j n τ) (.inl true) - K * (D + n) / L) := by
  set c := Real.log (Fintype.card κ)
  have hc : 0 ≤ c := Real.log_natCast_nonneg _
  have combined_geometry_hyp : 0 ≤ sum_abs_finset E * c := mul_nonneg (sum_abs_nonneg_indexed_norm_entropy_fiber E) hc
  have hq := constant_K_nonneg (ρ := ρ) (κ := κ) (I := I) (E := E)
  refine ⟨4 * (1 + (sum_abs_finset E * c + c + constant_K ρ κ I E)), by positivity, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have h_log_height_bound_2 := (bound_holds_indexed_norm_entropy_fiber hs hn h).perturbed_point (D := D + sum_abs_finset E * c * n + 1) hL (by positivity) (by positivity)
    (log_bound_indexed_norm_entropy_fiber hn h) (scaled_bound_indexed_norm_entropy_fiber hn h)
  rw [← as_scaled_product] at h_log_height_bound_2
  intro G hG A _ _ _ k
  have hout := mul_le_mul_of_nonneg_left (entropy_true_case_log_card_bound hn h) (by linarith : 0 ≤ L)
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (nonneg_indexed_norm_entropy_fiber_2 k)) _)
    (h_log_height_bound_2 G (by linarith [entropy_bound_with_log_card_indexed_norm_entropy_fiber hs hn h]) A k)
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  linarith [mul_nonneg hD (add_nonneg (add_nonneg combined_geometry_hyp hc) hq)]

end lift_growth_bounds_height_bound_implication_chain

theorem flat_val_bound_by_entropy {s : zeta_function_structure Nat_index_type ρ κ} (hs : s.valid_basis_conditions (modular_action_structure I E)) : ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → coeff_sum_abbreviation s I E j n τ ≠ 0 →
    G.val (mk_valuation_data_entropy_decomposition_determinant (coeff_sum_abbreviation s I E j n τ) (test_vector E j L)) ≤
      n * L * (fiber_weighted_sum I j + ∑ r, Real.negMulLog (tau_at_rho τ r / n)) +
        ∑ i, tau_at_kappa τ i * scaled_entropy_integral (s.x i) I j + K * n := by
  refine ⟨Real.log (Fintype.card κ) + sum_abs_finset E * Real.log (Fintype.card κ) + constant_K ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  rw [as_scaled_product]
  linarith [(bound_holds_indexed_norm_entropy_fiber hs hn h).flat_val_upper_bound_indexed_norm_entropy_fiber G hL, log_bound_indexed_norm_entropy_fiber hn h, entropy_bound_with_log_card_indexed_norm_entropy_fiber hs hn h,
    scaled_bound_indexed_norm_entropy_fiber hn h false, mul_le_mul_of_nonneg_left (entropy_true_case_neg_mul_log_bound hn h) (zero_le_one.trans hL)]

open Classical in
private theorem prime_sum_log_bound_indexed_norm_entropy_fiber_2 (C : minimal_flat_with_liouville_property) {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type}
    [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) {y : Bool ⊕ E → euclidean_plane} {j h : ℝ}
    (hj : 0 ≤ j) (hy : 0 < Flat.eval_subst_valuation y) (h_log_height_bound_2 : section_data T y (C.F.val (mk_valuation_data_entropy_decomposition_determinant T y) - 1) (log_fiber_cardinality T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) → ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (mk_valuation_data_entropy_decomposition_determinant T y) - cover_adjusted_inf_cost C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ (Flat.eval_subst_valuation y) T y) ≤ h + j :=
  prime_log_sum_inequality_variant C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a} (fun x hx => by simpa using ⟨x, hx, rfl⟩)
    one_pos hj le_rfl hy h_log_height_bound_2 (fun a => hh a _ (by simp)) S hS

theorem existence_of_transport_plan (C : minimal_flat_with_liouville_property) {s : zeta_function_structure Nat_index_type ρ κ} (hs : s.valid_basis_conditions (modular_action_structure I E)) :
    ∃ K : ℝ, ∀ (j n : ℕ) (L D : ℝ) τ, #I ≤ j → 2 ≤ L → 0 < n → 0 ≤ D → coeff_sum_abbreviation s I E j n τ ≠ 0 →
      n * L * (fiber_weighted_sum I j + Real.log (Fintype.card ρ)) + ∑ i, tau_at_kappa τ i * scaled_entropy_integral (s.x i) I j - D ≤
        C.F.val (mk_valuation_data_entropy_decomposition_determinant (coeff_sum_abbreviation s I E j n τ) (test_vector E j L)) →
      ∃ π : ρ → κ → ℕ, (∀ r i, s.v r i = 0 → π r i = 0) ∧ (∀ r, ∑ i, π r i = tau_at_rho τ r) ∧
        (∀ i, ∑ r, π r i = tau_at_kappa τ i) ∧ ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
        ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (mk_valuation_data_entropy_decomposition_determinant (coeff_sum_abbreviation s I E j n τ) (test_vector E j L)) -
          cover_adjusted_inf_cost C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ (Flat.eval_subst_valuation (test_vector E j L)) (coeff_sum_abbreviation s I E j n τ) (test_vector E j L)) ≤
        n * (∑ r, ∑ i, (π r i / n * Real.log |(s.v r i : ℝ)| + Real.negMulLog (π r i / n)) -
          ∑ r, Real.negMulLog (tau_at_rho τ r / n)) + K * Real.log (n + 1) + K * (D + n) / L := by
  obtain ⟨K, hK, h_log_height_bound_2⟩ := existence_of_constant_K hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r, i, ho, height_bound_bilinear⟩ := nonzero_witness_exponential_bound hn h
  have hν (a : ρ) : ∑ c, pair_multiset_count r i a c = tau_at_rho τ a := (sum_indicator_over_b_equals_count r i a).trans (congrFun ho.row a)
  refine ⟨pair_multiset_count r i, fun a c h0 => indicator_weight_zero_iff.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]), hν,
    fun c => (sum_indicator_over_a_equals_count r i c).trans (congrFun ho.Sub_scaled c), fun S hS => ?_⟩
  obtain ⟨-, ⟨c⟩, -⟩ := nonempty_types_from_nonzero_coefficient hn h
  obtain ⟨_, hV⟩ := flat_approx_bound (hs.1 c).2.2.1
  have l_pos : 0 < L := by linarith
  have hA := prime_sum_log_bound_indexed_norm_entropy_fiber_2 C determinant_polynomial_is_integral h (by positivity) (l_pos.trans_le (hV j L l_pos.le).1)
    (h_log_height_bound_2 j n L D _ τ hL hn hD h hf) height_bound_bilinear S hS
  have nonvanishing_log_representation : 0 ≤ K * Real.log (n + 1) := mul_nonneg hK (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))
  have h_prod_bound : 0 ≤ (Fintype.card ρ * Fintype.card κ : ℝ) * (D + n) / L := by positivity
  simp only [conditional_mutual_info_like, hν] at hA
  rw [add_mul, add_mul, add_div]
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
