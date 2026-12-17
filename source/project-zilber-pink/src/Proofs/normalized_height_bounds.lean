import Proofs.orbit_quadratic_forms
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
open Height
variable {g r M : ℕ}

theorem product_power_ratio_simplification {ι : Type} [Fintype ι] (a : ι → ℂ) (e : ι → ℤ) (h : ∑ o, e o = 0) {n : ℂ} (hn : n ≠ 0) :
    ∏ o, (a o / n) ^ e o = ∏ o, a o ^ e o := by
  classical
  have : ∀ t : Finset ι, ∏ o ∈ t, n ^ e o = n ^ ∑ o ∈ t, e o := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hn, ih]
  simp only [div_zpow, Finset.prod_div_distrib, this, h, zpow_zero, div_one]
def recursive_sequence_def {k : vector_field_and_frame_conditions} [NumberField k] (x : k) : ℝ := logHeight₁ x / Module.finrank ℚ k
section
variable {k : vector_field_and_frame_conditions} [NumberField k]
theorem normalized_log_height_nonneg_ultrametric_germ_davenport (x : k) : 0 ≤ recursive_sequence_def x := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem normalized_height_embedding_invariant (h0 : quotient_ker_one_minus_sigma_mod_range) {k' : vector_field_and_frame_conditions} [NumberField k'] {x : k} {x' : k'} (e : (x : ℂ) = x') : recursive_sequence_def x = recursive_sequence_def x' := by
  have a := log_height_pair_formula h0 k x 1 one_ne_zero
  have b := log_height_pair_formula h0 k' x' 1 one_ne_zero
  rw [div_one] at a b
  have c : (fun i => ((![x, 1] i : k) : ℂ)) = fun i => ((![x', 1] i : k') : ℂ) := funext (Fin.forall_fin_two.2 ⟨e, rfl⟩)
  exact a.symm.trans ((congrArg minimal_height_height_bounds_and_theta_series_approximation c).trans b)
theorem ht_eq_sum {κ : Type} [Fintype κ] (y : κ → k) : ht y = ∑ i, recursive_sequence_def (y i) := Finset.sum_div _ _ _
theorem component_height_bounded_by_tuple_height {κ : Type} [Fintype κ] (y : κ → k) (i : κ) : recursive_sequence_def (y i) ≤ ht y :=
  (Finset.single_le_sum (fun i _ => normalized_log_height_nonneg_ultrametric_germ_davenport (y i)) (Finset.mem_univ i)).trans (ht_eq_sum y).ge
theorem height_pow_eq_natAbs_mul (x : k) (n : ℤ) : recursive_sequence_def (x ^ n) = n.natAbs * recursive_sequence_def x := by rw [recursive_sequence_def, logHeight₁_zpow, mul_div_assoc, recursive_sequence_def]
theorem height_prod_le_sum_ultrametric_germ_davenport {ι : Type} [Fintype ι] (x : ι → k) : recursive_sequence_def (∏ i, x i) ≤ ∑ i, recursive_sequence_def (x i) :=
  (div_le_div_of_nonneg_right (logHeight₁_prod_le _ _) (Nat.cast_nonneg _)).trans (Finset.sum_div _ _ _).le
theorem height_quotient_bound_ultrametric_germ_davenport (a b c d : k) : recursive_sequence_def (a * b / (c * d)) ≤ recursive_sequence_def a + recursive_sequence_def b + (recursive_sequence_def c + recursive_sequence_def d) := by
  simp only [recursive_sequence_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [div_eq_mul_inv]
  exact (logHeight₁_mul_le _ _).trans (add_le_add (logHeight₁_mul_le _ _)
    ((logHeight₁_inv _).le.trans (logHeight₁_mul_le _ _)))
theorem schmidt_subspace_height_bound_ultrametric_germ_davenport (h0 : quotient_ker_one_minus_sigma_mod_range) {X : Type} [Fintype X] {T : triplet_structure (g + r)} {c₀ : optional_ordered_pair r → separating_model_data g M} {e : X → optional_ordered_pair r → ℤ} {k' : vector_field_and_frame_conditions}
    [NumberField k'] {y : coefficient_sum_type g r M × coefficient_sum_type g r M → k'} (hy : ∀ i, (y i : ℂ) = scaling_factor_existence (theta_series_lie_algebra.co M T) i)
    (ne : ∀ o, theta_series_lie_algebra.co M T (o, c₀ o) ≠ 0) (he : ∀ χ, ∑ o, e χ o = 0) (z : coefficient_sum_type g r M ⊕ X → k) (hz : ∀ j, (z j : ℂ) = combined_gauge_map c₀ e T j) :
    (∀ j, recursive_sequence_def (z j) ≤ (1 + ∑ χ, ∑ o, ((e χ o).natAbs : ℝ)) * ht y) ∧
    ((∀ o, theta_series_lie_algebra.co M T (o, c₀ o) = theta_series_lie_algebra.co M T (none, c₀ none) ∨ ∃ χ, e χ o ≠ 0 ∧
      ∀ o' ≠ o, e χ o' = 0 ∨ theta_series_lie_algebra.co M T (o', c₀ o') = theta_series_lie_algebra.co M T (none, c₀ none)) →
      ht y ≤ Fintype.card (coefficient_sum_type g r M × coefficient_sum_type g r M) * (4 * ht z)) := by
  have a1 : ∀ p, recursive_sequence_def (z (.inl p)) = recursive_sequence_def (y (p, p.1, c₀ p.1)) := fun p => normalized_height_embedding_invariant h0 (by rw [hz, hy]; rfl)
  have a2 : ∀ χ, recursive_sequence_def (z (.inr χ)) = recursive_sequence_def (∏ o, y ((o, c₀ o), none, c₀ none) ^ e χ o) := fun χ => normalized_height_embedding_invariant h0 (by
    rw [hz]
    change ∏ o, theta_series_lie_algebra.co M T (o, c₀ o) ^ e χ o = algebraMap k' ℂ _
    rw [← product_power_ratio_simplification (fun o => theta_series_lie_algebra.co M T (o, c₀ o)) (e χ) (he χ) (ne none), map_prod]
    exact Finset.prod_congr rfl fun o _ => by rw [map_zpow₀, IntermediateField.algebraMap_apply, hy]; rfl)
  have y0_in_domain_X : 0 ≤ ht y := (Finset.sum_nonneg fun i _ => normalized_log_height_nonneg_ultrametric_germ_davenport (y i)).trans (ht_eq_sum y).ge
  have s0 : ∀ χ, 0 ≤ ∑ o, ((e χ o).natAbs : ℝ) := fun χ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨?_, fun h => ?_⟩
  · rintro (p | χ)
    · exact ((a1 p).le.trans (component_height_bounded_by_tuple_height y _)).trans
        (le_mul_of_one_le_left y0_in_domain_X (le_add_of_nonneg_right (Finset.sum_nonneg fun χ _ => s0 χ)))
    · refine (a2 χ).le.trans ((height_prod_le_sum_ultrametric_germ_davenport _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le
        zero_le_one (Finset.single_le_sum (fun χ _ => s0 χ) (Finset.mem_univ χ))) y0_in_domain_X)))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun o _ => (height_pow_eq_natAbs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (component_height_bounded_by_tuple_height y _) (Nat.cast_nonneg _))
  have one : ∀ o, theta_series_lie_algebra.co M T (o, c₀ o) = theta_series_lie_algebra.co M T (none, c₀ none) → y ((o, c₀ o), none, c₀ none) = 1 := fun o h =>
    Subtype.ext (by
      rw [hy]
      change theta_series_lie_algebra.co M T (o, c₀ o) / theta_series_lie_algebra.co M T (none, c₀ none) = 1
      rw [h, div_self (ne none)])
  have a3 : ∀ o, recursive_sequence_def (y ((o, c₀ o), none, c₀ none)) ≤ ht z := fun o => by
    obtain h | ⟨χ, h1, h2⟩ := h o
    · rw [one o h, recursive_sequence_def, logHeight₁_one, zero_div]
      exact (normalized_log_height_nonneg_ultrametric_germ_davenport _).trans (component_height_bounded_by_tuple_height z (.inl (o, c₀ o)))
    · refine le_trans ?_ (component_height_bounded_by_tuple_height z (.inr χ))
      rw [a2, Finset.prod_eq_single o (fun o' _ ho => ?_) (by simp), height_pow_eq_natAbs_mul]
      · exact le_mul_of_one_le_left (normalized_log_height_nonneg_ultrametric_germ_davenport _) (Nat.one_le_cast.2 (Int.natAbs_pos.2 h1))
      · rcases h2 o' ho with h | h
        · rw [h, zpow_zero]
        · rw [one o' h, _root_.one_zpow]
  rw [ht_eq_sum, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun ⟨p, q⟩ _ => ?_
  have e : y (p, q) = y (p, p.1, c₀ p.1) * y ((p.1, c₀ p.1), none, c₀ none) /
      (y (q, q.1, c₀ q.1) * y ((q.1, c₀ q.1), none, c₀ none)) := (algebraMap k' ℂ).injective (by
    simp only [map_div₀, map_mul, IntermediateField.algebraMap_apply, hy, scaling_factor_existence, div_mul_div_cancel₀ (ne _),
      div_div_div_cancel_right₀ (ne none)])
  rw [e]
  refine (height_quotient_bound_ultrametric_germ_davenport _ _ _ _).trans ?_
  linarith [a1 p, a1 q, a3 p.1, a3 q.1, component_height_bounded_by_tuple_height z (.inl p), component_height_bounded_by_tuple_height z (.inl q)]
end

theorem constructed_element_in_field {𝔲 : Sub r} {T : triplet_structure (g + r)} {k : vector_field_and_frame_conditions} (h : ∀ e : coefficient_sum_type g r M → ℤ, ∑ j, e j = 0 →
    (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (mod_p_map S) = 0) → ∏ j, theta_series_lie_algebra.co M T j ^ e j ∈ k) {X : Type} (c₀ : optional_ordered_pair r → separating_model_data g M)
    {e : X → optional_ordered_pair r → ℤ} (he : ∀ χ, eigenvector_equation 𝔲 (e χ)) (j) : combined_gauge_map c₀ e T j ∈ k := by
  classical
  rcases j with p | χ
  · change theta_series_lie_algebra.co M T p / theta_series_lie_algebra.co M T (p.1, c₀ p.1) ∈ k
    by_cases hp : p = (p.1, c₀ p.1)
    · rw [← hp]
      by_cases z : theta_series_lie_algebra.co M T p = 0
      · rw [z, div_zero]; exact zero_mem _
      · rw [div_self z]; exact one_mem _
    · have := h (Pi.single p 1 - Pi.single (p.1, c₀ p.1) 1) (by simp) fun S _ => by
        simp [sub_mul, Pi.single_apply]
      rw [Fintype.prod_eq_mul _ _ hp fun x hx => by simp [hx.1, hx.2], Pi.sub_apply, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_same, Pi.single_eq_of_ne hp, Pi.single_eq_of_ne (Ne.symm hp)] at this
      simpa [div_eq_mul_inv] using this
  · have := h (fun j => if j.2 = c₀ j.1 then e χ j.1 else 0) (by simpa [Fintype.sum_prod_type] using (he χ).1)
      fun S hS => by simpa [Fintype.sum_prod_type] using (he χ).2 S hS
    simpa [Fintype.prod_prod_type, combined_gauge_map] using this

theorem analytic_vanishing_tendsto {a q h : ℕ → ℝ} {C : ℝ} (a0 : ∀ m, 0 ≤ a m) (ha : ∀ m, a m ≤ C * q m) (hq : ∀ m, 0 < q m)
    (hh : ∀ m : ℕ, (m + 1) * q m < h m) : Tendsto (fun m => a m / h m) (hyperfilter ℕ) (𝓝 0) := by
  have p : ∀ m : ℕ, 0 < (m + 1) * q m := fun m => mul_pos (by positivity) (hq m)
  refine (squeeze_zero (fun m => div_nonneg (a0 m) ((p m).trans (hh m)).le) (fun m => ?_)
    (mul_zero C ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)).mono_left Nat.hyperfilter_le_atTop
  refine (div_le_div₀ ((a0 m).trans (ha m)) (ha m) (p m) (hh m).le).trans (le_of_eq ?_)
  rw [mul_div_mul_right _ _ (hq m).ne', mul_one_div]

theorem triv (k : Type) [Field k] : ∃ v : AbsoluteValue k ℝ, (∀ p, v p ≤ 1) ∧ ∀ p q, v (p + q) ≤ Real.exp 0 * max (v p) (v q) := by
  classical
  have a : ∀ p : k, (AbsoluteValue.trivial : AbsoluteValue k ℝ) p ≤ 1 := fun p => by
    by_cases h : p = 0 <;> simp [h]
  refine ⟨_, a, fun p q => ?_⟩
  rw [Real.exp_zero, one_mul]
  by_cases h : p = 0
  · rw [h, zero_add]; exact le_max_right _ _
  · exact (a _).trans (le_max_of_le_left (AbsoluteValue.trivial_apply h).ge)

structure subspace_data_structure {𝔲 : Sub r} (D : cell_lifting_data g r M 𝔲) (E : vector_field_and_frame_conditions) (V : Set (triplet_structure (g + r)))
    (θ : Finset (algebraic_structure_data_centralizer_adjoin_approximation r) × (optional_ordered_pair r → separating_model_data g M) × Set (coefficient_sum_type g r M)) where
  T : triplet_structure (g + r)
  (k k₁ : vector_field_and_frame_conditions)
  product_sum_eval : NumberField k
  number_field_k1 : NumberField k₁
  y : coefficient_sum_type g r M × coefficient_sum_type g r M → k₁
  t : ℝ
  mem : T ∈ V
  le : E ≤ k
  ζ : epsilon_M M ∈ k
  rat : ∀ i, scaling_factor_existence (D.θ T) i ∈ k
  special_mu_set : family_of_points M T k₁ y
  perturbed_matrix : local_section_membership_in_twisted 𝔲 V T
  wt : p_adic_condition k (toroidal_decomposition_data M 𝔲 T) t
  bij : Function.Bijective fun (S : 𝔲) (m : θ.1) => mod_p_map S.1 m.1
  ne : ∀ o, theta_series_lie_algebra.co M T (o, θ.2.1 o) ≠ 0
  nm : ∀ μ ∈ θ.1, theta_series_lie_algebra.co M T (some μ, θ.2.1 (some μ)) = theta_series_lie_algebra.co M T (none, θ.2.1 none)
  weight_ker_subgroup : ∀ j, theta_series_lie_algebra.co M T j = 0 ↔ j ∈ θ.2.2
attribute [instance] subspace_data_structure.product_sum_eval subspace_data_structure.number_field_k1
theorem height_module_rank_nonneg (k : vector_field_and_frame_conditions) [NumberField k] {P t} (h : p_adic_condition k P t) : 0 ≤ normalized_log_discriminant_height_bounds_and_theta_series_approximation k ∧ 0 ≤ t ∧ (0 : ℝ) < Module.finrank ℚ k := by
  have d : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  exact ⟨div_nonneg ((Real.log_intCast_nonneg _).trans (Real.log_abs _).ge) d.le,
    nonneg_of_mul_nonneg_left (h ∅ fun _ h => absurd h (Finset.notMem_empty _)) d, d⟩


end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
