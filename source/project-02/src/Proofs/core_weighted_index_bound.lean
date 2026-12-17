module

public import Proofs.weighted_product_bounds

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J coproduct_type T : Type} [Fintype J] [Fintype coproduct_type] [Fintype T]
  (A : conditional_gate_encoding x w) (full_reduction_construction : dependent_function_type J coproduct_type T x w) (c : J → Bool ⊕ coproduct_type → F)

abbrev core_index_type (J coproduct_type : Type) (x w : ℕ) := J × ((Bool ⊕ coproduct_type) ⊕ index_pair_type_circuit_complexity_encoding x w) ⊕ Bool × J × index_pair_type_circuit_complexity_encoding x w
def core_hypothesis_statement : Prop := ∀ h a m,
  is_data_bundle (Sum.elim (fun q : Bool × (index_pair_type_circuit_complexity_encoding x w ⊕ approx_condition_A x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h)
                 fun q : Bool × index_pair_type_circuit_complexity_encoding x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))
def modified_energy_functional (x w : ℕ) (α : J × index_type_circuit_complexity_encoding_2 (x + 1) → F) : ℝ :=
  (x + 2) * w * wt (fun r : J × Bool × Bool => α (r.1, .inl r.2)) - wt α * w / 4
def core_bound_hypothesis_weighted_index_constructions_2 (γ : ℝ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ coproduct_type) → F), mf_truncation (fun j k => c (j, k)) →
  ∀ α : J × index_type_circuit_complexity_encoding_2 (x + 1) → F, is_data_bundle (fun r : J × index_pair_type_circuit_complexity_encoding κ w => decide (c (r.1, .inl false) = 1))
    (wt (fun j => c (j, .inl true)) * (κ.1 * w / 2 + 2 * w) + γ + modified_energy_functional x w α)
    fun z => ∑ y, is_unit_of_is_unit_submodule (∀ j, y (j, .inl (.inl true)) = α j) * (full_reduction_construction κ (Sum.elim (Sum.elim c z) y) * pair_type_of_A_F y)
def Core (m : J → nested_sum_type_x x → F) (α : bool_prod_fin_succ2 x → J × index_type_circuit_complexity_encoding_2 (x + 1) → F) (z : core_index_type J coproduct_type x w → F) : nnreal_weighted_index :=
  ∑ σ : J × approx_condition_A x w → F, (∑ θ : J → total_rank_sum x × Fin w → F, is_unit_of_is_unit_submodule (∀ j, θ j = θ (swap_pair c j)) *
    local_height A c (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) (fun j => Sum.elim (m j) (θ j))
      fun j q => σ (j, q)) *
    ∏ κ, ∑ Y, is_unit_of_is_unit_submodule (∀ j, Y (j, .inl (.inl true)) = α κ j) * (sqrt_eight_lambda_eta full_reduction_construction c m (fun j q => σ (j, q)) κ Y * pair_type_of_A_F Y)

lemma selector_bound_lemma {Λ : Type} (sd : Λ → Bool) (r : Bool × index_pair_type_circuit_complexity_encoding x w → Λ) : is_data_bundle sd (x * w) fun z => bool_independent_t fun q => z (r q) :=
  ((is_data_bundle.finprod_2 fun k => (is_data_bundle.delta_object (sd := sd) (r (false, k)) (r (true, k))).mono (b' := 1)
    (by split_ifs <;> norm_num)).mono (by simp)).congr fun z => (prod_ite_eq_ite_all _).symm

def ite_equiv (h : Bool) : core_index_type J coproduct_type x w ⊕ J × approx_condition_A x w → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun q => q.1 == h) fun q => decide (c q.1 (.inl false) = 1) && q.2.1 == h
def weight_nnratio (h : Bool) (m : nested_sum_type_x x → F) (w : ℕ) : ℝ :=
  x * w - (∑ c : Fin (x + 2), if m (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 + w
def per_vertex_contribution (m : J → nested_sum_type_x x → F) (z : core_index_type J coproduct_type x w ⊕ J × approx_condition_A x w → F) (j : J) (θ : total_rank_sum x × Fin w → F) : nnreal_weighted_index :=
  jac_times_prod A (c j) (Sum.elim (m j) θ) (fun q => z (.inr (j, q))) (fun k => z (.inl (.inl (j, .inr k))))
    fun q => z (.inl (.inr (q.1, j, q.2)))

variable {A full_reduction_construction c} {π : J → J} {m : J → nested_sum_type_x x → F}
lemma single_vertex_bound (h : Bool) {j : J} (a : c j (.inl true) ≠ 1) (z : m j = 0) :
    is_data_bundle (ite_equiv c h) (weight_nnratio h (m j) w) fun y => ∑ θ, per_vertex_contribution A c m y j θ := by
  refine (((is_data_bundle.finprod_2 fun q => is_data_bundle.center_subring (T := fun y => is_unit_of_is_unit_submodule (y (.inr (j, q)) = 0)) _ fun y y' e => by
    rw [e _ rfl]).mul (selector_bound_lemma (ite_equiv c h) fun q => .inl (.inr (q.1, j, q.2)))).mono
    (by simp [weight_nnratio, z])).congr fun y => ?_
  have e : ∀ θ : total_rank_sum x × Fin w → F, Sum.elim (0 : nested_sum_type_x x → F) θ = 0 ↔ θ = 0 := by simp [funext_iff]
  simp only [per_vertex_contribution, jac_times_prod, a, z, ite_false, e, ← prop_to_field_indicator_mul, mul_assoc, sum_ite_eq_right, prod_ite_eq_ite_all,
    funext_iff (g := (0 : approx_condition_A x w → F)), Pi.zero_apply]

lemma two_vertex_product_bound (h0 : stable_under_renaming A) (h2 : core_hypothesis_statement A) (h : Bool) {j j' : J} (k : c j (.inl true) = 1 ∧ c j (.inl false) = 1 ∧
    c j' (.inl true) = 1 ∧ c j' (.inl false) ≠ 1) (e : m j = m j') :
    is_data_bundle (ite_equiv c h) (weight_nnratio h (m j) w + weight_nnratio h (m j') w) fun y => ∑ θ, per_vertex_contribution A c m y j θ * per_vertex_contribution A c m y j' θ := by
  refine ((((h2 h (m j ∘ .inl) (m j ∘ .inr)).reindex_chain (h_mem := ite_equiv c h) (Sum.elim (fun p => p.2.elim
    (fun i => .inl (.inl (cond p.1 j' j, .inr i))) fun q => .inr (cond p.1 j' j, q))
    fun q => .inl (.inr (q.1, j, q.2))) (by rintro (⟨_ | _, _ | _⟩ | _) <;> simp [ite_equiv, k])).mul
    (selector_bound_lemma (ite_equiv c h) fun q => .inl (.inr (q.1, j', q.2)))).mono
    (by simp only [weight_nnratio, ← e, Function.comp_def]; linarith)).congr fun y => ?_
  simp only [per_vertex_contribution, jac_times_prod, k, ite_true, ite_false, ← e, Sum.elim_comp_inl_inr, Fintype.prod_bool, sum_mul, ← mul_assoc,
    mul_comm (A true _) (A false _)]
  refine sum_congr rfl fun θ _ => ?_
  rw [h0 _ _ _ fun q => y (.inl (.inr (q.1, j, q.2)))]
  congr 5 <;> ext (_ | _) <;> rfl

lemma cross_term_bound_weighted_index_constructions (h3 : core_bound_hypothesis_weighted_index_constructions_2 full_reduction_construction γ) (h : Bool) (κ : bool_prod_fin_succ2 x) (v : mf_truncation fun j k => pair_eliminate c (fun j => m j (.inr κ)) (j, k))
    (α : J × index_type_circuit_complexity_encoding_2 (x + 1) → F) : is_data_bundle (ite_equiv c h)
      (if κ.1 = h then wt (fun j => m j (.inr κ)) * (κ.2.1 * w / 2 + 2 * w) + γ + modified_energy_functional x w α else 0)
      fun y => ∑ Y, is_unit_of_is_unit_submodule (∀ j, Y (j, .inl (.inl true)) = α j) * (sqrt_eight_lambda_eta full_reduction_construction c m (fun j q => y (.inr (j, q))) κ Y * pair_type_of_A_F Y) := by
  split_ifs with e
  · exact (h3 κ.2 _ v α).reindex_chain (h_mem := ite_equiv c h) (fun p => .inr (p.1, κ.1, ⟨κ.2, p.2⟩)) fun p => by
      simp [ite_equiv, e, pair_eliminate]
  · refine is_data_bundle.center_subring false fun y y' o => ?_
    have : ∀ q : J × index_pair_type_circuit_complexity_encoding κ.2 w, y (.inr (q.1, κ.1, ⟨κ.2, q.2⟩)) = y' (.inr (q.1, κ.1, ⟨κ.2, q.2⟩)) := fun q =>
      o _ (by simp [ite_equiv, e])
    simp only [sqrt_eight_lambda_eta, this]

lemma total_weight_inequality (h : Bool) (z : ∀ j, wt (fun κ => m j (.inr (h, κ))) ≤ 1) :
    ∑ j, weight_nnratio h (m j) w + ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2 + 2 * w) ≤
      card J * (x * w) + 3 * card J * w := by
  have product_le_exponential : ∑ κ, wt (fun j => m j (.inr (h, κ))) ≤ card J := by
    rw [← wt_curried_sum_swap fun j κ => m j (.inr (h, κ))]
    simpa using sum_le_sum fun j (_ : j ∈ univ) => z j
  have card_le_two_pow_threshold : ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w) =
      ∑ j, ∑ κ : Fin (x + 2), if m j (.inr (h, κ)) = 1 then (κ.1 * w : ℝ) else 0 := by
    rw [sum_comm]; simp only [wt, ← sum_filter, sum_const, nsmul_eq_mul]
  rify at product_le_exponential
  simp only [weight_nnratio, mul_add, sum_add_distrib, sum_sub_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul, card_le_two_pow_threshold, sum_const,
    card_univ, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right product_le_exponential w.cast_nonneg]

lemma lower_bound_cardinality_inequality (h0 : stable_under_renaming A) (h2 : core_hypothesis_statement A) (h3 : core_bound_hypothesis_weighted_index_constructions_2 full_reduction_construction γ) (v : mf_truncation c) (z : ∀ j, m_weight_conditions (c j (.inl true)) (m j))
    (e : ∀ j, m j = m (swap_pair c j)) (α : bool_prod_fin_succ2 x → J × index_type_circuit_complexity_encoding_2 (x + 1) → F) (h : Bool) :
    is_data_bundle (Sum.elim (fun _ => false) fun q : Bool × J × index_pair_type_circuit_complexity_encoding x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, modified_energy_functional x w (α (h, κ))) (Core A full_reduction_construction c m α) := by
  have hi := involution_exists c v
  have one : ∀ j : {j // homogeneous_eval_membership_relation c j}, is_data_bundle (ite_equiv c h)
      (weight_nnratio h (m j) w + if swap_pair c j = j then 0 else weight_nnratio h (m (swap_pair c j)) w)
      fun y => ∑ θ, per_vertex_contribution A c m y j θ * if swap_pair c j = j then 1 else per_vertex_contribution A c m y (swap_pair c j) θ := fun ⟨j, a⟩ => by
    by_cases n : swap_pair c j = j
    · simpa only [n, ite_true, add_zero, mul_one] using single_vertex_bound h (fixed_point_not_one hi n) ((z j).1 (fixed_point_not_one hi n))
    · simpa only [n, ite_false] using two_vertex_product_bound h0 h2 h (non_fixed_point_values hi n a) (e j)
  refine ((is_data_bundle.growth_bound_finset_sum _ ((is_data_bundle.finprod_2 one).mul (is_data_bundle.finprod_2 fun κ =>
    cross_term_bound_weighted_index_constructions h3 h κ (equivalence_via_pi_map_for_m (L := Unit) hi z e κ).1 (α κ)))).mono ?_).congr fun y => sum_congr rfl fun σ _ => ?_
  · have := total_weight_inequality (w := w) h fun j => (z j).2.1 h
    rw [← sum_pair (involution_properties_weighted_index_constructions_2 hi) fun j => weight_nnratio h (m j) w, Fintype.sum_prod_type_right]
    simp only [sum_ite_eq', mem_univ, ite_true, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  · rw [← bool_case_object (involution_properties_weighted_index_constructions_2 hi) fun j θ => per_vertex_contribution A c m (Sum.elim y σ) j θ]
    rfl

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.weighted_index_constructions
