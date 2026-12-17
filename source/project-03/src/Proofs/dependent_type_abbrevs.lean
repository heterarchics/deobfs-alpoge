module

public import Proofs.circuit_complexity_encoding_6

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev total_rank_sum (x : ℕ) := Bool ⊕ Fin (x + 1)
abbrev bool_prod_fin_succ2 (x : ℕ) := Bool × Fin (x + 2)
abbrev nested_sum_type_x (x : ℕ) := total_rank_sum x ⊕ bool_prod_fin_succ2 x
abbrev lie_ideal_dimension_bounds (x w : ℕ) := nested_sum_type_x x ⊕ total_rank_sum x × Fin w
abbrev conditional_gate_encoding (x w : ℕ) := Bool → (lie_ideal_dimension_bounds x w ⊕ (polarization_lattice x w ⊕ approx_condition_A x w) ⊕ Bool × polarization_lattice x w → F) → nnreal_weighted_index
abbrev indexed_product_type (J T : Type) (x w : ℕ) := (J × index_type_circuit_complexity_encoding_2 (x + 1)) × ((Bool ⊕ T) ⊕ Fin w)
abbrev dependent_function_type (J coproduct_type T : Type) (x w : ℕ) :=
  ∀ c : Fin (x + 2), ((J × (Bool ⊕ coproduct_type) ⊕ J × polarization_lattice c w) ⊕ indexed_product_type J T x w → F) → nnreal_weighted_index

variable {x w : ℕ} {J coproduct_type T L : Type} [Fintype J] [Fintype coproduct_type] [Fintype T] [Fintype L]
  (A : conditional_gate_encoding x w) (continuity_law_structure : dependent_function_type J coproduct_type T x w) (cylinder_indicator : coproduct_type ↪ T) (em : nested_sum_type_x x ↪ Fin w) (c : J → Bool ⊕ coproduct_type → F)

def bool_independent_t (t : Bool × L → F) : nnreal_weighted_index := ite_one_zero (∀ k, t (false, k) = t (true, k))
def pair_eliminate (b : J → F) (p : J × (Bool ⊕ coproduct_type)) : F := p.2.elim (cond · (b p.1) (c p.1 (.inl false))) fun k => c p.1 (.inr k)
def nested_eliminate (u : J → lie_ideal_dimension_bounds x w → F) (o : Option (total_rank_sum x)) (p : J × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  p.2.elim (Sum.elim (cond · (o.elim (c p.1 (.inl true)) fun r => u p.1 (.inl (.inl r))) (c p.1 (.inl false)))
    (Function.extend cylinder_indicator (fun k => c p.1 (.inr k)) 0))
    (o.elim (Function.extend em (fun k => u p.1 (.inl k)) 0) fun r i => u p.1 (.inr (r, i)))
def constant_2 (c : Bool ⊕ coproduct_type → F) (u : lie_ideal_dimension_bounds x w → F) (σ : approx_condition_A x w → F) (y : polarization_lattice x w → F) (t : Bool × polarization_lattice x w → F) : nnreal_weighted_index :=
  if c (.inl true) = 1 then
    if c (.inl false) = 1 then A false (Sum.elim u (Sum.elim (Sum.elim y σ) t))
    else A true (Sum.elim u (Sum.elim (Sum.elim y σ) t)) * bool_independent_t t
  else ite_one_zero (u = 0 ∧ σ = 0) * bool_independent_t t
def alg_ev_map (m : J → nested_sum_type_x x → F) (σ : J → approx_condition_A x w → F) (κ : bool_prod_fin_succ2 x) (y : indexed_product_type J T x w → F) : nnreal_weighted_index :=
  continuity_law_structure κ.2 (Sum.elim (Sum.elim (pair_eliminate c fun j => m j (.inr κ)) fun p => σ p.1 (κ.1, ⟨κ.2, p.2⟩)) y)
def swap_pair : J → J := (inv_2 c).choose
def homogeneous_eval_membership_relation (j : J) : Prop := c j (.inl true) = 1 → c j (.inl false) = 1

def theta_non_degenerate : Prop := ∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
  (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
  (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ boolean_component_weight a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * boolean_component_weight a
def stable_under_renaming : Prop := ∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))
def m_weight_conditions (act : F) (m : nested_sum_type_x x → F) : Prop := (act ≠ 1 → m = 0) ∧ (∀ h, wt (fun c => m (.inr (h, c))) ≤ 1) ∧
  boolean_component_weight (fun r => m (.inl r)) ≤ 1 ∧ wt (fun r => m (.inl r)) ≤ 1 + (x + 1) * boolean_component_weight fun r => m (.inl r)

lemma not_one_iff_zero {a : F} : a ≠ 1 ↔ a = 0 := by revert a; decide
lemma involution_exists (h : mf_truncation c) : functional_equation_property_periodic_function_fourier c (swap_pair c) := (inv_2 c).choose_spec h

variable {A c} {π : J → J}
lemma involution_properties_weighted_index_constructions_2 (h : functional_equation_property_periodic_function_fourier c π) (j) : π (π j) = j ∧ (π j = j → homogeneous_eval_membership_relation c j) ∧ (π j ≠ j → (homogeneous_eval_membership_relation c (π j) ↔ ¬ homogeneous_eval_membership_relation c j)) := by
  have := h j; have := h (π j); have := @not_one_iff_zero _ (c j (.inl false)); have := @not_one_iff_zero _ (c (π j) (.inl false))
  grind [homogeneous_eval_membership_relation]
lemma non_fixed_point_values (h : functional_equation_property_periodic_function_fourier c π) {j} (n : π j ≠ j) (a : homogeneous_eval_membership_relation c j) : c j (.inl true) = 1 ∧
    c j (.inl false) = 1 ∧ c (π j) (.inl true) = 1 ∧ c (π j) (.inl false) ≠ 1 := by
  have := h j; have := h (π j); grind [homogeneous_eval_membership_relation]
lemma fixed_point_not_one (h : functional_equation_property_periodic_function_fourier c π) {j} (n : π j = j) : c j (.inl true) ≠ 1 := fun o => ((h j).2.2 o).1 (by rw [n])
lemma true_one_preserved_under_pi (h : functional_equation_property_periodic_function_fourier c π) {j} (a : c j (.inl true) = 1) : c (π j) (.inl true) = 1 :=
  ((((h j).2.2 a).2 _).2 (.inr rfl)).2.1
lemma equivalence_via_pi_map_for_b (h : functional_equation_property_periodic_function_fourier c π) {b : J → F} (a : ∀ j, (c j (.inl true) ≠ 1 → b j = 0) ∧ b j = b (π j)) :
    mf_truncation (fun j k => pair_eliminate c b (j, k)) ∧ ∀ y : J → L → F, (∀ i j, compatible_pair_circuit_complexity_encoding (fun j k => pair_eliminate c b (j, k)) i j →
      ∀ k, y i k = y j k) ↔ ∀ i, b i = 1 → ∀ k, y i k = y (π i) k :=
  h.sub_2 _ (fun i m => ⟨not_not.1 fun o => not_one_iff_zero.2 ((a i).1 o) m, (a i).2.symm.trans m⟩) (fun _ => rfl)
    fun _ _ => .rfl
lemma equivalence_via_pi_map_for_c (h : functional_equation_property_periodic_function_fourier c π) (y : J → L → F) :
    (∀ i j, compatible_pair_circuit_complexity_encoding c i j → ∀ k, y i k = y j k) ↔ ∀ i, c i (.inl true) = 1 → ∀ k, y i k = y (π i) k :=
  (h.sub_2 c (fun _ a => ⟨a, true_one_preserved_under_pi h a⟩) (fun _ => rfl) fun _ _ => .rfl).2 y

lemma support_function_set (h1 : theta_non_degenerate A) {c : Bool ⊕ coproduct_type → F} {u σ y t} (h : constant_2 A c u σ y t ≠ 0) :
    m_weight_conditions (c (.inl true)) (fun k => u (.inl k)) ∧ (∀ j i, u (.inl (.inl j)) = 0 → u (.inr (j, i)) = 0) ∧
    ∀ h c i, u (.inl (.inr (h, c))) = 0 → σ (h, ⟨c, i⟩) = 0 := by
  have k := fun b => h1 b ((u ∘ .inl) ∘ .inl) ((u ∘ .inl) ∘ .inr) (u ∘ .inr) y σ t
  simp only [Sum.elim_comp_inl_inr] at k
  unfold constant_2 at h
  split_ifs at h with a
  · exact ⟨⟨(absurd a ·), (k _ h).2.2⟩, (k _ h).1, (k _ h).2.1⟩
  · have k := k _ (left_ne_zero_of_mul h)
    exact ⟨⟨(absurd a ·), k.2.2⟩, k.1, k.2.1⟩
  · obtain ⟨rfl, rfl⟩ := prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul h)
    simp [m_weight_conditions, wt, boolean_component_weight, funext_iff]

lemma product_formula_under_nonvanishing {u : J → lie_ideal_dimension_bounds x w → F} (z : ∀ j, m_weight_conditions (c j (.inl true)) (fun k => u j (.inl k)) ∧
    ∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) :
    ∏ o, well_typed_assignment (nested_eliminate cylinder_indicator em c u o) = ite_one_zero (mf_truncation c ∧ ∀ j, u j = u (swap_pair c j)) := by
  simp only [well_typed_assignment, prod_ite_eq_ite_all, Option.forall]
  refine prop_to_field_indicator_iff (and_assoc.trans (and_congr (by simp only [mf_truncation, compatible_pair_circuit_complexity_encoding, nested_eliminate, Sum.elim_inl, Sum.elim_inr, extend_injective_iff_circuit_complexity_encoding_2]; rfl)
    .rfl) |>.trans (and_congr_right fun v => ?_))
  have h := involution_exists c v
  generalize swap_pair c = π at h
  have k := fun o a => h.sub_2 (V := Fin w) (fun j k => nested_eliminate cylinder_indicator em c u o (j, .inl k)) a
    (fun _ => rfl) fun i j => extend_injective_iff_circuit_complexity_encoding_2 cylinder_indicator (fun k => c i (.inr k)) fun k => c j (.inr k)
  have drop_first_var_aeval : (∀ i j, compatible_pair_circuit_complexity_encoding (fun j k => nested_eliminate cylinder_indicator em c u none (j, .inl k)) i j →
      ∀ k, nested_eliminate cylinder_indicator em c u none (i, .inr k) = nested_eliminate cylinder_indicator em c u none (j, .inr k)) ↔
      ∀ i k, u i (.inl k) = u (π i) (.inl k) := by
    refine ((k none fun i a => ⟨a, true_one_preserved_under_pi h a⟩).2 _).trans (forall_congr' fun i => ⟨fun e => ?_, fun e _ => ?_⟩)
    · by_cases a : c i (.inl true) = 1
      exacts [(extend_injective_iff_circuit_complexity_encoding_2 em _ _).1 (e a), by rw [(h i).2.1 a]; exact fun _ => rfl]
    · exact (extend_injective_iff_circuit_complexity_encoding_2 em _ _).2 e
  rw [drop_first_var_aeval]
  have ceiling_quotient_formula := fun (e : ∀ i k, u i (.inl k) = u (π i) (.inl k)) r => k (some r) fun i a =>
    ⟨not_not.1 fun o => not_one_iff_zero.2 (congrFun ((z i).1.1 o) (.inl r)) a, (e i (.inl r)).symm.trans a⟩
  refine ⟨fun ⟨e, H⟩ i => funext ?_, fun H => ?_⟩
  · rintro (q | ⟨r, q⟩)
    · exact e i q
    by_cases a : u i (.inl (.inl r)) = 1
    · exact ((ceiling_quotient_formula e r).2 _).1 (H _).2 i a _
    · exact ((z i).2 _ _ (not_one_iff_zero.1 a)).trans ((z _).2 _ _ ((e i _).symm.trans (not_one_iff_zero.1 a))).symm
  · have e : ∀ i k, u i (.inl k) = u (π i) (.inl k) := fun i k => congrFun (H i) _
    exact ⟨e, fun r => ⟨(ceiling_quotient_formula e r).1, ((ceiling_quotient_formula e r).2 _).2 fun i _ _ => congrFun (H i) _⟩⟩

lemma equivalence_via_pi_map_for_m (h : functional_equation_property_periodic_function_fourier c π) {m : J → nested_sum_type_x x → F} (z : ∀ j, m_weight_conditions (c j (.inl true)) (m j)) (e : ∀ j, m j = m (π j))
    (κ : bool_prod_fin_succ2 x) : mf_truncation (fun j k => pair_eliminate c (fun j => m j (.inr κ)) (j, k)) ∧ ∀ y : J → L → F,
      (∀ i j, compatible_pair_circuit_complexity_encoding (fun j k => pair_eliminate c (fun j => m j (.inr κ)) (j, k)) i j → ∀ k, y i k = y j k) ↔
      ∀ i, m i (.inr κ) = 1 → ∀ k, y i k = y (π i) k :=
  equivalence_via_pi_map_for_b h fun j => ⟨fun o => congrFun ((z j).1 o) _, congrFun (e j) _⟩

lemma sigma_pi_invariance_equivalence (h : functional_equation_property_periodic_function_fourier c π) {m : J → nested_sum_type_x x → F} {σ : J → approx_condition_A x w → F} (z : ∀ j, m_weight_conditions (c j (.inl true)) (m j))
    (z' : ∀ j h c i, m j (.inr (h, c)) = 0 → σ j (h, ⟨c, i⟩) = 0) (e : ∀ j, m j = m (π j)) :
    (∀ j, σ j = σ (π j)) ↔ ∀ κ : bool_prod_fin_succ2 x, ∀ i j, compatible_pair_circuit_complexity_encoding (fun j k => pair_eliminate c (fun j => m j (.inr κ)) (j, k)) i j →
      ∀ k, σ i (κ.1, ⟨κ.2, k⟩) = σ j (κ.1, ⟨κ.2, k⟩) := by
  have k := fun κ : bool_prod_fin_succ2 x => (equivalence_via_pi_map_for_m (L := polarization_lattice κ.2 w) h z e κ).2 fun j k => σ j (κ.1, ⟨κ.2, k⟩)
  refine ⟨fun H κ => (k κ).2 fun i _ _ => congrFun (H i) _, fun H i => funext fun p => ?_⟩
  by_cases a : m i (.inr (p.1, p.2.1)) = 1
  · exact (k _).1 (H _) i a _
  · exact (z' _ _ _ _ (not_one_iff_zero.1 a)).trans (z' _ _ _ _ ((congrFun (e i) _).symm.trans (not_one_iff_zero.1 a))).symm

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.weighted_index_constructions
