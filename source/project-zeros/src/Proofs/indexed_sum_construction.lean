module

public import Proofs.exponential_factorization_index
public import Proofs.weighted_family_properties

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
variable {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ]

open Classical in
@[reducible] def indexed_sum_structure_construction (a : ι → weighted_family A) : weighted_labeling_data where
  L := Σ i, (a i).L
  X p := Option ((a p.1).X p.2)
  d p := (a p.1).d p.2
  wt p o := o.elim 0 ((a p.1).wt p.2)
  blank _ := none
  wt_blank_zero _ := rfl

@[reducible] def weighted_family_from_matrix_and_coefficients (a : ι → weighted_family A) (v : Matrix ρ ι ℚ) : cost_structure (indexed_sum_structure_construction a) (ρ × A) where
  O := ι
  Z := Unit
  T i _ k x := v k.1 i * flat_instance_indexed_norm_entropy_fiber.marginalize_to_index (X := fun i => (a i).X) i ((a i).T k.2) x
  w i := (a i).kronecker_delta_index

def constant_family_from_real_constant (ρ A : Type) [Fintype A] (c : ℝ) : ρ → weighted_family A := fun _ => (weighted_family.pair_bounded A).up c

open Classical in
def selector_function (c : ℝ) (k : ρ × A) : ∀ l, (weighted_family.block_diagonal_matrix_house_bound_infrastructure (constant_family_from_real_constant ρ A c)).X l :=
  Option.rec k.1 fun p => if p.1 = k.1 then some k.2 else none

theorem injective_map_construction (c : ℝ) : Function.Injective (selector_function (ρ := ρ) (A := A) c) := by
  intro k k' h
  have h1 : k.1 = k'.1 := congrFun h none
  have h2 := congrFun h (some ⟨k.1, ()⟩)
  simp [selector_function, h1] at h2
  exact Prod.ext h1 (Option.some.inj h2)

theorem evaluation_at_construction (c : ℝ) (k : ρ × A) : (weighted_family.block_diagonal_matrix_house_bound_infrastructure (constant_family_from_real_constant ρ A c)).T k (selector_function c k) = 1 := by
  classical
  show (if k.1 = k.1 then _ else 0) = 1
  simp only [eq_self, ite_true]
  refine (t_expansion (X := fun r => (constant_family_from_real_constant ρ A c r).X) (i := k.1) (x := fun _ => k.2) ?_ ?_).trans
    ?_
  · intro j l hj
    simp [selector_function, hj]
  · intro l
    simp [selector_function]
  · simp [constant_family_from_real_constant, weighted_family.up, weighted_family.pair_bounded]

theorem unique_nonzero_preimage {c : ℝ} {k : ρ × A} {z} (h : (weighted_family.block_diagonal_matrix_house_bound_infrastructure (constant_family_from_real_constant ρ A c)).T k z ≠ 0) :
    z = selector_function c k := by
  classical
  change (if z none = k.1 then _ else 0) ≠ 0 at h
  split_ifs at h with h0
  · obtain ⟨h1, x, h2, h3⟩ := nonzero_reindex_concentrated h
    simp [constant_family_from_real_constant, weighted_family.up, weighted_family.pair_bounded] at h3
    funext l
    rcases l with _ | ⟨r, ⟨⟩⟩
    · exact h0
    · by_cases hr : r = k.1
      · subst hr
        exact (h2 ()).trans ((congrArg some h3).trans (ite_eq_left rfl).symm)
      · exact (h1 r () hr).trans (ite_eq_right hr).symm
  · exact absurd rfl h

private theorem option_elim_zero {α : Type} (o : Option α) : o.elim 0 (fun _ => (0 : ℝ)) = 0 := by
  cases o <;> rfl

private theorem dependent_tuple_reconstruction {L O Z K : Type} {X : L → Type} (x : ∀ v, augmented_label.flat_case_split O Z K X v) :
    augmented_label.mk_state (x .o) (x .z) (x .t) (fun l => x (.fiber_product_construction l)) = x := by
  funext v
  cases v <;> rfl

variable (s c : ℝ) (a : ι → weighted_family A) (v : Matrix ρ ι ℚ)

def fiberwise_index_construction (i : ι) (k : ρ × A) (x : ∀ l, (indexed_sum_structure_construction a).X l) :
    ∀ l, (onepoint_action s (constant_family_from_real_constant ρ A c) a v).X l :=
  Sum.rec (selector_function c k) (Option.rec i x)

theorem transport_of_construction (i k x) :
    (onepoint_action s (constant_family_from_real_constant ρ A c) a v).T (fiberwise_index_construction s c a v i k x) = (weighted_family_from_matrix_and_coefficients a v).T i () k x := by
  classical
  have hb : ∀ β, β ≠ k →
      (weighted_family.block_diagonal_matrix_house_bound_infrastructure (constant_family_from_real_constant ρ A c)).T β (fun l => fiberwise_index_construction s c a v i k x (.inl l)) = 0 := fun β hβ => by
    by_contra h
    exact hβ (injective_map_construction c (a₁ := k) (unique_nonzero_preimage h)).symm
  show ∑ β, ∑ α, _ = _
  rw [Finset.sum_eq_single k (fun β _ hβ => by simp [hb β hβ]) (by simp)]
  rw [Finset.sum_eq_single (i, k.2) ?_ (by simp)]
  · erw [evaluation_at_construction, mul_one]
    exact congrArg₂ (· * ·) (ite_eq_left rfl) (ite_eq_left rfl)
  · rintro ⟨j, ω⟩ _ kernel_nonzero_2
    by_cases hj : i = j
    · subst hj
      have : k.2 ≠ ω := fun e => kernel_nonzero_2 (by rw [e])
      simp [this]
    · have : (weighted_family.block_diagonal_matrix_house_bound_infrastructure a).T (j, ω) (fun l => fiberwise_index_construction s c a v i k x (.inr l)) = 0 := ite_eq_right hj
      simp [this]

theorem nonzero_elements_characterized (z) (h : (onepoint_action s (constant_family_from_real_constant ρ A c) a v).T z ≠ 0) :
    ∃ i k x, z = fiberwise_index_construction s c a v i k x := by
  classical
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  have hr := unique_nonzero_preimage (right_ne_zero_of_mul (left_ne_zero_of_mul hα))
  have ha := right_ne_zero_of_mul hα
  change (if z (.inr none) = α.1 then _ else 0) ≠ 0 at ha
  split_ifs at ha with h0
  · refine ⟨α.1, β, fun p => z (.inr (some p)), funext fun l => ?_⟩
    rcases l with l | _ | p
    · exact congrFun hr l
    · exact h0
    · rfl
  · exact absurd rfl ha

theorem valuation_formula_flat_instance_coproduct_construction (i k x) : (onepoint_action s (constant_family_from_real_constant ρ A c) a v).step_integral (fiberwise_index_construction s c a v i k x) =
    c + ((a i).kronecker_delta_index + ∑ l, (indexed_sum_structure_construction a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  simp only [flat_instance_indexed_norm_entropy_fiber.step_integral]
  erw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  simp [onepoint_action, link_exists_lift, flat_instance_indexed_norm_entropy_fiber.up, weighted_family.block_diagonal_matrix_house_bound_infrastructure, constant_family_from_real_constant, weighted_family.up, weighted_family.pair_bounded, fiberwise_index_construction]
  erw [Finset.sum_eq_zero fun p _ => option_elim_zero (selector_function c k (some p))]
  ring

theorem exponential_sum_formula (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) :
    (onepoint_action s (constant_family_from_real_constant ρ A c) a v).ex F G =
      Real.exp (-(s * Real.log (Fintype.card A)) / G) * (weighted_family_from_matrix_and_coefficients a v).ex F s s G := by
  have hi := bijective_local_map_implies_iso (a := ((weighted_family_from_matrix_and_coefficients a v).flat_instance_construction s s).up (-(s * Real.log (Fintype.card A))))
    (b := onepoint_action s (constant_family_from_real_constant ρ A c) a v) (fun x => fiberwise_index_construction s c a v (x .o) (x .t) fun l => x (.fiber_product_construction l))
    ?_ ?_ ?_ ?_ ?_
  · rw [← le_antisymm (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.dominates_ex_le F hi.1 hG) (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.dominates_ex_le F hi.2 hG), flat_instance_indexed_norm_entropy_fiber.ex_upper_equals_lift]
  · intro v' x₁ x₂ hx
    rcases v' with l | _ | p
    · have : x₁ .t = x₂ .t := hx .t (by
        cases l <;> simp [onepoint_action, link_exists_lift, flat_instance_indexed_norm_entropy_fiber.up, weighted_family.block_diagonal_matrix_house_bound_infrastructure, constant_family_from_real_constant, weighted_family.up, weighted_family.pair_bounded, weighted_labeling_data.pair_equiv_fin_mul]
        rfl)
      show selector_function c (x₁ .t) l = selector_function c (x₂ .t) l
      rw [this]
    · exact hx .o (by simp [onepoint_action, link_exists_lift, flat_instance_indexed_norm_entropy_fiber.up, weighted_family.block_diagonal_matrix_house_bound_infrastructure, weighted_labeling_data.pair_equiv_fin_mul])
    · exact hx (.fiber_product_construction p) rfl
  · intro x₁ x₂ h
    funext v
    rcases v with _ | _ | _ | l
    · exact congrFun h (.inr none)
    · rfl
    · exact injective_map_construction c (funext fun l => congrFun h (.inl l))
    · exact congrFun h (.inr (some l))
  · intro x
    exact (transport_of_construction s c a v _ _ _).symm
  · intro x' hx'
    obtain ⟨i, k, x, rfl⟩ := nonzero_elements_characterized s c a v x' hx'
    exact ⟨augmented_label.mk_state i () k x, rfl⟩
  · intro x _
    obtain ⟨i, b, k, y, rfl⟩ : ∃ i b k y, x = augmented_label.mk_state i b k y := ⟨_, _, _, _, (dependent_tuple_reconstruction x).symm⟩
    show _ = (onepoint_action s (constant_family_from_real_constant ρ A c) a v).step_integral (fiberwise_index_construction s c a v i k y)
    rw [valuation_formula_flat_instance_coproduct_construction]
    have hu : (((weighted_family_from_matrix_and_coefficients a v).flat_instance_construction s s).up (-(s * Real.log (Fintype.card A)))).step_integral
        (augmented_label.mk_state i b k y) =
          ((weighted_family_from_matrix_and_coefficients a v).flat_instance_construction s s).step_integral (augmented_label.mk_state i b k y) - s * Real.log (Fintype.card A) := by
      simp only [flat_instance_indexed_norm_entropy_fiber.step_integral, flat_instance_indexed_norm_entropy_fiber.up]
      rw [zero_add, add_zero, ← sub_eq_add_neg]
      rfl
    rw [hu, cost_structure.eval_state_with_weight, hc]
    ring

@[reducible] def coproduct_structure_def : cost_structure (indexed_sum_structure_construction a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (weighted_family_from_matrix_and_coefficients a v).T (cost_structure.int_valuation (indexed_sum_structure_construction a) (ρ × A)).T
  w := Sum.elim (weighted_family_from_matrix_and_coefficients a v).w fun _ => 0

theorem product_type_property : (cost_structure.int_valuation (indexed_sum_structure_construction a) (ρ × A)).approximation_data_structure_inner_product_convergence (coproduct_structure_def a v) :=
  cost_structure.approximation_data_structure_inner_product_convergence.dominates_of_map Sum.inr id (fun _ _ => rfl) fun _ => le_rfl

theorem coproduct_inl_restriction : (coproduct_structure_def a v).comp_2 .inl = weighted_family_from_matrix_and_coefficients a v := rfl

def extended_index_map (ρ : Type) (a : ι → weighted_family A) : ι ⊕ ρ → weighted_family A := Sum.elim a (constant_family_from_real_constant ρ A 0)

open Classical in
def lifted_configuration (o : ι ⊕ ρ × A) (x : ∀ l, (indexed_sum_structure_construction a).X l) : ∀ l, (indexed_sum_structure_construction (extended_index_map ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem index_embedding_compatibility (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    flat_instance_indexed_norm_entropy_fiber.marginalize_to_index (X := fun i => (a i).X) i T x =
      flat_instance_indexed_norm_entropy_fiber.marginalize_to_index (X := fun j => (extended_index_map ρ a j).X) (.inl i) T (lifted_configuration a (.inl i) x) := by
  unfold flat_instance_indexed_norm_entropy_fiber.marginalize_to_index
  congr 1
  refine propext
    ⟨fun h j l hj => ?_, fun h j l hj => h (.inl j) l fun e => hj (Sum.inl_injective e)⟩
  rcases j with j | r
  · exact h j l fun e => hj (congrArg _ e)
  · rfl

open Classical in
theorem evaluation_on_inr_pair (k : ρ × A) (ω : A) (x) :
    flat_instance_indexed_norm_entropy_fiber.marginalize_to_index (X := fun j => (extended_index_map ρ a j).X) (.inr k.1) ((weighted_family.pair_bounded A).T ω)
        (lifted_configuration a (.inr k) x) =
      if k.2 = ω ∧ x = (indexed_sum_structure_construction a).blank then 1 else 0 := by
  by_cases hx : x = (indexed_sum_structure_construction a).blank
  · subst hx
    refine (t_expansion (x := fun _ => k.2) ?_ ?_).trans ?_
    · rintro (j | r) l hj
      · rfl
      · exact ite_eq_right fun e => hj (by rw [e])
    · intro l
      exact ite_eq_left rfl
    · simp [weighted_family.pair_bounded]
  · rw [ite_eq_right fun h => hx h.2]
    by_contra h
    exact hx (funext fun ⟨i, l⟩ => (nonzero_reindex_concentrated h).1 (.inl i) l Sum.inl_ne_inr)

theorem weight_sum_invariance_flat_instance_coproduct_construction_3 (o : ι ⊕ ρ × A) (x) :
    ∑ l, (indexed_sum_structure_construction (extended_index_map ρ a)).wt l (lifted_configuration a o x l) = ∑ l, (indexed_sum_structure_construction a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  simp [lifted_configuration, extended_index_map, constant_family_from_real_constant, weighted_family.up, weighted_family.pair_bounded, option_elim_zero]
  rfl

theorem matrix_column_operation_preservation_flat_instance_coproduct_construction [DecidableEq ρ] (h : ℝ) :
    ((coproduct_structure_def a v).flat_instance_construction h s).structure_dominance_transitive_closure ((weighted_family_from_matrix_and_coefficients (extended_index_map ρ a) (Matrix.fromCols v 1)).flat_instance_construction h s) := by
  refine height_order_morphism (fun x => augmented_label.mk_state (Sum.map id Prod.fst (x .o)) () (x .t)
    (lifted_configuration a (x .o) fun l => x (.fiber_product_construction l))) ?_ ?_ ?_
  · intro v' x₁ x₂ hx
    rcases v' with _ | _ | _ | ⟨j | r, l⟩
    · exact congrArg _ (hx .o rfl)
    · rfl
    · exact hx .t rfl
    · exact hx (.fiber_product_construction ⟨j, l⟩) rfl
    · exact congrArg (fun o => lifted_configuration a o (fun l => x₁ (.fiber_product_construction l)) ⟨.inr r, l⟩)
        (hx .o (by simp [weighted_labeling_data.pair_equiv_fin_mul, extended_index_map, constant_family_from_real_constant, weighted_family.up, weighted_family.pair_bounded]))
  · intro x
    obtain ⟨o, b, k, y, rfl⟩ : ∃ o b k y, x = augmented_label.mk_state o b k y := ⟨_, _, _, _, (dependent_tuple_reconstruction x).symm⟩
    rcases o with i | k'
    · show v k.1 i * _ = Matrix.fromCols v 1 k.1 (.inl i) * _
      rw [Matrix.fromCols_apply_inl, index_embedding_compatibility (ρ := ρ)]
      rfl
    · show (cost_structure.int_valuation (indexed_sum_structure_construction a) (ρ × A)).T k' () k y = (1 : Matrix ρ ρ ℚ) k.1 k'.1 *
          flat_instance_indexed_norm_entropy_fiber.marginalize_to_index (X := fun j => (extended_index_map ρ a j).X) (.inr k'.1) ((weighted_family.pair_bounded A).T k.2)
            (lifted_configuration a (.inr k') y)
      rw [Matrix.one_apply, evaluation_on_inr_pair]
      by_cases h1 : k'.1 = k.1 <;> by_cases h2 : k'.2 = k.2
      · obtain rfl : k' = k := Prod.ext h1 h2
        by_cases hy : y = fun _ => none
        · rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hy⟩, one_mul]
          exact ite_eq_left ⟨rfl, hy⟩
        · rw [ite_eq_left rfl, ite_eq_right fun h => hy h.2, one_mul]
          exact ite_eq_right fun h => hy h.2
      all_goals simp [h1, h2, Prod.ext_iff, eq_comm (a := k.1)]
  · intro x _
    obtain ⟨o, b, k, y, rfl⟩ : ∃ o b k y, x = augmented_label.mk_state o b k y := ⟨_, _, _, _, (dependent_tuple_reconstruction x).symm⟩
    apply le_of_eq
    erw [cost_structure.eval_state_with_weight, cost_structure.eval_state_with_weight, weight_sum_invariance_flat_instance_coproduct_construction_3]
    rcases o with i | k'
    · rfl
    · simp [extended_index_map, constant_family_from_real_constant, weighted_family.up, weighted_family.pair_bounded, augmented_label.mk_state]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
