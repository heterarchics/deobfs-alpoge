module

public import Proofs.flat_instance_energy_weight

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
open flat_instance_indexed_norm_entropy_fiber
variable {a b : flat_instance_indexed_norm_entropy_fiber}

theorem entropy_transfer_inequality {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [∀ v, Fintype (Y v)] (F : Flat) (o : V) {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → euclidean_plane)
    (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (h : polynomial_interpolation_condition_entropy_decomposition_determinant_2 A e S T) (h0 : S ≠ 0) (hT : T ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} {c : ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) →
      ∑ v, ws v (x v) ≤ ∑ v, wt v (z v) + c) :
    (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y).sup_valuation_ratio S ws ≤ (entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y).sup_valuation_ratio T wt + c := by
  have hsum (z : ∀ v, Y v) : ∑ v, (wt v (z v) + if v = o then c else 0) = ∑ v, wt v (z v) + c := by
    simp [sum_add_distrib]
  refine (entropy_comparison_via_polynomial F.tovaluation_class_entropy_decomposition_determinant_2 y A e h h0 (wt := fun v a => wt v a + if v = o then c else 0)
    fun x z hz hA => ?_).trans ((entropy_structure_instance F.tovaluation_class_entropy_decomposition_determinant_2 y).entropy_weight_monotonicity hT fun z _ => (hsum z).le)
  rw [hsum]
  exact hw x z hz hA

section section_start_10
variable {K V V' : Type} {X : V → Type} {X' : V' → Type} {y : V → euclidean_plane} {y' : V' → euclidean_plane} (S : local_coupling K X X' y y')

open Classical in
def sign_type_from_embedding [Zero K] [One K] (x₀ : ∀ v, X' v) (o : Option S.Z) (α : ∀ v, X v) (β : ∀ v, X' v) : K :=
  if ∀ v, some (S.p' v) ≠ o → β v = x₀ v then o.elim 1 fun z => S.A z α β else 0

open Classical in
def lift_to_QD (x₀ x' : ∀ v, X' v) (o : Option S.Z) (v : V') : X' v := if some (S.p' v) = o then x' v else x₀ v

theorem update_at_option_at_match (x₀ x' : ∀ v, X' v) (v : V') : lift_to_QD S x₀ x' (some (S.p' v)) v = x' v := ite_eq_left rfl

theorem eta_factors_through_update [Zero K] [One K] {x₀ : ∀ v, X' v} {ζ : Option S.Z → ∀ v, X v} {η : Option S.Z → ∀ v, X' v}
    (h : ∀ o, sign_type_from_embedding S x₀ o (ζ o) (η o) ≠ 0) : η = lift_to_QD S x₀ fun v => η (some (S.p' v)) v := by
  classical
  funext o v
  unfold lift_to_QD
  split_ifs with boolean_component_weight
  · rw [← boolean_component_weight]
  · exact (ite_ne_right_iff.1 (h o)).1 v boolean_component_weight

theorem elim_option [Zero K] [One K] (x₀ x' : ∀ v, X' v) (ζ : Option S.Z → ∀ v, X v) (o : Option S.Z) :
    sign_type_from_embedding S x₀ o (ζ o) (lift_to_QD S x₀ x' o) = o.elim 1 fun z => S.A z (fun v => ζ (some (S.p v)) v) x' := by
  have h : ∀ v, some (S.p' v) ≠ o → lift_to_QD S x₀ x' o v = x₀ v := fun v boolean_component_weight => ite_eq_right boolean_component_weight
  rw [sign_type_from_embedding, ite_eq_left h]
  rcases o with _ | z
  · rfl
  · exact S.loc z _ _ _ _ (fun v boolean_component_weight => by rw [boolean_component_weight]) fun v boolean_component_weight => by rw [← boolean_component_weight, update_at_option_at_match]

theorem sum_product_swap_option [CommSemiring K] [Fintype V'] [DecidableEq V'] [DecidableEq S.Z] [∀ v, Fintype (X' v)]
    (x₀ : ∀ v, X' v) (ζ : Option S.Z → ∀ v, X v) (t : (∀ v, X' v) → K) :
    ∑ η : Option S.Z → ∀ v, X' v, (∏ o, sign_type_from_embedding S x₀ o (ζ o) (η o)) * t (fun v => η (some (S.p' v)) v) =
      ∑ x', (∏ z, S.A z (fun v => ζ (some (S.p v)) v) x') * t x' := by
  refine (Fintype.sum_of_injective (lift_to_QD S x₀) (fun x₁ x₂ h => funext fun v => ?_) _ _ (fun η hη => ?_)
    fun x' => ?_).symm
  · rw [← update_at_option_at_match S x₀ x₁, h, update_at_option_at_match]
  · obtain ⟨o, ho⟩ := not_forall.1 fun h => hη ⟨_, (eta_factors_through_update S (ζ := ζ) h).symm⟩
    rw [prod_eq_zero (mem_univ o) (not_not.1 ho), zero_mul]
  · simp only [elim_option, update_at_option_at_match, Fintype.prod_option, Option.elim, one_mul]
end section_start_10

theorem filtered_ring_structure_witt_verschiebung_filtration.ne_zero_of_equiv (h : a.filtered_ring_structure_witt_verschiebung_filtration b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  obtain ⟨S, e, hT, -⟩ := h
  intro hb
  refine h0 (funext fun x => ?_)
  simpa [hb] using (hT x e le_rfl).symm

theorem filtered_ring_structure_witt_verschiebung_filtration.counting_at_N_bound (F : Flat) (h : a.filtered_ring_structure_witt_verschiebung_filtration b) (h0 : a.T ≠ 0) : a.flat_energy F ≤ b.flat_energy F := by
  classical
  have hb := filtered_ring_structure_witt_verschiebung_filtration.ne_zero_of_equiv h h0
  obtain ⟨S, e, hT, hw⟩ := h
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hb
  let y : Option S.Z → euclidean_plane := fun o => o.elim 0 S.place
  have ha' := entropy_pushforward F.tovaluation_class_entropy_decomposition_determinant_2 (fun v => some (S.p v)) h0 y a.wt
  have hb' := entropy_pushforward F.tovaluation_class_entropy_decomposition_determinant_2 (fun v => some (S.p' v)) hb y b.wt
  rw [show (y ∘ fun v => some (S.p v)) = a.y from funext fun v => (S.hp v).symm] at ha'
  rw [show (y ∘ fun v => some (S.p' v)) = b.y from funext fun v => (S.hp' v).symm] at hb'
  have last_component_2 {V : Type} [Fintype V] {X : V → Type} (p : V → Option S.Z) (w : ∀ v, X v → ℝ)
      (ζ : Option S.Z → ∀ v, X v) : ∑ o, ∑ v with p v = o, w v (ζ o v) = ∑ v, w v (ζ (p v) v) := by
    rw [← sum_fiberwise univ p]
    exact sum_congr rfl fun o _ => sum_congr rfl fun v boolean_component_weight => by rw [(mem_filter.1 boolean_component_weight).2]
  have key := entropy_transfer_inequality F none y (sign_type_from_embedding S x₀) e
    (S := push (fun v => some (S.p v)) a.T) (T := push (fun v => some (S.p' v)) b.T)
    (fun ζ i hi => by
      have := hT (fun v => ζ (some (S.p v)) v) i hi
      rw [← sum_product_swap_option S x₀ ζ fun x' => Polynomial.C (b.T x')] at this
      exact this)
    (push_nonzero h0 _) (push_nonzero hb _)
    (ws := fun o α => ∑ v with some (S.p v) = o, a.wt v (α v))
    (wt := fun o β => ∑ v with some (S.p' v) = o, b.wt v (β v)) (c := b.kronecker_delta_index - a.kronecker_delta_index) fun ζ η hη hA => by
      have := hw (fun v => ζ (some (S.p v)) v) _ hη fun z => by
        have hz := hA (some z)
        rw [eta_factors_through_update S hA, elim_option] at hz
        exact hz
      rw [last_component_2, last_component_2]
      unfold step_integral at this
      linarith
  rw [ha', hb'] at key
  unfold flat_energy
  linarith

theorem field_lifting_and_implicit_function.dual_vector_sum_formula (h : a.field_lifting_and_implicit_function b) : a.filtered_ring_structure_witt_verschiebung_filtration b := by
  obtain ⟨S, hT, hw⟩ := h
  refine ⟨{ S with
    A := fun z x x' => Polynomial.C (S.A z x x')
    loc := fun z _ _ _ _ h h' => congrArg _ (S.loc z _ _ _ _ h h') }, 0, fun x i hi => ?_,
    fun x x' hx' hA => hw x x' hx' fun z hz => hA z (by simp [hz])⟩
  obtain rfl := Nat.le_zero.1 hi
  simp only [← map_prod, ← map_mul, ← map_sum, Polynomial.coeff_C_zero, hT x, ite_true]

theorem structure_dominance_transitive_closure.ne_zero_of_equiv (h : a.structure_dominance_transitive_closure b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ h ih => exact filtered_ring_structure_witt_verschiebung_filtration.ne_zero_of_equiv (field_lifting_and_implicit_function.dual_vector_sum_formula h) ih

theorem structure_dominance_transitive_closure.counting_at_N_bound (F : Flat) (h : a.structure_dominance_transitive_closure b) (h0 : a.T ≠ 0) : a.flat_energy F ≤ b.flat_energy F := by
  induction h with
  | refl => exact le_rfl
  | tail h₁ h ih => exact ih.trans (filtered_ring_structure_witt_verschiebung_filtration.counting_at_N_bound F (field_lifting_and_implicit_function.dual_vector_sum_formula h) (structure_dominance_transitive_closure.ne_zero_of_equiv h₁ h0))

theorem field_lifting_and_implicit_function.counting_at_N_bound (F : Flat) (h : a.field_lifting_and_implicit_function b) (h0 : a.T ≠ 0) : a.flat_energy F ≤ b.flat_energy F := filtered_ring_structure_witt_verschiebung_filtration.counting_at_N_bound F (field_lifting_and_implicit_function.dual_vector_sum_formula h) h0

theorem field_lifting_and_implicit_function.ne_zero_of_equiv (h : a.field_lifting_and_implicit_function b) (h0 : a.T ≠ 0) : b.T ≠ 0 := filtered_ring_structure_witt_verschiebung_filtration.ne_zero_of_equiv (field_lifting_and_implicit_function.dual_vector_sum_formula h) h0

theorem field_lifting_and_implicit_function.criterion (S : local_coupling Prop a.X b.X a.y b.y)
    (hT : ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x') → a.T x = b.T x' ∧ a.step_integral x ≤ b.step_integral x')
    (huniq : ∀ x x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → (∀ z, S.A z x x₁) → (∀ z, S.A z x x₂) → x₁ = x₂)
    (hex : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x') : a.field_lifting_and_implicit_function b := by
  classical
  refine ⟨{ S with
    A := fun z x x' => if S.A z x x' then 1 else 0
    loc := fun z _ _ _ _ h h' => by rw [S.loc z _ _ _ _ h h'] }, fun x => ?_,
    fun x x' hx' hA => (hT x x' hx' fun z => (ite_ne_right_iff.1 (hA z)).1).2⟩
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  by_cases h : ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x'
  · obtain ⟨x', hx', hA⟩ := h
    rw [sum_eq_single x' (fun x₂ _ kernel_nonzero => ?_) (by simp), ite_eq_left hA, (hT x x' hx' hA).1]
    by_contra h2
    obtain ⟨h3, h4⟩ := ite_ne_right_iff.1 h2
    exact kernel_nonzero (huniq x _ _ h4 hx' h3 hA)
  · rw [not_not.1 fun hx => h (hex x hx)]
    exact (sum_eq_zero fun x' _ => not_not.1 fun h2 =>
      h ⟨x', (ite_ne_right_iff.1 h2).2, (ite_ne_right_iff.1 h2).1⟩).symm

theorem field_lifting_and_implicit_function.entailment_intro (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.step_integral z ≤ b.step_integral fun v => r v (z (h v))) : a.field_lifting_and_implicit_function b := by
  classical
  have hA (x : ∀ v, a.X v) (x' : ∀ v, b.X v) :
      ∏ u, (f u (x u) * if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0) =
        if x' = fun v => r v (x (h v)) then ∏ u, f u (x u) else 0 := by
    rw [prod_mul_distrib, Fintype.prod_boole, mul_ite, mul_one, mul_zero]
    exact if_congr ⟨fun H => funext fun v => H _ v rfl, fun H _ v _ => congrFun H v⟩ rfl rfl
  refine ⟨⟨a.V, a.y, id, h, fun _ => rfl, hy,
    fun u x x' => f u (x u) * if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0,
    fun u x₁ x₂ x₁' x₂' h₁ h₂ => ?_⟩, fun x => ?_, fun x x' hx' kernel_nonzero => ?_⟩
  · rw [h₁ u rfl]
    congr 1
    exact if_congr (forall₂_congr fun v boolean_component_weight => by rw [h₂ v boolean_component_weight, h₁ _ boolean_component_weight]) rfl rfl
  · simp only [hA, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, hT x]
  · obtain ⟨rfl, h2⟩ := ite_ne_right_iff.1 (hA x x' ▸ prod_ne_zero_iff.2 fun u _ => kernel_nonzero u)
    exact hw x (hT x ▸ mul_ne_zero h2 hx')

theorem field_lifting_and_implicit_function.via_predicate_support (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (p : ∀ v, a.X v → Prop)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, (∀ v, p v (z v)) → a.T z = b.T fun v => r v (z (h v)))
    (h0 : ∀ z, a.T z ≠ 0 → ∀ v, p v (z v))
    (hw : ∀ z, a.T z ≠ 0 → a.step_integral z ≤ b.step_integral fun v => r v (z (h v))) : a.field_lifting_and_implicit_function b := by
  classical
  refine field_lifting_and_implicit_function.entailment_intro h hy (fun v x => if p v x then 1 else 0) r (fun z => ?_) hw
  rw [Fintype.prod_boole]
  split_ifs with hz
  · rw [one_mul, hT z hz]
  · rw [zero_mul]
    exact not_not.1 fun hx => hz (h0 z hx)

theorem mul_expectation (a b : flat_instance_indexed_norm_entropy_fiber) (z : ∀ v, (a.mul b).X v) :
    (a.mul b).step_integral z = a.step_integral (fun v => z (.inl v)) + b.step_integral fun v => z (.inr v) := by
  have : (a.mul b).step_integral z = ∑ v : a.V ⊕ b.V, (a.mul b).wt v (z v) + (a.kronecker_delta_index + b.kronecker_delta_index) := rfl
  rw [this, Fintype.sum_sum_type]
  simp only [step_integral, mul]
  ring

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_fiber_sigma
