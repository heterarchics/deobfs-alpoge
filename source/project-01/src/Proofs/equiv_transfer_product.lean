module

public import Proofs.augmented_fiber_lifting

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.augmented_fiber_approximation
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  {D : mesh_data B}

theorem equiv_transfer_exists (t : data_structure_indexed_norm_entropy_fiber D Z' W') {S : smooth_nonvanishing_theta_structure B Z' W' V X'} {T : smooth_nonvanishing_theta_structure B Z W V X} (e : Z' ≃ Z)
    (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) :
    ∃ t' : data_structure_indexed_norm_entropy_fiber D Z W, (∀ b, t'.entropy_weight b = t.entropy_weight b) ∧ (∀ i, t'.defect_quantity i = t.defect_quantity i) ∧
      approximation_data_structure_inner_product_convergence (t.conditional_sum_over_fiber S) (t'.conditional_sum_over_fiber T) := by
  let t' : data_structure_indexed_norm_entropy_fiber D Z W :=
    { bounded_mv_polynomial_norm := t.bounded_mv_polynomial_norm, data_structure_height_bounds_and_theta_series_approximation := t.data_structure_height_bounds_and_theta_series_approximation, Dc := t.Dc, η := t.η
      u := fun b l z => k (t.u b l (e.symm z))
      θ := fun b l z => t.θ b l (e.symm z) }
  let r : ∀ p, sum_type_family X' t.combined_index_type_entropy_partition_weight p → sum_type_family X t'.combined_index_type_entropy_partition_weight p := fun p => match p with
    | .inl v => g v
    | .inr _ => id
  refine ⟨t', fun _ => rfl, fun _ => rfl, approximation_data_structure_inner_product_convergence.sub' r fun x => ?_⟩
  refine sum_congr rfl fun l _ => if_congr Iff.rfl (congrArg _ ?_) rfl
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => ?_
  simp only [h, t', r, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
  rfl

variable {bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation : Type} {Dc : D.J → Type} [Fintype bounded_mv_polynomial_norm] [Nonempty bounded_mv_polynomial_norm] [Fintype data_structure_height_bounds_and_theta_series_approximation] [Nonempty data_structure_height_bounds_and_theta_series_approximation]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)] {n : ℕ}

def local_data_update (l : B → Fin n → bounded_mv_polynomial_norm) (x : ∀ p, Fin n → augmented_fiber_type D bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation Dc X p) : ∀ p, Fin n → augmented_fiber_type D bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation Dc X p
  | .inl p => x (.inl p)
  | .inr j => fun i => (l (D.edge_node j) i, x (.inl (.inr (.inr (.inl j)))) i, x (.inl (.inr (.inr (.inr j)))) i)

open Classical in
theorem chain_map_evaluation (T : smooth_nonvanishing_theta_structure B Z W V X) (z : B → Fin n → Z × bounded_mv_polynomial_norm) (w : B → Fin n → W)
    (x : ∀ p, Fin n → augmented_fiber_type D bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation Dc X p) : (blowup_sequence_term D bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation Dc T).power_sum_product_bound n z w x =
      if x = local_data_update (fun b i => (z b i).2) x ∧
          ∀ a, D.mesh_data_map a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2 then
        T.power_sum_product_bound n (fun b i => (z b i).1) w fun v => x (.inl (.inl v)) else 0 := by
  simp only [smooth_nonvanishing_theta_structure.power_sum_product_bound, blowup_sequence_term, Fintype.prod_ite_zero]
  refine ite_congr (propext ⟨fun h => ⟨funext ?_, fun a ha => funext fun i => (h i).1 a ha⟩,
    fun h i => ⟨fun a ha => congrFun (h.2 a ha) i, fun j => congrFun (congrFun h.1 (.inr j)) i⟩⟩)
    (fun _ => rfl) fun _ => rfl
  rintro (p | j)
  · rfl
  · exact funext fun i => (h i).2 j

open Classical in
def product_structure_construction (u : B → (Fin n → Z × bounded_mv_polynomial_norm) → Fin n → W) (θ : B → (Fin n → Z × bounded_mv_polynomial_norm) → ℚ)
    (φ : D.J → (∀ p, Fin n → augmented_fiber_type D bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation Dc X p) → ℚ) (x₀ : ∀ p, Fin n → augmented_fiber_type D bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation Dc X p) :
    data_structure_indexed_norm_entropy_fiber D (Fin n → Z) (Fin n → W) where
  bounded_mv_polynomial_norm := Fin n → bounded_mv_polynomial_norm
  data_structure_height_bounds_and_theta_series_approximation := Fin n → data_structure_height_bounds_and_theta_series_approximation
  Dc j := Fin n → Dc j
  u b l z := u b fun i => (z i, l i)
  θ b l z := θ b fun i => (z i, l i)
  η j l c m := φ j (Function.update x₀ (.inr j) fun i => (l i, c i, m i))

def identity_witness_for_product (u : B → (Fin n → Z × bounded_mv_polynomial_norm) → Fin n → W) (θ : B → (Fin n → Z × bounded_mv_polynomial_norm) → ℚ)
    (φ : D.J → (∀ p, Fin n → augmented_fiber_type D bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation Dc X p) → ℚ) (x₀ : ∀ p, Fin n → augmented_fiber_type D bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation Dc X p) :
    ∀ p, (Fin n → augmented_fiber_type D bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation Dc X (.inl p)) → sum_type_family (fun v => Fin n → X v) (product_structure_construction u θ φ x₀).combined_index_type_entropy_partition_weight p
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr (.inl _)) => id
  | .inr (.inr (.inr _)) => id

def pair_swap_equiv : (B → Fin n → bounded_mv_polynomial_norm) × (B → Fin n → Z) ≃ (B → Fin n → Z × bounded_mv_polynomial_norm) where
  toFun p b i := (p.2 b i, p.1 b i)
  invFun z := (fun b i => (z b i).2, fun b i => (z b i).1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem ite_sum_distribute {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (f : ι → ℚ) :
    (if c then ∑ z, f z else 0) = ∑ z, if c then f z else 0 := by
  split_ifs <;> simp

theorem evaluation_compatibility_under_map_augmented_fiber_approximation {P₀ : Type} (T : smooth_nonvanishing_theta_structure B Z W V X) (pl : V ⊕ D.A ⊕ D.J ⊕ D.J → P₀)
    (u : B → (Fin n → Z × bounded_mv_polynomial_norm) → Fin n → W) (θ : B → (Fin n → Z × bounded_mv_polynomial_norm) → ℚ)
    {φ : D.J → (∀ p, Fin n → augmented_fiber_type D bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation Dc X p) → ℚ} (hφ : weighted_sum_independence_2 (Sum.map pl id) φ)
    (x₀ x : ∀ p, Fin n → augmented_fiber_type D bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation Dc X p) :
    weighted_sum_partial_trace (Sum.map pl id) φ (((blowup_sequence_term D bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation Dc T).power_sum_product_bound n).disjunction_bound_unification u θ) x =
      (product_structure_construction u θ φ x₀).conditional_sum_over_fiber (T.power_sum_product_bound n) fun p => identity_witness_for_product u θ φ x₀ p (x (.inl p)) := by
  classical
  have germ_weighted_count : ∀ (l : B → Fin n → bounded_mv_polynomial_norm) (x' : ∀ p, Fin n → augmented_fiber_type D bounded_mv_polynomial_norm data_structure_height_bounds_and_theta_series_approximation Dc X p),
      (∀ p, (Sum.map pl id p).isLeft → x' p = x p) → x' = local_data_update l x' → x' = local_data_update l x := fun l x' h1 h2 => by
    have h3 : ∀ p, x' (.inl p) = x (.inl p) := fun p => h1 _ rfl
    rw [h2]
    funext p
    rcases p with p | j
    · exact h3 p
    · simp only [local_data_update, h3]
  have hnew : ∀ (l : B → Fin n → bounded_mv_polynomial_norm) p, (Sum.map pl id p).isLeft → local_data_update l x p = x p := fun l p hp => by
    rcases p with p | j
    · rfl
    · simp at hp
  have hφ' : ∀ (l : B → Fin n → bounded_mv_polynomial_norm) j, φ j (local_data_update l x) = (product_structure_construction u θ φ x₀).η j (l (D.edge_node j))
      (x (.inl (.inr (.inr (.inl j))))) (x (.inl (.inr (.inr (.inr j))))) := fun l j => hφ j _ _ fun p hp => by
    rcases p with p | j'
    · simp at hp
    · obtain rfl : j' = j := by simpa using hp
      rw [Function.update_self]
      rfl
  simp only [weighted_sum_partial_trace, smooth_nonvanishing_theta_structure.disjunction_bound_unification, mul_sum, data_structure_indexed_norm_entropy_fiber.conditional_sum_over_fiber]
  simp only [ite_sum_distribute]
  rw [sum_comm, ← (pair_swap_equiv (B := B) (Z := Z) (bounded_mv_polynomial_norm := bounded_mv_polynomial_norm) (n := n)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (local_data_update l x) _ (by simp), ite_eq_left (hnew l), chain_map_evaluation, mul_ite, mul_ite, mul_zero, mul_zero]
  · refine @if_ctx_congr _ _ _ _ (_) _ _ _ _ ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩ (fun _ => ?_) fun _ => rfl
    · funext p
      rcases p with p | j <;> rfl
    · rw [prod_congr rfl fun j _ => hφ' l j]
      rfl
  · intro x' _ hx
    split_ifs with h1
    · rw [chain_map_evaluation, ite_eq_right fun h => hx (germ_weighted_count l x' h1 h.1), mul_zero, mul_zero]
    · rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.augmented_fiber_approximation
