module

public import Proofs.exponential_monotone_bounds

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
open Flat (eval_subst_valuation)

variable {a b : flat_instance_indexed_norm_entropy_fiber}

theorem local_to_global_product_factorization_flat_instance_coproduct_construction_3 {𝕜 J : Type} [CommMonoid 𝕜] [Fintype J] (a b : flat_instance_indexed_norm_entropy_fiber) (q : J → euclidean_plane)
    (A : J → (∀ v, a.X v) → (∀ v, b.X v) → 𝕜)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) →
      (∀ v, b.y v = q j → x₁' v = x₂' v) → A j x₁ x₁' = A j x₂ x₂') :
    ∃ S : pairing_structure 𝕜 a.X b.X a.y b.y, ∀ x x', ∏ z, S.A z x x' = ∏ j, A j x x' := by
  classical
  let P : Finset euclidean_plane := univ.image a.y ∪ univ.image b.y ∪ univ.image q
  let g : J → P := fun j => ⟨q j, by simp [P]⟩
  refine ⟨⟨P, Subtype.val, fun v => ⟨a.y v, by simp [P]⟩, fun v => ⟨b.y v, by simp [P]⟩,
    fun _ => rfl, fun _ => rfl, fun z x x' => ∏ j with g j = z, A j x x', ?_⟩,
    fun x x' => prod_fiberwise _ g _⟩
  intro z x₁ x₂ x₁' x₂' h h'
  refine prod_congr rfl fun j hj => loc j _ _ _ _ (fun v boolean_component_weight => h v ?_) fun v boolean_component_weight => h' v ?_ <;>
    exact (Subtype.ext boolean_component_weight).trans (mem_filter.1 hj).2

theorem local_factorization_implies_morphism {J : Type} [Fintype J] (q : J → euclidean_plane)
    (A : J → (∀ v, a.X v) → (∀ v, b.X v) → ℚ)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) →
      (∀ v, b.y v = q j → x₁' v = x₂' v) → A j x₁ x₁' = A j x₂ x₂')
    (hT : ∀ x, a.T x = ∑ x', (∏ j, A j x x') * b.T x')
    (hw : ∀ x x', b.T x' ≠ 0 → ∏ j, A j x x' ≠ 0 → a.step_integral x ≤ b.step_integral x') : a.field_lifting_and_implicit_function b := by
  obtain ⟨S, hS⟩ := local_to_global_product_factorization_flat_instance_coproduct_construction_3 a b q A loc
  exact ⟨S, fun x => by simp_rw [hS]; exact hT x,
    fun x x' hb hz => hw x x' hb (hS x x' ▸ prod_ne_zero_iff.2 fun z _ => hz z)⟩

def Loc (a b : flat_instance_indexed_norm_entropy_fiber) (r : (∀ v, a.X v) → ∀ v, b.X v) : Prop :=
  ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → r x₁ v' = r x₂ v'

open Classical in
private lemma prod_ite_eq' {V R : Type} [Fintype V] [CommMonoidWithZero R] {X : V → Type}
    (x y : ∀ v, X v) (f : V → R) :
    ∏ v, (if x v = y v then f v else 0) = if x = y then ∏ v, f v else 0 := by
  split_ifs with h
  · simp [h]
  · obtain ⟨v, boolean_component_weight⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ v) (ite_eq_right boolean_component_weight)

open Classical in
theorem height_order_morphism (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r)
    (hT : ∀ x, a.T x = b.T (r x)) (hw : ∀ x, a.T x ≠ 0 → a.step_integral x ≤ b.step_integral (r x)) : a.structure_dominance_transitive_closure b := by
  refine .single (local_factorization_implies_morphism b.y (fun v x x' => if r x v = x' v then 1 else 0)
    (fun j _ _ _ _ h h' => by rw [hr j _ _ h, h' j rfl]) (fun x => ?_) fun x x' hb h => ?_)
  · simp [prod_ite_eq', ite_mul, hT]
  · obtain rfl : r x = x' := by_contra fun e => h (by rw [prod_ite_eq', ite_eq_right e])
    exact hw x (hT x ▸ hb)

open Classical in
theorem push_eval_reverse (m : (∀ v, b.X v) → ∀ v, a.X v) (hm : Loc b a m)
    (inj : ∀ x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → m x₁ = m x₂ → x₁ = x₂)
    (hT : ∀ x, b.T x ≠ 0 → a.T (m x) = b.T x)
    (curry_factorizes_through_a : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ m x' = x)
    (hw : ∀ x, b.T x ≠ 0 → a.step_integral (m x) ≤ b.step_integral x) : a.structure_dominance_transitive_closure b := by
  refine .single (local_factorization_implies_morphism a.y (fun v x x' => if x v = m x' v then 1 else 0)
    (fun j _ _ _ _ h h' => by rw [h j rfl, hm j _ _ h']) (fun x => ?_) fun x x' hb h => ?_)
  · simp only [prod_ite_eq', prod_const_one, ite_mul, one_mul, zero_mul]
    by_cases ha : a.T x = 0
    · refine ha.trans (sum_eq_zero fun x' _ => ?_).symm
      split_ifs with e
      · by_contra hb; exact hb (by rw [← hT x' hb, ← e, ha])
      · rfl
    obtain ⟨x', hb, rfl⟩ := curry_factorizes_through_a x ha
    rw [sum_eq_single x' (fun x'' _ kernel_nonzero_2 => ?_) (by simp), ite_eq_left rfl, hT x' hb]
    split_ifs with e
    · by_contra hb'; exact kernel_nonzero_2 (inj _ _ hb' hb e.symm)
    · rfl
  · obtain rfl : x = m x' := by_contra fun e => h (by rw [prod_ite_eq', ite_eq_right e])
    exact hw x' hb

theorem bijective_local_map_implies_iso (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r) (inj : Function.Injective r)
    (hT : ∀ x, a.T x = b.T (r x)) (curry_factorizes_through_a : ∀ x', b.T x' ≠ 0 → ∃ x, r x = x')
    (hw : ∀ x, a.T x ≠ 0 → a.step_integral x = b.step_integral (r x)) : a.structure_dominance_transitive_closure b ∧ b.structure_dominance_transitive_closure a :=
  ⟨height_order_morphism r hr hT fun x h => (hw x h).le,
    push_eval_reverse r hr (fun _ _ _ _ e => inj e) (fun x h => (hT x).symm)
      (fun x' h => (curry_factorizes_through_a x' h).imp fun x e => ⟨by rw [hT, e]; exact h, e⟩)
      fun x h => (hw x h).ge⟩

open Classical in
theorem restriction_to_degree_preserves_morphism (a : flat_instance_indexed_norm_entropy_fiber) (g : ∀ v, a.X v → ℕ) (e : ℕ)
    (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.flat_set_T fun x => if ∑ v, g v (x v) = e then a.T x else 0).divisibility_relation a := by
  obtain ⟨S, hS⟩ := local_to_global_product_factorization_flat_instance_coproduct_construction_3 (a.flat_set_T fun x => if ∑ v, g v (x v) = e then a.T x else 0) a a.y
    (fun v x x' => if x' v = x v then (Polynomial.X : Polynomial ℚ) ^ g v (x v) else 0)
    fun j _ _ _ _ h h' => by rw [h j rfl, h' j rfl]
  refine ⟨S, e, fun (x : ∀ v, a.X v) i hi => ?_, fun (x x' : ∀ v, a.X v) hb hz => ?_⟩
  · simp only [hS x, prod_ite_eq', flat_instance_indexed_norm_entropy_fiber.flat_set_T, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      prod_pow_eq_pow_sum, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases ha : a.T x = 0
    · simp [ha]
    have := h x ha
    split_ifs <;> first | rfl | (exfalso; omega) | simp
  · have := hS x x' ▸ prod_ne_zero_iff.2 fun z _ => hz z
    simp only [prod_ite_eq'] at this
    obtain rfl : x' = x := by_contra fun e => this (ite_eq_right e)
    exact le_rfl

section marginalize_to_index
variable {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (L i)] [∀ i l, Fintype (X i l)] {i : ι} {T : (∀ l, X i l) → ℚ}
  {z : ∀ p : Σ i, L i, Option (X p.1 p.2)}

theorem t_expansion {x : ∀ l, X i l} (h : ∀ j l, j ≠ i → z ⟨j, l⟩ = none)
    (hx : ∀ l, z ⟨i, l⟩ = some (x l)) : flat_instance_indexed_norm_entropy_fiber.marginalize_to_index i T z = T x := by
  classical
  rw [flat_instance_indexed_norm_entropy_fiber.marginalize_to_index, ite_eq_left h,
    sum_eq_single x (fun x' _ kernel_nonzero_2 => ite_eq_right fun h' => kernel_nonzero_2 ?_) (by simp), ite_eq_left hx]
  exact funext fun l => Option.some_injective _ ((h' l).symm.trans (hx l))

theorem nonzero_reindex_concentrated (h : flat_instance_indexed_norm_entropy_fiber.marginalize_to_index i T z ≠ 0) :
    (∀ j l, j ≠ i → z ⟨j, l⟩ = none) ∧ ∃ x, (∀ l, z ⟨i, l⟩ = some (x l)) ∧ T x ≠ 0 := by
  classical
  rw [flat_instance_indexed_norm_entropy_fiber.marginalize_to_index] at h
  split_ifs at h with h0
  · obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨h0, x, ite_ne_right_iff.1 hx⟩
  · exact absurd rfl h

end marginalize_to_index

section linear_bound_with_coefficient_C
variable {V : Type} [Fintype V]

theorem dist_bounded_by_diameter (y : V → euclidean_plane) (u v : V) : dist (y u) (y v) ≤ eval_subst_valuation y := by
  rw [eq_range]
  exact dist_le_diameter_indexed_norm_entropy_fiber_3 (Set.finite_range y).isBounded ⟨u, rfl⟩ ⟨v, rfl⟩

theorem dist_fin_two_interval {s t : ℝ} (h : s ≤ t) : dist (!₂[0, s] : euclidean_plane) !₂[0, t] = t - s := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 h)]

theorem scale_zero_id : (!₂[0, 0] : euclidean_plane) = 0 := by
  simp

theorem dist_zero_point_eq_t {t : ℝ} (h : 0 ≤ t) : dist (0 : euclidean_plane) !₂[0, t] = t := by
  rw [← scale_zero_id, dist_fin_two_interval h, sub_zero]

theorem length_bound_via_segments (y : V → euclidean_plane) {s R : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R ∨ ∃ τ ∈ Set.Icc 0 s, y v = !₂[0, τ]) : eval_subst_valuation y ≤ s + Real.pi * R := by
  have hb : Bornology.IsBounded ({0, !₂[0, s]} : Set euclidean_plane) := (Set.toFinite _).isBounded
  have h0 : (0 : euclidean_plane) ∈ convexHull ℝ {0, !₂[0, s]} := subset_convexHull ℝ _ (by simp)
  have hK : mean_width (convexHull ℝ {0, !₂[0, s]}) = s := by
    rw [convex_hull_eq hb, ← Matrix.range_cons_cons_empty (0 : euclidean_plane) !₂[0, s] ![], ← eq_range,
      length_two_points, dist_zero_point_eq_t hs]
  rw [eq_range, ← hK]
  refine diameter_approx_bound_indexed_norm_entropy_fiber_3 (isBounded_convexHull.2 hb) hR ?_
  rintro _ ⟨v, rfl⟩
  rcases h v with hn | ⟨τ, ⟨nonneg_on_rationals, h_tendsto_5⟩, he⟩
  · exact ⟨0, h0, by rwa [dist_zero_right]⟩
  refine ⟨y v, ?_, by rwa [dist_self]⟩
  rcases hs.eq_or_lt with rfl | hpos
  · rw [he, le_antisymm h_tendsto_5 nonneg_on_rationals]; exact subset_convexHull ℝ _ (by simp)
  have : y v = (τ / s) • !₂[0, s] := by
    rw [he]; ext i; fin_cases i <;> simp [hpos.ne']
  rw [this]
  exact (convex_convexHull ℝ _).smul_mem_of_zero_mem h0 (subset_convexHull ℝ _ (by simp))
    ⟨div_nonneg nonneg_on_rationals hs, (div_le_one hpos).2 h_tendsto_5⟩

end linear_bound_with_coefficient_C
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
