module

public import Proofs.flat_energy_exponential

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
open Flat (eval_subst_valuation)

variable {a b : flat_instance_indexed_norm_entropy_fiber}

theorem local_to_global_product_factorization_flat_instance_coproduct_construction_2 {𝕜 J : Type} [CommMonoid 𝕜] [Fintype J] (a b : flat_instance_indexed_norm_entropy_fiber) (q : J → euclidean_plane)
    (A : J → (∀ v, a.X v) → (∀ v, b.X v) → 𝕜)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) → (∀ v, b.y v = q j → x₁' v = x₂' v) →
      A j x₁ x₁' = A j x₂ x₂') :
    ∃ S : local_coupling 𝕜 a.X b.X a.y b.y, ∀ x x', ∏ z, S.A z x x' = ∏ j, A j x x' := by
  classical
  let P : Finset euclidean_plane := univ.image a.y ∪ univ.image b.y ∪ univ.image q
  let q' : J → P := fun j => ⟨q j, by simp [P]⟩
  refine ⟨{ Z := P
            place := Subtype.val
            p := fun v => ⟨a.y v, by simp [P]⟩
            p' := fun v => ⟨b.y v, by simp [P]⟩
            hp := fun _ => rfl
            hp' := fun _ => rfl
            A := fun z x x' => ∏ j with q' j = z, A j x x'
            loc := fun z x₁ x₂ x₁' x₂' h h' => prod_congr rfl fun j hj => ?_ }, fun x x' => ?_⟩
  · have hj' : q' j = z := (mem_filter.1 hj).2
    exact loc j _ _ _ _ (fun v boolean_component_weight => h v (hj' ▸ Subtype.ext boolean_component_weight)) fun v boolean_component_weight => h' v (hj' ▸ Subtype.ext boolean_component_weight)
  · exact prod_fiberwise univ q' _

theorem transfer_via_local_forms {J : Type} [Fintype J] (q : J → euclidean_plane) (A : J → (∀ v, a.X v) → (∀ v, b.X v) → ℚ)
    (loc : ∀ j x₁ x₂ x₁' x₂', (∀ v, a.y v = q j → x₁ v = x₂ v) → (∀ v, b.y v = q j → x₁' v = x₂' v) →
      A j x₁ x₁' = A j x₂ x₂')
    (hT : ∀ x, a.T x = ∑ x', (∏ j, A j x x') * b.T x')
    (hw : ∀ x x', b.T x' ≠ 0 → ∏ j, A j x x' ≠ 0 → a.step_integral x ≤ b.step_integral x') : a.field_lifting_and_implicit_function b := by
  obtain ⟨S, hS⟩ := local_to_global_product_factorization_flat_instance_coproduct_construction_2 a b q A loc
  refine ⟨S, fun x => by simp only [hS, hT x], fun x x' h h' => hw x x' h ?_⟩
  rw [← hS]
  exact prod_ne_zero_iff.2 fun z _ => h' z

def Loc (a b : flat_instance_indexed_norm_entropy_fiber) (r : (∀ v, a.X v) → ∀ v, b.X v) : Prop :=
  ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → r x₁ v' = r x₂ v'

theorem witness_criterion (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r) (hT : ∀ x, a.T x = b.T (r x))
    (hw : ∀ x, a.T x ≠ 0 → a.step_integral x ≤ b.step_integral (r x)) : a.structure_dominance_transitive_closure b := by
  classical
  have key : ∀ x x', (∏ v, if x' v = r x v then (1 : ℚ) else 0) = if x' = r x then 1 else 0 := fun x x' => by
    rw [prod_ite_zero]; simp [funext_iff]
  refine flat_instance_indexed_norm_entropy_fiber.field_lifting_and_implicit_function.mapped_sub (transfer_via_local_forms b.y (fun v x x' => if x' v = r x v then 1 else 0) ?_ ?_ ?_)
  · intro v x₁ x₂ x₁' x₂' h h'
    rw [hr v x₁ x₂ h, h' v rfl]
  · intro x
    simp [key, hT]
  · intro x x' h h'
    obtain rfl : x' = r x := by simpa [key] using h'
    exact hw x (hT x ▸ h)

theorem tensor_push_val_eqn_b (m : (∀ v, b.X v) → ∀ v, a.X v) (hm : Loc b a m)
    (inj : ∀ x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → m x₁ = m x₂ → x₁ = x₂) (hT : ∀ x, b.T x ≠ 0 → a.T (m x) = b.T x)
    (surjective_cover : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ m x' = x) (hw : ∀ x, b.T x ≠ 0 → a.step_integral (m x) ≤ b.step_integral x) :
    a.structure_dominance_transitive_closure b := by
  classical
  have key : ∀ x x', (∏ v, if x v = m x' v then (1 : ℚ) else 0) = if x = m x' then 1 else 0 := fun x x' => by
    rw [prod_ite_zero]; simp [funext_iff]
  refine flat_instance_indexed_norm_entropy_fiber.field_lifting_and_implicit_function.mapped_sub (transfer_via_local_forms a.y (fun v x x' => if x v = m x' v then 1 else 0) ?_ ?_ ?_)
  · intro v x₁ x₂ x₁' x₂' h h'
    rw [hm v x₁' x₂' h', h v rfl]
  · intro x
    simp only [key]
    by_cases hx : ∃ x', b.T x' ≠ 0 ∧ m x' = x
    · obtain ⟨x', hx', rfl⟩ := hx
      rw [sum_eq_single x', ite_eq_left rfl, one_mul, hT x' hx']
      · intro x'' _ kernel_nonzero
        by_cases h0 : b.T x'' = 0
        · rw [h0, mul_zero]
        · rw [ite_eq_right fun e => kernel_nonzero (inj _ _ h0 hx' e.symm), zero_mul]
      · simp
    · rw [not_not.1 fun h => hx (surjective_cover x h)]
      refine (sum_eq_zero fun x' _ => ?_).symm
      by_cases h0 : b.T x' = 0
      · rw [h0, mul_zero]
      · rw [ite_eq_right fun e => hx ⟨x', h0, e.symm⟩, zero_mul]
  · intro x x' h h'
    obtain rfl : x = m x' := by simpa [key] using h'
    exact hw x' h

theorem local_bijection_implies_symmetric_relation (r : (∀ v, a.X v) → ∀ v, b.X v) (hr : Loc a b r) (inj : Function.Injective r)
    (hT : ∀ x, a.T x = b.T (r x)) (surjective_cover : ∀ x', b.T x' ≠ 0 → ∃ x, r x = x')
    (hw : ∀ x, a.T x ≠ 0 → a.step_integral x = b.step_integral (r x)) : a.structure_dominance_transitive_closure b ∧ b.structure_dominance_transitive_closure a := by
  refine ⟨witness_criterion r hr hT fun x h => (hw x h).le, tensor_push_val_eqn_b r hr (fun _ _ _ _ e => inj e)
    (fun x _ => (hT x).symm) (fun x' h => ?_) fun x h => (hw x h).ge⟩
  obtain ⟨x, rfl⟩ := surjective_cover x' h
  exact ⟨x, hT x ▸ h, rfl⟩

theorem degree_truncation_preserves_property (a : flat_instance_indexed_norm_entropy_fiber) (g : ∀ v, a.X v → ℕ) (e : ℕ) (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.flat_set_T fun x => if ∑ v, g v (x v) = e then a.T x else 0).filtered_ring_structure_witt_verschiebung_filtration a := by
  classical
  have key : ∀ x x' : ∀ v, a.X v, (∏ v, if x' v = x v then (Polynomial.X : Polynomial ℚ) ^ g v (x v) else 0) =
      if x' = x then Polynomial.X ^ ∑ v, g v (x v) else 0 := fun x x' => by
    rw [prod_ite_zero, prod_pow_eq_pow_sum]; simp [funext_iff]
  obtain ⟨S, hS⟩ := local_to_global_product_factorization_flat_instance_coproduct_construction_2 a a a.y
    (fun v x x' => if x' v = x v then (Polynomial.X : Polynomial ℚ) ^ g v (x v) else 0)
    fun v x₁ x₂ x₁' x₂' h h' => by rw [h v rfl, h' v rfl]
  simp only [key] at hS
  refine ⟨S, e, fun (x : ∀ v, a.X v) i hi => ?_, fun (x : ∀ v, a.X v) x' _ h' => ?_⟩
  · change (∑ x', (∏ z, S.A z x x') * Polynomial.C (a.T x')).coeff i =
      if i = e then (if ∑ v, g v (x v) = e then a.T x else 0) else 0
    simp only [hS, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases h0 : a.T x = 0
    · simp [h0]
    · have := h x h0
      split_ifs <;> first | omega | simp
  · have h1 : ∏ z, S.A z x x' ≠ 0 := prod_ne_zero_iff.2 fun z (_ : z ∈ univ) => h' z
    rw [hS] at h1
    obtain rfl : x' = x := (ite_ne_right_iff.1 h1).1
    exact le_rfl

section conditional_sum_over_fiber
variable {ι : Type} {L : ι → Type} {X : ∀ i, L i → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
  [∀ i l, Fintype (X i l)] {i : ι} {T : (∀ l, X i l) → ℚ} {z : ∀ p : Σ i, L i, Option (X p.1 p.2)}

theorem eval_composition_law {x : ∀ l, X i l} (h : ∀ j l, j ≠ i → z ⟨j, l⟩ = none) (hx : ∀ l, z ⟨i, l⟩ = some (x l)) :
    flat_instance_indexed_norm_entropy_fiber.conditional_sum_over_fiber i T z = T x := by
  classical
  rw [flat_instance_indexed_norm_entropy_fiber.conditional_sum_over_fiber, ite_eq_left h, sum_eq_single x, ite_eq_left hx]
  · intro x' _ kernel_nonzero
    exact ite_eq_right fun h' => kernel_nonzero (funext fun l => Option.some_injective _ ((h' l).symm.trans (hx l)))
  · simp

theorem nonzero_embedding_characterization (h : flat_instance_indexed_norm_entropy_fiber.conditional_sum_over_fiber i T z ≠ 0) :
    (∀ j l, j ≠ i → z ⟨j, l⟩ = none) ∧ ∃ x, (∀ l, z ⟨i, l⟩ = some (x l)) ∧ T x ≠ 0 := by
  classical
  rw [flat_instance_indexed_norm_entropy_fiber.conditional_sum_over_fiber] at h
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h2
  exact ⟨h1, x, ite_ne_right_iff.1 hx⟩

end conditional_sum_over_fiber

section def_nu_bounds
variable {V : Type} [Fintype V]

theorem dist_bounded_by_diameter (y : V → euclidean_plane) (u v : V) : dist (y u) (y v) ≤ eval_subst_valuation y := by
  rw [schmidt_bound_equals_mean_width_of_range]
  exact dist_le_diameter_indexed_norm_entropy_fiber_2 (Set.finite_range y).isBounded ⟨u, rfl⟩ ⟨v, rfl⟩

theorem dist_interval_endpoints {s t : ℝ} (h : s ≤ t) : dist (!₂[0, s] : euclidean_plane) !₂[0, t] = t - s := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.2 h)]

theorem scale_zero_id : (!₂[0, 0] : euclidean_plane) = 0 := by
  ext i
  fin_cases i <;> rfl

theorem dist_zero_point_eq_t {t : ℝ} (h : 0 ≤ t) : dist (0 : euclidean_plane) !₂[0, t] = t := by
  rw [← scale_zero_id, dist_interval_endpoints h, sub_zero]

theorem length_bound_via_parameterized_points (y : V → euclidean_plane) {s R : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R ∨ ∃ τ ∈ Set.Icc 0 s, y v = !₂[0, τ]) : eval_subst_valuation y ≤ s + Real.pi * R := by
  have hb : Bornology.IsBounded (Set.range ![(0 : euclidean_plane), !₂[0, s]]) := (Set.finite_range _).isBounded
  have h1 : mean_width (convexHull ℝ (Set.range ![(0 : euclidean_plane), !₂[0, s]])) = s := by
    rw [diameter_convex_hull_eq hb, ← schmidt_bound_equals_mean_width_of_range, length_two_points, dist_zero_point_eq_t hs]
  have h0 : (0 : euclidean_plane) ∈ convexHull ℝ (Set.range ![(0 : euclidean_plane), !₂[0, s]]) := subset_convexHull _ _ ⟨0, rfl⟩
  have ht : (!₂[0, s] : euclidean_plane) ∈ convexHull ℝ (Set.range ![(0 : euclidean_plane), !₂[0, s]]) := subset_convexHull _ _ ⟨1, rfl⟩
  rw [schmidt_bound_equals_mean_width_of_range]
  refine (diameter_approx_bound_indexed_norm_entropy_fiber_2 (isBounded_convexHull.2 hb) hR ?_).trans_eq (by rw [h1])
  rintro _ ⟨v, rfl⟩
  rcases h v with boolean_component_weight | ⟨τ, hτ, boolean_component_weight⟩
  · exact ⟨0, h0, by rwa [dist_zero_right]⟩
  · refine ⟨y v, ?_, by rwa [dist_self]⟩
    rcases hs.eq_or_lt with rfl | hs'
    · rw [boolean_component_weight, le_antisymm hτ.2 hτ.1]
      exact ht
    · have := (convex_convexHull ℝ _).smul_mem_of_zero_mem h0 ht (t := τ / s)
        ⟨div_nonneg hτ.1 hs, div_le_one_of_le₀ hτ.2 hs⟩
      convert this using 1
      rw [boolean_component_weight]
      ext i
      fin_cases i <;> simp [hs'.ne']

end def_nu_bounds
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction
