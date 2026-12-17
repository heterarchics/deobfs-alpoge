module

public import Proofs.option_space_probability
import Proofs.extension_entropy_bounds
import Proofs.support_function_geometry

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
open Flat (eval_subst_valuation)

def negation_vector (δ : ℝ) : euclidean_plane := !₂[-δ, 0]

def shifted_pair_vectors (δ : ℝ) : Fin 2 → euclidean_plane := ![negation_vector δ, negation_vector δ + !₂[0, 1]]

def zero_and_unit_vectors : Fin 2 → euclidean_plane := ![0, 0 + !₂[0, 1]]

private theorem zero_unit_vector_simplification : zero_and_unit_vectors = ![0, !₂[0, 1]] := by rw [zero_and_unit_vectors, zero_add]

private theorem shifted_pair_expansion (δ : ℝ) : shifted_pair_vectors δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  simp only [shifted_pair_vectors, negation_vector]
  congr 2
  ext i
  fin_cases i <;> simp

private theorem measure_difference_equals_delta_private {δ : ℝ} (hδ : 0 ≤ δ) : eval_subst_valuation (Sum.elim zero_and_unit_vectors (shifted_pair_vectors δ)) - eval_subst_valuation zero_and_unit_vectors = δ := by
  have h0 : (0 : euclidean_plane) = !₂[0, 0] := by
    ext i
    fin_cases i <;> simp
  have hr : Set.range (Sum.elim zero_and_unit_vectors (shifted_pair_vectors δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0, 1]] := by
    rw [Set.Sum.elim_range, zero_unit_vector_simplification, shifted_pair_expansion, h0]
    ext p
    simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    tauto
  rw [length_range_invariant _ _ hr, length_trapezoid_tour (by linarith) (by linarith) zero_le_one, zero_unit_vector_simplification, length_two_points,
    dist_zero_left, support_function_geometry.norm_eq_sqrt_sum_sq]
  simp
  ring

private theorem potential_increase_lower_bound {V : Type} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) (y : V → euclidean_plane) {u v : V} (hu : y u = 0)
    (boolean_component_weight : y v = 0 + !₂[0, 1]) (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ eval_subst_valuation (Sum.elim y (shifted_pair_vectors δ)) - eval_subst_valuation y := by
  have : Nonempty V := ⟨u⟩
  rw [zero_add] at boolean_component_weight
  conv_lhs => rw [← measure_difference_equals_delta_private hδ]
  simp only [schmidt_bound_equals_mean_width_of_range]
  refine support_function_geometry.width_difference_monotone (support_function_geometry.range_is_bounded _) (support_function_geometry.range_is_bounded _) (support_function_geometry.range_is_bounded _)
    (support_function_geometry.range_is_bounded _) fun θ => ?_
  have hmono : support_function_set (Set.range y) θ ≤ support_function_set (Set.range (Sum.elim y (shifted_pair_vectors δ))) θ :=
    support_function_geometry.support_of_range_le_uniform_bound fun w => support_function_geometry.support_le_sup_of_range (Sum.elim y (shifted_pair_vectors δ)) (.inl w) θ
  have h_edge_surj : support_function_set (Set.range zero_and_unit_vectors) θ = max (support_function_theta θ 0) (support_function_theta θ !₂[0, 1]) := by rw [zero_unit_vector_simplification, support_function_geometry.support_of_pair]
  rcases le_total 0 (Real.cos θ) with hc | hc
  · have : support_function_set (Set.range (Sum.elim zero_and_unit_vectors (shifted_pair_vectors δ))) θ ≤ support_function_set (Set.range zero_and_unit_vectors) θ := by
      refine support_function_geometry.support_of_range_le_uniform_bound ?_
      rintro (i | i)
      · exact support_function_geometry.support_le_sup_of_range zero_and_unit_vectors i θ
      · rw [h_edge_surj, shifted_pair_expansion]
        have hneg := mul_nonneg hδ hc
        fin_cases i <;> exact support_function_geometry.support_point_bound_by_origin_and_height (by simpa using hneg) (by simp) (by simp)
    linarith
  · have h1 : support_function_set (Set.range y) θ ≤ support_function_set (Set.range zero_and_unit_vectors) θ := h_edge_surj ▸ support_function_geometry.support_of_range_le_uniform_bound fun w =>
      support_function_geometry.support_point_bound_by_origin_and_height (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2
    have h2 : support_function_set (Set.range (Sum.elim zero_and_unit_vectors (shifted_pair_vectors δ))) θ ≤ support_function_set (Set.range (Sum.elim y (shifted_pair_vectors δ))) θ := by
      refine support_function_geometry.support_of_range_le_uniform_bound ?_
      rintro (i | i)
      · rw [zero_unit_vector_simplification]
        fin_cases i
        exacts [hu ▸ support_function_geometry.support_le_sup_of_range (Sum.elim y (shifted_pair_vectors δ)) (.inl u) θ,
          boolean_component_weight ▸ support_function_geometry.support_le_sup_of_range (Sum.elim y (shifted_pair_vectors δ)) (.inl v) θ]
      · exact support_function_geometry.support_le_sup_of_range (Sum.elim y (shifted_pair_vectors δ)) (.inr i) θ
    linarith

private theorem potential_shift_on_unit_type {δ : ℝ} (hδ : 0 ≤ δ) (t : euclidean_plane) :
    eval_subst_valuation (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => negation_vector δ + t) - eval_subst_valuation (fun _ : Unit => 0 + t) = δ := by
  have hr : Set.range (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => negation_vector δ + t) = Set.range ![0 + t, negation_vector δ + t] := by
    rw [Set.Sum.elim_range, Set.range_const, Set.range_const, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty]
  rw [length_range_invariant _ _ hr, length_two_points, length_constant_map_zero, dist_add_right, dist_zero_left, support_function_geometry.norm_eq_sqrt_sum_sq]
  simp [negation_vector, Real.sqrt_sq hδ]

private theorem zero_in_segment_symmetrized_configurations_2 {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (0 : euclidean_plane) ∈ segment ℝ (negation_vector δ) !₂[x, 0] := by
  have hpos : 0 < x + δ := by linarith
  refine ⟨x / (x + δ), δ / (x + δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i
  fin_cases i
  · simp [negation_vector]; ring
  · simp [negation_vector]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

def embed_single_coord (x : Fin q → ℝ) (r : Fin q) : euclidean_plane := !₂[x r, 0]

abbrev weighted_potential_configuration (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : euclidean_plane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : flat_instance_indexed_norm_entropy_fiber :=
  onepoint_action 1 (fun k => option_space_construction n p₀ (embed_single_coord (z k)) (d k)) (fun i => option_space_construction n p₀ (embed_single_coord (x i)) (c i)) m

abbrev weighted_configuration_indexing (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : euclidean_plane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × dyadic_partition_structure n → ∀ v, (weighted_potential_configuration n m p₀ z d x c).X v :=
  double_sum_selection_function 1 m (fun k => option_space_sample_fn p₀ (embed_single_coord (z k)) (d k)) fun i => option_space_sample_fn p₀ (embed_single_coord (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem weighted_configuration_satisfies_constraint (p₀ : euclidean_plane) : t_is_supported_on_phi_image (weighted_potential_configuration n m p₀ z d x c) (fun σ => m σ.1.1 σ.1.2) (weighted_configuration_indexing n m p₀ z d x c) :=
  double_sum_selection_satisfies_property 1 m (fun _ => option_space_is_probability _ _ _) fun _ => option_space_is_probability _ _ _

theorem weighted_configuration_value_formula (p₀ : euclidean_plane) (σ) : (weighted_potential_configuration n m p₀ z d x c).step_integral (weighted_configuration_indexing n m p₀ z d x c σ) =
    d σ.1.1 + c σ.1.2 - 1 * Real.log (Fintype.card (dyadic_partition_structure n)) := by
  rw [double_sum_selection_value, option_space_cost_equals_c, option_space_cost_equals_c]

private theorem potential_map_congruence {A : Type} {a : ι → weighted_family A} (ψ : ∀ i, A → ∀ l, (a i).X l) {i i' : ι} {ω ω' : A}
    (hi : i = i') (hω : ω = ω') (l) : product_section a ψ (i, ω) l = product_section a ψ (i', ω') l := by rw [hi, hω]

abbrev shifted_weighted_configuration (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : flat_instance_indexed_norm_entropy_fiber :=
  ext (weighted_potential_configuration n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (weighted_configuration_indexing n m 0 z d x c) Prod.snd (shifted_pair_vectors δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (dyadic_partition_structure n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

theorem exponential_moment_lower_bound {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ} (hG : 0 < G) :
    (weighted_potential_configuration n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (dyadic_partition_structure n)) / G) ≤
      (shifted_weighted_configuration n m δ z d x c).ex F G := by
  have hC := t_is_supported_on_phi_image.ext_entropy_lower_bound F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (μ := fun σ : κ × ι => m σ.1 σ.2)
    (weighted_configuration_satisfies_constraint (n := n) m z d x c 0) ?_ ?_ (.inr none)
    ((double_sum_fiber_property 1 m (approximation_step_frobenius_approximation_convergence := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2)
    (shifted_pair_vectors δ) hG
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 F G _)) hC
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)) hG.le
    refine potential_increase_lower_bound hδ _ (u := .inr none) (v := .inl none) rfl rfl ?_
    have top : ∀ p : euclidean_plane, 0 ≤ p 0 → p 1 = 0 → let p' : euclidean_plane := p + !₂[0, 1]; 0 ≤ p' 0 ∧ 0 ≤ p' 1 ∧ p' 1 ≤ 1 :=
      fun p h0 h1 => by simp [h0, h1]
    have low : ∀ p : euclidean_plane, 0 ≤ p 0 → p 1 = 0 → 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := fun p h0 h1 => by simp [h0, h1]
    rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩)
    exacts [top 0 le_rfl rfl, top 0 le_rfl rfl, top _ (hz k r) rfl, low 0 le_rfl rfl, low 0 le_rfl rfl,
      low _ (hx i r) rfl]
  · have hg : ∀ (g : ∀ r, Equiv.Perm (Fin (n r))) (p : Fin q → euclidean_plane) (c : ℝ) l (ω ω' : dyadic_partition_structure n),
        option_space_sample_fn 0 p c ω l = option_space_sample_fn 0 p c ω' l → option_space_sample_fn 0 p c (g • ω) l = option_space_sample_fn 0 p c (g • ω') l := by
      rintro g p c (_ | r) ω ω' h
      exacts [congrArg (g • · : dyadic_partition_structure n → dyadic_partition_structure n) h, congrArg (g r) h]
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ σ' h
    · exact h
    · exact lookup_transfer_under_equivalence (ψ := fun k ω => option_space_sample_fn (n := n) 0 (embed_single_coord (z k)) (d k) (g • ω))
        (ψ' := fun k => option_space_sample_fn (n := n) 0 (embed_single_coord (z k)) (d k)) (j := k) (s := (σ.1.1, σ.2)) (s' := (σ'.1.1, σ'.2))
        (hg g _ _ l) h
    · exact h
    · exact lookup_transfer_under_equivalence (ψ := fun i ω => option_space_sample_fn (n := n) 0 (embed_single_coord (x i)) (c i) (g • ω))
        (ψ' := fun i => option_space_sample_fn (n := n) 0 (embed_single_coord (x i)) (c i)) (j := i) (s := (σ.1.2, σ.2)) (s' := (σ'.1.2, σ'.2))
        (hg g _ _ l) h
  · have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ {X : Type} (o o' : Option X), o.elim (0 : ℝ) (fun _ => 0) = o'.elim 0 fun _ => 0 := by
      rintro X (_ | _) (_ | _) <;> rfl
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ
    exacts [rfl, house_zero_eq_zero_house_function_and_theta_polynomials _ _, rfl, house_zero_eq_zero_house_function_and_theta_polynomials _ _]

theorem exponential_moment_upper_bound [Nonempty (dyadic_partition_structure n)] {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (shifted_weighted_configuration n m δ z d x c).ex F G ≤
      (weighted_potential_configuration n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (dyadic_partition_structure n)) / G) := by
  have h := (weighted_configuration_satisfies_constraint (n := n) m z d x c 0).ext_entropy_upper_bound F Prod.snd zero_and_unit_vectors ?_ (shifted_pair_vectors δ) hG
  · rwa [measure_difference_equals_delta_private hδ] at h
  · intro u
    fin_cases u
    · exact (double_sum_fiber_property 1 m (approximation_step_frobenius_approximation_convergence := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2
    · exact (fiberwise_constant_implies_equality 1 m (approximation_step_frobenius_approximation_convergence := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2

abbrev symmetrized_potential_element (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : weighted_family (dyadic_partition_structure n) :=
  (option_space_construction n (negation_vector δ) (embed_single_coord x) c).tensor_preserves (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0

abbrev symmetrized_potential_indexing (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : dyadic_partition_structure n → ∀ l, (symmetrized_potential_element n δ x c).X l :=
  extended_section (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (option_space_sample_fn (negation_vector δ) (embed_single_coord x) c)

theorem symmetrized_potential_constraint [Nonempty (dyadic_partition_structure n)] {δ : ℝ} (hδ : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r) (c : ℝ) :
    (symmetrized_potential_element n δ x c).refinement_with_convex_hull_condition (option_space_construction n (negation_vector δ) (embed_single_coord x) c) := by
  obtain ⟨omega_singleton⟩ := ‹Nonempty (dyadic_partition_structure n)›
  refine ⟨Fin q, inferInstance, _, inferInstance, _, _, weighted_family.structure_dominance_transitive_closure.Le_refl _, fun r => ⟨{none, some r},
    Option.rec (fun ω => ω r) fun r' v => Function.update omega_singleton r' v r, ?_, fun ω y hy => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (zero_in_segment_symmetrized_configurations_2 hδ (hx r))
    exacts [⟨none, .inl rfl, rfl⟩, ⟨some r, .inr rfl, rfl⟩]
  · obtain rfl := (option_space_is_probability _ _ _).eq hy
    rintro _ (rfl | rfl)
    exacts [rfl, Function.update_self r _ omega_singleton]

theorem shifted_exponent_bound_upper [Nonempty (dyadic_partition_structure n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (shifted_weighted_configuration n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (weighted_potential_configuration n m (negation_vector δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  let χ := fun k => symmetrized_potential_indexing n δ (z k) (d k - e)
  let ψ := fun i => symmetrized_potential_indexing n δ (x i) (c i - e)
  let χ₀ := fun k => option_space_sample_fn (n := n) 0 (embed_single_coord (z k)) (d k)
  let h_iso_2 := fun i => option_space_sample_fn (n := n) 0 (embed_single_coord (x i)) (c i)
  have hM := double_sum_selection_satisfies_property 1 m (χ := χ) (ψ := ψ) (fun _ => (option_space_is_probability _ _ _).tensor_preserves _ _ _)
    fun _ => (option_space_is_probability _ _ _).tensor_preserves _ _ _
  refine ((ext_satisfies_predicate _ _).ex_upper_bound_probabilistic_independence_bounds_2 hM ?_ (fun σ => ?_) F hG).trans (mul_le_mul_of_nonneg_left
    (matrix_entropy_monotone_indexed_norm_entropy_fiber_2 F hG (fun k => symmetrized_potential_constraint hδ (hz k) _) (fun i => symmetrized_potential_constraint hδ (hx i) _) m)
    (Real.exp_nonneg _))
  · rintro (((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) | u)
    · exact fun _ _ h => h (.inl none) rfl
    · intro σ σ' h
      have hk : σ.1.1 = σ'.1.1 := h (.inl none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (lookup_injectivity (ψ := χ) (h (.inl (some ⟨σ.1.1, .inr r⟩)) rfl)).2
      exact potential_map_congruence χ₀ hk hω (some ⟨k, none⟩)
    · exact fun _ _ h => lookup_transfer_under_equivalence (ψ := χ₀) (ψ' := χ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inl (some ⟨k, .inl (some r)⟩)) rfl)
    · exact fun _ _ h => h (.inr none) rfl
    · intro σ σ' h
      have hi : σ.1.2 = σ'.1.2 := h (.inr none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (lookup_injectivity (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inr r⟩)) rfl)).2
      exact potential_map_congruence h_iso_2 hi hω (some ⟨i, none⟩)
    · exact fun _ _ h => lookup_transfer_under_equivalence (ψ := h_iso_2) (ψ' := ψ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inr (some ⟨i, .inl (some r)⟩)) rfl)
    · fin_cases u
      · exact fun σ _ h => (lookup_injectivity (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inl none⟩)) rfl)).2
      · exact fun σ _ h => (lookup_injectivity (ψ := χ) (h (.inl (some ⟨σ.1.1, .inl none⟩)) rfl)).2
  · rw [ext_eval, weighted_configuration_value_formula, double_sum_selection_value, tensor_projection, tensor_projection, option_space_cost_equals_c, option_space_cost_equals_c]
    linarith

theorem shifted_exponent_bound_lower {δ : ℝ} (hδ : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (weighted_potential_configuration n m (negation_vector δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((shifted_weighted_configuration n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let χ₀ := fun k => option_space_sample_fn (n := n) 0 (embed_single_coord (z k)) (d k)
  let h_iso_2 := fun i => option_space_sample_fn (n := n) 0 (embed_single_coord (x i)) (c i)
  let χ := fun k => option_space_sample_fn (n := n) (negation_vector δ) (embed_single_coord (z k)) (d k - e)
  let ψ := fun i => option_space_sample_fn (n := n) (negation_vector δ) (embed_single_coord (x i)) (c i - e)
  have h₁ := ext_satisfies_predicate (μ := fun σ => m σ.1.1 σ.1.2) (φ := weighted_configuration_indexing n m 0 z d x c) Prod.snd (shifted_pair_vectors δ)
  have h₂ := ext_satisfies_predicate (μ := fun σ => m σ.1.1 σ.1.2)
    (φ := ext_index_map _ (fun σ => m σ.1.1 σ.1.2) (weighted_configuration_indexing n m 0 z d x c) Prod.snd (shifted_pair_vectors δ))
    (fun σ => some σ.1.2) fun _ : Unit => negation_vector δ + 0
  have t₂ := h₁.ext_entropy_upper_bound F (fun σ => some σ.1.2) (fun _ : Unit => 0 + 0)
    (fun _ _ _ h => congrArg some (h (.inl (.inr none)) (add_zero 0).symm)) (fun _ : Unit => negation_vector δ + 0) hG
  have t₃ := h₂.ext_entropy_upper_bound F (fun σ => some σ.1.1) (fun _ : Unit => 0 + !₂[0, 1])
    (fun _ _ _ h => congrArg some (h (.inl (.inl (.inl none))) rfl)) (fun _ : Unit => negation_vector δ + !₂[0, 1]) hG
  rw [potential_shift_on_unit_type hδ] at t₂ t₃
  refine ((weighted_configuration_satisfies_constraint m z _ x _ _).ex_upper_bound_probabilistic_independence_bounds_2 (ext_satisfies_predicate _ _) ?_ (fun σ => ?_) F hG).trans
    (mul_le_mul_of_nonneg_left (t₃.trans (mul_le_mul_of_nonneg_right t₂ (Real.exp_nonneg _))) (Real.exp_nonneg _))
  · rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) σ σ' h
    · exact h (.inl (.inl (.inl (.inl none)))) rfl
    · have hk : σ.1.1 = σ'.1.1 := Option.some.inj (h (.inr ()) rfl)
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 1))) rfl
      exact potential_map_congruence χ hk hω (some ⟨k, none⟩)
    · exact lookup_transfer_under_equivalence (ψ := χ) (ψ' := χ₀) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inl (some ⟨k, some r⟩))))) rfl)
    · exact h (.inl (.inl (.inl (.inr none)))) rfl
    · have hi : σ.1.2 = σ'.1.2 := Option.some.inj (h (.inl (.inr ())) (add_zero _))
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 0))) rfl
      exact potential_map_congruence ψ hi hω (some ⟨i, none⟩)
    · exact lookup_transfer_under_equivalence (ψ := ψ) (ψ' := h_iso_2) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inr (some ⟨i, some r⟩))))) rfl)
  · rw [ext_eval, ext_eval, ext_eval, weighted_configuration_value_formula, weighted_configuration_value_formula]
    linarith

theorem shifted_exponent_bound_combined [Nonempty (dyadic_partition_structure n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (dyadic_partition_structure n))
    let L := (weighted_potential_configuration n m (negation_vector δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (weighted_potential_configuration n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card (Option κ))))) ≤ H := by
  intro e L H
  have he : δ * Real.log (Fintype.card (dyadic_partition_structure n)) / 1 = 2 * e / 1 := by simp only [e]; ring
  have h1 := (exponential_moment_lower_bound F (n := n) m z d x c hδ.le hz hx one_pos).trans
    (shifted_exponent_bound_upper F m z d x c hδ hz hx e one_pos)
  have h2 := shifted_exponent_bound_lower F (n := n) m z d x c hδ.le e one_pos
  have h3 := exponential_moment_upper_bound F (n := n) m z d x c hδ.le one_pos
  rw [he] at h1 h3
  refine ⟨le_of_mul_le_mul_right (h1.trans_eq (mul_comm _ _)) (Real.exp_pos _), ?_⟩
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
    (Real.exp_nonneg _)) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans_eq ?_)
  rw [mul_assoc, mul_assoc, mul_left_comm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
