module

public import Proofs.option_space_evaluation
import Proofs.extension_permutation_bounds
import Proofs.support_function_width

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
open Flat (eval_subst_valuation)

def negation_vector (δ : ℝ) : euclidean_plane := !₂[-δ, 0]

def shifted_pair_vectors (δ : ℝ) : Fin 2 → euclidean_plane := ![negation_vector δ, negation_vector δ + !₂[0, 1]]

def zero_and_unit_vectors : Fin 2 → euclidean_plane := ![0, 0 + !₂[0, 1]]

private theorem zero_and_unit_vectors_identity : zero_and_unit_vectors = ![0, !₂[0, 1]] := by
  simp [zero_and_unit_vectors]

private theorem shifted_pair_vectors_identity (δ : ℝ) : shifted_pair_vectors δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shifted_pair_vectors, negation_vector]

private theorem measure_increment_by_delta {δ : ℝ} (hδ : 0 ≤ δ) : eval_subst_valuation (Sum.elim zero_and_unit_vectors (shifted_pair_vectors δ)) - eval_subst_valuation zero_and_unit_vectors = δ :=
    by
  have h : Set.range (Sum.elim zero_and_unit_vectors (shifted_pair_vectors δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0,
      1]] := by
    rw [Set.Sum.elim_range, zero_and_unit_vectors_identity, shifted_pair_vectors_identity]
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty]
    ext p; simp only [Set.mem_union, Set.mem_singleton_iff]
    have : (0 : euclidean_plane) = !₂[0, 0] := by ext i; fin_cases i <;> simp
    rw [this]; tauto
  rw [range_eq_2 _ _ h, perimeter_trapezoid_formula (by linarith) (by linarith) zero_le_one, zero_and_unit_vectors_identity, length_two_points,
    dist_comm, dist_zero_right, support_function_geometry.norm_eq_sqrt_sum_sq]
  simp; ring

private theorem measure_increment_lower_bound_symmetrized_configurations {V : Type} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) (y : V → euclidean_plane) {u v : V} (hu
    : y u = 0)
    (boolean_component_weight : y v = 0 + !₂[0, 1]) (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ eval_subst_valuation (Sum.elim y (shifted_pair_vectors δ)) - eval_subst_valuation y := by
  have : Nonempty V := ⟨u⟩
  have hb : ∀ {W : Type} [Fintype W] (f : W → euclidean_plane), Bornology.IsBounded (Set.range f) :=
    fun f => (Set.finite_range f).isBounded
  refine (measure_increment_by_delta hδ).symm.trans_le ?_
  rw [eq_range, eq_range, eq_range, eq_range]
  refine support_function_geometry.support_function_difference_monotone (hb _) (hb _) (hb _) (hb _) fun θ => ?_
  have hyL : ∀ w, support_function_theta θ (y w) ≤ support_function_set (Set.range (Sum.elim y (shifted_pair_vectors δ))) θ :=
    fun w => support_function_geometry.support_function_ge_support_point (Sum.elim y (shifted_pair_vectors δ)) (Sum.inl w) θ
  rcases le_total 0 (Real.cos θ) with hc | hc
  ·
    have h1 : support_function_set (Set.range (Sum.elim zero_and_unit_vectors (shifted_pair_vectors δ))) θ ≤ support_function_set (Set.range zero_and_unit_vectors) θ := by
      refine support_function_geometry.support_function_le_of_pointwise_bound fun w => ?_
      rcases w with i | i
      · exact support_function_geometry.support_function_ge_support_point _ i θ
      · refine le_trans ?_ (support_function_geometry.support_function_ge_support_point _ i θ)
        rw [zero_and_unit_vectors_identity, shifted_pair_vectors_identity]
        fin_cases i <;> simp [support_function_theta] <;> nlinarith [mul_nonneg hδ hc]
    linarith [support_function_geometry.support_function_le_of_pointwise_bound hyL]
  ·
    have h1 : support_function_set (Set.range (Sum.elim zero_and_unit_vectors (shifted_pair_vectors δ))) θ ≤
        support_function_set (Set.range (Sum.elim y (shifted_pair_vectors δ))) θ := by
      refine support_function_geometry.support_function_le_of_pointwise_bound fun w => ?_
      rcases w with i | i
      · rw [zero_and_unit_vectors_identity]
        fin_cases i
        · simpa [hu] using hyL u
        · simpa [boolean_component_weight] using hyL v
      · exact support_function_geometry.support_function_ge_support_point (Sum.elim y (shifted_pair_vectors δ)) (Sum.inr i) θ
    have h2 : support_function_set (Set.range y) θ ≤ support_function_set (Set.range zero_and_unit_vectors) θ := by
      refine support_function_geometry.support_function_le_of_pointwise_bound fun w => ?_
      rw [zero_and_unit_vectors_identity, support_function_geometry.support_function_pair]
      exact support_function_geometry.projection_bounded_by_segment_endpoints (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1
        (hy w).2.2
    linarith

private theorem unit_measure_increment {δ : ℝ} (hδ : 0 ≤ δ) {t t' : euclidean_plane} (h : t' = negation_vector δ + t) :
    eval_subst_valuation (Sum.elim (fun _ : Unit => t) fun _ : Unit => t') - eval_subst_valuation (fun _ : Unit => t) = δ := by
  have hr : Set.range (Sum.elim (fun _ : Unit => t) fun _ : Unit => t') = Set.range ![t, t'] := by
    simp [Set.Sum.elim_range, Matrix.range_cons, Set.union_comm]
  rw [range_eq_2 _ _ hr, length_two_points, constant_zero_indexed_norm_entropy_fiber, h, add_comm, dist_self_add_right,
    support_function_geometry.norm_eq_sqrt_sum_sq]
  simp [negation_vector, Real.sqrt_sq hδ]

private theorem zero_in_segment_symmetrized_configurations_3 {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (0 : euclidean_plane) ∈ segment ℝ (negation_vector δ) !₂[x, 0] := by
  have hp : 0 < x + δ := by linarith
  refine ⟨x / (x + δ), δ / (x + δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i; fin_cases i
  · simp [negation_vector]; field_simp; ring
  · simp [negation_vector]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

def embed_single_coord (x : Fin q → ℝ) (r : Fin q) : euclidean_plane := !₂[x r, 0]

abbrev construct_flat_instance_from_indexed_system (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : euclidean_plane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : flat_instance_indexed_norm_entropy_fiber :=
  onepoint_action 1 (fun k => option_space_construction n p₀ (embed_single_coord (z k)) (d k)) (fun i => option_space_construction n p₀ (embed_single_coord (x i)) (c i)) m

abbrev construct_indexed_family_symmetrized_configurations (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : euclidean_plane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι
    → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × dyadic_partition_structure n → ∀ v, (construct_flat_instance_from_indexed_system n m p₀ z d x c).X v :=
  double_sum_selection_function 1 m (fun k => option_rec_extension p₀ (embed_single_coord (z k)) (d k)) fun i => option_rec_extension p₀ (embed_single_coord (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem constructed_object_satisfies_property_symmetrized_configurations (p₀ : euclidean_plane) : t_is_supported_on_phi_image (construct_flat_instance_from_indexed_system n m p₀ z d x c) (fun σ => m σ.1.1 σ.1.2) (construct_indexed_family_symmetrized_configurations n m p₀
    z d x c) :=
  product_construction_satisfies_property _ _ (fun _ => holds_for_extension _ _ _) fun _ => holds_for_extension _ _ _

theorem weighted_configuration_value_formula (p₀ : euclidean_plane) (σ) : (construct_flat_instance_from_indexed_system n m p₀ z d x c).step_integral (construct_indexed_family_symmetrized_configurations n m p₀ z d x c σ) =
    d σ.1.1 + c σ.1.2 - 1 * Real.log (Fintype.card (dyadic_partition_structure n)) := by
  rw [product_construction_valuation_formula, constant_function_eval, constant_function_eval]

private theorem product_section_respects_index_equality {A : Type} {a : ι → weighted_family A} (ψ : ∀ i, A → ∀ l, (a i).X l) {i i' : ι} {ω
    ω' : A}
    (hi : i = i') (hω : ω = ω') (l) : product_section a ψ (i, ω) l = product_section a ψ (i', ω') l := by
  subst hi hω; rfl

private theorem two_coordinate_projections (p₀ : euclidean_plane) :
    well_defined_on_phi_fibers (construct_flat_instance_from_indexed_system n m p₀ z d x c) (construct_indexed_family_symmetrized_configurations n m p₀ z d x c) p₀ (fun σ => (σ.1.2, σ.2)) ∧
      well_defined_on_phi_fibers (construct_flat_instance_from_indexed_system n m p₀ z d x c) (construct_indexed_family_symmetrized_configurations n m p₀ z d x c) (p₀ + !₂[0, 1]) fun σ => (σ.1.1, σ.2)
          := by
  exact ⟨product_construction_first_projection_separates (ψ := fun i => option_rec_extension p₀ (embed_single_coord (x i)) (c i)) (b := fun k => option_space_construction n p₀ (embed_single_coord (z k))
      (d k))
      1 m fun _ => ⟨none, rfl, fun _ _ => id⟩,
    product_construction_second_projection_separates (χ := fun k => option_rec_extension p₀ (embed_single_coord (z k)) (d k)) (a := fun i => option_space_construction n p₀ (embed_single_coord (x i)) (c i))
      1 m fun _ => ⟨none, rfl, fun _ _ => id⟩⟩

abbrev construct_with_delta_offset (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι →
    Fin q → ℝ)
    (c : ι → ℝ) : flat_instance_indexed_norm_entropy_fiber :=
  ext (construct_flat_instance_from_indexed_system n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (construct_indexed_family_symmetrized_configurations n m 0 z d x c) Prod.snd (shifted_pair_vectors δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (dyadic_partition_structure n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

theorem ex_lower_bound_via_log_card {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ}
    (hG : 0 < G) :
    (construct_flat_instance_from_indexed_system n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (dyadic_partition_structure n)) / G) ≤
      (construct_with_delta_offset n m δ z d x c).ex F G := by
  have hV := measure_increment_lower_bound_symmetrized_configurations hδ (construct_flat_instance_from_indexed_system n m 0 z d x c).y (u := Sum.inr none) (v := Sum.inl none) rfl rfl
      ?_
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) (t_is_supported_on_phi_image.extension_lower_bound (I := κ × ι) (M := dyadic_partition_structure n)
      (μ := fun p => m p.1 p.2) F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (constructed_object_satisfies_property_symmetrized_configurations m z d x c 0) ?_ ?_
          (Sum.inr none)
      ((two_coordinate_projections (n := n) m z d x c 0).1.mono fun _ _ h => (Prod.ext_iff.1 h).2) (shifted_pair_vectors δ) hG)
    · gcongr
    · unfold flat_instance_indexed_norm_entropy_fiber.ex; split_ifs <;> positivity
    · rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) g s s' h <;>
        simp only [construct_indexed_family_symmetrized_configurations, double_sum_selection_function, product_section, option_rec_extension] at h ⊢ <;> grind [Pi.smul_apply']
    · rintro ((_ | ⟨k, l⟩) | (_ | ⟨i, l⟩)) g s
      · rfl
      · by_cases hk : k = s.1.1 <;> simp [construct_indexed_family_symmetrized_configurations, double_sum_selection_function, product_section, hk]
        rfl
      · rfl
      · by_cases hi : i = s.1.2 <;> simp [construct_indexed_family_symmetrized_configurations, double_sum_selection_function, product_section, hi]
        rfl
  rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) <;> simp [construct_flat_instance_from_indexed_system, onepoint_action, link_exists_lift, weighted_family.block_diagonal_matrix_house_bound_infrastructure, option_space_construction, embed_single_coord,
      flat_instance_indexed_norm_entropy_fiber.up, hz, hx]

theorem ex_upper_bound_via_log_card [Nonempty (dyadic_partition_structure n)] {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (construct_with_delta_offset n m δ z d x c).ex F G ≤
      (construct_flat_instance_from_indexed_system n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (dyadic_partition_structure n)) / G) := by
  have h := (constructed_object_satisfies_property_symmetrized_configurations (n := n) m z d x c 0).extension_upper_bound F Prod.snd zero_and_unit_vectors (fun u => ?_) (shifted_pair_vectors δ) hG
  · rwa [measure_increment_by_delta hδ] at h
  fin_cases u
  · exact (two_coordinate_projections (n := n) m z d x c 0).1.mono fun _ _ h => (Prod.ext_iff.1 h).2
  · exact (two_coordinate_projections (n := n) m z d x c 0).2.mono fun _ _ h => (Prod.ext_iff.1 h).2

abbrev symmetrized_potential_element (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : weighted_family (dyadic_partition_structure n) :=
  (option_space_construction n (negation_vector δ) (embed_single_coord x) c).pi_map_x (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0

abbrev shifted_index_construction_symmetrized_configurations (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : dyadic_partition_structure n → ∀ l, (symmetrized_potential_element n δ x c).X l
    :=
  lift_sum_sections (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (option_rec_extension (negation_vector δ) (embed_single_coord x) c)

theorem shifted_index_well_defined [Nonempty (dyadic_partition_structure n)] {δ : ℝ} (hδ : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r)
    (c : ℝ) :
    (symmetrized_potential_element n δ x c).is_fiber_refinement (option_space_construction n (negation_vector δ) (embed_single_coord x) c) := by
  obtain ⟨omega_singleton⟩ := ‹Nonempty (dyadic_partition_structure n)›
  refine ⟨Fin q, inferInstance, fun r => Fin (n r), inferInstance, fun r ω => ω r, fun _ => 0,
    Relation.ReflTransGen.refl, fun r => ⟨{none, some r}, fun l => match l with
      | none => fun y => y r
      | some i => fun y => Function.update omega_singleton i y r, ?_, fun ω y hy l hl => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (zero_in_segment_symmetrized_configurations_3 (x := x r) hδ (hx r))
    exacts [⟨none, Or.inl rfl, rfl⟩, ⟨some r, Or.inr rfl, rfl⟩]
  · obtain rfl := (holds_for_extension (negation_vector δ) (embed_single_coord x) c).eq hy
    obtain rfl | rfl := hl
    · rfl
    · simp [option_rec_extension]

theorem ex_upper_bound_with_shift [Nonempty (dyadic_partition_structure n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx :
    ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (construct_with_delta_offset n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (construct_flat_instance_from_indexed_system n m (negation_vector δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  let h_witness_49 := fun k => shifted_index_construction_symmetrized_configurations n δ (z k) (d k - e)
  let h_const_choice := fun i => shifted_index_construction_symmetrized_configurations n δ (x i) (c i - e)
  have hcol : well_defined_on_phi_fibers _ (double_sum_selection_function 1 m h_witness_49 h_const_choice) 0 fun σ => (σ.1.2, σ.2) := fun s s' h =>
    Prod.ext (kernel_holds_for_y (φ := double_sum_selection_function 1 m h_witness_49 h_const_choice) (Sum.inr none) s s' h) (funext fun r =>
      congrArg Prod.snd (product_construction_first_projection_separates (χ := h_witness_49) (ψ := h_const_choice) (approximation_step_frobenius_approximation_convergence := fun ω => ω r) 1 m
        (fun _ => ⟨Sum.inr r, rfl, fun _ _ => id⟩) s s' h))
  have height_bound_bilinear : well_defined_on_phi_fibers _ (double_sum_selection_function 1 m h_witness_49 h_const_choice) (0 + !₂[0, 1]) fun σ => (σ.1.1, σ.2) := fun s s' h =>
    Prod.ext (kernel_holds_for_y (φ := double_sum_selection_function 1 m h_witness_49 h_const_choice) (Sum.inl none) s s' h) (funext fun r =>
      congrArg Prod.snd (product_construction_second_projection_separates (χ := h_witness_49) (ψ := h_const_choice) (approximation_step_frobenius_approximation_convergence := fun ω => ω r) 1 m
        (fun _ => ⟨Sum.inr r, rfl, fun _ _ => id⟩) s s' h))
  have h1 := (ext_satisfies_property (μ := fun σ => m σ.1.1 σ.1.2) (φ := construct_indexed_family_symmetrized_configurations n m 0 z d x c)
    Prod.snd (shifted_pair_vectors δ)).dominates_ex_le (product_construction_satisfies_property 1 m (χ := h_witness_49) (ψ := h_const_choice) (fun _ => (holds_for_extension _ _
        _).pi_map_x _ _ _)
      fun _ => (holds_for_extension _ _ _).pi_map_x _ _ _) ?_ (c := 2 * e) ?_ F hG
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    exact matrix_entropy_monotone_indexed_norm_entropy_fiber_3 F hG (fun k => shifted_index_well_defined hδ (hz k) _) (fun i => shifted_index_well_defined hδ (hx
        i) _) m
  · rintro (((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩)) | j)
    · exact height_bound_bilinear.mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact height_bound_bilinear.mono fun _ _ h => product_section_respects_index_equality (a := fun k => option_space_construction n 0 (embed_single_coord (z k)) (d k))
        (fun k => option_rec_extension 0 (embed_single_coord (z k)) (d k)) (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2 (some ⟨k,
            none⟩)
    · exact (kernel_holds_for_y (φ := double_sum_selection_function 1 m h_witness_49 h_const_choice) (Sum.inl (some ⟨k, Sum.inl (some r)⟩))).mono
        fun _ _ => id
    · exact hcol.mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact hcol.mono fun _ _ h => product_section_respects_index_equality (a := fun i => option_space_construction n 0 (embed_single_coord (x i)) (c i))
        (fun i => option_rec_extension 0 (embed_single_coord (x i)) (c i)) (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2 (some ⟨i,
            none⟩)
    · exact (kernel_holds_for_y (φ := double_sum_selection_function 1 m h_witness_49 h_const_choice) (Sum.inr (some ⟨i, Sum.inl (some r)⟩))).mono
        fun _ _ => id
    · fin_cases j
      · exact (product_construction_first_projection_separates (χ := h_witness_49) (ψ := h_const_choice) (approximation_step_frobenius_approximation_convergence := id) 1 m fun _ => ⟨Sum.inl none, rfl, fun _ _
          => id⟩).mono
          fun _ _ h => (Prod.ext_iff.1 h).2
      · exact (product_construction_second_projection_separates (χ := h_witness_49) (ψ := h_const_choice) (approximation_step_frobenius_approximation_convergence := id) 1 m fun _ => ⟨Sum.inl none, rfl, fun _ _
          => id⟩).mono
          fun _ _ h => (Prod.ext_iff.1 h).2
  · intro s
    simp only [h_witness_49, h_const_choice, ext_eq, product_construction_valuation_formula, lift_sum_eval, constant_function_eval]
    linarith

theorem ex_lower_bound_with_shift {δ : ℝ} (hδ : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (construct_flat_instance_from_indexed_system n m (negation_vector δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((construct_with_delta_offset n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let μ : (κ × ι) × dyadic_partition_structure n → ℚ := fun σ => m σ.1.1 σ.1.2
  let φ₁ := ext_index_map (construct_flat_instance_from_indexed_system n m 0 z d x c) μ (construct_indexed_family_symmetrized_configurations n m 0 z d x c) Prod.snd (shifted_pair_vectors δ)
  let a₂ := ext (construct_with_delta_offset n m δ z d x c) μ φ₁ (fun σ => some σ.1.2) fun _ : Unit => negation_vector δ
  let φ₂ := ext_index_map (construct_with_delta_offset n m δ z d x c) μ φ₁ (fun σ => some σ.1.2) fun _ : Unit => negation_vector δ
  let φ₃ := ext_index_map a₂ μ φ₂ (fun σ => some σ.1.1) fun _ : Unit => negation_vector δ + !₂[0, 1]
  have k₀ := two_coordinate_projections (n := n) m z d x c 0
  have e₂ := (ext_satisfies_property (μ := μ) (φ := construct_indexed_family_symmetrized_configurations n m 0 z d x c) Prod.snd
    (shifted_pair_vectors δ)).extension_upper_bound F (fun σ => some σ.1.2) (fun _ : Unit => 0)
      (fun _ => (k₀.1.ext _ _).mono fun _ _ h => congrArg some (Prod.ext_iff.1 h).1) (fun _ : Unit
          => negation_vector δ) hG
  have e₃ := (ext_satisfies_property (μ := μ) (φ := φ₁) (fun σ => some σ.1.2)
    fun _ : Unit => negation_vector δ).extension_upper_bound F (fun σ => some σ.1.1) (fun _ : Unit => 0 + !₂[0, 1])
      (fun _ => ((k₀.2.ext _ _).ext _ _).mono fun _ _ h => congrArg some (Prod.ext_iff.1 h).1)
      (fun _ : Unit => negation_vector δ + !₂[0, 1]) hG
  have h_poly_coeff_nonneg : well_defined_on_phi_fibers _ φ₃ (negation_vector δ) Prod.snd := ((ext_relation_at_q _ _ 0).ext _ _).ext _ _
  have hA1 : well_defined_on_phi_fibers _ φ₃ (negation_vector δ + !₂[0, 1]) Prod.snd :=
    ((ext_relation_at_q _ _ 1).ext _ _).ext _ _
  have hB0 : well_defined_on_phi_fibers _ φ₃ (negation_vector δ) fun σ => some σ.1.2 := (ext_relation_at_q _ _ ()).ext _ _
  have hB1 : well_defined_on_phi_fibers _ φ₃ (negation_vector δ + !₂[0, 1]) fun σ => some σ.1.1 := ext_relation_at_q _ _ ()
  rw [unit_measure_increment hδ (add_zero _).symm] at e₂
  rw [unit_measure_increment hδ (congrArg (negation_vector δ + ·) (zero_add _).symm)] at e₃
  have e₄ := (constructed_object_satisfies_property_symmetrized_configurations m z (fun k => d k - e) x (fun i => c i - e) (negation_vector δ)).dominates_ex_le
    (ext_satisfies_property (a := a₂) (μ := μ) (φ := φ₂) (fun σ => some σ.1.1) fun _ : Unit => negation_vector δ + !₂[0, 1])
        ?_ (c := -(2 * e)) ?_ F hG
  · exact e₄.trans (mul_le_mul_of_nonneg_left (e₃.trans (mul_le_mul_of_nonneg_right e₂
      (Real.exp_pos _).le))
      (Real.exp_pos _).le)
  · rintro ((_ | ⟨k, _ | r⟩) | (_ | ⟨i, _ | r⟩))
    · exact (((k₀.2.ext _ _).ext _ _).ext _ _).mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact fun s s' h => product_section_respects_index_equality (a := fun k => option_space_construction n (negation_vector δ) (embed_single_coord (z k)) (d k - e))
        (fun k => option_rec_extension (negation_vector δ) (embed_single_coord (z k)) (d k - e)) (Option.some.inj (hB1 s s' h)) (hA1 s s' h)
            (some ⟨k, none⟩)
    · exact ((((kernel_holds_for_y (φ := construct_indexed_family_symmetrized_configurations n m 0 z d x c) (Sum.inl (some ⟨k, some r⟩))).ext _ _).ext
        _ _).ext _ _).mono
        fun _ _ => id
    · exact (((k₀.1.ext _ _).ext _ _).ext _ _).mono fun _ _ h => (Prod.ext_iff.1 h).1
    · exact fun s s' h => product_section_respects_index_equality (a := fun i => option_space_construction n (negation_vector δ) (embed_single_coord (x i)) (c i - e))
        (fun i => option_rec_extension (negation_vector δ) (embed_single_coord (x i)) (c i - e)) (Option.some.inj (hB0 s s' h)) (h_poly_coeff_nonneg s s' h)
            (some ⟨i, none⟩)
    · exact ((((kernel_holds_for_y (φ := construct_indexed_family_symmetrized_configurations n m 0 z d x c) (Sum.inr (some ⟨i, some r⟩))).ext _ _).ext
        _ _).ext _ _).mono
        fun _ _ => id
  · intro s
    simp only [a₂, φ₂, φ₁, μ, construct_with_delta_offset, ext_eq, weighted_configuration_value_formula]
    linarith

theorem combined_shift_bound [Nonempty (dyadic_partition_structure n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r,
    0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (dyadic_partition_structure n))
    let L := (construct_flat_instance_from_indexed_system n m (negation_vector δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (construct_flat_instance_from_indexed_system n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card
        (Option κ))))) ≤ H := by
  intro e L H
  have hΛ : 2 * e = δ * Real.log (Fintype.card (dyadic_partition_structure n)) := by simp only [e]; ring
  have h1 := ex_lower_bound_via_log_card (n := n) F m z d x c hδ.le hz hx one_pos
  have h2 := ex_upper_bound_with_shift (n := n) F m z d x c hδ hz hx e one_pos
  have h3 := ex_upper_bound_via_log_card (n := n) F m z d x c hδ.le one_pos
  have h4 := ex_lower_bound_with_shift (n := n) F m z d x c hδ.le e one_pos
  simp only [div_one, hΛ] at h1 h2 h3 h4
  refine ⟨le_of_mul_le_mul_right (h1.trans (h2.trans_eq (mul_comm _ _))) (Real.exp_pos _), ?_⟩
  have hL : L ≤ H * (Real.exp (δ * Real.log (Fintype.card (Option ι))) *
      Real.exp (δ * Real.log (Fintype.card (Option κ)))) := by
    refine h4.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h3
      (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_)
    rw [Real.exp_neg]
    field_simp
    rfl
  rwa [mul_add, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, ← mul_inv, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.symmetrized_configurations
