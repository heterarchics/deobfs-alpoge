module

public import Proofs.witt_vector_frobenius
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.dense_orbit_transform
public import Proofs.level_set_submodule
public import Proofs.witt_conjugation_wedge
public import Proofs.gaussian_weighted_products
public import Proofs.finsupp_char_coeff
public import Proofs.witt_vector_congruence_2

@[expose] public section

open Filter
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace witt_vector_ghost_map_congruence
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
theorem fixes_zero_component_implies_zero_action {g : transfer_structure_congruence p m} (hH : cyclic_permutation g (hyp 1 0) = hyp 1 0) {v : finsupp_zmod_p_pow p m} (boolean_component_weight : v 0 = 0) : g.1 v 0 = 0 :=
  hyp_one_iff_vanishes.1 (hH.le (Submodule.mem_map_of_mem (hyp_one_iff_vanishes.2 boolean_component_weight)))

omit [Fact p.Prime] in
theorem decompose_witt_vector_at_zero {g : transfer_structure_congruence p m} (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (v : finsupp_zmod_p_pow p m) : g.1 v = v 0 • single_finsupp_probabilistic_independence_bounds 0 + g.1 (v.erase 0) := by
  conv_lhs => rw [← Finsupp.single_add_erase 0 v]
  rw [map_add, ← Finsupp.smul_single_one, map_smul, hg]

omit [Fact p.Prime] in
theorem commutation_relation_at_zero {g : transfer_structure_congruence p m} (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (hH : cyclic_permutation g (hyp 1 0) = hyp 1 0) (u : finsupp_zmod_p_pow p m) :
    g * unit_from_truncation 0 u = unit_from_truncation 0 (g.1 u) * g := by
  have off : ∀ v : finsupp_zmod_p_pow p m, g.1 (v.erase 0) 0 = 0 := fun v => fixes_zero_component_implies_zero_action hH Finsupp.erase_same
  have zero : ∀ v : finsupp_zmod_p_pow p m, g.1 v 0 = v 0 := fun v => by
    rw [decompose_witt_vector_at_zero hg v, Finsupp.add_apply, off, add_zero, Finsupp.smul_apply, smul_eq_mul]
    simp
  have erase : (g.1 u).erase 0 = g.1 (u.erase 0) := by
    rw [decompose_witt_vector_at_zero hg u, Finsupp.erase_add, Finsupp.erase_of_notMem_support (f := g.1 (u.erase 0)) (by simpa using off u)]
    simp
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change g.1 ((unit_from_truncation 0 u).1 v) = (unit_from_truncation 0 (g.1 u)).1 (g.1 v)
  rw [elementary_row_equiv_apply, elementary_row_equiv_apply, map_add, map_smul, zero, erase]

section Action
variable {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {g : transfer_structure_congruence p m}

theorem commutation_X_a_single (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (hH : cyclic_permutation g (hyp 1 0) = hyp 1 0) (u : finsupp_zmod_p_pow p m) (D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :
    X.a g * X.combined_subspace 0 u D t = X.combined_subspace 0 (g.1 u) D t * X.a g := by
  have fix : X.map_submodule_by_action g (X.coordinate_cell 0) = X.coordinate_cell 0 := by
    rw [← X.element_from_vector_zero_eq_coordinate_cell_zero, X.equivariance_of_witt_ring_over_predicate_3 hH (u := 0) (by simpa using hg) 0]
    simp
  have comm : ∀ s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ, X.a g * units_to_order_iso_sub ((X.coordinate_cell 0).tor p D s) = units_to_order_iso_sub ((X.coordinate_cell 0).tor p D s) * X.a g :=
    fun s => by rw [X.tor_commute_a, fix]
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨s, rfl⟩
  · rw [X.zero_exponent, X.zero_exponent, mul_one, one_mul]
  · simp only [equivariant_zeta_structure.combined_subspace, s.ne_zero, dite_false, Units.mk0_val]
    rw [← map_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (X.a g), comm, mul_assoc, ← mul_assoc (X.a g) (X.a (unit_from_truncation 0 u)), ← map_mul, commutation_relation_at_zero hg hH,
      map_mul, mul_assoc, comm]

theorem commutation_X_a_list (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (hH : cyclic_permutation g (hyp 1 0) = hyp 1 0) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (D : ℕ) :
    X.a g * X.gaussian_weight D u = X.gaussian_weight D (u.map fun x => (g.1 x.1, x.2)) * X.a g := by
  induction u with
  | nil => simp [equivariant_zeta_structure.gaussian_weight]
  | cons x u ih =>
    simp only [equivariant_zeta_structure.gaussian_weight, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, commutation_X_a_single X hg hH, mul_assoc, ih, mul_assoc]

theorem smul_X_list_commutes (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (hH : cyclic_permutation g (hyp 1 0) = hyp 1 0) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (D : ℕ) :
    X.a g • X.power_2 D u = X.power_2 D (u.map fun x => (g.1 x.1, x.2)) := by
  rw [equivariant_zeta_structure.power_2, equivariant_zeta_structure.power_2, ← mul_smul, commutation_X_a_list X hg hH, mul_smul, X.zeta_mul_action g (.inl (Submodule.fg_span_singleton _))]
  congr 2
  rw [cyclic_permutation, Submodule.map_span, Set.image_singleton]
  simp [hg]

end Action

def split_at_index (a : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :=
  u.flatMap fun x => [(x.1 - x.1 a • single_finsupp_probabilistic_independence_bounds a, x.2), (x.1 a • single_finsupp_probabilistic_independence_bounds a, t * x.2)]

theorem split_preserves_zero_component {a : ℕ} (ha : a ≠ 0) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) {u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (hu : ∀ x ∈ u, x.1 0 = 0) :
    ∀ x ∈ split_at_index a t u, x.1 0 = 0 := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [hu y hy, Ne.symm ha]

theorem ghost_map_split_at_index (a : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (l : ℕ) :
    witt_vector_word_sum (split_at_index a t u) l = if l = a then WittVector.teichmuller p t * witt_vector_word_sum u l else witt_vector_word_sum u l := by
  induction u with
  | nil => simp [split_at_index, ghost_map_nil_zero]
  | cons x u ih =>
    rw [split_at_index, List.flatMap_cons, ← split_at_index, ghost_map_append, ghost_map_cons, ghost_map_cons, ghost_map_nil_zero,
      ghost_map_cons]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, ghost_component_eq_val, ih, map_mul, add_zero]
    by_cases e : l = a
    · subst e
      simp only [↓reduceIte, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      simp
      ring
    · simp [e]

theorem trunc_split_at_index_update {a : ℕ} (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) {u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {w : witt_vector_finsupp p}
    (h : (witt_vector_word_sum u).SubmoduleRelation (m + 1) w) :
    (witt_vector_word_sum (split_at_index a t u)).SubmoduleRelation (m + 1) (w.update a (WittVector.teichmuller p t * w a)) := fun l => by
  rw [ghost_map_split_at_index, Finsupp.update_apply]
  split_ifs with e
  · subst e
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (h l) _
  · exact h l

def to_nat_indexed_pairs (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : indexed_list_type p m ℕ := u.map fun x => (x.1, fun i => inverse_iterate_frobenius i x.2)

def scalar_sum_at_index (a : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : integer_monoid_algebra (ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :=
  (u.map fun x => ((x.1 a).val : ℤ) • single_element fun i => inverse_iterate_frobenius i x.2).sum

def remainder_after_split (a : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : adjoin_degree_subfield p m ℕ :=
  finsupp_char_to_coeff (u.map fun x => (x.1 - x.1 a • single_finsupp_probabilistic_independence_bounds a, fun i => inverse_iterate_frobenius i x.2))

theorem int_smul_eq_zmod_smul (c : ZMod (p ^ (m + 1))) (v : finsupp_zmod_p_pow p m) : ((c.val : ℤ)) • v = c • v := by
  rw [← Int.cast_smul_eq_zsmul (ZMod (p ^ (m + 1))), Int.cast_natCast, ZMod.natCast_zmod_val]

theorem decomposition_formula_witt_vector_ghost_map_congruence (a : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    finsupp_char_to_coeff (to_nat_indexed_pairs u) = char_coeff_map_range (scalar_sum_at_index a u) (single_finsupp_probabilistic_independence_bounds a) + remainder_after_split a u := by
  induction u with
  | nil => simp [to_nat_indexed_pairs, scalar_sum_at_index, remainder_after_split, finsupp_char_to_coeff, eval_zero_module_map_teichmuller]
  | cons x u ih =>
    simp only [to_nat_indexed_pairs, scalar_sum_at_index, remainder_after_split, List.map_cons, List.sum_cons, eval_cons_decomposition_module_map_teichmuller] at ih ⊢
    rw [ih, eval_additive_module_map_teichmuller, eval_smul_single_module_map_teichmuller_3, int_smul_eq_zmod_smul]
    have e : (Finsupp.single (fun i => inverse_iterate_frobenius i x.2) x.1 : adjoin_degree_subfield p m ℕ) =
        Finsupp.single (fun i => inverse_iterate_frobenius i x.2) (x.1 a • single_finsupp_probabilistic_independence_bounds a) +
          Finsupp.single (fun i => inverse_iterate_frobenius i x.2) (x.1 - x.1 a • single_finsupp_probabilistic_independence_bounds a) := by
      rw [← Finsupp.single_add, add_sub_cancel]
    rw [e]
    abel

theorem ghost_component_zero_at_index_a (a : ℕ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (s : ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : remainder_after_split a u s a = 0 := by
  classical
  induction u with
  | nil => simp [remainder_after_split, finsupp_char_to_coeff]
  | cons x u ih =>
    simp only [remainder_after_split, List.map_cons, eval_cons_decomposition_module_map_teichmuller] at ih ⊢
    rw [Finsupp.add_apply, Finsupp.add_apply, ih, Finsupp.single_apply]
    split_ifs <;> simp

theorem ghost_map_mul_witt_vector_ghost_map_congruence (D : ℕ) (t s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : inverse_iterate_frobenius D (t * s) = inverse_iterate_frobenius D t * inverse_iterate_frobenius D s :=
  map_mul _ t s

theorem ghost_map_smul_mul (r s : ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (z : ℤ) : single_element r * (z • single_element s) = z • single_element (r * s) := by
  rw [mul_smul_comm, single_element, single_element, single_element, MonoidAlgebra.single_mul_single, one_mul]

theorem teichmuller_shift_decomposition (a : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    finsupp_char_to_coeff (to_nat_indexed_pairs (split_at_index a (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) u)) =
      char_coeff_map_range ((single_element fun i => ((inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 i t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) * scalar_sum_at_index a u) (single_finsupp_probabilistic_independence_bounds a) + remainder_after_split a u := by
  induction u with
  | nil => simp [to_nat_indexed_pairs, split_at_index, scalar_sum_at_index, remainder_after_split, finsupp_char_to_coeff, eval_zero_module_map_teichmuller]
  | cons x u ih =>
    have e : (fun i => inverse_iterate_frobenius i ((t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) * x.2)) =
        (fun i => ((inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 i t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) * fun i => inverse_iterate_frobenius i x.2 :=
      funext fun i => ghost_map_mul_witt_vector_ghost_map_congruence i _ _
    simp only [to_nat_indexed_pairs, split_at_index, scalar_sum_at_index, remainder_after_split, List.flatMap_cons, List.map_append, List.map_cons,
      List.map_nil, List.sum_cons, to_finsupp_add, eval_cons_decomposition_module_map_teichmuller] at ih ⊢
    rw [ih, mul_add, eval_additive_module_map_teichmuller, ghost_map_smul_mul, eval_smul_single_module_map_teichmuller_3, int_smul_eq_zmod_smul, ← e, show finsupp_char_to_coeff ([] : indexed_list_type p m ℕ) = 0 from rfl]
    abel

section Points
variable {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

def wittpoly_seq_from_list (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (D : ℕ) : Ω.F := X.power_2 D (witt_vector_word_truncate D u)

def wittpoly_representable (w : witt_vector_finsupp p) (y : Ω.F) : Prop := ∃ u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), (∀ x ∈ u, x.1 0 = 0) ∧
  (witt_vector_word_sum u).SubmoduleRelation (m + 1) w ∧ cauchy_seq_witt_vector p (wittpoly_seq_from_list X u) y

def wittpoly_choice (w : witt_vector_finsupp p) : Ω.F := @Classical.epsilon _ ⟨X.ζ ⊥⟩ (wittpoly_representable X w)

omit [Fact p.Prime] in
theorem convergence_transfer_witt_vector_ghost_map_congruence {L : Type} [valued_complete_lattice L] {x x' : ℕ → step_function_structure_entropy_decomposition_determinant L} {y : step_function_structure_entropy_decomposition_determinant L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, corner_distance_structure (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : cauchy_seq_witt_vector p x' y) : cauchy_seq_witt_vector p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD => add_div c c' ((p : ℝ) ^ D) ▸ hD.1.trans hD.2⟩

theorem wittpoly_seq_converges_to_choice (lim : p_adic_separation_and_convergence) (hcg : witt_vector_word_convergence X) (hca : witt_vector_word_cauchy X)
    (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (w : witt_vector_finsupp p) (hu : ∀ x ∈ u, x.1 0 = 0) (hw : (witt_vector_word_sum u).SubmoduleRelation (m + 1) w) :
    cauchy_seq_witt_vector p (wittpoly_seq_from_list X u) (wittpoly_choice X w) := by
  obtain ⟨y, hy⟩ := (lim p Ω (wittpoly_seq_from_list X u)).1 (hca u)
  obtain ⟨u', hu', hw', hl⟩ := Classical.epsilon_spec (p := wittpoly_representable X w) ⟨y, u, hu, hw, hy⟩
  exact convergence_transfer_witt_vector_ghost_map_congruence (hcg u u' hu hu' (congruence_transitive hw (congruence_symmetric hw'))) hl

theorem choice_equivariance (lim : p_adic_separation_and_convergence) (hcg : witt_vector_word_convergence X) (hca : witt_vector_word_cauchy X) (g : transfer_structure_congruence p m) (w : witt_vector_finsupp p)
    (hw : w 0 = 0) (hg : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0) (hH : cyclic_permutation g (hyp 1 0) = hyp 1 0) :
    X.a g • wittpoly_choice X w = wittpoly_choice X (witt_vector_group_action g w) := by
  obtain ⟨u, hu, hc⟩ := preimage_of_generated_element (m := m) w hw
  have hu' : ∀ x ∈ u.map (fun x => (g.1 x.1, x.2)), x.1 0 = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact fixes_zero_component_implies_zero_action hH (hu y hy)
  have quotient_shifted_product : cauchy_seq_witt_vector p (wittpoly_seq_from_list X (u.map fun x => (g.1 x.1, x.2))) (X.a g • wittpoly_choice X w) := by
    obtain ⟨c, hc'⟩ := wittpoly_seq_converges_to_choice X lim hcg hca u w hu hc
    refine ⟨c, hc'.mono fun D hD => ?_⟩
    have e : wittpoly_seq_from_list X (u.map fun x => (g.1 x.1, x.2)) D = X.a g • wittpoly_seq_from_list X u D := by
      rw [wittpoly_seq_from_list, wittpoly_seq_from_list, smul_X_list_commutes X hg hH]
      simp [witt_vector_word_truncate, List.map_map, Function.comp_def]
    rw [e]
    exact hD.smul _
  exact (lim p Ω _).2.1 _ _ quotient_shifted_product (wittpoly_seq_converges_to_choice X lim hcg hca _ _ hu'
    (congruence_transitive (congruence_symmetric (ghost_map_commutes_with_trunc_witt_vector_ghost_map_congruence g u)) (frobenius_map_respects_congruence g hc)))

theorem teichmuller_tor_asymptotic {a : ℕ} (ha : a ≠ 0) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) (u : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, corner_distance_structure (units_to_order_iso_sub ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) • wittpoly_seq_from_list X u D)
      (wittpoly_seq_from_list X (split_at_index a (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) u) D) (c / (p : ℝ) ^ D) := by
  have s₁ := (X.to_witt_ring_over_predicate (to_nat_indexed_pairs u)).smul fun D i => units_to_order_iso_sub ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 i t))
  rw [decomposition_formula_witt_vector_ghost_map_congruence a u] at s₁
  have s₂ := X.unit_scaling_sum ha (scalar_sum_at_index a u) (ghost_component_zero_at_index_a a u) fun i => inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 i t
  have s₃ := X.to_witt_ring_over_predicate (to_nat_indexed_pairs (split_at_index a (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) u))
  rw [teichmuller_shift_decomposition a t u] at s₃
  obtain ⟨c, hc⟩ := s₁.trans (s₂.trans s₃.symm)
  have e : ∀ v : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), ∀ D, X.field_element_at_index_definition (to_nat_indexed_pairs v) D D = wittpoly_seq_from_list X v D := fun v D => by
    simp [equivariant_zeta_structure.field_element_at_index_definition, indexed_list_type.at, to_nat_indexed_pairs, wittpoly_seq_from_list, witt_vector_word_truncate, List.map_map, Function.comp_def]
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have h := hD D
  simp only at h
  rwa [e, e] at h

theorem teichmuller_update_convergence (lim : p_adic_separation_and_convergence) (hcg : witt_vector_word_convergence X) (hca : witt_vector_word_cauchy X) {a : ℕ} (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ)
    (w : witt_vector_finsupp p) (ha : a ≠ 0) (hw : w 0 = 0) :
    cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)) • wittpoly_choice X w)
      (wittpoly_choice X (w.update a (WittVector.teichmuller p (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) * w a))) := by
  obtain ⟨u, hu, hc⟩ := preimage_of_generated_element (m := m) w hw
  obtain ⟨c₁, h₁⟩ := wittpoly_seq_converges_to_choice X lim hcg hca u w hu hc
  obtain ⟨c₂, h₂⟩ := teichmuller_tor_asymptotic X ha t u
  obtain ⟨c₃, h₃⟩ := wittpoly_seq_converges_to_choice X lim hcg hca _ _ (split_preserves_zero_component ha _ hu) (trunc_split_at_index_update (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) hc)
  refine ⟨c₁ + c₂ + c₃, (h₁.and (h₂.and h₃)).mono fun D hD => ?_⟩
  have h := ((hD.1.smul (units_to_order_iso_sub ((X.coordinate_cell a).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t)))).symm.trans hD.2.1).trans hD.2.2
  rwa [← add_div, ← add_div] at h

end Points

end witt_vector_ghost_map_congruence

open witt_vector_ghost_map_congruence in
theorem main_result_algebraic_number_theory_minkowski_2 : witt_vector_ghost_map_congruence := by
  intro lim p _ m Ω κ X _ hcg hca
  exact ⟨{ pt := wittpoly_choice X
           word := fun u w hu hw => wittpoly_seq_converges_to_choice X lim hcg hca u w hu hw
           move := fun g w hw hg hH => choice_equivariance X lim hcg hca g w hw hg hH
           normalized_transfer_map := fun a t w ha hw => teichmuller_update_convergence X lim hcg hca t w ha hw }⟩

end spectral_character_approximation.witt_vector_p_adic_framework
