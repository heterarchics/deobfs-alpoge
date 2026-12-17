import Proofs.valuation_approximation_hierarchy

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V IsLocalRing WithZero
open scoped Classical
namespace divisor_approximation_global_sections

section
variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [transcendence_cone_data k F]

theorem dual_submodule_construction (h : combinatorial_structure_probabilistic_independence_bounds_2) (D : valuation_finsupp_type k F) (A : Finset (place_type_measure_minkowski_constructions k F)) (τ : place_type_measure_minkowski_constructions k F → F) (w : place_type_measure_minkowski_constructions k F → k)
    (hτ : ∀ P, P.1 (τ P) = exp (D P)) (d : 2 * (genus_2 k F : ℤ) - 1 + A.card ≤ D.degree) :
    ∃ y ∈ bounded_element_submodule D, ∀ P ∈ A, P.1 (y / τ P - algebraMap k F (w P)) < 1 := by
  obtain ⟨y, hy, e⟩ := (h k F).2 D (D - ∑ Q ∈ A, scaled_y0 Q) (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp))
    (by simp; omega) (fun P => algebraMap k F (w P) * τ P) fun P => by
      rw [map_mul, hτ]; exact mul_le_of_le_one_left' (valuation_unit_bound_valuation_derivation_degree P _)
  refine ⟨y, hy, fun P a => ?_⟩
  have t0 : τ P ≠ 0 := fun z => by simpa [z] using (hτ P).symm
  have e : P.1 (algebraMap k F (w P) * τ P - y) ≤ exp ((D - ∑ Q ∈ A, scaled_y0 Q) P) := e P
  have q : (D - ∑ Q ∈ A, scaled_y0 Q : valuation_finsupp_type k F) P = D P - 1 := by simp [Finsupp.single_apply, a]
  rw [div_sub' t0, map_div₀, Valuation.map_sub_swap, mul_comm, hτ, div_lt_one₀ (by simp [pos_iff_ne_zero])]
  exact e.trans_lt (by rw [q, exp_lt_exp]; omega)

theorem degree_zero_divisor (h : combinatorial_structure_probabilistic_independence_bounds_2) {D : valuation_finsupp_type k F} (g : (genus_2 k F : ℤ) = 0) (d : D.degree = 0) :
    ∃ y : F, y ≠ 0 ∧ D + monomial_weight k y = 0 := by
  have e := (h k F).1 D (by omega)
  obtain ⟨y, hy, residual_vector⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := bounded_element_submodule D) fun z => by
    rw [bounded_dimension, z, finrank_bot] at e
    omega
  refine ⟨y, residual_vector, ?_⟩
  have p := (mem_divisor_module_iff residual_vector).1 hy
  have q : (monomial_weight k y + D).degree = 0 := by rw [map_add, valuation_degree_zero, d, add_zero]
  rw [add_comm]
  ext P
  by_contra c
  exact c ((Finset.sum_eq_zero_iff_of_nonneg fun R _ => p R).1 q P (Finsupp.mem_support_iff.2 c))

omit [CharZero k] in
theorem divisor_shift_mul {D : valuation_finsupp_type k F} {x s : F} (s0 : s ≠ 0) (hx : x ∈ bounded_element_submodule (D + monomial_weight k s)) : x * s ∈ bounded_element_submodule D := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  · rw [mem_divisor_module_iff (mul_ne_zero x0 s0), p_adic_val_times_p_pow_m x0 s0, add_assoc, add_comm _ D]
    exact (mem_divisor_module_iff x0).1 hx

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L}

theorem gen_val_eq_basis_val (c : tangent_data W f) (b : tower_solution L W) (a : b.1 ∈ relevant_valuations_set W f) :
    b.2.1 (b.1.subgroup_map (c.t (b.center_subring f))) = exp (c.E b.1 b.2) := by
  rw [c.closed b a]; exact b.2.v_factors_through_W (b.1.valuation_eq_one_iff_unit_map_nonzero.2 (c.unit b a))

variable [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L]

theorem local_variable_finite_range (h : prop_level_6_valuation_approximation_hierarchy_2) (hW : ∀ q : ℚ, (q : K) ∈ W) (c : tangent_data W f) (N : Finset (tower_solution L W))
    (w : Subring L → ResidueField W) {V : lifted_valuation L W} (hV : V ∈ relevant_valuations_set W f)
    (d : 2 * V.g - 1 + (N.filter fun b => b.1 = V).card ≤ (c.E V).degree) : ∃ y ∈ bounded_element_submodule (c.E V), ∀ p, ⟨V, p⟩ ∈ N →
      p.1 (y / V.subgroup_map (c.t (tower_solution.center_subring ⟨V, p⟩ f)) - algebraMap _ _ (w (tower_solution.center_subring ⟨V, p⟩ f))) < 1 := by
  obtain ⟨_, _, frame_derivative_formula, -⟩ := h.basic K L W hW
  have := (frame_derivative_formula V).1
  have inj : Function.Injective fun p : place_type_measure_minkowski_constructions (ResidueField W) V.residue_field_of_lift => (⟨V, p⟩ : tower_solution L W) :=
    fun p q e => by cases e; rfl
  have le : (N.preimage _ inj.injOn).card ≤ (N.filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn _ (fun p a => Finset.mem_filter.2 ⟨Finset.mem_preimage.1 a, rfl⟩) inj.injOn
  obtain ⟨y, hy, e⟩ := dual_submodule_construction h.construct_jacket_instance (c.E V) (N.preimage _ inj.injOn) (fun p => V.subgroup_map (c.t (tower_solution.center_subring ⟨V, p⟩ f)))
    (fun p => w (tower_solution.center_subring ⟨V, p⟩ f)) (fun p => gen_val_eq_basis_val c ⟨V, p⟩ hV) (by unfold lifted_valuation.g at d; omega)
  exact ⟨y, hy, fun p a => e p (Finset.mem_preimage.2 a)⟩

theorem c_construction (h : prop_level_6_valuation_approximation_hierarchy_2) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : counting_bound_axioms W f Q) (c : tangent_data W f)
    (w : Subring L → ResidueField W) {y : ∀ V : lifted_valuation L W, V.residue_field_of_lift} (hy : ∀ V ∈ relevant_valuations_set W f, y V ∈ bounded_element_submodule (c.E V))
    (e : ∀ b ∈ ν.N, b.2.ev (y b.1 / b.1.subgroup_map (c.t (b.center_subring f))) = w (b.center_subring f)) : c.consistency y :=
  ⟨hy, fun b b' a a' l => by
    by_cases q : b = b'
    · subst q; rfl
    · have two := (h.exact K L W hW f m Q ν).2.1
      rw [e b (two b b' a a' l q).1, e b' (two b' b a' a l.symm (Ne.symm q)).1, l]⟩

theorem cubic_growth_dominance (h : prop_level_6_valuation_approximation_hierarchy_2) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : counting_bound_axioms W f Q) (c : tangent_data W f) {b : tower_solution L W}
    (hb : b.1 ∈ relevant_valuations_set W f) (d : ∀ V ∈ relevant_valuations_set W f, V ≠ b.1 → 2 * V.g - 1 + ν.count_in_N V ≤ (c.E V).degree)
    (d' : 2 * b.1.g + ν.count_in_N b.1 ≤ (c.E b.1).degree) :
    ∃ z ∈ bounded_element_submodule c.D, (∀ V ∈ relevant_valuations_set W f, z ∈ V.V) ∧ b.2.1 (b.1.subgroup_map z) = exp (c.E b.1 b.2) := by
  choose! y hy e using fun V (hV : V ∈ relevant_valuations_set W f) => local_variable_finite_range h hW c (insert b ν.N) 1 hV (by
    rw [Finset.filter_insert]
    split_ifs with q
    · subst q
      have := Finset.card_insert_le b (ν.N.filter fun a => a.1 = b.1)
      unfold counting_bound_axioms.count_in_N at d'
      omega
    · exact d V hV (Ne.symm q))
  obtain ⟨x, hx, r⟩ := h.lift K L W hW f m Q ν c ∅ (by simp) (by simp) (fun V a _ => by
    by_cases q : V = b.1
    · subst q; omega
    · exact d V a q) y (c_construction h hW ν c 1 hy fun a n => a.2.valuation_residue_unique (e a.1 (ν.on a n) a.2 (Finset.mem_insert_of_mem n)))
  refine ⟨x, hx, fun V a => (r V a).1, ?_⟩
  have := b.2.1.map_one_add_of_lt (e b.1 hb b.2 (Finset.mem_insert_self _ _))
  rw [Pi.one_apply, map_one, add_sub_cancel, map_div₀, gen_val_eq_basis_val c b hb, div_eq_one_iff_eq (by simp)] at this
  rw [(r _ hb).2, this]

theorem trivial (h : prop_level_6_valuation_approximation_hierarchy_2) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : counting_bound_axioms W f Q) (c : tangent_data W f) {V₀ : lifted_valuation L W}
    (h₀ : V₀ ∈ relevant_valuations_set W f) (d : ∀ V ∈ relevant_valuations_set W f, V ≠ V₀ → 2 * V.g - 1 + ν.count_in_N V ≤ (c.E V).degree) (g : V₀.g = 0)
    (e₀ : c.E V₀ = 0) (self : ∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = V₀ → a'.1 = V₀ → a.center_subring f = a'.center_subring f → a = a') :
    ∃ z ∈ bounded_element_submodule c.D, (∀ V ∈ relevant_valuations_set W f, z ∈ V.V) ∧ V₀.subgroup_map z = 1 := by
  have : ∀ O : Subring L, ∃ w : ResidueField W, ∀ a ∈ ν.N, a.1 = V₀ → a.center_subring f = O →
      a.2.ev (1 / a.1.subgroup_map (c.t (a.center_subring f))) = w := fun O => by
    by_cases q : ∃ a ∈ ν.N, a.1 = V₀ ∧ a.center_subring f = O
    · obtain ⟨a, n, p, rfl⟩ := q
      exact ⟨_, fun a' n' p' l => by rw [self a' n' a n p' p l]⟩
    · exact ⟨0, fun a n p l => (q ⟨a, n, p, l⟩).elim⟩
  choose w hw using this
  choose! y hy e using fun V (hV : V ∈ relevant_valuations_set W f) (q : V ≠ V₀) => local_variable_finite_range h hW c ν.N w hV (d V hV q)
  obtain ⟨x, hx, r⟩ := h.lift K L W hW f m Q ν c {V₀} (by simp [g, e₀]) self d (fun V => if V = V₀ then 1 else y V)
    (c_construction h hW ν c w (fun V a => by
      split_ifs with q
      · subst q
        exact e₀ ▸ mem_bounded_iff_valuation_bound.2 fun _ => by simp
      · exact hy V a q) fun a n => by
      split_ifs with q
      · exact hw _ a n q rfl
      · exact a.2.valuation_residue_unique (e a.1 (ν.on a n) q a.2 n))
  exact ⟨x, hx, fun V a => (r V a).1, by rw [(r _ h₀).2, ite_eq_left rfl]⟩

theorem twisted_gl_map (h : prop_level_6_valuation_approximation_hierarchy_2) (hW : ∀ q : ℚ, (q : K) ∈ W) (tr : Transcendental K f) (c : tangent_data W f) {s : L}
    (u : ∀ V ∈ relevant_valuations_set W f, V.V.valuation s = 1) :
    ∃ c' : tangent_data W f, c'.D = c.D + monomial_weight K s ∧ ∀ V, c'.E V = c.E V + monomial_weight _ (V.subgroup_map s) := by
  obtain ⟨_, _, frame_derivative_formula, -⟩ := h.basic K L W hW
  obtain ⟨c', -, scaled_product_param, exponential_bound_k_bounded_field_degree_framework⟩ := (h.sections K L W hW f tr).2.2 c ⟨fun _ => s, -monomial_weight K s, fun V => -monomial_weight _ (V.subgroup_map s),
    fun a n => u _ n, fun R => by rw [Finsupp.neg_apply, valuation_of_element], fun a n => by
      have := (frame_derivative_formula a.1).1
      rw [Finsupp.neg_apply, valuation_of_element]⟩ (-1)
  exact ⟨c', by rw [scaled_product_param, neg_one_zsmul, neg_neg], fun V => by rw [exponential_bound_k_bounded_field_degree_framework, neg_one_zsmul, neg_neg]⟩

end divisor_approximation_global_sections
open divisor_approximation_global_sections

theorem triple_implication_transcendence_to_graded (h : prop_level_6_valuation_approximation_hierarchy_2) : valuation_approximation_hierarchy.independent_pair_structure := by
  intro K L _ _ _ _ _ _ W hW f m Q ν c b hb _ d d'
  obtain d' | ⟨g, d', self⟩ := d'
  · exact cubic_growth_dominance h hW ν c hb d d'
  obtain ⟨_, _, frame_derivative_formula, -⟩ := h.basic K L W hW
  have : ∀ V : lifted_valuation L W, ∃ y : V.residue_field_of_lift, y ≠ 0 ∧ (V = b.1 → c.E V + monomial_weight _ y = 0) := fun V => by
    by_cases q : V = b.1
    · subst q
      have := (frame_derivative_formula b.1).1
      exact (degree_zero_divisor h.construct_jacket_instance g d').imp fun y a => ⟨a.1, fun _ => a.2⟩
    · exact ⟨1, one_ne_zero, fun e => (q e).elim⟩
  choose y residual_vector hy using this
  obtain ⟨s, hs⟩ := (h.closure K L W hW f ν.tr).2.2.2.2.2.2.2.2 y
  have u : ∀ V ∈ relevant_valuations_set W f, V.V.valuation s = 1 := fun V a => V.valuation_eq_one_iff_unit_map_nonzero.1 ((hs V a).2.trans_ne (residual_vector V))
  have s0 : s ≠ 0 := fun z => by simpa [z] using u _ hb
  obtain ⟨c', scaled_product_param, exponential_bound_k_bounded_field_degree_framework⟩ := twisted_gl_map h hW ν.tr c u
  obtain ⟨x, hx, r, r'⟩ := divisor_approximation_global_sections.trivial h hW ν c' hb (fun V a q => by
    have := (frame_derivative_formula V).1
    rw [exponential_bound_k_bounded_field_degree_framework, map_add, valuation_degree_zero, add_zero]; exact d V a q) g (by rw [exponential_bound_k_bounded_field_degree_framework, (hs _ hb).2, hy _ rfl]) self
  have hz : x * s ∈ bounded_element_submodule c.D := divisor_approximation_global_sections.divisor_shift_mul s0 (frame_rank_monotone scaled_product_param.le hx)
  have r₁ : ∀ V ∈ relevant_valuations_set W f, x * s ∈ V.V := fun V a => V.V.mul_mem x s (r V a) (hs V a).1
  refine ⟨x * s, hz, r₁, ?_⟩
  have := (frame_derivative_formula b.1).1
  rw [b.1.cast_zmod_mul (r _ hb) (hs _ hb).1, r', one_mul, (hs _ hb).2, b.2.v_factors_through_W (residual_vector _),
    eq_neg_of_add_eq_zero_left (hy _ rfl), Finsupp.neg_apply, valuation_of_element]

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
