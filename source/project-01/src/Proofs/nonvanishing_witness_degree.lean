import Proofs.power_bound_approximation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.K
open MvPolynomial Module
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)
open reduction_valuation_roth.D reduction_valuation_roth.zeta_theta_valuation_subring Set
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] {ξ η : Fin N → Ω} {P P' : clifford_algebra_relations N} {k k' : ℕ} {S : Set (lie_adjoint_and_bilinear_forms N)}
def poly_degree_bound_structure (ξ η : Fin N → Ω) (k : ℕ) (P : clifford_algebra_relations N) : Prop := ∃ q : lie_adjoint_and_bilinear_forms N, q.totalDegree ≤ k ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧
  ∀ a b, witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → P a b
theorem poly_degree_bound_structure.mono (h : poly_degree_bound_structure ξ η k P) (m : ∀ a b, P a b → P' a b) (l : k ≤ k') : poly_degree_bound_structure ξ η k' P' :=
  h.imp fun _ h => ⟨h.1.trans l, h.2.1, fun a b i n => m a b (h.2.2 a b i n)⟩
theorem poly_degree_bound_structure.holds_for_and (h : poly_degree_bound_structure ξ η k P) (h' : poly_degree_bound_structure ξ η k' P') : poly_degree_bound_structure ξ η (k + k') fun a b => P a b ∧ P' a b := by
  obtain ⟨q, a, b, c⟩ := h
  obtain ⟨q', a', b', c'⟩ := h'
  refine ⟨q * q', (totalDegree_mul _ _).trans (add_le_add a a'), (map_mul _ _ _).trans_ne (mul_ne_zero b b'),
    fun x y i n => ?_⟩
  rw [map_mul] at n
  exact ⟨c x y i (left_ne_zero_of_mul n), c' x y i (right_ne_zero_of_mul n)⟩
theorem aeval_rename_swap (x y : Fin N → Ω) (q : lie_adjoint_and_bilinear_forms N) : aeval (Sum.elim x y) (rename Sum.swap q) = aeval (Sum.elim y x) q := by
  rw [aeval_rename, Sum.elim_swap]
theorem degree_bound_swap {Ω' : Type} [Field Ω'] [Algebra dual_algebraic_closure_Q Ω'] {a b : Fin N → Ω'}
    (h : witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim a b)) : witt_ideal dual_algebraic_closure_Q (Sum.elim η ξ) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim b a) :=
  fun q hq => (aeval_rename_swap a b q).symm.trans (h ((aeval_rename_swap ξ η q).trans hq))
theorem poly_degree_bound_structure.swap (h : poly_degree_bound_structure ξ η k P) : poly_degree_bound_structure η ξ k fun a b => P b a :=
  let ⟨q, a, b, c⟩ := h
  ⟨rename Sum.swap q, (totalDegree_rename_le _ _).trans a, (aeval_rename_swap _ _ q).trans_ne b,
    fun x y i n => c y x (degree_bound_swap i) ((aeval_rename_swap x y q).symm.trans_ne n)⟩
theorem approximation_existence_algebraic_independence_heights_3.swap (h : approximation_existence_algebraic_independence_heights_3 ξ η k P) : approximation_existence_algebraic_independence_heights_3 η ξ k fun a b => P b a := fun q d n =>
  let ⟨a, b, p, i, r⟩ := h (rename Sum.swap q) ((totalDegree_rename_le _ _).trans d) ((aeval_rename_swap _ _ q).trans_ne n)
  ⟨b, a, p, degree_bound_swap i, (aeval_rename_swap a b q).symm.trans_ne r⟩
theorem basis_element_gives_witness {B : poly_q N} (h : aeval η B ≠ 0) (d : B.totalDegree ≤ k) : poly_degree_bound_structure ξ η k fun _ b => eval b B ≠ 0 :=
  ⟨rename Sum.inr B, (totalDegree_rename_le _ _).trans d, (aeval_rename _ _ _).trans_ne h,
    fun a b _ n => (eval_rename Sum.inr (Sum.elim a b) B).symm.trans_ne n⟩
theorem Top.swap (t : Top S (Sum.elim ξ η)) : Top (rename Sum.swap '' S) (Sum.elim η ξ) :=
  ⟨by rintro _ ⟨q, hq, rfl⟩; exact (aeval_rename_swap _ _ q).trans (t.1 q hq), fun Ω' _ _ _ z o l => by
    have := t.2 Ω' (z ∘ Sum.swap) (fun q hq => (aeval_rename _ _ _).symm.trans (o _ ⟨q, hq, rfl⟩))
      (Sum.elim_swap (f := η) (g := ξ) ▸ complexity_monotone_under_composition l Sum.swap)
    rwa [rank_in_subset, Sum.swap_rightInverse.surjective.range_comp z, rank_in_subset, Sum.elim_range, union_comm, ← Sum.elim_range] at this⟩
theorem range_x_subset_elim_x_y (x y : Fin N → Ω) : range x ⊆ range (Sum.elim x y) := range_comp_subset_range Sum.inl (Sum.elim x y)
theorem threshold_count (x y : Fin N → Ω) : range y ⊆ range (Sum.elim x y) := range_comp_subset_range Sum.inr (Sum.elim x y)
theorem bounded_height_property_algebraic_independence_heights_3.top_from_openness (h : bounded_height_property_algebraic_independence_heights_3 S N) (i : period_lift_condition ξ) (o : is_pull_family S (Sum.elim ξ η)) : Top S (Sum.elim ξ η) :=
  h.top i o ((degree_eq_iff_fin_N.1 i).trans (degree_monotone_in_range ((range_x_subset_elim_x_y ξ η).trans (subset_alg_indep_closure _))))
theorem bounded_height_property_algebraic_independence_heights_3.eq [IsAlgClosed Ω] (h : bounded_height_property_algebraic_independence_heights_3 S N) (i : period_lift_condition ξ) (j : period_lift_condition η) (o : is_pull_family S (Sum.elim ξ η)) :
    epsilon_closure (range η) = epsilon_closure (range ξ) :=
  (closure_monotone_via_subset ((threshold_count ξ η).trans (range_subset_integral_closure_of_degree_bound i (range_x_subset_elim_x_y ξ η) (h Ω ξ η i o)))).antisymm
    (closure_monotone_via_subset ((range_x_subset_elim_x_y ξ η).trans (range_subset_integral_closure_of_degree_bound j (threshold_count ξ η) (h Ω ξ η i o))))
def probability_x (i j : Fin 4) : Fin N ⊕ Fin N → Fin 4 × Fin N := Sum.elim (Prod.mk i) (Prod.mk j)
theorem aeval_rename_pair_embedding (z : Fin 4 × Fin N → Ω) (i j) (q : lie_adjoint_and_bilinear_forms N) :
    aeval z (rename (probability_x i j) q) = aeval (Sum.elim (z ∘ Prod.mk i) (z ∘ Prod.mk j)) q := by
  rw [aeval_rename, probability_x, Sum.comp_elim]
def root_counting_bound (S : Set (lie_adjoint_and_bilinear_forms N)) : Set (MvPolynomial (Fin 4 × Fin N) dual_algebraic_closure_Q) :=
  rename (probability_x 0 1) '' S ∪ (rename (probability_x 2 1) '' S ∪ rename (probability_x 2 3) '' S)
theorem triangle_vanishing_iff {z : Fin 4 × Fin N → Ω} : is_pull_family (root_counting_bound S) z ↔ is_pull_family S (Sum.elim (z ∘ Prod.mk 0) (z ∘ Prod.mk 1)) ∧
    is_pull_family S (Sum.elim (z ∘ Prod.mk 2) (z ∘ Prod.mk 1)) ∧ is_pull_family S (Sum.elim (z ∘ Prod.mk 2) (z ∘ Prod.mk 3)) := by
  simp only [is_pull_family, root_counting_bound, mem_union, or_imp, forall_and, forall_mem_image, aeval_rename_pair_embedding]
theorem triangle_degree_preservation {T : ℕ} (d : filtered_ring_structure_witt_verschiebung_filtration S T) : filtered_ring_structure_witt_verschiebung_filtration (root_counting_bound S) T := by
  rintro _ (⟨q, h, rfl⟩ | ⟨q, h, rfl⟩ | ⟨q, h, rfl⟩) <;> exact (totalDegree_rename_le _ _).trans (d q h)
theorem range_subset_under_vanishing [IsAlgClosed Ω] (h : bounded_height_property_algebraic_independence_heights_3 S N) {z : Fin 4 × Fin N → Ω} (i : ∀ s, period_lift_condition (z ∘ Prod.mk s)) (o : is_pull_family (root_counting_bound S) z) (t : Fin 4) :
    range z ⊆ epsilon_closure (range (z ∘ Prod.mk t)) := by
  obtain ⟨a, b, c⟩ := triangle_vanishing_iff.1 o
  have a := h.eq (i 0) (i 1) a
  have b := h.eq (i 2) (i 1) b
  have c := h.eq (i 2) (i 3) c
  have e : ∀ s, epsilon_closure (range (z ∘ Prod.mk s)) = epsilon_closure (range (z ∘ Prod.mk 1)) := fun s => by
    fin_cases s
    exacts [a.symm, rfl, b.symm, c.trans b.symm]
  rintro _ ⟨⟨s, l⟩, rfl⟩
  rw [e t, ← e s]
  exact subset_alg_indep_closure _ ⟨l, rfl⟩
theorem triangle_topological_property (h : bounded_height_property_algebraic_independence_heights_3 S N) {z : Fin 4 × Fin N → Ω} (i : ∀ s, period_lift_condition (z ∘ Prod.mk s)) (o : is_pull_family (root_counting_bound S) z) : Top (root_counting_bound S) z :=
  ⟨o, fun _ _ _ _ z' o' l => (degree_monotone_in_range (range_subset_under_vanishing h (fun s => independence_preserved_under_smaller_degree l _ (i s)) o' 0)).trans ((degree_le_card_index _).trans
    ((by simpa using degree_eq_iff_fin_N.1 (i 0) : _ ≤ rank_in_subset dual_algebraic_closure_Q (z ∘ Prod.mk 0)).trans
      (degree_monotone_in_range ((range_comp_subset_range _ _).trans (subset_alg_indep_closure _)))))⟩
def four_vector_interleave (x y x' y' : Fin N → Ω) (p : Fin 4 × Fin N) : Ω := ![x, y, x', y'] p.1 p.2
theorem four_vector_interleave_nonzero {x y x' y' : Fin N → Ω} (a : period_lift_condition x) (b : period_lift_condition y) (c : period_lift_condition x') (d : period_lift_condition y') (s) : period_lift_condition (four_vector_interleave x y x' y' ∘ Prod.mk s) := by
  fin_cases s
  exacts [a, b, c, d]
theorem nonzero_map_degree_le {ι : Type} {z : ι → Ω} (h : period_lift_condition z) (a : ι → dual_algebraic_closure_Q) : witt_ideal dual_algebraic_closure_Q z ≤ witt_ideal dual_algebraic_closure_Q a := fun q hq => by
  rw [algebraicIndependent_iff.1 h q hq]; exact zero_mem _
theorem nonvanishing_eval_implies_nonzero_poly {ι : Type} {z : ι → Ω} {q : MvPolynomial ι dual_algebraic_closure_Q} (h : aeval z q ≠ 0) : q ≠ 0 := fun e => h (by simp [e])
theorem main_composition_existence_algebraic_independence_heights_3 (int : polynomial_transfer_property) (N : ℕ) : ∃ c : ℕ, ∀ (T K k : ℕ) (S : Set (lie_adjoint_and_bilinear_forms N)) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω]
    (x y x' y' : Fin N → Ω) (A : (Fin N → dual_algebraic_closure_Q) → Prop) (P₁ P₂ P₃ : clifford_algebra_relations N), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → K + K + K + k ≤ T → bounded_height_property_algebraic_independence_heights_3 S N →
    period_lift_condition x → period_lift_condition y → period_lift_condition x' → period_lift_condition y' → is_pull_family S (Sum.elim x y) → is_pull_family S (Sum.elim x' y) → is_pull_family S (Sum.elim x' y') → poly_degree_bound_structure x y K P₁ →
    poly_degree_bound_structure x' y K P₂ → poly_degree_bound_structure x' y' K P₃ → (∀ ρ : poly_q N, ρ ≠ 0 → ρ.totalDegree ≤ T ^ c → ∃ a, A a ∧ eval a ρ ≠ 0) →
      approximation_existence_algebraic_independence_heights_3 x y' k fun a b' => A a ∧ ∃ b a', P₁ a b ∧ P₂ a' b ∧ P₃ a' b' := (int (Fin 4 × Fin N) (Fin N)).imp
  fun c int T K k S Ω _ _ _ x y x' y' A P₁ P₂ P₃ h d l ratio_le_sum_cross choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 one_le_I1 one_le_two_pow_nat one_le_Co_choice_cardinality_bounds_2 ⟨q₁, a1, box_power, c1⟩ ⟨q₂, a2, box_scalar_multiple, c2⟩
      ⟨q₃, a3, card_le_two_pow_threshold, matrix_divisibility_implies_subspace_preservation⟩ gen q a_le_t_minus_invR_times_J_with_Q complex_expression_le_bound => by
  have o : is_pull_family (root_counting_bound S) (four_vector_interleave x y x' y') := triangle_vanishing_iff.2 ⟨one_le_I1, one_le_two_pow_nat, one_le_Co_choice_cardinality_bounds_2⟩
  have i := four_vector_interleave_nonzero choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2
  have specialized_dimension := fun s t (q : lie_adjoint_and_bilinear_forms N) => totalDegree_rename_le (probability_x s t) q
  obtain ⟨ρ, r1, r2, real_inequality_convexity⟩ := int T _ Ω _ (Prod.mk 0)
    (rename (probability_x 0 1) q₁ * rename (probability_x 2 1) q₂ * rename (probability_x 2 3) q₃ * rename (probability_x 0 3) q) h (triangle_degree_preservation d) (triangle_topological_property ratio_le_sum_cross i o) (range_subset_under_vanishing ratio_le_sum_cross i o 0)
    (((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
      (add_le_add ((specialized_dimension _ _ _).trans a1) ((specialized_dimension _ _ _).trans a2))) ((specialized_dimension _ _ _).trans a3))) ((specialized_dimension _ _ _).trans a_le_t_minus_invR_times_J_with_Q))).trans l)
    (by simp only [map_mul, aeval_rename_pair_embedding]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero box_power box_scalar_multiple) card_le_two_pow_threshold) complex_expression_le_bound)
  obtain ⟨a, ha, n⟩ := gen ρ (nonvanishing_eval_implies_nonzero_poly r2) r1
  obtain ⟨O, r, P, m, rfl⟩ := exists_valuation_reduction (nonzero_map_degree_le choice_I2_lower_bound a)
  obtain ⟨term_one_x, total_scale⟩ := real_inequality_convexity O r P m n
  change aeval _ _ ≠ 0 at total_scale
  simp only [map_mul, aeval_rename_pair_embedding, mul_ne_zero_iff] at total_scale
  have j := fun s t => P.height_monotone_under_map_reduction_ring_height_bounds (ξ := four_vector_interleave x y x' y' ∘ Prod.mk s) (η := four_vector_interleave x y x' y' ∘ Prod.mk t) (fun _ => term_one_x _) fun _ => term_one_x _
  exact ⟨_, r ∘ y', ⟨ha, r ∘ y, r ∘ x', c1 _ _ (j 0 1) total_scale.1.1.1, c2 _ _ (j 2 1) total_scale.1.1.2, matrix_divisibility_implies_subspace_preservation _ _ (j 2 3) total_scale.1.2⟩, j 0 3, total_scale.2⟩
theorem iterative_composition_bound (bounded_cover_monotone : pairwise_projection_bound) (N : ℕ) : ∃ c : ℕ, ∀ (S : Set (lie_adjoint_and_bilinear_forms N)) (f f' : ℕ → E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (L W i ρ : ℕ) (U h₀ : ℝ) (Ω : Type)
    [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (ξ η : Fin N → Ω), construction_data_foundations f L W U → construction_data_foundations f' L W U → (iterate_system f' 0 i).d = (iterate_system f 0 i).d → i ≤ L → 1 ≤ ρ →
    ρ * c ≤ i → 0 ≤ h₀ → filtered_ring_structure_witt_verschiebung_filtration S (W ^ ρ) → Top S (Sum.elim ξ η) → period_lift_condition ξ → range η ⊆ epsilon_closure (range ξ) →
    approximation_existence_algebraic_independence_heights_3 ξ η (W ^ (2 * i * c)) (fun a b => density_condition_good_points_density f 0 i a ∧ density_condition_good_points_density f' 0 i b ∧ vector_height (orbit_action f 0 a i) ≤ U ∧ ∀ l, pair_height (orbit_action f' 0 b i l) ≤ h₀) →
      poly_degree_bound_structure ξ η (W ^ (2 * i * c + 3 * i + 2)) fun a b => density_condition_good_points_density f 0 i a ∧ density_condition_good_points_density f' 0 i b ∧
        ∀ l, pair_height (orbit_action f' 0 b i l) ≤ (1 + 1 / (W ^ ρ : ℕ)) * h₀ + W ^ (ρ * c) * (U + vector_height (orbit_action f 0 a i)) :=
  (bounded_cover_monotone N).imp fun c bounded_cover_monotone S f f' L W i ρ U h₀ Ω _ _ ξ η s s' e l r1 r2 h0 d t i' al g => by
  have h := s.two
  have l' : 0 + i ≤ L := by omega
  have d' := power_le_exp_ge_two h (s.product_degree_bounds_product_degree_height_induction l').2 (b := c) le_rfl
  obtain ⟨o, o'⟩ := g.domain_membership fun _ _ p => ⟨p.1, p.2.1⟩
  refine (((basis_element_gives_witness (iterate_product_nonzero_iff.1 o) (s.product_total_degree_bound_product_degree_height_induction l')).swap.holds_for_and (basis_element_gives_witness (iterate_product_nonzero_iff.1 o') (s'.product_total_degree_bound_product_degree_height_induction l'))).holds_for_and
    (bounded_cover_monotone S _ _ Ω ξ η (W ^ ρ) U h₀ (two_le_power h r1) ((power_le_exp_ge_two h le_rfl r2).trans (s.product_degree_bounds_product_degree_height_induction l').1) e s.one h0 d t i'
      (fun l => mem_closure_iff_algebraic.1 (al ⟨l, rfl⟩)) (g.mono (fun a b p => ⟨s.function_pullback_morphism l' p.1, s'.function_pullback_morphism l' p.2.1, by
        rw [p.1.iterate_system.2, p.2.1.iterate_system.2]; exact p.2.2⟩) d'))).mono (fun a b ⟨⟨p, p'⟩, q⟩ => ?_)
    (sum_le_exp_ge_two h (sum_le_exp_ge_two h le_rfl le_rfl (c := 3 * i + 1) (by omega)) d' (by omega))
  have p := iterate_product_nonzero_iff.2 p
  have p' := iterate_product_nonzero_iff.2 p'
  have := q (s.function_pullback_morphism l' p) (s'.function_pullback_morphism l' p')
  rw [p.iterate_system.2, p'.iterate_system.2, ← Nat.cast_pow, ← pow_mul, Nat.cast_pow W (ρ * c)] at this
  exact ⟨p, p', this⟩
section
variable {α : Type} (T : α → α → Prop)
def transitive_closure_n_steps (n : ℕ) : α → α → Prop := Nat.rec Eq (fun _ R a c => a = c ∨ ∃ b, T a b ∧ R b c) n
variable {T}
theorem transitive_closure_n_steps.up {n : ℕ} : ∀ {a b}, transitive_closure_n_steps T n a b → transitive_closure_n_steps T (n + 1) a b ∧ ∀ c, T b c → transitive_closure_n_steps T (n + 1) a c := by
  induction n with
  | zero => rintro a _ rfl; exact ⟨.inl rfl, fun c h => .inr ⟨c, h, rfl⟩⟩
  | succ n ih =>
    rintro a b (rfl | ⟨d, h, k⟩)
    · exact ⟨.inl rfl, fun c h => .inr ⟨c, h, .inl rfl⟩⟩
    · exact ⟨.inr ⟨d, h, (ih k).1⟩, fun c l => .inr ⟨d, h, (ih k).2 c l⟩⟩
theorem ramsey_all_set_countable {a : α} {n : ℕ} (h : {c | transitive_closure_n_steps T n a c}.encard ≤ n) : ∃ m < n, ∀ c, Relation.ReflTransGen T a c → transitive_closure_n_steps T m a c := by
  by_contra! H
  have : ∀ m ≤ n, ((m + 1 : ℕ) : ℕ∞) ≤ {c | transitive_closure_n_steps T m a c}.encard := fun m => by
    induction m with
    | zero => exact fun _ => one_le_encard_iff_nonempty.2 ⟨a, rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, p, q⟩ : ∃ c, transitive_closure_n_steps T (m + 1) a c ∧ ¬ transitive_closure_n_steps T m a c := by
        by_contra! K
        obtain ⟨c, p, q⟩ := H m hm
        refine q ?_
        clear q
        induction p with
        | refl => exact K a (.inl rfl)
        | tail _ t i => exact K _ (i.up.2 _ t)
      rw [Nat.cast_succ]
      exact (add_le_add (ih (by omega)) le_rfl).trans ((encard_insert_of_notMem q).ge.trans
        (encard_le_encard (insert_subset p fun _ k => (transitive_closure_n_steps.up k).1)))
  have := (this n le_rfl).trans h
  norm_cast at this; omega
end

end height_chain_conjectures.K
