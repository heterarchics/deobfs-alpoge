import Proofs.graded_alg_hom_iterated
import Proofs.special_set_lift
import Proofs.antisymmetric_lie_algebra

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.B
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups automorphic_transfer_framework automorphic_transfer_framework.L automorphic_transfer_framework.augmented_filter_structure
open matrix_quadratic_form_bounds (matrix_over triplet_structure)
open theta_series_lie_algebra (extended_siegel_domain)
variable {g r j : ℕ} {B : augmented_filter_structure g} {B' : augmented_filter_structure (g * j)} {e : Fin j × Fin B.D.n ≃ Fin B'.D.n}
  {b : Fin B.transfer_structure_transfer_structure_and_integral_closure.n → matrix_over g ℤ} {b' : Fin B'.transfer_structure_transfer_structure_and_integral_closure.n → matrix_over (g * j) ℤ}

theorem equiv_map_injective {R : Type} : Function.Injective (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing (R := R) e) := fun x y h => funext fun i => funext fun k => by
  simpa only [fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing, Equiv.symm_apply_apply] using congrFun h (e (i, k))
theorem equiv_map_left_inverse {R : Type} (z : vec_2 B'.D.n R) : fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e (fun i k => z (e (i, k))) = z := funext fun k =>
  congrArg z (e.apply_symm_apply k)
theorem poly_eq_of_sum_type {R : Type} {n : ℕ} {B : augmented_filter_structure n} {z w : vec_2 B.E.n R} (h : z ∘ (B.e ∘ .inl) = w ∘ (B.e ∘ .inl))
    (h' : z ∘ (B.e ∘ .inr) = w ∘ (B.e ∘ .inr)) : z = w := funext fun i => by
  obtain ⟨i | i, rfl⟩ := B.e.surjective i
  exacts [congrFun h i, congrFun h' i]
section
variable {R S : Type} [Field R] [CharZero R] [Field S] {x x' : Fin j → vec_2 B.E.n R} {z z' : vec_2 B'.E.n R}
variable (e b b') in
def respects_quadratic_scaling {R : Type} [Field R] (x : Fin j → vec_2 B.E.n R) (z : vec_2 B'.E.n R) : Prop :=
  threshold_count R b' (z ∘ (B'.e ∘ .inl)) = polynomial_nat_bounded_by_power R j (fun i => threshold_count R b (x i ∘ (B.e ∘ .inl))) ∧
    z ∘ (B'.e ∘ .inr) = fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e fun i => x i ∘ (B.e ∘ .inr)
omit [CharZero R] in
theorem eval_map_ring_hom_linear_algebra_transfer {n g : ℕ} (b : Fin n → matrix_over g ℤ) (f : R →+ S) (x : vec_2 n R) : threshold_count S b (f ∘ x) = (threshold_count R b x).map f := by
  ext p q
  simp only [rank_equals_kR, Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_sum, mul_comm _ (Int.cast _),
    ← zsmul_eq_mul, map_zsmul, Function.comp_apply]
omit [CharZero R] in
theorem respects_quadratic_scaling.map (h : respects_quadratic_scaling e b b' x z) (f : R →+ S) : respects_quadratic_scaling e b b' (fun i => f ∘ x i) (f ∘ z) :=
  ⟨(eval_map_ring_hom_linear_algebra_transfer b' f _).trans ((congrArg (Matrix.map · f) h.1).trans ((vec_block_diag_map_ring_hom f.map_zero j _).trans
    (congrArg _ (funext fun _ => (eval_map_ring_hom_linear_algebra_transfer b f _).symm)))), congrArg (f ∘ ·) h.2⟩
variable (m : main_structure_graded_algebra_evaluation_complex B.transfer_structure_transfer_structure_and_integral_closure b B.π) (m' : main_structure_graded_algebra_evaluation_complex B'.transfer_structure_transfer_structure_and_integral_closure b' B'.π)
include m' in
theorem respects_quadratic_scaling.relation_B_unique (h : respects_quadratic_scaling e b b' x z) (h' : respects_quadratic_scaling e b b' x z') : z = z' := poly_eq_of_sum_type (m'.coord_injective (h.1.trans h'.1.symm)) (h.2.trans h'.2.symm)
include m
theorem respects_quadratic_scaling.inj (h : respects_quadratic_scaling e b b' x z) (h' : respects_quadratic_scaling e b b' x' z) : x = x' := funext fun i =>
  poly_eq_of_sum_type (m.coord_injective (congrFun (pure_graded_alg_hom_injective j (h.1.symm.trans h'.1)) i)) (congrFun (equiv_map_injective (h.2.symm.trans h'.2)) i)
include m'
omit [CharZero R] in
theorem respects_quadratic_scaling.commutator_x (p : fast_growing_bounds_algebraic.U.product_dimension_structure e) (h : respects_quadratic_scaling e b b' x z) (h' : respects_quadratic_scaling e b b' x' z') :
    respects_quadratic_scaling e b b' (fun i => ad B.E.L R (x i) *ᵥ x' i) (ad B'.E.L R z *ᵥ z') := ⟨by
  rw [left_inclusion_is_embedding B'.prod_card_bound, m'.commutator_x, h.1, h'.1, ← map_mul, ← map_mul, ← map_sub]
  exact congrArg _ (funext fun i => by rw [left_inclusion_is_embedding B.prod_card_bound, m.commutator_x]; rfl), by
  rw [right_inclusion_is_embedding B'.prod_card_bound, h.2, h'.2, p.1]
  exact congrArg _ (funext fun i => (right_inclusion_is_embedding B.prod_card_bound _ _ _).symm)⟩
variable (e R) in
theorem exists_equivalence_x : ∃ t : (Fin j → vec_2 B.E.n R) →ₗ[R] vec_2 B'.E.n R, ∀ x, respects_quadratic_scaling e b b' x (t x) := by
  choose s hs using fun x : Fin j → vec_2 B.E.n R => m'.coord_surjective_onto_special (pure_graded_property_lift j (fun i => threshold_count R b (x i ∘ (B.e ∘ .inl))) fun _ => m.coord_is_special _)
  obtain ⟨t, h⟩ : ∃ t : _ → vec_2 B'.E.n R, ∀ x, respects_quadratic_scaling e b b' x (t x) :=
    ⟨fun x => probability_x B'.e (s x) _, fun x => ⟨(congrArg _ (projection_recovery _ _)).trans (hs x), cross_projection_vanishes _ _⟩⟩
  refine ⟨⟨⟨t, fun x y => (h _).relation_B_unique m' ⟨?_, congrArg₂ (· + ·) (h x).2 (h y).2⟩⟩, fun c x => (h _).relation_B_unique m' ⟨?_, congrArg (c • ·) (h x).2⟩⟩, h⟩
  · rw [Pi.add_comp, map_add, (h x).1, (h y).1, ← map_add]
    exact congrArg _ (funext fun i => (map_add _ _ _).symm)
  · refine (map_smul _ c (t x ∘ _)).trans ?_
    rw [(h x).1, ← map_smul]
    exact congrArg _ (funext fun i => (map_smul (threshold_count R b) c (x i ∘ _)).symm)
end
theorem left_inverse_of_evaluation_map (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (p : fast_growing_bounds_algebraic.U.product_dimension_structure e) : ∃ q t, transfer_structure_linear_algebra_transfer (E := B.E) (F := B'.E) q t ∧
    ∀ x : Fin j → B.P r, (∀ i, (x i).1 ∈ extended_siegel_domain g r) → B'.shifted_value (diophantine_approximation_bounds_7.reindex_family_via_equiv_structure_transfer_via_reindexing e x) = t fun i => B.shifted_value (x i) := by
  obtain ⟨b, -, m⟩ := good_config_implies_basis B.pi_single_one_degree_bound
  obtain ⟨b', -, m'⟩ := good_config_implies_basis B'.pi_single_one_degree_bound
  obtain ⟨q, hq⟩ := exists_equivalence_x e ℚ m m'
  obtain ⟨t, ht⟩ := exists_equivalence_x e ℝ m m'
  refine ⟨q, t, ⟨fun x y h => (ht x).inj m (h ▸ ht y), fun x y => ((hq x).commutator_x m m' p (hq y)).relation_B_unique m' (hq _),
    fun x y => ((ht x).commutator_x m m' p (ht y)).relation_B_unique m' (ht _), fun φ x => ((ht x).map φ.toAddMonoidHom).relation_B_unique m' (hq _),
    fun x => ((hq x).map (Rat.castHom ℝ).toAddMonoidHom).relation_B_unique m' (ht _)⟩, fun x h => respects_quadratic_scaling.relation_B_unique m' ⟨?_,
      (cross_projection_vanishes _ _).trans (congrArg (fast_growing_bounds_algebraic.U.reindex_family_via_equiv_structure_transfer_via_reindexing e) (funext fun i => (cross_projection_vanishes (e := B.e) _ (x i).2).symm))⟩ (ht _)⟩
  have c := block_diag_real_map_decomposition a h
  rw [m'.cast_to_complex (theta_series_lie_algebra.delta_i _) (theta_series_lie_algebra.lie_ideal_dimension_bounds.block_matrix_symm_posdef j _ h).2, funext fun i => m.cast_to_complex (theta_series_lie_algebra.delta_i _) (h i).2] at c
  simp only [compose_inl_eq_pi, projection_recovery]
  exact smul_right_injective _ two_ne_zero (c.trans (map_smul (polynomial_nat_bounded_by_power ℝ j) (2 : ℝ) fun i => threshold_count ℝ b (B.π (theta_series_lie_algebra.delta_i (x i).1))))
theorem update_sub_single {α X : Type} [AddGroup X] (f : α → X) (p : Fin j → α) (i : Fin j) (z : α) :
    ((fun k => f (Function.update p i z k)) - fun k => f (p k)) = Pi.single i (f z - f (p i)) := funext fun k => by
  rcases eq_or_ne k i with rfl | h <;> simp [*]

theorem fromBlocks_2 (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (d : submodule_correspondence_property) : product_structure_property := fun g r j B B' e p => by
  have X : ∀ x : Fin j → B.P r, diophantine_approximation_bounds_7.reindex_family_via_equiv_structure_transfer_via_reindexing e x ∈ B'.X (r * j) ↔ ∀ i, x i ∈ B.X r := fun x =>
    ⟨fun h i => ⟨block_diag_membership_component j _ h.1 i, (p.2.1 fun i => (x i).2).1 h.2 i⟩, fun h => ⟨theta_series_lie_algebra.lie_ideal_dimension_bounds.block_matrix_symm_posdef j _ fun i => (h i).1, (p.2.1 _).2 fun i => (h i).2⟩⟩
  obtain ⟨q, t, L, f⟩ := left_inverse_of_evaluation_map (r := r) a p
  refine ⟨fun x z h => funext fun i => Prod.ext (congrFun (block_diag_injective_linear_algebra_transfer j (congrArg Prod.fst h)) i) 
      (congrFun (equiv_map_injective (e := e) (a₁ := fun i => (x i).2) (a₂ := fun i => (z i).2) (congrArg Prod.snd h)) i),
    X, ?_, fun l x i o => ?_, fun l x₀ x o w => ?_⟩
  · obtain ⟨𝔨, h⟩ := unit_avoidance_subset (g := g) (r := r) (j := j) a
    refine ⟨(𝔨, ⊤), fun z => ⟨fun o => ?_, ?_⟩⟩
    · obtain ⟨m, T, u⟩ := (h _).1 o.1
      exact ⟨membership_X_r_iff m o.2.1, fun i => (T i, fun k => z.2 (e (i, k))), Prod.ext u (equiv_map_left_inverse _)⟩
    · rintro ⟨m, x, rfl⟩
      exact ⟨(h _).2 ⟨m.1, _, rfl⟩, maps_into_E_X m, fun _ _ _ _ => trivial, mem_real_span_top⟩
  · have m := (X x).1 (membership_X_r_iff o.1.1 o.2.1)
    obtain ⟨𝔨, n, h⟩ := box_sum_over_finite_set a o.1 i
    obtain ⟨k, n', h'⟩ := L.box_sum_over_finite_set (f x (fun i => (m i).1) ▸ o.2) (maps_into_E_X (m i))
    refine ⟨(𝔨, k), ⟨n, n'⟩, Set.ext fun z => ?_⟩
    have c : ∀ u : ∀ k, Function.update x i z k ∈ B.X r, (theta_series_lie_algebra.to_onnf_abbrev z.1 - theta_series_lie_algebra.to_onnf_abbrev (x i).1 ∈ theta_series_lie_algebra.cons_bit 𝔨 ↔
        theta_series_lie_algebra.to_onnf_abbrev (diophantine_approximation_bounds_7.reindex_family_via_equiv_structure_transfer_via_reindexing e (Function.update x i z)).1 - theta_series_lie_algebra.to_onnf_abbrev (diophantine_approximation_bounds_7.reindex_family_via_equiv_structure_transfer_via_reindexing e x).1 ∈ theta_series_lie_algebra.cons_bit l.1) ∧ (B.shifted_value z - B.shifted_value (x i) ∈ real_span_lie k ↔
        B'.shifted_value (diophantine_approximation_bounds_7.reindex_family_via_equiv_structure_transfer_via_reindexing e (Function.update x i z)) - B'.shifted_value (diophantine_approximation_bounds_7.reindex_family_via_equiv_structure_transfer_via_reindexing e x) ∈ real_span_lie l.2) := fun u => ⟨by
      rw [h, ← update_sub_single (fun z : B.P r => theta_series_lie_algebra.to_onnf_abbrev z.1), map_sub, ← block_diag_complex_linear_map a j _ fun i => (u i).1, ← block_diag_complex_linear_map a j _ fun i => (m i).1]; rfl, by
      rw [h', ← update_sub_single, map_sub, f _ fun i => (u i).1, f _ fun i => (m i).1]⟩
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have u : ∀ k, Function.update x i z k ∈ B.X r :=
        (Function.forall_update_iff x fun _ z => z ∈ B.X r).2 ⟨membership_X_r_iff v.1.1 v.2.1, fun k _ => m k⟩
      exact ⟨⟨((X _).2 u).1, (c u).1.1 v.1.2⟩, maps_into_E_X ((X _).2 u), (c u).2.1 v.2.2⟩
    · have u := (X _).1 (membership_X_r_iff v.1.1 v.2.1)
      have s := ((Function.forall_update_iff x fun _ z => z ∈ B.X r).1 u).1
      exact ⟨⟨s.1, (c u).1.2 v.1.2⟩, maps_into_E_X s, (c u).2.2 v.2.2⟩
  · have s : ∀ r, theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds (⊥ : theta_series_lie_algebra.Sub r) := fun _ S u => (Submodule.mem_bot ℚ).1 u ▸ isSymm_zero
    have n := fun i => ((((dimension_and_lattice_properties_from_hypotheses a y d g r B).2 l x₀).2 o).2.2.1 _ (w i)).1
    have m := fun i => membership_X_r_iff (n i).1.1 (n i).2.1
    have e1 := up a (T := fun i => (x i).1) (fun i => (n i).1) fun i k => by
      simpa only [sub_sub_sub_cancel_right] using sub_mem (w i).1.2 (w k).1.2
    have v := fun i => ((E_fiber_correspondence a d o).2.1 _ (w i)).2
    have e2 := L.up (fun i => (E_fiber_correspondence a d (n i)).1) (fun i k => by
      simpa only [sub_sub_sub_cancel_right] using sub_mem (v i) (v k)) (f x (fun i => (m i).1) ▸ maps_into_E_X ((X x).2 m))
    have g_inverse_lipschitz : ∑ i, theta_series_lie_algebra.product_height (l.1 ⊓ theta_series_lie_algebra.minimal_sub_object (x i).1 ⊓ q_nonneg g r) (x i).1 + ∑ i, B.E.product_height (p_lifts_to_ring l ⊓ B.E.minimal_sub_object (B.shifted_value (x i))) (B.shifted_value (x i)) ≤
        ∑ i, product_height (l ⊓ combined_lie_algebra ⊥ (x i)) (x i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [rank_formula_two_times_dim a (l := l ⊓ combined_lie_algebra ⊥ (x i)) fun A u => o.1.2.1 A u.1, ← ext_orthogonal_bound]
      exact add_le_add le_rfl (rank_inequality_intersection a d y (s r) (n i))
    rw [section_decomposition_coproduct_maps_and_lie_subalgebra_structure a d (s _) ((X x).2 m), ext_orthogonal_bound, f x fun i => (m i).1]
    exact (add_le_add e1 e2).trans (by omega)
end diophantine_approximation_bounds_7.B
