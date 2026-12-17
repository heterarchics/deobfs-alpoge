import Proofs.intertwining_galois_transfer

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework.G
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.arithmetic_galois_representation_data
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound map_int_to_rat)
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {c : chart_data_structure D} {Y : good_element_structure_graded_factorization_step} {reflection_fixes_v : analytic_division_lemma} {T : structure_equiv_lift} (K : (exists_decomposition c Y reflection_fixes_v).germ_data_structure T)

theorem projection_smul_invariant (s : ℂˣ) (x : T.X) : (K.pt.symm (s • x)).2 = (K.pt.symm x).2 := by
  obtain ⟨⟨t, y⟩, rfl⟩ := K.pt.surjective x
  rw [K.sc, K.pt.symm_apply_apply, K.pt.symm_apply_apply]
theorem eq_scaled_up (x : T.X) : x = (K.pt.symm x).1 • K.pt (1, (K.pt.symm x).2) := by rw [K.sc, mul_one]; exact (K.pt.apply_symm_apply x).symm
theorem g_indexed_property_equiv {M : ℕ} {P : T.G → Prop} : (∀ γ ∈ conjugation_refl.OpSubgroupStructure M, P (K.g γ)) ↔ ∀ g, ∀ γ ∈ D.tag_of M, (K.g.symm g).1.1 = map_int_to_rat γ.1 → P g :=
  ⟨fun h g γ a e => K.g.apply_symm_apply g ▸ h _ (conjugation_refl.lift_zero_mem.2 ⟨γ, a, (one_mul _).trans (e.trans (mul_one _).symm)⟩), fun h g m =>
    let ⟨γ, a, e⟩ := conjugation_refl.lift_zero_mem.1 m; h _ γ a ((congrArg (·.1.1) (K.g.symm_apply_apply g)).trans ((one_mul _).symm.trans (e.trans (mul_one _))))⟩
open scoped Classical in
def subtype_lift (y : vec_2 D.n ℝ) : D.X := if h : y ∈ D.X then ⟨y, h⟩ else ⟨_, zero_mem_V⟩
theorem subtype_lift_eq {y : vec_2 D.n ℝ} (h : y ∈ D.X) : subtype_lift y = ⟨y, h⟩ := dif_pos h
def ideal_O_mul_vec_closed (J : intertwining_matrix_structure_galois_transfer_and_transition_matrices (D := D) (D' := D) 1 1) (n : c.N = good_dim D.L D.y₀) : arithmetic_data_structure_arithmetic_galois_representation_data T D where
  pr x := (K.pt.symm x).2.1
  mat := (Units.coeHom _).comp ((exists_renaming_subgroup D).subtype.comp K.g.symm.toMonoidHom)
  im := ⟨(Set.range_subset_iff.2 fun x => (K.pt.symm x).2.2).antisymm fun y h => ⟨K.pt (1, ⟨y, h⟩), congrArg (·.2.1)
    (K.pt.symm_apply_apply _)⟩, fun x x' => ⟨fun e => ⟨(K.pt.symm x').1 * (K.pt.symm x).1⁻¹, by
      rw [mul_smul, inv_smul_eq_iff.2 (eq_scaled_up K x), show (K.pt.symm x).2 = (K.pt.symm x').2 from Subtype.ext e]
      exact eq_scaled_up K x'⟩, fun ⟨s, e⟩ => by rw [e, projection_smul_invariant]⟩⟩
  inj := ⟨Units.val_injective.comp (Subtype.val_injective.comp K.g.symm.injective), fun α => ⟨fun ⟨g, e⟩ => e ▸ (automorphism_is_inverse_pair (K.g.symm g)).mul_preservation,
    fun ⟨_, _, a, β, b, e, e', _⟩ => ⟨K.g ⟨⟨α, β, e', e⟩, a, b⟩, congrArg (·.1.1) (K.g.symm_apply_apply _)⟩⟩⟩
  eqv g x := by
    obtain ⟨s, e, -⟩ := K.act (K.g.symm g) (K.pt.symm x).2
    rw [K.g.apply_symm_apply] at e
    rw [congrArg (g • ·) (eq_scaled_up K x), T.mapped_G_satisfies_condition, projection_smul_invariant, ← projection_smul_invariant K s, ← e, K.pt.symm_apply_apply]
    rfl
  op A := (K.op A).trans (exists_congr fun _ => and_congr_right fun _ => g_indexed_property_equiv K (P := (· ∈ A)))
  can := ⟨K.can.1, K.can.2.trans n⟩
  sec y := K.pt (1, subtype_lift y)
  sc y h := ⟨by rw [K.pt.symm_apply_apply, subtype_lift_eq h], fun g => by
    obtain ⟨s, e, k⟩ := K.act (K.g.symm g) ⟨y, h⟩
    rw [K.g.apply_symm_apply] at e
    exact ⟨s, (congrArg (fun z => K.pt (1, z)) (subtype_lift_eq ((K.g.symm g).2.1.2 y h))).trans (e.trans (by rw [subtype_lift_eq h])),
      k.trans (congrArg (· ^ _) (determinant_eval_identity c Y _ _))⟩⟩
  theta_specialization M i f p := by
    have q : ∀ {f} (m : f ∈ D.tempered_analytic_functions), (exists_decomposition c Y reflection_fixes_v).symplectic_change_of_basis (conjugation_refl.OpSubgroupStructure M) (T.k * i) (mk m) ↔ D.symplectic_change_of_basis M (T.k * i) f := fun m =>
      equivalence_galois_transfer_and_transition_matrices c Y reflection_fixes_v conjugation_refl J m fun y => by rw [hom_identity_action, Pi.one_apply, inv_one, one_pow, mul_one]; rfl
    refine ⟨fun k => (K.theta_specialization _ ⟨M, p, le_rfl⟩ i _ ((q k.1).2 k)).imp fun l => .imp fun a => .imp fun b e => ⟨fun z => ⟨(e.1 z).1,
      (g_indexed_property_equiv K (P := fun g => T.ρ g (b z) = b z)).1 (e.1 z).2⟩, fun y h => by rw [subtype_lift_eq h]; exact e.2 ⟨y, h⟩⟩, fun ⟨l, a, b, u, e⟩ => ?_⟩
    choose F hF using K.jet_implies
    replace e : ∀ y : D.X, f y = ∑ z, a z * T.ev (K.pt (1, y)) (b z) := fun y => (e _ y.2).trans (by rw [subtype_lift_eq y.2])
    refine (q (membership_preserved_on_X (sum_preserves_S Finset.univ fun z => (symplectic_family_condition D).smul_mem (action_membership (F (b z))) (a z)) fun y h => (e ⟨y, h⟩).trans
      (Finset.sum_congr rfl fun z _ => congrArg (a z * ·) ((extend_by_zero_on_subtype _ h).trans (hF _ _)).symm))).1 fun (g : exists_renaming_subgroup D) m => (equivariance_characterization c Y reflection_fixes_v g).2 fun y =>
        (e (g • y)).trans (.trans ?_ (congrArg _ (e y).symm))
    obtain ⟨s, k, k'⟩ := K.act g y
    rw [Finset.mul_sum, pow_mul, ← k'.trans (congrArg (· ^ _) (determinant_eval_identity c Y g y))]
    refine Finset.sum_congr rfl fun z _ => (congrArg (a z * T.ev · _) k).trans ?_
    have r := T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action (K.g g) (b z) (K.pt (1, y))
    rw [show T.ρ (K.g g) (b z) = b z from (g_indexed_property_equiv K (P := fun g => T.ρ g (b z) = b z)).2 (u z).2 g m] at r
    exact (congrArg (a z * ·) (((u z).1 s _).trans (congrArg (_ * ·) r))).trans (mul_left_comm _ _ _)
theorem is_fixed_by_l (J₁ n) {α β j} (h : matrix_inverse_pair D D' α β) (J : intertwining_matrix_structure_galois_transfer_and_transition_matrices α j) (C : D'.galois_descent_data_approximation_admissibility) {M w e : ℕ} (p : 0 < M) (d : 3 ∣ M) (wt : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D' M (C.θ M) w)
    (k : T.k = w * (e + 1)) : ∃ m, Is (ideal_O_mul_vec_closed K J₁ n) α C M m ∧ ∃ (ε : m.κ ≃ (Fin (e + 1) → Fin (C.r M))) (s : ℂ), ∀ y ∈ D.X, ∀ i,
      T.ev ((ideal_O_mul_vec_closed K J₁ n).sec y) (m.z i) = ∏ l, C.θ M (transpose_2 α y) (ε i l) * (s * (j y)⁻¹ ^ w) := by
  obtain ⟨s, θ, s0, hθ, b⟩ := approximation_main_estimate c Y reflection_fixes_v h J C p d wt
  obtain ⟨m, ε, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, E, transfer_integral_closure⟩ := K.product_height _ _ _ _ _ e b k
  replace double_poly_map := fun y i => (double_poly_map y i).trans (Finset.prod_congr rfl fun l _ => hθ y (ε i l))
  obtain ⟨ζ, integer_matrix_one, total_scale⟩ := transcendence_flatness_framework.P.algebraic_fixed_point ((E.finite_toSet.image Subtype.val).insert (C.ζ M)) (Set.forall_mem_insert.2
    ⟨(C.base M p d).2, Set.forall_mem_image.2 fun a _ => mem_algebraicClosure_iff.1 a.2⟩)
  refine ⟨m, ⟨fun g => ((congrArg (· ∈ m.Γ) (K.g.apply_symm_apply g)).to_iff.symm.trans (m1 _)).trans h.lift_zero_mem, ⟨e, ε, fun x =>
    ⟨(K.pt.symm x).1 * (s * (j (K.pt.symm x).2.1)⁻¹ ^ w) ^ (e + 1), fun i => (congrArg (T.ev · _) (eq_scaled_up K x)).trans
      ((m.integer_matrix_one i _ _).trans ?_)⟩, ad_J_is_idempotent_cubed, galois_division_valuation⟩, ζ, (integer_matrix_one.tower_top (A := ℚ)).isAlgebraic, fun σ y y' u a q r => ?_⟩, ε, s, fun y q i =>
        (congrArg (fun z => T.ev (K.pt (1, z)) _) (subtype_lift_eq q)).trans (double_poly_map ⟨y, q⟩ i)⟩
  · beta_reduce
    rw [double_poly_map, pow_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_assoc, mul_comm (∏ l, _)]
    rfl
  have p_adic_prime_nonzero : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  obtain ⟨Φ, f1, f2, l_fixes_vector_c⟩ := transfer_integral_closure σ _ _ (fun b t => transcendence_flatness_framework.P.ring_aut_fixes_primitive_root (total_scale _ (.inr ⟨b, t, rfl⟩)) a) (property_under_scaling c Y reflection_fixes_v h J C p d q)
    (fun N => h.le (dvd_mul_right M N)) fun (y y' : D.X) ⟨v, t, t'⟩ => by
      rw [mul_one] at t'
      have := tensor_factorization_of_related_vectors ((C.ex M σ p d (transcendence_flatness_framework.P.ring_aut_fixes_primitive_root (total_scale _ (.inl rfl)) a)).2 _ _ v t (transfer_structure_congruence.relation_M_transitive t' r)).2.2 ((map_ne_zero σ).2 (p_adic_prime_nonzero y)) (p_adic_prime_nonzero y')
      simp only [← map_mul, ← hθ] at this
      exact this
  refine ⟨Φ, f1, f2, fun N A t l x x' v a b => ?_⟩
  have := l_fixes_vector_c N A t (fun γ m => (h.lift_zero_mem.1 (h.le (dvd_mul_left N M) m)).elim fun δ k => l _ δ k.1 ((congrArg (α * ·.1.1)
    (K.g.symm_apply_apply γ)).trans k.2)) _ _ (K.pt.symm x).1 (K.pt.symm x').1 ⟨v, a, b⟩
  rwa [Prod.mk.eta, Prod.mk.eta, K.pt.apply_symm_apply, K.pt.apply_symm_apply] at this

theorem trivial_property_from_hypotheses_bundle (Y : good_element_structure_graded_factorization_step) : main_conjunction_galois_analytic_division_framework := fun iterated_power_tower_bounded_height_finiteness reflection_fixes_v list_to_fin_function => by
  have coordinate_growth_bound : ∀ {D D' : data_bundle_almost_complex_lattice_automorphic} {α β}, matrix_inverse_pair D D' α β → ∃ j, intertwining_matrix_structure_galois_transfer_and_transition_matrices α j ∧ (D = D' → α ≍ (1 : sq_matrix D.n ℚ) → j = 1) := fun h =>
    h.mul_preservation.elim fun d k => let ⟨j, a, b, c, e, _, f, g⟩ := list_to_fin_function _ _ d _ k; ⟨j, ⟨a, b, c, f, g⟩, e⟩
  have J₁ : ∀ D : data_bundle_almost_complex_lattice_automorphic, intertwining_matrix_structure_galois_transfer_and_transition_matrices (D := D) (D' := D) 1 1 := fun D => (coordinate_growth_bound conjugation_refl).elim fun j k => k.2 rfl .rfl ▸ k.1
  have key : ∀ {D D' : data_bundle_almost_complex_lattice_automorphic} {α β j}, matrix_inverse_pair D D' α β → intertwining_matrix_structure_galois_transfer_and_transition_matrices α j → ∀ (C : D'.galois_descent_data_approximation_admissibility) {M w}, 0 < M → 3 ∣ M → good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D' M (C.θ M) w → ∀ e,
      ∃ (c : chart_data_structure D) (T : structure_equiv_lift), c.N = good_dim D.L D.y₀ ∧ T.k = w * (e + 1) ∧ Nonempty ((exists_decomposition c Y reflection_fixes_v).germ_data_structure T) := fun {D D' α β j} h J C M w p d wt e => by
    obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.matrix_entry_bound_conjTranspose D) (Y.matrix_entry_bound_conjTranspose D')
    obtain ⟨_, θ, -, -, m⟩ := approximation_main_estimate c Y reflection_fixes_v h J C p d wt
    obtain ⟨T, k⟩ := iterated_power_tower_bounded_height_finiteness (exists_decomposition c Y reflection_fixes_v) _ ⟨⟨_, w, _, e, θ, m.tocartan_matrix_condition, rfl⟩, co_y_x_fixed_by_l_and_pm c Y reflection_fixes_v h J C⟩
    have := (Y.action_preserves_subspace_and_rank D D' α ⊤ _ h.lift_map_ring_equiv_compat matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.top_divides_y0).2.2.1
    rw [Submodule.map_top, LinearMap.range_eq_top.2 fun x => ⟨β *ᵥ x, (mulVec_mulVec _ _ _).trans (by rw [h.2.2.2, one_mulVec])⟩,
      show D.product_height ⊤ D.y₀ = good_dim D.L D.y₀ by rw [data_bundle_almost_complex_lattice_automorphic.product_height, show real_span_lie (⊤ : nat_le_mul_class D.n) = ⊤ from top_unique fun _ _ => L.mem_real_span_top, top_inf_eq]; rfl] at this
    exact ⟨c, T, (Nat.succ.inj (J.wr c c').1).symm.trans ((Y.wz D' M _ _ _ p d (C.base M p d).1 c' _ (h.1.2 _ zero_mem_V)).1.trans this), k⟩
  refine ⟨fun D l D' C α M p_adic_prime_nonzero h => ?_, fun D C M p d => ?_⟩
  · choose β v using fun i => (h i).1.elim fun _ ⟨_, a, β, b, e, e', _⟩ => (⟨β, a, b, e, e'⟩ : ∃ β, matrix_inverse_pair D (D' i) (α i) β)
    choose j J _ using fun i => coordinate_growth_bound (v i)
    choose w wt using fun i => ((C i).base _ (h i).2.1 (h i).2.2).1.full
    choose e he using fun i => Nat.exists_eq_succ_of_ne_zero (Finset.prod_pos (s := Finset.univ.erase i) fun i _ => (wt i).1).ne'
    replace he : ∀ i, ∏ i, w i = w i * (e i + 1) := fun i => (Finset.mul_prod_erase _ w (Finset.mem_univ i)).symm.trans (congrArg _ (he i))
    obtain ⟨c, T, n, k, ⟨K⟩⟩ := key (v ⟨0, p_adic_prime_nonzero⟩) (J _) (C _) (h _).2.1 (h _).2.2 (wt _) (e ⟨0, p_adic_prime_nonzero⟩)
    exact ⟨T, ideal_O_mul_vec_closed K (J₁ D) n, fun i => (is_fixed_by_l K _ n (v i) (J i) (C i) (h i).2.1 (h i).2.2 (wt i) (k.trans ((he _).symm.trans (he i)))).imp
      fun _ => And.left⟩
  obtain ⟨w, wt⟩ := (C.base M p d).1.full
  obtain ⟨c, T, n, k, ⟨K⟩⟩ := key conjugation_refl (J₁ D) C p d wt 0
  obtain ⟨m, a, ε, s, b⟩ := is_fixed_by_l K (J₁ D) n conjugation_refl (J₁ D) C p d wt k
  exact ⟨T, _, m, a, (k.trans (mul_one w)).symm ▸ wt, ε.trans (Equiv.funUnique (Fin 1) _), s, fun y q i => (b y q i).trans (by
    simp [hom_identity_action, mul_comm])⟩

end almost_complex_lattice_automorphic.galois_analytic_division_framework.G
